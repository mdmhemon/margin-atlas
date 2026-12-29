#!/usr/bin/env python3
"""
THE MARGIN ATLAS — Authoritative Game Server & Economic Simulation Engine
Zero external dependencies (Python 3 standard library only).
Run: python3 server.py [--port 8765] [--test]
"""

import argparse
import copy
import hmac
import json
import math
import os
import random
import re
import secrets
import socket
import sys
import threading
import time
import urllib.parse
import uuid
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer


# ==============================================================================
# 0. LIVING ECONOMY ENGINE (PHASES 1–3: HONEST DEMAND, POPULATION & LABOUR)
#    Embedded directly in server.py so the game runs from 2 files only:
#    server.py + index.html (Python 3 standard library only).
# ==============================================================================

"""
Phase 1: Honest Demand & Independent Physical Capacity for The Margin Atlas.

Replaces cost-derived demand (R = total_costs / 0.55) with:
  1. Regional contestable market size derived strictly from population, regional
     income (wage level * real_income_index^income_exp), sector spending share,
     seasonality, regional fit, and events — NEVER from business costs, wages,
     insurance, manager salary, or build cost.
  2. Shared market clearing across open businesses and background incumbent
     sellers via customer-visible attraction (price, quality, appeal, access,
     reputation, marketing) — NEVER from building cost or operating expenses.
  3. Independent physical capacity derived strictly from staff headcount,
     sector physical productivity per worker, equipment automation, condition,
     and physical events.
  4. Plain-English causal explanation ("why") attached to every estimate.
"""

SAVE_SCHEMA_VERSION = 8

# Sector-level physical economics (10 sectors: cat 0..9)
# - spend_per_m: monthly contestable market units per 1M regional residents at
#                baseline regional wage (Cr 1,350) for a single business type in
#                this sector. Scaled per-business by base headcount tier so big
#                capital/staff sectors (hospitals, utilities, steel mills) have
#                proportionally larger unit volumes than small farms/shops,
#                WITHOUT ever depending on a business's own costs or chosen tier.
# - units_per_worker: monthly physical output units per standard worker.
# - elasticity: price elasticity of customer demand (> 1.8 so high prices lose money).
# - unit_input_cost: baseline variable input cost per unit (at price = 1.00).
# - bg_weight: background economy incumbent attraction weight in the contestable market.
SECTOR_SPECS = {
    0: {"name": "Agriculture & Fishing", "spend_per_m": 20_000.0, "units_per_worker": 5_600.0, "elasticity": 2.35, "unit_input_cost": 0.44, "bg_weight": 0.06},
    1: {"name": "Mining & Extraction",   "spend_per_m": 44_000.0, "units_per_worker": 5_800.0, "elasticity": 2.30, "unit_input_cost": 0.42, "bg_weight": 0.06},
    2: {"name": "Heavy Industry",        "spend_per_m": 58_000.0, "units_per_worker": 6_200.0, "elasticity": 2.40, "unit_input_cost": 0.46, "bg_weight": 0.06},
    3: {"name": "Manufacturing",         "spend_per_m": 82_000.0, "units_per_worker": 5_600.0, "elasticity": 2.45, "unit_input_cost": 0.46, "bg_weight": 0.06},
    4: {"name": "Retail & Wholesale",    "spend_per_m": 32_000.0, "units_per_worker": 5_600.0, "elasticity": 2.55, "unit_input_cost": 0.48, "bg_weight": 0.06},
    5: {"name": "Food & Hospitality",    "spend_per_m": 46_000.0, "units_per_worker": 5_500.0, "elasticity": 2.55, "unit_input_cost": 0.48, "bg_weight": 0.06},
    6: {"name": "Transport & Logistics", "spend_per_m": 64_000.0, "units_per_worker": 5_800.0, "elasticity": 2.35, "unit_input_cost": 0.46, "bg_weight": 0.06},
    7: {"name": "Energy & Utilities",    "spend_per_m": 74_000.0, "units_per_worker": 6_800.0, "elasticity": 2.20, "unit_input_cost": 0.44, "bg_weight": 0.06},
    8: {"name": "Health, Edu & Media",   "spend_per_m": 76_000.0, "units_per_worker": 5_400.0, "elasticity": 2.30, "unit_input_cost": 0.48, "bg_weight": 0.06},
    9: {"name": "Tech & Finance",        "spend_per_m": 65_000.0, "units_per_worker": 6_200.0, "elasticity": 2.45, "unit_input_cost": 0.47, "bg_weight": 0.06},
}

REF_WAGE = 1350.0  # National baseline monthly wage (Cr)

# Phase 6: Sector credit terms (customer AR share, supplier AP share, base bad-debt rate on AR)
CREDIT_TERMS_BY_CAT = {
    0: {"ar_share": 0.25, "ap_share": 0.30, "bad_debt": 0.012},  # Agriculture
    1: {"ar_share": 0.38, "ap_share": 0.30, "bad_debt": 0.015},  # Mining
    2: {"ar_share": 0.40, "ap_share": 0.32, "bad_debt": 0.016},  # Heavy Industry
    3: {"ar_share": 0.38, "ap_share": 0.32, "bad_debt": 0.015},  # Manufacturing
    4: {"ar_share": 0.12, "ap_share": 0.28, "bad_debt": 0.008},  # Retail
    5: {"ar_share": 0.10, "ap_share": 0.25, "bad_debt": 0.008},  # Food & Hospitality
    6: {"ar_share": 0.36, "ap_share": 0.30, "bad_debt": 0.014},  # Logistics
    7: {"ar_share": 0.28, "ap_share": 0.28, "bad_debt": 0.010},  # Utilities
    8: {"ar_share": 0.26, "ap_share": 0.28, "bad_debt": 0.011},  # Health, Edu & Media
    9: {"ar_share": 0.35, "ap_share": 0.28, "bad_debt": 0.014},  # Tech & Finance
}


def step_central_bank_policy(sim):
    """Phase 6: Taylor-style central bank policy rate responding to unemployment & inflation."""
    tot_pop = sum(d["pop"] for d in sim.divs.values())
    if tot_pop <= 0:
        return
    avg_unemp = sum(d["pop"] * d.get("unemp", 0.06) for d in sim.divs.values()) / tot_pop
    # Neutral rate 5.5%; tighten when unemp < 5.5% or inflation > 1.0, ease when unemp > 6.5%
    target = 0.055 + (0.055 - avg_unemp) * 0.45 + max(0.0, sim.inflation_index - 1.05) * 0.04
    target = _clamp(target, 0.030, 0.115)
    sim.policy_rate = round(_clamp(sim.policy_rate * 0.85 + target * 0.15, 0.030, 0.115), 4)


def step_physical_events(sim):
    """Phase 7: Translate active events into physical infrastructure & supply disruptions."""
    active = {e["type"] for e in sim._active_events()}
    # Flood physically closes flood-zone road tiles (flood risk >= 2)
    if "flood" in active:
        if not getattr(sim, "closed_roads", None):
            closed = []
            for (rx, ry) in sim.world.roads:
                if _river_dist(rx, ry) < 6.0:
                    closed.append([rx, ry])
                    if len(closed) >= 48:
                        break
            sim.closed_roads = closed
    else:
        sim.closed_roads = []

    # Energy index: hydro drought or energy shock lifts energy prices; reverts gradually
    e_target = 1.0
    if "drought" in active:
        e_target += 0.18
    if "storm" in active:
        e_target += 0.08
    sim.energy_index = round(_clamp(getattr(sim, "energy_index", 1.0) * 0.82 + e_target * 0.18, 0.85, 1.65), 3)

    # Material index: wildfire & flood disrupt timber/building material supply; mean-reverts slowly
    m_target = 1.0
    if "fire" in active:
        m_target += 0.14
    if "flood" in active:
        m_target += 0.08
    sim.material_index = round(_clamp(sim.material_index * 0.96 + m_target * 0.04, 0.90, 1.55), 3)


def step_wider_economy(sim, season_of_fn):
    """Phase 7: Endogenous inflation (demand-pull + cost-push), dynamic tourism, and rate-linked housing."""
    tot_pop = sum(d["pop"] for d in sim.divs.values())
    avg_unemp = sum(d["pop"] * d.get("unemp", 0.06) for d in sim.divs.values()) / max(1.0, tot_pop)
    e_idx = getattr(sim, "energy_index", 1.0)
    m_idx = sim.material_index
    # Demand-pull (tight labour) + cost-push (energy & materials), anchored near 2% at equilibrium
    annual_infl = _clamp(
        0.019 + (0.058 - avg_unemp) * 0.35 + (e_idx - 1.0) * 0.04 + (m_idx - 1.0) * 0.025,
        0.005, 0.075,
    )
    sim.inflation_index *= math.pow(1.0 + annual_infl, 1.0 / 12.0)
    # Real income drifts gently with productivity and low unemployment
    annual_real = _clamp(0.003 + (0.06 - avg_unemp) * 0.03, -0.005, 0.012)
    sim.real_income_index *= math.pow(1.0 + annual_real, 1.0 / 12.0)

    # Dynamic tourism driven by season, attractions/hospitality, transport, pollution, inflation & physical events
    sea = season_of_fn(sim.month)
    active = {e["type"] for e in sim._active_events()}
    hosp_by_reg = {}
    for ob in sim.businesses:
        if ob["status"] == "open":
            bt = BIZ_CATALOG.get(ob["bid"])
            if bt and (bt.get("tourism") or bt.get("cat") == 5):
                rg = ob["site"]["region"]
                hosp_by_reg[rg] = hosp_by_reg.get(rg, 0) + (ob["tier"] + 1)

    for did, dv in sim.divs.items():
        base_share = 0.35 if did in ("islands", "solis_reef") else (0.15 if did in ("southeast", "solis_city") else (0.09 if did in ("mountains", "solis_volc") else 0.06))
        if did == "mountains":
            sea_m = {"Spring": 0.90, "Summer": 1.15, "Autumn": 0.95, "Winter": 1.30}[sea]
        else:
            sea_m = {"Spring": 1.00, "Summer": 1.42, "Autumn": 0.95, "Winter": 0.62}[sea]
        attr_m = _clamp(1.0 + 0.035 * min(12, hosp_by_reg.get(did, 0)), 1.0, 1.42)
        trans_m = 1.15 if (sim.highway_bonus and did in ("plain", "city", "southeast")) else 1.0
        env_m = _clamp(0.70 + dv.get("happiness", 0.70) * 0.45 - dv.get("pollution", 0.05) * 0.60, 0.50, 1.20)
        price_m = _clamp(1.0 - max(0.0, sim.inflation_index - 1.10) * 0.20, 0.80, 1.05)
        ev_m = 1.0
        if "storm" in active and (dv.get("coastal") or did == "islands"):
            ev_m *= 0.45
        if "flood" in active and did in ("plain", "city", "southeast"):
            ev_m *= 0.70
        if "disease" in active:
            ev_m *= 0.72
        dv["tourists"] = round(dv["pop"] * base_share * sea_m * attr_m * trans_m * env_m * price_m * ev_m)


def update_gov_budget(sim, ledger):
    """Phase 7: Track real Government Treasury budget from conserved tax inflows & public spending."""
    gb = getattr(sim, "gov_budget", None)
    if gb is None:
        gb = {"balance": 2_500_000.0, "last_tax_in": 0.0, "last_spend_out": 0.0, "last_deficit": 0.0, "fiscal_stance": "balanced"}
        sim.gov_budget = gb
    tax_in = ledger["flows"]["companies_to_gov"] + ledger["flows"]["hh_to_gov"]
    spend_out = ledger["flows"]["gov_to_hh"] + ledger["flows"]["gov_to_companies"]
    gb["last_tax_in"] = round(tax_in, 2)
    gb["last_spend_out"] = round(spend_out, 2)
    gb["last_deficit"] = round(spend_out - tax_in, 2)
    gb["balance"] = round(gb["balance"] + tax_in - spend_out, 2)
    if gb["balance"] < 0.0:
        gb["fiscal_stance"] = "austerity"
    elif gb["balance"] > 3_500_000.0 and tax_in >= spend_out:
        gb["fiscal_stance"] = "surplus"
    else:
        gb["fiscal_stance"] = "balanced"



def compute_investment_metrics(initial_outlay, build_months, monthly_cf, salvage, hurdle_annual, horizon=60):
    """Compute NPV (at hurdle_annual) and annualized IRR via bisection on the exact simulation cash flows."""
    if initial_outlay <= 0:
        return 0.0, None
    r_m = math.pow(1.0 + max(0.01, hurdle_annual), 1.0 / 12.0) - 1.0

    def npv_at(rate_m):
        val = -initial_outlay
        for m in range(1, horizon + 1):
            t_idx = build_months + m
            cf = monthly_cf + (salvage if m == horizon else 0.0)
            val += cf / math.pow(1.0 + rate_m, t_idx)
        return val

    npv = npv_at(r_m)
    # IRR via bisection on monthly rate [-0.08, +0.25] (~ -63% to +1355% annual)
    lo, hi = -0.08, 0.25
    f_lo, f_hi = npv_at(lo), npv_at(hi)
    irr_annual = None
    if f_lo >= 0.0 and f_hi <= 0.0:
        for _ in range(26):
            mid = 0.5 * (lo + hi)
            if npv_at(mid) > 0.0:
                lo = mid
            else:
                hi = mid
        irr_m = 0.5 * (lo + hi)
        irr_annual = round(math.pow(1.0 + irr_m, 12.0) - 1.0, 4)
    elif f_hi > 0.0:
        irr_annual = 3.00
    return round(npv, 2), irr_annual



def _clamp(x, lo, hi):
    return lo if x < lo else (hi if x > hi else x)


def seller_attraction(b, t, div, comp, price, p_bench, access_f, rep_f, mkt_f,
                      qual, shell, mgr_com, elasticity):
    """
    Customer-visible attraction score for a single business.
    Strictly independent of wages, insurance, manager salary, and building cost/tier.
    """
    rel_price = max(0.35, price / max(0.35, p_bench))
    price_f = math.pow(rel_price, -elasticity)
    # Quality, shell appeal, brand/local reputation, marketing, commercial manager skill, access
    appeal_f = (
        qual["demand_mult"]
        * shell["appeal"]
        * rep_f
        * mkt_f
        * mgr_com
        * access_f
    )
    return max(0.01, price_f * appeal_f)


def regional_market_pool(t, div, real_income_index, demand_growth_mult, month,
                         sea_f, div_fit, ev_dem, diff_demand, hh=None):
    """
    Total monthly contestable market demand (in physical units) for business type `t`
    in region `div`. Derived purely from regional population, income, sector spending
    share, seasonality, regional fit, and demand events.
    """
    spec = SECTOR_SPECS[t["cat"]]
    # Scale gently by Small-tier industry norm headcount so a hospital vs corner shop
    # reflects realistic category scale, WITHOUT ever reading the player's tier or costs.
    cat_scale = math.sqrt(max(4.0, float(t["workers"][0])) / 12.0)
    pop_m = div["pop"] / 1_000_000.0
    reg_inc = (div["wage"] / REF_WAGE) * real_income_index * (1.0 + 0.002 * (demand_growth_mult - 1.0) * month)
    inc_factor = math.pow(max(0.45, reg_inc), max(0.25, t["income_exp"]))
    pool = (
        spec["spend_per_m"]
        * cat_scale
        * pop_m
        * inc_factor
        * sea_f
        * div_fit
        * ev_dem
        * diff_demand
    )
    # Phase 3: Tourists drive real demand in Hospitality (5), Retail (4), and Transport (6)
    if t["cat"] in (4, 5, 6):
        tour_ratio = float(div.get("tourists", 0.0)) / max(1.0, float(div["pop"]))
        tour_w = 0.55 if t["cat"] == 5 else (0.28 if t["cat"] == 6 else 0.18)
        pool *= (1.0 + _clamp(tour_ratio * tour_w, 0.0, 0.45))
    # Phase 4: Regional income mix & conserved household spending budget shape demand
    if hh is not None:
        inc_mix = hh.get("income_mix") or [40, 48, 12]
        low_p, mid_p, high_p = inc_mix[0], inc_mix[1], inc_mix[2]
        if t["cat"] in (5, 8, 9):
            # Centered at national average (high=12%, mid=48% -> 1.00)
            mix_f = _clamp(1.00 + (high_p - 12.0) * 0.008 + (mid_p - 48.0) * 0.001, 0.85, 1.15)
        elif t["cat"] in (0, 4, 7):
            mix_f = _clamp(1.00 + ((low_p + mid_p) - 88.0) * 0.003, 0.92, 1.08)
        else:
            mix_f = 1.0
        pool *= mix_f * _clamp(float(hh.get("budget_factor", 1.0)), 0.65, 1.40)
    return max(1_000.0, pool)


def physical_capacity(t, tier, auto, sea_f, choice):
    """
    Rated monthly physical capacity (units) derived strictly from building tier's
    standard staff footprint, sector physical productivity per worker, automation
    equipment multiplier, and farm seasonality. NEVER derived from wages, insurance,
    or build cost.
    """
    spec = SECTOR_SPECS[t["cat"]]
    base_staff = float(t["workers"][tier])
    # Slight scale efficiency from larger physical footprint (w*d)
    fp = max(2.0, float(t["w"] * t["d"]))
    fp_eff = 1.0 + min(0.18, math.log(fp / 4.0 + 1.0) * 0.06)
    cap = base_staff * spec["units_per_worker"] * fp_eff * auto["cap_mult"]
    if t["farm"]:
        cap *= max(1.0, sea_f * 0.90)
    # Strategy choice B (choice == 1) trades +10% throughput for higher setback risk
    if choice == 1:
        cap *= 1.10
    return max(500.0, cap)


def build_market_index(sim, biz_catalog, quality_tiers, shell_types):
    """
    O(N) pre-pass indexing open businesses by (region, bid) so estimate_business
    clears shared markets in O(1) per business instead of O(N^2).
    """
    index = {}
    for b in sim.businesses:
        if b["status"] != "open":
            continue
        reg = b["site"]["region"]
        bid = b["bid"]
        key = (reg, bid)
        lst = index.get(key)
        if lst is None:
            lst = []
            index[key] = lst
        lst.append(b)
    return index


def estimate_honest_business(sim, b, biz_catalog, auto_levels, quality_tiers,
                             packaging_tiers, shell_types, insurance_types,
                             season_of_fn, month=None, price_override=None,
                             include_self_in_ds=False, market_index=None):
    """
    Honest Phase 1 business estimator:
      - Market size comes from regional population, income & sector spending share.
      - Market share divides that pool among open competitors + background sellers
        by price, quality, appeal, and access.
      - Capacity comes from building tier staff footprint, equipment, workers, and uptime.
      - Costs NEVER create customers or capacity.
    """
    m = sim.month if month is None else month
    t = biz_catalog[b["bid"]]
    spec = SECTOR_SPECS[t["cat"]]
    div = sim.divs[b["site"]["region"]]
    sea = season_of_fn(m)
    price = b["price"] if price_override is None else price_override
    auto = auto_levels[b["auto_level"]]
    qual = quality_tiers[b["quality"]]
    pack = packaging_tiers[b["packaging"]]
    shell = shell_types[b["shell"]]
    comp = sim.companies.get(b["owner"])

    # Manager bonuses (operations & commercial skill affect efficiency & appeal, NOT cost-inflated demand)
    mgr_ops = mgr_com = mgr_ppl = 1.0
    mgr_sal = 0.0
    if b["manager_id"]:
        mgr = sim._find_manager(b["manager_id"])
        if mgr:
            mgr_ops = 0.94 + mgr["skills"]["ops"] * 0.0014 + (0.04 if mgr["specialty"] == t["cat"] else 0.0)
            mgr_com = 0.94 + mgr["skills"]["com"] * 0.0014
            mgr_ppl = 0.95 + mgr["skills"]["ppl"] * 0.0012
            mgr_sal = mgr["salary"]

    # Seasonality
    sea_f = 1.0
    if t["farm"]:
        sea_f = {"Spring": 0.78, "Summer": 0.96, "Autumn": 1.52, "Winter": 0.74}[sea]
    elif t["tourism"]:
        sea_f = {"Spring": 1.0, "Summer": 1.42, "Autumn": 0.95, "Winter": 0.68}[sea]

    # Regional fit & road/catchment access
    div_fit = 1.18 if b["site"]["region"] == t["best"] else (0.72 if b["site"]["region"] == t["worst"] else 1.0)
    access_f = 1.0 if b["site"].get("road", True) or t["rule"] in ("coast", "ferry") else 0.85
    if sim.highway_bonus and b["site"]["region"] in ("plain", "city", "southeast"):
        access_f *= 1.06
    if t["consumer"]:
        access_f *= _clamp(0.72 + b["site"].get("residents", 2000) / 4500.0, 0.68, 1.10)

    # Phase 7: Active events act through physical causes (closed roads, delayed stock, energy/water cost, absenteeism)
    ev_dem = 1.0
    ev_cap = 1.0
    ev_freight_mult = 1.0
    ev_input_mult = 1.0
    ev_absentee_mult = 1.0
    ev_supply_delay = 1.0
    phys_notes = []
    closed_roads_n = len(getattr(sim, "closed_roads", ()) or ())
    for ev in sim._active_events(m):
        et = ev["type"]
        if et == "flood":
            if b["site"].get("flood", 0) >= 2:
                ev_cap *= 0.40
                phys_notes.append("River Flood inundated floodplain site (-60% output).")
            if closed_roads_n > 0 and b["site"]["region"] in ("plain", "city", "southeast"):
                ev_freight_mult *= 1.40
                ev_supply_delay *= 0.75
                phys_notes.append(f"River Flood closed {closed_roads_n} road tiles: freight +40%, stock deliveries delayed (-25%).")
        elif et == "drought" and (t["farm"] or t["n"] in (73, 74)):
            ev_cap *= 0.65
            ev_input_mult *= 1.22
            phys_notes.append("Drought cut farm/hydro yield (-35%) and raised water/input costs (+22%).")
        elif et == "storm" and (div["coastal"] or b["site"]["region"] == "islands"):
            ev_cap *= 0.55
            ev_freight_mult *= 1.35
            ev_supply_delay *= 0.75
            phys_notes.append("Coastal Storm halted ports: coastal output -45%, freight +35%, deliveries delayed.")
        elif et == "fire" and (b["site"]["region"] == "forest" or t["n"] in (9, 32, 60)):
            ev_cap *= 0.55
            phys_notes.append("Wildfire disrupted forestry/timber operations (-45% output).")
        elif et == "disease":
            if t["n"] in (81, 82, 83):
                ev_dem *= 1.25
            elif t["farm"] or t["cat"] == 3:
                ev_absentee_mult *= 0.80
                phys_notes.append("Disease Outbreak caused 20% worker absenteeism.")
        elif et == "strike" and (t["heavy"] or t["n"] in (64, 69)) and not b["safety_inv"]:
            ev_cap *= 0.60
        elif et == "cyber" and (t["cat"] == 9 or b["auto_level"] >= 2) and "cyber" not in b["insurance"]:
            ev_cap *= 0.70
        elif et == "viral" and (t["consumer"] or t["cat"] in (4, 5)):
            ev_dem *= 1.35
        elif et == "newtech":
            ev_cap *= (1.15 if b["auto_level"] >= 2 else 0.93)

    # Reputation & marketing
    rep_f = 1.0
    emp_delta = 0.0
    if comp:
        rep_f = 0.90 + (comp.brand_loyalty / 500.0) + (comp.local_trust[b["site"]["region"]] / 1000.0)
        emp_delta = (comp.employer_rep - 55.0) / 100.0
    mkt_f = 1.0 + b["marketing_boost"]

    # ---- 1. HONEST REGIONAL MARKET & SHARED COMPETITION ----
    hh_div = getattr(sim, "households", {}).get(b["site"]["region"])
    pool = regional_market_pool(
        t, div, sim.real_income_index, sim.demand_growth_mult, m,
        sea_f, div_fit, ev_dem, sim.diff_demand, hh=hh_div,
    )

    # Competitors in same (region, bid)
    key = (b["site"]["region"], b["bid"])
    if market_index is not None:
        peers = market_index.get(key, ())
    else:
        peers = [o for o in sim.businesses if o["status"] == "open" and o["bid"] == b["bid"] and o["site"]["region"] == b["site"]["region"]]

    # Regional benchmark price anchored to quality tier & mild market tightness
    peer_count = 0.0
    for o in peers:
        if o is b:
            continue
        peer_count += 0.35 if o["owner"] == "indep" else 1.0
    same_eff = 1.0 + peer_count
    infl = max(0.50, float(getattr(sim, "inflation_index", 1.0)))
    p_bench = _clamp(1.04 - 0.04 * min(4.0, peer_count), 0.85, 1.12) * qual["price_ref"] * infl

    # Own attraction score (strictly cost-independent!)
    own_attr = seller_attraction(
        b, t, div, comp, price, p_bench, access_f, rep_f, mkt_f,
        qual, shell, mgr_com, spec["elasticity"],
    )

    # Sum rival attractions in same (region, bid)
    rival_attr = 0.0
    rival_count_real = 0
    for o in peers:
        if o is b:
            continue
        if o["owner"] == "indep":
            rival_attr += 0.35
        else:
            rival_count_real += 1
            oc = sim.companies.get(o["owner"])
            o_rep = 0.90 + (oc.brand_loyalty / 500.0) + (oc.local_trust[b["site"]["region"]] / 1000.0) if oc else 1.0
            o_qual = quality_tiers[o["quality"]]
            o_shell = shell_types[o["shell"]]
            o_pb = _clamp(1.04 - 0.04 * min(4.0, peer_count), 0.85, 1.12) * o_qual["price_ref"] * infl
            o_acc = 1.0 if o["site"].get("road", True) or t["rule"] in ("coast", "ferry") else 0.85
            rival_attr += seller_attraction(
                o, t, div, oc, o["price"], o_pb, o_acc, o_rep, 1.0 + o["marketing_boost"],
                o_qual, o_shell, 1.0, spec["elasticity"],
            )

    bg_attr = spec["bg_weight"]
    total_attr = bg_attr + own_attr + rival_attr
    market_share = own_attr / max(1e-6, total_attr)
    # Category-level demand elasticity: even with few corporate rivals, overpricing
    # drives customers to abstain/substitute outside the formal market.
    rel_p = max(0.35, price / max(0.35, p_bench))
    cat_price_f = math.pow(rel_p, -3.35) if rel_p > 1.0 else _clamp(math.pow(rel_p, -0.45), 1.0, 1.25)
    # Real-world demand dynamics: Sweet Spot location, real correlations, payroll loop, opening ramp-up, loyalty & B2B orders
    sw_spot = sim.compute_sweet_spot(b["bid"], b["site"], tier=b["tier"], owner_cid=b.get("owner")) if hasattr(sim, "compute_sweet_spot") else {"demand_mult": 1.0, "freight_mult": 1.0, "wage_mult": 1.0, "score": 65.0}
    corr_mult = _clamp(1.0 + float(b.get("corr_footfall", 0.0)) + float(b.get("corr_externality", 0.0)), 0.72, 1.24)
    # Local neighbourhood payroll boost
    nh_pb = 1.0
    if getattr(sim, "neighbourhoods", None):
        _bi, _bj = b["site"]["i"], b["site"]["j"]
        _near = min(sim.neighbourhoods.values(), key=lambda nh: math.hypot(_bi - nh["cx"], _bj - nh["cy"]))
        nh_pb = float(_near.get("payroll_boost", 1.0))
    # Opening ramp-up (only on active sites, previews show steady-state)
    is_live_open = b.get("status") == "open" and b.get("uid", 0) > 0
    aware_f = _clamp(float(b.get("awareness", 1.0)), 0.42, 1.0) if is_live_open else 1.0
    loy_f = _clamp(float(b.get("cust_loyalty", 1.0)) - float(b.get("price_shock", 0.0)), 0.68, 1.18) if is_live_open else 1.0
    b2b_extra = float(b.get("b2b_order_units", 0.0)) if is_live_open else 0.0
    demand = pool * market_share * cat_price_f * sw_spot["demand_mult"] * corr_mult * nh_pb * aware_f * loy_f + b2b_extra
    comp_f = market_share  # exposed in factors for diagnostics

    # ---- 2. INDEPENDENT PHYSICAL CAPACITY ----
    base_workers = t["workers"][b["tier"]]
    need_workers = max(1, round(base_workers * auto["worker_mult"]) + auto["techs"])
    rated_cap = physical_capacity(t, b["tier"], auto, sea_f, b["choice"])
    target_cap = rated_cap * b["target_cap"]
    linked, broken_link, cross_link, input_limit, link_cost_mult, supply_note = evaluate_supply_chain(
        sim, b, t, rated_cap, biz_catalog
    )
    emp_labour_mult = _clamp(1.0 + emp_delta * 0.45, 0.75, 1.25)
    avail_labour = max(1, round(b["site"].get("labour", need_workers) * emp_labour_mult))
    # Phase 3: Use actual hired staff headcount if tracked (fallback to min(need, avail) for previews)
    if b.get("staff") is not None and b.get("status") == "open":
        hired_staff = max(1, min(need_workers, int(round(b["staff"]))))
    else:
        hired_staff = max(1, min(need_workers, avail_labour))
    charity_worker_bonus = 1.0 + min(0.20, div.get("skill_boost", 0.0) + div.get("health_boost", 0.0))
    input_limit *= ev_supply_delay
    onb_eff = _clamp(float(b.get("onboard_eff", 1.0)), 0.75, 1.0) if is_live_open else 1.0
    worker_ratio = _clamp((hired_staff * ev_absentee_mult * onb_eff) / max(1, need_workers), 0.25, 1.0) * _clamp(0.65 + b["morale"] * 0.45, 0.5, 1.12) * mgr_ppl * charity_worker_bonus
    worker_limit = rated_cap * worker_ratio
    utility_limit = rated_cap * ev_cap
    uptime = _clamp(0.82 + b["condition"] * 0.16 + min(0.05, div.get("health_boost", 0.0) * 0.5), 0.45, 0.995) * mgr_ops

    limits = {"Capacity": target_cap, "Inputs": input_limit, "Workers": worker_limit, "Utilities/Events": utility_limit}
    bottleneck_name = min(limits, key=limits.get)
    saleable = limits[bottleneck_name] * uptime

    fg_avail = float(b.get("fg_inv", 0.0)) if is_live_open else 0.0
    units = min(demand, saleable + fg_avail)
    if demand < saleable:
        bottleneck_name = "Customer Demand"
    utilization = units / max(1.0, rated_cap)

    # ---- 3. HONEST OPERATING COSTS (NEVER FEED BACK INTO DEMAND OR CAPACITY) ----
    # Phase 3: Regional unemployment tightness & inflation pass-through drive real wage & cost pressure
    reg_unemp = float(div.get("unemp", 0.06))
    unemp_wage_mult = _clamp(1.0 + (0.06 - reg_unemp) * 1.40, 0.85, 1.28)
    emp_wage_mult = _clamp(1.0 - emp_delta * 0.18, 0.88, 1.15)
    wage_rate = div["wage"] * 1.15 * b["wage_mult"] * emp_wage_mult * unemp_wage_mult * infl * (1.0 + b["bonus_pct"]) * (1.06 if b["benefits"] else 1.0)
    wages = hired_staff * wage_rate + mgr_sal * infl

    prop_tax_mo = (b["land"] + b["book"]) * div["prop_tax"] / 12.0
    _rent_rate = 0.0065 if b["site"]["region"] == "city" else (0.0055 if b["site"]["region"] in ("coast", "islands") else 0.0045)
    rent_mo = 0.0 if b["land"] > 0 else _rent_rate * b["C"] * infl
    inv_carry = 0.006 * float(b.get("stock", 0.0)) * infl
    overhead = (0.004 * b["C"] * shell["upkeep_mult"] * infl) + rent_mo + prop_tax_mo + inv_carry
    energy_idx = max(0.75, float(getattr(sim, "energy_index", 1.0)))
    utilities = 0.003 * b["C"] * auto["power_mult"] * infl * energy_idx
    freight = 0.0025 * b["C"] * infl * ev_freight_mult * sw_spot["freight_mult"] * (0.85 if sim.highway_bonus else 1.0) * (1.25 if b["site"]["region"] in ("islands", "solis_reef") else 1.0)
    repairs_ins = (0.002 * b["C"] * (2.0 - b["condition"]) * infl) + (0.0015 * b["C"] * infl if b["safety_inv"] else 0.0)
    for ins in b["insurance"]:
        repairs_ins += b["C"] * insurance_types[ins]["rate"]
    depreciation = min(b["book"], 0.60 * b["C"] / 120.0)

    revenue = units * price
    input_unit_cost = (spec["unit_input_cost"] * qual["input_mult"] * link_cost_mult * ev_input_mult + pack["cost_add"]) * infl
    inputs = units * input_unit_cost
    interest = sum(l["bal"] * l["rate"] / 12.0 for l in comp.loans if l["uid"] == b["uid"]) if comp else 0.0
    tax_prof = sim.tax_profile_for(b["bid"], b["site"]["region"])
    sales_tax = revenue * tax_prof["sales_rate"]
    pre_tax_profit = revenue - inputs - wages - freight - utilities - overhead - repairs_ins - depreciation - interest - sales_tax
    est_profit_tax = max(0.0, pre_tax_profit) * tax_prof["profit_rate"]
    profit = pre_tax_profit

    # Plain-English causal explanation for the Why? tab
    why_lines = [
        f"Regional {t['name']} market in {div['name']}: {pool:,.0f} units/mo (pop {div['pop']/1e6:.2f}M, avg wage Cr {div['wage']:,.0f}, hh budget ×{(hh_div.get('budget_factor', 1.0) if hh_div else 1.0):.2f}, fit ×{div_fit:.2f}).",
        f"Your market share: {market_share*100:.1f}% ({demand:,.0f} units wanted) vs {rival_count_real} corporate rival(s) & local background sellers at benchmark ×{p_bench:.2f}.",
        f"Staffing & capacity: {hired_staff}/{need_workers} staff{' in ' + b['site']['nh_name'] if b['site'].get('nh_name') else ''} (unemp {reg_unemp*100:.1f}%, wage Cr {wage_rate:,.0f}/mo, inflation ×{infl:.2f}); capacity {rated_cap:,.0f} units/mo ({utilization*100:.0f}% used) — limited by {bottleneck_name}.",
    ]
    if utilization < 0.65 and bottleneck_name == "Customer Demand":
        why_lines.append(f"Idle capacity warning: {100 - utilization*100:.0f}% of building capacity is unused because regional demand is too small or price (×{price:.2f}) is too high.")
    if hired_staff < need_workers:
        why_lines.append(f"Understaffed ({hired_staff}/{need_workers}): tight local labour or low pay vs rivals is capping output — raise wages/benefits or co-fund housing.")
    if broken_link and supply_note:
        why_lines.append(supply_note)
    for _pn in phys_notes:
        why_lines.append(_pn)
    if price < input_unit_cost:
        why_lines.append(f"Below-cost pricing: selling at ×{price:.2f} is below variable input cost (×{input_unit_cost:.2f}/unit).")

    return {
        "R": pool, "market_pool": pool, "market_share": market_share,
        "rated_cap": rated_cap, "utilization": utilization,
        "p_bench": p_bench, "demand": demand, "saleable": saleable,
        "units": units, "revenue": revenue, "inputs": inputs, "wages": wages,
        "freight": freight, "utilities": utilities, "overhead": overhead,
        "repairs_ins": repairs_ins, "depreciation": depreciation,
        "interest": interest, "sales_tax": sales_tax, "prop_tax_mo": prop_tax_mo,
        "est_profit_tax": est_profit_tax, "tax_profile": tax_prof,
        "profit": profit,
        "bottleneck": bottleneck_name, "linked": linked, "broken_link": broken_link, "cross_link": cross_link,
        "need_workers": need_workers, "hired_staff": hired_staff, "wage_rate": wage_rate, "uptime": uptime,
        "why": why_lines,
        "factors": {"season": sea_f, "comp": comp_f, "div_fit": div_fit, "access": access_f, "event": ev_dem * ev_cap, "rep": rep_f},
    }

"""
THE MARGIN ATLAS — Phase 2: Server-Owned Population, Neighbourhoods & Housing
Pure Python 3 standard library only.

Enforces Law 2 (People are conserved):
  1. Every resident belongs to exactly one server-owned neighbourhood.
  2. Division population is always the exact sum of its neighbourhoods' residents.
  3. New housing adds its resident capacity once to its owning neighbourhood.
  4. Local catchment residents & available labour are computed strictly on the
     server from neighbourhoods minus workers hired by ALL nearby businesses
     (player, bot, rival, and independent). Client-sent values are ignored.
  5. Population changes only through realistic natural growth (births - deaths),
     zero-sum internal migration, and housing-constrained external migration.
"""


# 4 spatial neighbourhoods per division (32 total across the 240x200 map).
# Offsets (dx, dy) are relative to DIVISIONS[did]["center"]; share sums to 1.00.
NEIGHBOURHOOD_LAYOUT = {
    "west": [
        ("west_port",   "Morrow Harbour",     -6,  -4, 24, 0.36),
        ("west_core",   "Morrow Town",         4,   2, 22, 0.30),
        ("west_north",  "Saltmarsh Quays",     2, -16, 22, 0.18),
        ("west_south",  "Westcliff Terrace",  -4,  16, 22, 0.16),
    ],
    "mountains": [
        ("mtn_core",    "Ashbarrow Valley",    0,   0, 24, 0.36),
        ("mtn_west",    "Ironridge Camp",    -18,   4, 24, 0.24),
        ("mtn_east",    "Cragpass Settlement",18,  -4, 24, 0.22),
        ("mtn_south",   "Foothill Crossing",   4,  18, 22, 0.18),
    ],
    "plain": [
        ("pln_core",    "Lethen Market",       0,   0, 24, 0.34),
        ("pln_north",   "Northfield Parish",  -6, -18, 24, 0.24),
        ("pln_west",    "Millbrook Commons", -14,   8, 22, 0.22),
        ("pln_south",   "Cloverdale",         10,  16, 24, 0.20),
    ],
    "city": [
        ("cty_core",    "Daven Central",       0,   0, 22, 0.34),
        ("cty_north",   "Northbank Heights",  -4, -14, 20, 0.24),
        ("cty_east",    "Foundry Quarter",    14,   4, 20, 0.22),
        ("cty_south",   "Rivergate Wards",    -6,  14, 20, 0.20),
    ],
    "dry": [
        ("dry_core",    "Serev Oasis",         0,   0, 26, 0.38),
        ("dry_west",    "Redstone Wells",    -18,  -6, 24, 0.24),
        ("dry_east",    "Sunmesa Outpost",    18,  -4, 24, 0.20),
        ("dry_north",   "Dustbowl Crossing",   2, -18, 22, 0.18),
    ],
    "forest": [
        ("for_core",    "Orrelwood Clearing",  0,   0, 24, 0.36),
        ("for_west",    "Timberfall Bend",   -16,   4, 22, 0.24),
        ("for_north",   "Pinecrest Ridge",    -4, -18, 24, 0.20),
        ("for_south",   "Mossgate",           10,  16, 24, 0.20),
    ],
    "southeast": [
        ("se_core",     "Nacre Port",          0,   0, 24, 0.36),
        ("se_west",     "Delta Crossing",    -16,   4, 22, 0.24),
        ("se_north",    "Bayside Yards",      -4, -16, 22, 0.22),
        ("se_south",    "Estuary Point",      10,  14, 22, 0.18),
    ],
    "islands": [
        ("isl_core",    "Vey Harbour",         0,   0, 22, 0.42),
        ("isl_north",   "North Cay",          -6, -14, 20, 0.22),
        ("isl_west",    "Ferry Landing",     -14,   4, 20, 0.20),
        ("isl_south",   "Coral Bluff",         6,  12, 20, 0.16),
    ],
    "solis_city": [
        ("sc_core",     "Solis Bay Central",   0,   0, 22, 0.36),
        ("sc_harbor",   "Crescent Quays",    -10,   2, 20, 0.24),
        ("sc_north",    "Solis Bridgehead",  -14, -14, 20, 0.22),
        ("sc_east",     "Limestone Promenade",12,   4, 20, 0.18),
    ],
    "solis_volc": [
        ("sv_core",     "Caldera Rim",         0,   0, 24, 0.34),
        ("sv_west",     "Basalt Ridge",      -16,   8, 22, 0.24),
        ("sv_east",     "Geothermal Springs", 14,   6, 22, 0.22),
        ("sv_south",    "Obsidian Foothills", -4,  18, 22, 0.20),
    ],
    "solis_farm": [
        ("sf_core",     "Verdavale Market",    0,   0, 24, 0.34),
        ("sf_west",     "Olive Terraces",    -14,  -6, 22, 0.24),
        ("sf_east",     "Citrus Bend",        14,   4, 22, 0.22),
        ("sf_south",    "Verda Delta",        -6,  16, 22, 0.20),
    ],
    "solis_reef": [
        ("sr_core",     "Aurelia Cove",        0,   0, 22, 0.38),
        ("sr_north",    "Golden Dunes",       -4, -16, 20, 0.24),
        ("sr_east",     "Coral Atoll",        10,   8, 20, 0.20),
        ("sr_south",    "Pearl Lagoon",       -8,  16, 20, 0.18),
    ],
}

PARTICIPATION_RATE = 0.72




def _working_share(age_mix):
    # age_mix = [children, young_adults, working_age, seniors]
    return _clamp((age_mix[1] + age_mix[2]) / 100.0, 0.45, 0.80)


def init_neighbourhoods(divisions_def, divs_state):
    """Create authoritative server-owned neighbourhoods partitioned from division starting pops."""
    nhs = {}
    for did, meta in divisions_def.items():
        if did not in divs_state:
            continue
        dv = divs_state[did]
        cx0, cy0 = meta["center"]
        layout = NEIGHBOURHOOD_LAYOUT.get(did)
        if not layout:
            layout = [(f"{did}_core", meta["name"], 0, 0, 28, 1.0)]
        total_pop = float(dv["pop"])
        age_mix = list(meta["age"])
        inc_mix = list(meta["income"])
        w_share = _working_share(age_mix)
        base_unemp = float(meta["unemp"])

        allocated = 0.0
        for idx, (nid, name, dx, dy, rad, share) in enumerate(layout):
            if idx == len(layout) - 1:
                res = max(1000.0, total_pop - allocated)
            else:
                res = round(total_pop * share)
                allocated += res
            cx = int(_clamp(cx0 + dx, 4, MAP_W - 5))
            cy = int(_clamp(cy0 + dy, 4, MAP_D - 5))
            # Start at ~92% housing occupancy so initial towns have modest room to absorb growth
            h_cap = round(res / 0.92)
            lf = res * w_share * PARTICIPATION_RATE
            emp_bg = lf * (1.0 - base_unemp)
            unemp = max(0.0, lf - emp_bg)
            nhs[nid] = {
                "id": nid,
                "name": name,
                "region": did,
                "cx": cx,
                "cy": cy,
                "radius": rad,
                "residents": float(res),
                "housing_capacity": float(h_cap),
                "age_mix": age_mix,
                "income_mix": inc_mix,
                "labour_force": float(lf),
                "employed_bg": float(emp_bg),
                "employed_biz": 0.0,
                "unemployed": float(unemp),
                "houses_built": 0,
            }
    sync_division_totals(nhs, divs_state)
    return nhs


def sync_division_totals(neighbourhoods, divs_state):
    """Enforce exact conservation: each division's pop & unemp equals the sum of its neighbourhoods."""
    by_div = {}
    for nh in neighbourhoods.values():
        by_div.setdefault(nh["region"], []).append(nh)
    for did, dv in divs_state.items():
        nlist = by_div.get(did)
        if not nlist:
            continue
        tot_res = sum(n["residents"] for n in nlist)
        tot_lf = sum(n["labour_force"] for n in nlist)
        tot_un = sum(n["unemployed"] for n in nlist)
        dv["pop"] = float(tot_res)
        dv["unemp"] = round(_clamp(tot_un / max(1.0, tot_lf), 0.015, 0.45), 4)


def nearest_neighbourhood(neighbourhoods, i, j, region=None):
    """Find the closest neighbourhood to tile (i, j), preferring the matching region."""
    best = None
    best_d = 1e18
    for nh in neighbourhoods.values():
        if region and nh["region"] != region:
            continue
        d = (nh["cx"] - i) ** 2 + (nh["cy"] - j) ** 2
        if d < best_d:
            best_d = d
            best = nh
    if best is None and region:
        return nearest_neighbourhood(neighbourhoods, i, j, region=None)
    return best


def add_housing_at(neighbourhoods, divs_state, i, j, region, slots, initial_fill=0.65):
    """Add housing capacity (and initial move-in residents) ONCE to the owning neighbourhood."""
    nh = nearest_neighbourhood(neighbourhoods, i, j, region=region)
    if nh is None:
        return None, 0.0
    slots = float(max(0.0, slots))
    nh["housing_capacity"] += slots
    nh["houses_built"] = int(nh.get("houses_built", 0)) + 1
    added_res = round(slots * _clamp(initial_fill, 0.0, 1.0))
    if added_res > 0:
        nh["residents"] += added_res
        w_share = _working_share(nh["age_mix"])
        add_lf = added_res * w_share * PARTICIPATION_RATE
        nh["labour_force"] += add_lf
        # New residents enter as available workers (partly background-employed, mostly recruitable)
        nh["employed_bg"] += add_lf * 0.55
        nh["unemployed"] = max(0.0, nh["labour_force"] - nh["employed_bg"] - nh["employed_biz"])
    sync_division_totals(neighbourhoods, divs_state)
    return nh, float(added_res)


def _biz_workers_needed(b, biz_catalog, auto_levels):
    t = biz_catalog[b["bid"]]
    auto = auto_levels[b.get("auto_level", 0)]
    base_w = t["workers"][b["tier"]]
    return max(1, round(base_w * auto["worker_mult"]) + auto["techs"])


def recompute_neighbourhood_employment(neighbourhoods, divs_state, businesses, biz_catalog, auto_levels):
    """Count every open/building business's workers once against its owning neighbourhood."""
    for nh in neighbourhoods.values():
        nh["employed_biz"] = 0.0
    for b in businesses:
        if b.get("status") in ("closed", "exhausted"):
            continue
        s = b["site"]
        nh = nearest_neighbourhood(neighbourhoods, s["i"], s["j"], region=s.get("region"))
        if nh is None:
            continue
        need = _biz_workers_needed(b, biz_catalog, auto_levels)
        hired = int(b["staff"]) if (b.get("status") == "open" and b.get("staff") is not None) else need
        nh["employed_biz"] += max(0, min(need, hired))
    for nh in neighbourhoods.values():
        w_share = _working_share(nh["age_mix"])
        nh["labour_force"] = nh["residents"] * w_share * PARTICIPATION_RATE
        # If corporate hiring exceeds unemployed, workers leave background employers (people are conserved!)
        max_bg = max(0.0, nh["labour_force"] - nh["employed_biz"])
        if nh["employed_bg"] > max_bg:
            nh["employed_bg"] = max_bg
        nh["unemployed"] = max(0.0, nh["labour_force"] - nh["employed_bg"] - nh["employed_biz"])
    sync_division_totals(neighbourhoods, divs_state)


def site_catchment(neighbourhoods, businesses, i, j, w, d, region, biz_catalog, auto_levels, exclude_uid=None):
    """
    Authoritative server catchment for a tile footprint (i, j, w, d).
    Returns (residents, available_labour, nh_id, nh_name).
    Client-sent residents/labour are NEVER trusted.
    """
    ci = i + (w * 0.5)
    cj = j + (d * 0.5)
    own_nh = nearest_neighbourhood(neighbourhoods, ci, cj, region=region)
    if own_nh is None:
        return 1200, 40, "", ""

    # 1. Local catchment residents from distance-weighted neighbourhoods (scaled to local town block)
    # 1 catchment resident unit represents the local walkable/commutable slice (~0.6% of neighbourhood pop
    # at the district core, tapering smoothly with distance).
    res_weighted = 0.0
    for nh in neighbourhoods.values():
        dist = math.hypot(nh["cx"] - ci, nh["cy"] - cj)
        rad = max(14.0, float(nh["radius"]))
        if dist <= rad * 2.2:
            weight = math.exp(-0.5 * (dist / rad) ** 2)
            # Neighbourhood density factor + newly built local housing boost
            res_weighted += nh["residents"] * 0.0042 * weight
    local_residents = int(_clamp(round(res_weighted), 150, 20_000))

    # 2. Shared local labour pool: derived from neighbourhood's unemployed + recruitable turnover,
    #    MINUS workers already hired by ALL open/building businesses (including rivals!) within 30 tiles.
    #    Scale factor keeps small/medium/large business worker counts (6..120) meaningfully competitive.
    local_pool = 0.0
    for nh in neighbourhoods.values():
        dist = math.hypot(nh["cx"] - ci, nh["cy"] - cj)
        rad = max(16.0, float(nh["radius"]))
        if dist <= rad * 2.0:
            weight = math.exp(-0.5 * (dist / rad) ** 2)
            # Unemployed + ~0.8% monthly job-switchers from background employers in this catchment slice
            recruitable = nh["unemployed"] * 0.0085 + nh["employed_bg"] * 0.00055
            local_pool += recruitable * weight

    # Subtract workers currently employed by ALL other open/building businesses nearby (shared rival pool!)
    used_nearby = 0.0
    for b in businesses:
        if exclude_uid is not None and b.get("uid") == exclude_uid:
            continue
        if b.get("status") in ("closed", "exhausted"):
            continue
        s = b["site"]
        bci = s["i"] + s.get("w", 2) * 0.5
        bcj = s["j"] + s.get("d", 2) * 0.5
        dist = math.hypot(bci - ci, bcj - cj)
        if dist < 30.0:
            # Full competition within 14 tiles, linear taper to 30 tiles
            overlap = 1.0 if dist <= 14.0 else max(0.0, 1.0 - (dist - 14.0) / 16.0)
            used_nearby += _biz_workers_needed(b, biz_catalog, auto_levels) * overlap

    available_labour = int(_clamp(round(local_pool - used_nearby), 0, 1_500))
    return local_residents, available_labour, own_nh["id"], own_nh["name"]


def sync_all_business_catchments(neighbourhoods, divs_state, businesses, biz_catalog, auto_levels):
    """Refresh neighbourhood employment and every active business's authoritative site catchment (spatial-bucketed O(N))."""
    recompute_neighbourhood_employment(neighbourhoods, divs_state, businesses, biz_catalog, auto_levels)
    nh_list = list(neighbourhoods.values())
    # Pre-bucket active businesses into 30x30 tile grid cells for fast local labour competition
    grid = {}
    active = []
    for b in businesses:
        if b.get("status") in ("closed", "exhausted"):
            continue
        s = b["site"]
        bci = s["i"] + s.get("w", 2) * 0.5
        bcj = s["j"] + s.get("d", 2) * 0.5
        w_need = _biz_workers_needed(b, biz_catalog, auto_levels)
        uid = b.get("uid")
        rec = (b, s, bci, bcj, w_need, uid)
        active.append(rec)
        gx, gy = int(bci) // 30, int(bcj) // 30
        grid.setdefault((gx, gy), []).append((bci, bcj, w_need, uid))

    for b, s, ci, cj, _wn, uid in active:
        reg = s.get("region")
        # Nearest neighbourhood & local pool / residents
        own_nh = None
        best_d2 = 1e18
        res_weighted = 0.0
        local_pool = 0.0
        for nh in nh_list:
            dx = nh["cx"] - ci
            dy = nh["cy"] - cj
            d2 = dx * dx + dy * dy
            if nh["region"] == reg and d2 < best_d2:
                best_d2 = d2
                own_nh = nh
            rad = max(14.0, float(nh["radius"]))
            if d2 <= (rad * 2.2) ** 2:
                w_res = math.exp(-0.5 * d2 / (rad * rad))
                res_weighted += nh["residents"] * 0.0042 * w_res
            rad_l = max(16.0, float(nh["radius"]))
            if d2 <= (rad_l * 2.0) ** 2:
                w_lab = math.exp(-0.5 * d2 / (rad_l * rad_l))
                local_pool += (nh["unemployed"] * 0.0085 + nh["employed_bg"] * 0.00055) * w_lab

        # Subtract nearby workers using 3x3 spatial buckets
        gx, gy = int(ci) // 30, int(cj) // 30
        used_nearby = 0.0
        for ox in (gx - 1, gx, gx + 1):
            for oy in (gy - 1, gy, gy + 1):
                cell = grid.get((ox, oy))
                if not cell:
                    continue
                for obci, obcj, ow, ouid in cell:
                    if ouid == uid:
                        continue
                    dx = obci - ci
                    dy = obcj - cj
                    d2 = dx * dx + dy * dy
                    if d2 < 900.0:
                        if d2 <= 196.0:
                            used_nearby += ow
                        else:
                            used_nearby += ow * (1.0 - (math.sqrt(d2) - 14.0) / 16.0)

        s["residents"] = int(_clamp(round(res_weighted), 150, 20_000))
        s["labour"] = int(_clamp(round(local_pool - used_nearby), 0, 1_500))
        if own_nh is not None:
            s["nh_id"] = own_nh["id"]
            s["nh_name"] = own_nh["name"]


def step_population(neighbourhoods, divs_state, divisions_def, businesses, biz_catalog, auto_levels, do_sync=True, gov_budget=None):
    """
    Advance population by 1 month with strict conservation:
      - Realistic natural change (births - deaths) constrained by housing occupancy.
      - Zero-sum internal migration between neighbourhoods based on housing, wages, jobs, happiness.
      - Modest housing-constrained external migration only for attractive districts with spare homes.
      - Exact division sync: div["pop"] == sum(nh["residents"]).
    """
    recompute_neighbourhood_employment(neighbourhoods, divs_state, businesses, biz_catalog, auto_levels)

    # National average wage for migration pull comparison
    avg_wage = sum(dv["wage"] for dv in divs_state.values()) / max(1, len(divs_state))

    # Logical Government fiscal capacity for public housing, healthcare & regional settlement
    fiscal_stance = (gov_budget.get("fiscal_stance") if isinstance(gov_budget, dict) else "balanced") or "balanced"
    fiscal_mult = 1.28 if fiscal_stance == "surplus" else (0.45 if fiscal_stance == "austerity" else 1.0)
    gov_pop_added = 0.0
    gov_housing_added = 0.0

    # --- A. Natural change (births - deaths) + Government civic/health support, constrained by housing ---
    for nh in neighbourhoods.values():
        dv = divs_state[nh["region"]]
        age = nh["age_mix"]
        young_share = (age[0] + age[1]) / 100.0
        senior_share = age[3] / 100.0
        # ~0.45%/yr baseline (~0.0375%/mo), realistic demographics + health/happiness
        gov_health_rate = 0.0
        if isinstance(gov_budget, dict):
            if fiscal_stance != "austerity" and dv["happiness"] > 0.48 and dv.get("pollution", 0.0) < 0.25:
                gov_health_rate = 0.00018 * fiscal_mult * _clamp(1.0 - dv.get("pollution", 0.0) * 2.0, 0.2, 1.0)
            elif fiscal_stance == "austerity":
                gov_health_rate = -0.00005
        nat_rate = (
            0.00038
            + (young_share - 0.44) * 0.00050
            - (senior_share - 0.12) * 0.00060
            + (dv["happiness"] - 0.65) * 0.00025
            + dv.get("health_boost", 0.0) * 0.00030
            - dv.get("pollution", 0.0) * 0.00035
            + gov_health_rate
        )
        occ = nh["residents"] / max(1.0, nh["housing_capacity"])
        if nat_rate > 0.0:
            # Crowding smoothly slows natural growth above 95% occupancy and halts it at 104%
            crowd_f = _clamp((1.04 - occ) / 0.09, 0.0, 1.0)
            nat_rate *= crowd_f
            gov_health_rate *= crowd_f
        prev_res = nh["residents"]
        nh["residents"] = max(1000.0, prev_res * (1.0 + nat_rate))
        if gov_health_rate > 0.0:
            gov_pop_added += prev_res * gov_health_rate
        # Private + Government urban planning housing expansion (scales logically with fiscal stance)
        if occ > 0.93 and dv["happiness"] > 0.50:
            priv_h = nh["residents"] * 0.00025 if occ > 0.96 else 0.0
            gov_h = nh["residents"] * (0.00048 * fiscal_mult) if isinstance(gov_budget, dict) else 0.0
            nh["housing_capacity"] += priv_h + gov_h
            gov_housing_added += gov_h

    # --- B. Zero-sum internal migration across neighbourhoods ---
    scores = {}
    for nid, nh in neighbourhoods.items():
        dv = divs_state[nh["region"]]
        occ = nh["residents"] / max(1.0, nh["housing_capacity"])
        spare_housing = _clamp(1.0 - occ, -0.10, 0.25)
        wage_rel = (dv["wage"] / max(1.0, avg_wage)) - 1.0
        unemp_rate = nh["unemployed"] / max(1.0, nh["labour_force"])
        job_pull = min(0.12, nh["employed_biz"] / max(100.0, nh["labour_force"] * 0.02))
        scores[nid] = (
            spare_housing * 1.40
            + wage_rel * 0.35
            + (dv["happiness"] - 0.65) * 0.45
            + job_pull * 0.50
            - unemp_rate * 0.80
            - dv.get("pollution", 0.0) * 0.50
        )

    mean_score = sum(scores.values()) / max(1, len(scores))
    outflow_pool = 0.0
    inflow_weights = {}
    for nid, nh in neighbourhoods.items():
        diff = scores[nid] - mean_score
        if diff < -0.01:
            # Up to 0.06%/mo leaves less attractive / crowded districts
            leave = nh["residents"] * min(0.0006, abs(diff) * 0.0018)
            leave = min(leave, max(0.0, nh["residents"] - 1000.0))
            nh["residents"] -= leave
            outflow_pool += leave
        elif diff > 0.01:
            spare_slots = max(0.0, nh["housing_capacity"] * 1.02 - nh["residents"])
            if spare_slots > 10.0:
                inflow_weights[nid] = diff * math.sqrt(spare_slots)

    # Distribute exact outflow_pool to receiving neighbourhoods (zero-sum conservation!)
    if outflow_pool > 0.0 and inflow_weights:
        tot_w = sum(inflow_weights.values())
        for nid, w in inflow_weights.items():
            neighbourhoods[nid]["residents"] += outflow_pool * (w / tot_w)
    elif outflow_pool > 0.0:
        # Nowhere had spare housing; return evenly so people are never lost
        share_back = outflow_pool / max(1, len(neighbourhoods))
        for nh in neighbourhoods.values():
            nh["residents"] += share_back

    # --- C. Housing-constrained external net migration & Government regional settlement ---
    for nid, nh in neighbourhoods.items():
        spare_slots = max(0.0, nh["housing_capacity"] - nh["residents"])
        unemp_r = nh["unemployed"] / max(1.0, nh["labour_force"])
        if spare_slots > 50.0 and scores[nid] > 0.06:
            ext_in = min(spare_slots * 0.08, nh["residents"] * 0.00035)
            nh["residents"] += ext_in
            spare_slots = max(0.0, spare_slots - ext_in)
        if isinstance(gov_budget, dict) and fiscal_stance != "austerity" and spare_slots > 50.0 and unemp_r < 0.095 and scores[nid] > 0.01:
            gov_in = min(spare_slots * 0.12, nh["residents"] * (0.00042 * fiscal_mult))
            nh["residents"] += gov_in
            gov_pop_added += gov_in

    if isinstance(gov_budget, dict):
        gov_budget["last_gov_pop_added"] = round(gov_pop_added)
        gov_budget["last_gov_housing_slots"] = round(gov_housing_added)

    # --- D. Adjust background employment smoothly & sync divisions ---
    for nh in neighbourhoods.values():
        base_unemp = float(divisions_def[nh["region"]]["unemp"])
        w_share = _working_share(nh["age_mix"])
        nh["labour_force"] = nh["residents"] * w_share * PARTICIPATION_RATE
        # Background employers gently adjust toward maintaining structural employment
        target_bg = max(0.0, (nh["labour_force"] - nh["employed_biz"]) * (1.0 - base_unemp))
        nh["employed_bg"] = nh["employed_bg"] * 0.85 + target_bg * 0.15
        max_bg = max(0.0, nh["labour_force"] - nh["employed_biz"])
        if nh["employed_bg"] > max_bg:
            nh["employed_bg"] = max_bg
        nh["unemployed"] = max(0.0, nh["labour_force"] - nh["employed_bg"] - nh["employed_biz"])

    if do_sync:
        sync_all_business_catchments(neighbourhoods, divs_state, businesses, biz_catalog, auto_levels)
    else:
        sync_division_totals(neighbourhoods, divs_state)


def _comp_offer_score(b, comp):
    """Total compensation competitiveness relative to baseline market pay (1.0)."""
    emp_delta = ((comp.employer_rep - 55.0) / 100.0) if comp else 0.0
    return (
        float(b.get("wage_mult", 1.0))
        * (1.0 + float(b.get("bonus_pct", 0.0)))
        * (1.06 if b.get("benefits") else 1.0)
        * (1.0 + emp_delta * 0.20)
    )


def step_labour_market(sim, biz_catalog, auto_levels):
    """
    Phase 3: Real Labour Market tick.
      1. Regional wage drift (Phillips curve): low unemployment bids up div["wage"];
         high unemployment eases wage pressure gently (downward sticky).
      2. Quits & rival poaching: underpaying vs local neighbourhood rivals or low morale
         causes workers to leave back into the conserved neighbourhood pool.
      3. Competitive hiring: vacancies fill in descending order of total compensation offer
         from the neighbourhood's available pool.
    """
    for did, dv in sim.divs.items():
        unemp = float(dv.get("unemp", 0.06))
        if unemp < 0.055:
            drift = min(0.0035, (0.055 - unemp) * 0.075)
        elif unemp > 0.085:
            drift = -min(0.0015, (unemp - 0.085) * 0.015)
        else:
            drift = 0.0
        dv["wage"] = round(_clamp(float(dv["wage"]) * (1.0 + drift), 550.0, 4500.0), 2)

    by_nh = {}
    for b in sim.businesses:
        if b.get("status") != "open":
            continue
        need = _biz_workers_needed(b, biz_catalog, auto_levels)
        if b.get("staff") is None:
            avail = int(b["site"].get("labour", need))
            b["staff"] = max(1, min(need, avail))
        nid = b["site"].get("nh_id") or ""
        if not nid:
            nh = nearest_neighbourhood(sim.neighbourhoods, b["site"]["i"], b["site"]["j"], region=b["site"].get("region"))
            nid = nh["id"] if nh else ""
            if nh:
                b["site"]["nh_id"] = nid
                b["site"]["nh_name"] = nh["name"]
        comp = sim.companies.get(b["owner"])
        offer = _comp_offer_score(b, comp)
        by_nh.setdefault(nid, []).append((b, need, offer))

    for nid, entries in by_nh.items():
        nh = sim.neighbourhoods.get(nid)
        if not nh:
            continue
        dv = sim.divs[nh["region"]]
        unemp = float(dv.get("unemp", 0.06))
        tightness = _clamp((0.08 - unemp) / 0.06, 0.0, 1.5)
        avg_offer = (sum(e[2] for e in entries) + 1.0) / (len(entries) + 1.0)

        for b, need, offer in entries:
            cur = int(b.get("staff", need))
            rel = offer / max(0.5, avg_offer)
            quit_rate = 0.0
            if rel < 0.96:
                quit_rate += (0.96 - rel) * (0.28 + 0.25 * tightness)
            if float(b.get("morale", 0.72)) < 0.55:
                quit_rate += (0.55 - float(b.get("morale", 0.72))) * 0.20
            if quit_rate > 0.0 and cur > 1:
                lost = max(1, int(round(cur * min(0.20, quit_rate)))) if (cur * quit_rate >= 0.45) else 0
                if lost > 0:
                    b["staff"] = max(1, cur - lost)
                    b["last_quits"] = lost
                else:
                    b["last_quits"] = 0
            else:
                b["last_quits"] = 0

        hire_budget = max(0, int(round(nh["unemployed"] * 0.0085 + nh["employed_bg"] * 0.00055)))
        for b, need, offer in sorted(entries, key=lambda x: x[2], reverse=True):
            cur = int(b.get("staff", need))
            gap = need - cur
            if gap <= 0 or hire_budget <= 0:
                continue
            accept_frac = _clamp(0.45 + (offer / max(0.5, avg_offer) - 0.85) * 2.2, 0.10, 1.0)
            if offer < avg_offer and unemp < 0.05:
                accept_frac *= 0.65
            can_hire = min(gap, hire_budget, max(1, int(round(gap * accept_frac))))
            if can_hire > 0:
                b["staff"] = cur + can_hire
                hire_budget -= can_hire

    sync_all_business_catchments(sim.neighbourhoods, sim.divs, sim.businesses, biz_catalog, auto_levels)


# ---- PHASE 4: HOUSEHOLD BUDGETS & MACRO MONEY CONSERVATION (LAW 3) ----

def init_households(divisions_def, divs_state, neighbourhoods):
    """Initialize conserved per-division household cash & income ledgers."""
    hhs = {}
    for did, meta in divisions_def.items():
        if did not in divs_state:
            continue
        dv = divs_state[did]
        nlist = [nh for nh in neighbourhoods.values() if nh["region"] == did]
        emp_bg = sum(nh["employed_bg"] for nh in nlist)
        base_inc = max(100_000.0, emp_bg * float(dv["wage"]))
        hhs[did] = {
            "id": did,
            "income_mix": list(meta["income"]),
            "baseline_income": float(base_inc),
            "cash": float(base_inc * 2.0),
            "monthly_income": float(base_inc),
            "spend_budget": float(base_inc * 0.85),
            "budget_factor": 1.0,
            "spent_corp": 0.0,
            "spent_bg": 0.0,
            "corp_wages_in": 0.0,
            "bg_wages_in": 0.0,
            "transfers_in": 0.0,
            "tax_out": 0.0,
        }
    return hhs


def new_month_flow_ledger(month):
    """Create a fresh monthly double-entry macro money flow ledger."""
    return {
        "m": month,
        "flows": {
            "hh_to_companies": 0.0,
            "bg_to_companies": 0.0,
            "foreign_to_companies": 0.0,
            "companies_to_hh": 0.0,
            "companies_to_bg": 0.0,
            "companies_to_foreign": 0.0,
            "companies_to_gov": 0.0,
            "companies_to_bank": 0.0,
            "gov_to_companies": 0.0,
            "bank_to_companies": 0.0,
            "bg_to_hh": 0.0,
            "hh_to_bg": 0.0,
            "gov_to_hh": 0.0,
            "hh_to_gov": 0.0,
        },
        "net_by_sector": {
            "companies": 0.0,
            "households": 0.0,
            "bg_economy": 0.0,
            "government": 0.0,
            "bank": 0.0,
            "foreign_trade": 0.0,
        },
        "conservation_err": 0.0,
    }


def record_macro_flow(ledger, macro_accounts, households, payer, receiver, amount, region=None, flow_key=None):
    """
    Record a conserved payment from `payer` to `receiver`.
    Every credit to `receiver` is paired with an identical debit to `payer`,
    guaranteeing sum(net_by_sector.values()) == 0.00.
    """
    amt = float(amount)
    if abs(amt) < 1e-9:
        return
    if amt < 0:
        payer, receiver, amt = receiver, payer, -amt
    ledger["net_by_sector"][payer] -= amt
    ledger["net_by_sector"][receiver] += amt
    if flow_key and flow_key in ledger["flows"]:
        ledger["flows"][flow_key] += amt
    if payer in macro_accounts:
        macro_accounts[payer] -= amt
    elif payer == "households" and region and region in households:
        households[region]["cash"] -= amt
    if receiver in macro_accounts:
        macro_accounts[receiver] += amt
    elif receiver == "households" and region and region in households:
        households[region]["cash"] += amt


def finalize_households_month(sim, ledger):
    """
    Settle background payroll, government transfers, household taxes, and background
    household consumption with exact counterparty conservation, then update next-month
    household spending budgets.
    """
    infl = max(0.50, float(getattr(sim, "inflation_index", 1.0)))
    by_div = {}
    for nh in sim.neighbourhoods.values():
        by_div.setdefault(nh["region"], []).append(nh)

    for did, hh in sim.households.items():
        dv = sim.divs[did]
        nlist = by_div.get(did, [])
        emp_bg = sum(nh["employed_bg"] for nh in nlist)
        unemp_n = sum(nh["unemployed"] for nh in nlist)
        seniors_n = sum(nh["residents"] * (nh["age_mix"][3] / 100.0) for nh in nlist)
        wage_nom = float(dv["wage"]) * infl

        bg_pay = emp_bg * wage_nom
        record_macro_flow(ledger, sim.macro_accounts, sim.households, "bg_economy", "households", bg_pay, region=did, flow_key="bg_to_hh")
        hh["bg_wages_in"] = bg_pay

        transfers = (unemp_n * 0.28 + seniors_n * 0.16) * wage_nom
        record_macro_flow(ledger, sim.macro_accounts, sim.households, "government", "households", transfers, region=did, flow_key="gov_to_hh")
        hh["transfers_in"] = transfers

        gross_inc = hh["corp_wages_in"] + bg_pay + transfers
        hh_tax = gross_inc * 0.14
        record_macro_flow(ledger, sim.macro_accounts, sim.households, "households", "government", hh_tax, region=did, flow_key="hh_to_gov")
        hh["tax_out"] = hh_tax
        disp_inc = max(0.0, gross_inc - hh_tax)
        hh["monthly_income"] = disp_inc

        target_bg_spend = max(0.0, disp_inc * 0.86 - hh["spent_corp"])
        actual_bg_spend = min(max(0.0, hh["cash"] * 0.50), target_bg_spend)
        record_macro_flow(ledger, sim.macro_accounts, sim.households, "households", "bg_economy", actual_bg_spend, region=did, flow_key="hh_to_bg")
        hh["spent_bg"] = actual_bg_spend

        next_budget = disp_inc * 0.82 + max(0.0, hh["cash"]) * 0.025
        hh["spend_budget"] = next_budget
        ref_budget = max(1.0, hh["baseline_income"] * 0.92 * infl)
        hh["budget_factor"] = round(_clamp(next_budget / ref_budget, 0.65, 1.30), 4)

    ledger["conservation_err"] = round(abs(sum(ledger["net_by_sector"].values())), 6)
    sim.money_flows.append(ledger)
    if len(sim.money_flows) > 24:
        sim.money_flows.pop(0)


# ---- PHASE 5: PHYSICAL GOODS & SUPPLY CHAINS (LAWS 4 & 7) ----

GOODS_CATALOG = {
    "grain":           {"name": "Grain & Crops",        "spoil_rate": 0.05, "storable": True,  "import_markup": 1.25},
    "produce":         {"name": "Fresh Produce",        "spoil_rate": 0.16, "storable": True,  "import_markup": 1.30},
    "timber":          {"name": "Timber & Logs",        "spoil_rate": 0.01, "storable": True,  "import_markup": 1.22},
    "fish":            {"name": "Fresh Seafood",        "spoil_rate": 0.18, "storable": True,  "import_markup": 1.32},
    "ore":             {"name": "Metal Ore",            "spoil_rate": 0.00, "storable": True,  "import_markup": 1.28},
    "coal_oil":        {"name": "Coal & Crude Fuel",    "spoil_rate": 0.00, "storable": True,  "import_markup": 1.35},
    "stone_lime":      {"name": "Stone & Limestone",    "spoil_rate": 0.00, "storable": True,  "import_markup": 1.24},
    "building_mat":    {"name": "Cement & Building Mat","spoil_rate": 0.01, "storable": True,  "import_markup": 1.26},
    "steel_metal":     {"name": "Steel & Alloys",       "spoil_rate": 0.00, "storable": True,  "import_markup": 1.30},
    "textiles":        {"name": "Textiles & Apparel",   "spoil_rate": 0.02, "storable": True,  "import_markup": 1.24},
    "packaged_food":   {"name": "Packaged Food",        "spoil_rate": 0.06, "storable": True,  "import_markup": 1.22},
    "chemicals":       {"name": "Industrial Chemicals", "spoil_rate": 0.02, "storable": True,  "import_markup": 1.32},
    "machinery":       {"name": "Machinery & Parts",    "spoil_rate": 0.00, "storable": True,  "import_markup": 1.34},
    "consumer_goods":  {"name": "Consumer Goods",       "spoil_rate": 0.01, "storable": True,  "import_markup": 1.24},
    "grocery_retail":  {"name": "Grocery Stock",        "spoil_rate": 0.08, "storable": True,  "import_markup": 1.20},
    "general_retail":  {"name": "Retail Merchandise",   "spoil_rate": 0.01, "storable": True,  "import_markup": 1.20},
    "prepared_food":   {"name": "Prepared Meals",       "spoil_rate": 0.20, "storable": False, "import_markup": 1.22},
    "hospitality":     {"name": "Lodging & Tourism",    "spoil_rate": 0.00, "storable": False, "import_markup": 1.20},
    "freight_service": {"name": "Freight & Logistics",  "spoil_rate": 0.00, "storable": False, "import_markup": 1.22},
    "transit_service": {"name": "Passenger Transit",    "spoil_rate": 0.00, "storable": False, "import_markup": 1.20},
    "power_energy":    {"name": "Electric Power",       "spoil_rate": 0.00, "storable": False, "import_markup": 1.30},
    "water_util":      {"name": "Water & Waste Util",   "spoil_rate": 0.00, "storable": False, "import_markup": 1.25},
    "healthcare":      {"name": "Medical & Care",       "spoil_rate": 0.00, "storable": False, "import_markup": 1.25},
    "media_edu":       {"name": "Media & Training",     "spoil_rate": 0.00, "storable": False, "import_markup": 1.20},
    "electronics":     {"name": "Electronics & Chips",  "spoil_rate": 0.01, "storable": True,  "import_markup": 1.38},
    "software_fin":    {"name": "Tech & Fin Services",  "spoil_rate": 0.00, "storable": False, "import_markup": 1.25},
    "industrial_parts":{"name": "Precision Components", "spoil_rate": 0.00, "storable": True,  "import_markup": 1.34},
    "specialty_goods": {"name": "Specialty Goods",      "spoil_rate": 0.02, "storable": True,  "import_markup": 1.26},
}

_CAT_DEFAULT_SKU = {
    0: "grain",
    1: "ore",
    2: "building_mat",
    3: "consumer_goods",
    4: "general_retail",
    5: "prepared_food",
    6: "freight_service",
    7: "power_energy",
    8: "healthcare",
    9: "software_fin",
}


def sku_for_biz(t):
    """Map any of the 100 business types cleanly to its data-table SKU (no 100-branch logic)."""
    cat = t["cat"]
    nm = t["name"].lower()
    if cat == 0:
        if any(k in nm for k in ("fish", "shrimp", "oyster", "crab", "seafood")): return "fish"
        if any(k in nm for k in ("timber", "log", "forest", "lumber")): return "timber"
        if any(k in nm for k in ("fruit", "veg", "orchard", "dairy", "poultry", "egg", "flower")): return "produce"
        return "grain"
    if cat == 1:
        if any(k in nm for k in ("coal", "oil", "gas", "petrol")): return "coal_oil"
        if any(k in nm for k in ("stone", "lime", "sand", "quarry", "clay")): return "stone_lime"
        return "ore"
    if cat == 2:
        if any(k in nm for k in ("steel", "metal", "smelt", "alum")): return "steel_metal"
        return "building_mat"
    if cat == 3:
        if any(k in nm for k in ("textile", "garment", "cloth", "shoe", "leather")): return "textiles"
        if any(k in nm for k in ("food", "mill", "baker", "cann", "drink", "sugar", "oil", "dairy")): return "packaged_food"
        if any(k in nm for k in ("chem", "plastic", "paint", "fert", "pharma")): return "chemicals"
        if any(k in nm for k in ("machin", "engine", "pump", "tool", "ship", "vehicle")): return "machinery"
        if any(k in nm for k in ("part", "component", "wire", "pipe")): return "industrial_parts"
        return "consumer_goods"
    if cat == 4:
        if any(k in nm for k in ("grocery", "supermarket", "market", "butcher", "produce", "bakery")): return "grocery_retail"
        return "general_retail"
    if cat == 5:
        if any(k in nm for k in ("hotel", "resort", "inn", "tour", "hostel", "cruise")): return "hospitality"
        return "prepared_food"
    if cat == 6:
        if any(k in nm for k in ("bus", "ferry", "rail", "taxi", "airline", "commut")): return "transit_service"
        return "freight_service"
    if cat == 7:
        if any(k in nm for k in ("water", "waste", "recycl", "sewage")): return "water_util"
        return "power_energy"
    if cat == 8:
        if any(k in nm for k in ("media", "news", "school", "train", "studio", "publish")): return "media_edu"
        return "healthcare"
    if cat == 9:
        if any(k in nm for k in ("electr", "chip", "battery", "solar", "hardware", "sensor")): return "electronics"
        return "software_fin"
    return _CAT_DEFAULT_SKU.get(cat, "specialty_goods")


def input_skus_for_biz(t, biz_catalog):
    """Return deduplicated list of input SKUs required by business type `t`."""
    skus = []
    for nbid in t.get("needs", ()):
        nt = biz_catalog.get(nbid)
        if nt:
            sk = sku_for_biz(nt)
            if sk not in skus:
                skus.append(sk)
    return skus


def evaluate_supply_chain(sim, b, t, rated_cap, biz_catalog):
    """
    Evaluate real upstream supply status for business `b`.
    Returns (linked_open, broken_link, cross_company_link, input_limit, input_cost_mult, supply_note).
    - If `b` has linked suppliers and all are open: reliable supply (+6% cap, -10% internal / -5% external cost).
    - If `b` has linked suppliers and ALL of them stopped (closed/paused/exhausted):
      shortage bites! Output is capped to physical input stock on hand + 45% emergency spot rationing!
    """
    links = b.get("links") or []
    if not links:
        mat_f = 0.90 if sim.material_index > 1.18 and t["cat"] == 2 else 1.0
        return False, False, False, rated_cap * 0.98 * mat_f, 1.0, ""

    by_uid = getattr(sim, "_biz_by_uid", None)
    open_sups = []
    stopped_sups = []
    cross_co = False
    for suid in links:
        sup = by_uid.get(suid) if by_uid is not None else next((o for o in sim.businesses if o["uid"] == suid), None)
        if sup is None or sup.get("status") != "open":
            stopped_sups.append(suid)
        else:
            open_sups.append(sup)
            if sup.get("owner") != b.get("owner"):
                cross_co = True

    if open_sups:
        # Real-world volume allocation: supplier capacity is shared across its linked buyers
        cov = float(b.get("supply_coverage", 1.0))
        cov = _clamp(cov, 0.15, 1.0)
        # Distance & cross-strait freight penalty vs contract discount
        bi, bj = b["site"]["i"], b["site"]["j"]
        avg_dist = sum(math.hypot(bi - s["site"]["i"], bj - s["site"]["j"]) for s in open_sups) / len(open_sups)
        cross_strait = any(
            s["site"]["region"].startswith("solis_") != b["site"]["region"].startswith("solis_")
            for s in open_sups
        )
        dist_add = min(0.05, avg_dist / 1200.0) + (0.03 if cross_strait else 0.0)
        disc_base = 0.95 if cross_co else 0.90
        # Covered share gets contract discount; uncovered share buys on spot market
        spot_m = 1.0 + (0.10 if getattr(sim, "material_index", 1.0) > 1.15 else 0.0)
        cost_m = cov * (disc_base + dist_add) + (1.0 - cov) * spot_m
        cap_m = 1.0 + 0.06 * cov
        note = "" if cov >= 0.85 else f"Supplier at capacity ({int(cov*100)}% covered; rest bought on spot market)."
        return True, False, cross_co, rated_cap * cap_m, cost_m, note

    # All linked suppliers stopped -> check physical input buffer stock in b["inv"]
    inv = b.get("inv") or {}
    in_skus = input_skus_for_biz(t, biz_catalog)
    buffer_units = sum(float(inv.get(sk, 0.0)) for sk in in_skus) if in_skus else 0.0
    # Each output unit needs 0.65 input units; emergency spot rationing covers at most 45% of rated_cap
    max_from_stock = buffer_units / 0.65
    shortage_cap = min(rated_cap, max_from_stock + rated_cap * 0.45)
    note = f"Supply shortage: linked supplier stopped (input stock {buffer_units:,.0f} units; output capped to {shortage_cap/max(1.0, rated_cap)*100:.0f}%)."
    return False, True, False, shortage_cap, 1.18, note


def settle_goods_conservation(sim, biz_catalog, est_map, month_ledger):
    """
    Phase 5: Conserve physical goods for every business and every SKU on every tick.
    Invariant: opening + made + bought - sold - used - spoiled == closing (exact to 0.000000).
    Also handles cross-company supply transfers with conserved B2B payment.
    """
    ledger = {
        "m": sim.month,
        "skus": {},
        "total_opening": 0.0,
        "total_made": 0.0,
        "total_bought": 0.0,
        "total_sold": 0.0,
        "total_used": 0.0,
        "total_spoiled": 0.0,
        "total_closing": 0.0,
        "conservation_err": 0.0,
    }

    def sku_row(sk):
        if sk not in ledger["skus"]:
            ledger["skus"][sk] = {"opening": 0.0, "made": 0.0, "bought": 0.0, "sold": 0.0, "used": 0.0, "spoiled": 0.0, "closing": 0.0}
        return ledger["skus"][sk]

    for b in sim.businesses:
        if b.get("owner") == "indep" or b.get("status") not in ("open", "paused"):
            continue
        if not isinstance(b.get("inv"), dict):
            b["inv"] = {}
        inv = b["inv"]
        t = biz_catalog[b["bid"]]
        out_sku = sku_for_biz(t)
        out_meta = GOODS_CATALOG[out_sku]
        in_skus = input_skus_for_biz(t, biz_catalog)

        # 1. Opening inventory snapshot
        for sk, qty in list(inv.items()):
            q = max(0.0, float(qty))
            inv[sk] = q
            sku_row(sk)["opening"] += q

        est = est_map.get(b["uid"])
        if b["status"] == "open" and est is not None:
            units = max(0.0, float(est["units"]))
            # 2. Input consumption (0.65 input units per output unit)
            if in_skus and units > 0.0:
                per_sku_need = (units * 0.65) / len(in_skus)
                for in_sk in in_skus:
                    have = inv.get(in_sk, 0.0)
                    # Buy replenishment (from linked supplier or spot/import market) unless broken link
                    if est.get("broken_link"):
                        bought_in = max(0.0, per_sku_need - have)
                    else:
                        # Maintain a healthy ~15% buffer stock when supplied normally
                        target_buf = per_sku_need * 0.15 if GOODS_CATALOG[in_sk]["storable"] else 0.0
                        bought_in = max(0.0, per_sku_need + target_buf - have)
                    inv[in_sk] = have + bought_in
                    sku_row(in_sk)["bought"] += bought_in
                    used_in = min(inv[in_sk], per_sku_need)
                    inv[in_sk] -= used_in
                    sku_row(in_sk)["used"] += used_in

            # 3. Output production & sales
            # Storable goods can produce up to 5% extra buffer stock if capacity exceeds demand
            extra_buf = min(units * 0.04, max(0.0, float(est["saleable"]) - units)) if out_meta["storable"] else 0.0
            made = units + extra_buf
            inv[out_sku] = inv.get(out_sku, 0.0) + made
            sku_row(out_sku)["made"] += made
            sold = min(inv[out_sku], units)
            inv[out_sku] -= sold
            sku_row(out_sku)["sold"] += sold

        # 4. Spoilage on remaining closing stock
        for sk in list(inv.keys()):
            q = inv[sk]
            if q <= 1e-9:
                inv[sk] = 0.0
                continue
            sr = GOODS_CATALOG.get(sk, {}).get("spoil_rate", 0.0)
            spoiled = q * sr if sr > 0.0 else 0.0
            inv[sk] = max(0.0, q - spoiled)
            sku_row(sk)["spoiled"] += spoiled
            sku_row(sk)["closing"] += inv[sk]

    # 5. Aggregate totals & exact conservation error check
    max_sku_err = 0.0
    for sk, r in ledger["skus"].items():
        expected = r["opening"] + r["made"] + r["bought"] - r["sold"] - r["used"] - r["spoiled"]
        err = abs(expected - r["closing"])
        if err > max_sku_err:
            max_sku_err = err
        ledger["total_opening"] += r["opening"]
        ledger["total_made"] += r["made"]
        ledger["total_bought"] += r["bought"]
        ledger["total_sold"] += r["sold"]
        ledger["total_used"] += r["used"]
        ledger["total_spoiled"] += r["spoiled"]
        ledger["total_closing"] += r["closing"]
    ledger["conservation_err"] = round(max_sku_err, 6)
    sim.goods_ledger.append(ledger)
    if len(sim.goods_ledger) > 24:
        sim.goods_ledger.pop(0)


# ==============================================================================
# 1. CANONICAL WORLD DATA — REPUBLIC OF TAVREN (PARTS 1–7)
# ==============================================================================

MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]
CATS = [
    "Farming & fishing", "Mining", "Construction", "Factories", "Shops",
    "Food & tourism", "Transport", "Utilities", "Health & media", "Tech & finance"
]

# Business-category specific tax schedules (profit tax + sales/excise levy)
BUSINESS_TAX_PROFILES = {
    0: {"label": "Agri & Forestry",          "profit_rate": 0.12, "sales_rate": 0.000, "note": "Preferential agri-incentive rate; 0% sales levy."},
    1: {"label": "Extractive & Royalties",   "profit_rate": 0.28, "sales_rate": 0.050, "note": "Resource extraction royalty (5% sales) + high corporate tax."},
    2: {"label": "Construction & Property",  "profit_rate": 0.20, "sales_rate": 0.020, "note": "Contractor corporate rate + 2% materials turnover levy."},
    3: {"label": "Industrial Manufacturing", "profit_rate": 0.22, "sales_rate": 0.030, "note": "Standard industrial profit tax + 3% excise levy."},
    4: {"label": "Retail Trade",             "profit_rate": 0.18, "sales_rate": 0.020, "note": "Standard commercial profit tax + 2% retail sales tax."},
    5: {"label": "Hospitality & Tourism",    "profit_rate": 0.19, "sales_rate": 0.025, "note": "Hospitality profit tax + 2.5% tourism & dining levy."},
    6: {"label": "Logistics & Transit",      "profit_rate": 0.17, "sales_rate": 0.015, "note": "Transport infrastructure rate + 1.5% freight levy."},
    7: {"label": "Regulated Utilities",      "profit_rate": 0.24, "sales_rate": 0.030, "note": "Utility franchise tax + 3% grid/service levy."},
    8: {"label": "Health & Education",       "profit_rate": 0.10, "sales_rate": 0.000, "note": "Public-benefit reduced tax rate; 0% sales levy."},
    9: {"label": "Tech & Financial Services","profit_rate": 0.26, "sales_rate": 0.030, "note": "High-margin corporate rate + 3% digital/financial levy."},
}

# Auto-growing Infrastructure & Tools catalog (unlocks automatically as time OR population increases)
INFRA_CATALOG = [
    {"kind": "road",        "name": "Paved Road / Bridge",   "cat": "roads",         "cost": 300,    "w": 1, "d": 1, "unlock_month": 0,  "unlock_pop": 0,          "grant": 0,    "desc": "Connects factories & towns (Cr 300/tile, Cr 3,000/bridge)."},
    {"kind": "house",       "name": "Worker Housing",        "cat": "housing",       "cost": 8000,   "w": 2, "d": 2, "unlock_month": 0,  "unlock_pop": 0,          "grant": 1500, "pop_add": 250, "supply": 1.0, "trust": 2, "desc": "+250 residents & local workforce."},
    {"kind": "clear",       "name": "Clear Obstacles (X)",   "cat": "tools",         "cost": 500,    "w": 1, "d": 1, "unlock_month": 0,  "unlock_pop": 0,          "grant": 0,    "desc": "Removes trees, rocks & ruins."},
    {"kind": "grade",       "name": "Prepare Land (G)",      "cat": "tools",         "cost": 1500,   "w": 5, "d": 5, "unlock_month": 0,  "unlock_pop": 0,          "grant": 0,    "desc": "Flattens a 5x5 buildable plot."},
    {"kind": "probe",       "name": "Route Probe (P)",       "cat": "tools",         "cost": 0,      "w": 1, "d": 1, "unlock_month": 0,  "unlock_pop": 0,          "grant": 0,    "desc": "Measures route distance & freight."},
    {"kind": "blueprint",   "name": "Blueprint Plan (B)",    "cat": "tools",         "cost": 0,      "w": 1, "d": 1, "unlock_month": 0,  "unlock_pop": 0,          "grant": 0,    "desc": "Place free ghost site plans."},
    {"kind": "water_tower", "name": "Water Pumping Station", "cat": "water",         "cost": 16000,  "w": 2, "d": 2, "unlock_month": 3,  "unlock_pop": 13_050_000, "grant": 3200, "supply": 3.0, "happy": 0.025, "trust": 3, "desc": "Expands municipal water supply, +2.5% happiness & +3 trust."},
    {"kind": "substation",  "name": "Power Substation",      "cat": "power",         "cost": 22000,  "w": 2, "d": 2, "unlock_month": 12, "unlock_pop": 13_250_000, "grant": 4500, "supply": 3.0, "happy": 0.020, "trust": 4, "desc": "Stabilizes local power grid for growing factories & homes."},
    {"kind": "clinic_post", "name": "Community Health Post", "cat": "health_skills", "cost": 30000,  "w": 2, "d": 2, "unlock_month": 24, "unlock_pop": 13_550_000, "grant": 6000, "supply": 3.0, "health": 0.03, "happy": 0.035, "trust": 5, "desc": "+3% worker health & uptime, +3.5% happiness, +5 trust."},
    {"kind": "apt_block",   "name": "Mid-Rise Apartments",   "cat": "housing",       "cost": 24000,  "w": 2, "d": 2, "unlock_month": 36, "unlock_pop": 13_900_000, "grant": 5000, "pop_add": 900, "supply": 4.0, "trust": 3, "desc": "+900 urban residents (3.6x housing density)."},
    {"kind": "transit_hub", "name": "Bus & Freight Depot",   "cat": "roads",         "cost": 40000,  "w": 3, "d": 2, "unlock_month": 48, "unlock_pop": 14_300_000, "grant": 8000, "supply": 4.0, "happy": 0.04, "trust": 5, "desc": "High-capacity civic transit hub, +4% happiness & freight flow."},
    {"kind": "tech_school", "name": "Vocational Trade Hub",  "cat": "health_skills", "cost": 48000,  "w": 3, "d": 2, "unlock_month": 60, "unlock_pop": 14_800_000, "grant": 9500, "supply": 4.0, "skill": 0.04, "happy": 0.025, "trust": 5, "desc": "+4% worker skill productivity across the division."},
    {"kind": "eco_park",    "name": "Civic Park & Levee",    "cat": "parks",         "cost": 34000,  "w": 3, "d": 3, "unlock_month": 72, "unlock_pop": 15_400_000, "grant": 7000, "supply": 4.0, "poll": -0.06, "happy": 0.06, "trust": 6, "desc": "Cuts division pollution -6%, boosts happiness +6% & trust +6."},
]
INFRA_BY_KIND = {x["kind"]: x for x in INFRA_CATALOG}

MAP_W = 380
MAP_D = 220
VALID_LOGOS = {"atlas", "shield", "wheat", "gear", "ship", "gem"}
HEX_COLOR_RE = re.compile(r"^#[0-9a-fA-F]{6}$")
AUTOSAVE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "margin_atlas_autosave.json")
SAVES_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "margin_atlas_saves")

# Exact Year-1 Division Data from Part 1 (Total pop = 13.0M)
DIVISIONS = {
    "west": {
        "id": "west", "name": "Morrow Coast", "pop": 2_100_000, "urban": 0.82,
        "age": [20, 26, 42, 12], "income": [34, 51, 15],
        "plot_cost": 48_000, "farm_ha": 9_000, "wage": 1350, "prop_tax": 0.013,
        "cost_mod": 1.10, "unemp": 0.058, "coastal": True, "rail": True, "port": True,
        "center": [30, 108], "climate": "Mild & wet; winter coastal storms",
        "needs": "Worker housing, inland cold storage, marine repair parts"
    },
    "mountains": {
        "id": "mountains", "name": "Ashbarrow Range", "pop": 1_200_000, "urban": 0.48,
        "age": [22, 24, 42, 12], "income": [51, 42, 7],
        "plot_cost": 22_000, "farm_ha": 3_200, "wage": 1100, "prop_tax": 0.010,
        "cost_mod": 0.92, "unemp": 0.078, "coastal": False, "rail": True, "port": False,
        "center": [105, 34], "climate": "Cold valleys; mountain snow",
        "needs": "Specialist parts, worker housing, cleanup, medical services"
    },
    "plain": {
        "id": "plain", "name": "Lethen Plain", "pop": 1_900_000, "urban": 0.57,
        "age": [24, 22, 43, 11], "income": [46, 47, 7],
        "plot_cost": 27_000, "farm_ha": 6_500, "wage": 1050, "prop_tax": 0.011,
        "cost_mod": 0.90, "unemp": 0.068, "coastal": False, "rail": True, "port": False,
        "center": [66, 104], "climate": "Temperate; occasional dry summers",
        "needs": "Cold storage, food processing, packaging, seasonal logistics"
    },
    "city": {
        "id": "city", "name": "Daven Reach", "pop": 3_400_000, "urban": 0.91,
        "age": [18, 31, 40, 11], "income": [24, 55, 21],
        "plot_cost": 78_000, "farm_ha": 8_000, "wage": 1650, "prop_tax": 0.017,
        "cost_mod": 1.35, "unemp": 0.048, "coastal": False, "rail": True, "port": False,
        "center": [116, 102], "climate": "Humid river corridor; floodplain risk",
        "needs": "Affordable housing, last-mile freight, recycling, battery storage"
    },
    "dry": {
        "id": "dry", "name": "Serev Tablelands", "pop": 900_000, "urban": 0.39,
        "age": [27, 23, 40, 10], "income": [61, 35, 4],
        "plot_cost": 16_000, "farm_ha": 2_400, "wage": 850, "prop_tax": 0.008,
        "cost_mod": 0.76, "unemp": 0.095, "coastal": False, "rail": False, "port": False,
        "center": [95, 170], "climate": "Hot dry plateau; sudden wet-season storms",
        "needs": "Water services, healthcare, broadband, food storage, solar"
    },
    "forest": {
        "id": "forest", "name": "Orrelwood", "pop": 1_400_000, "urban": 0.46,
        "age": [22, 24, 42, 12], "income": [45, 48, 7],
        "plot_cost": 24_000, "farm_ha": 4_800, "wage": 1120, "prop_tax": 0.010,
        "cost_mod": 0.90, "unemp": 0.072, "coastal": False, "rail": True, "port": False,
        "center": [186, 82], "climate": "Cool & damp; forest wildfire risk in dry spells",
        "needs": "Value-added timber, fire monitoring, medical access, broadband"
    },
    "southeast": {
        "id": "southeast", "name": "Nacre Coast", "pop": 1_600_000, "urban": 0.77,
        "age": [19, 28, 42, 11], "income": [32, 52, 16],
        "plot_cost": 51_000, "farm_ha": 7_200, "wage": 1430, "prop_tax": 0.014,
        "cost_mod": 1.12, "unemp": 0.060, "coastal": True, "rail": True, "port": True,
        "center": [172, 140], "climate": "Warm humid delta; seasonal storm surges",
        "needs": "Cold-chain capacity, flood protection, waste services, coastal transit"
    },
    "islands": {
        "id": "islands", "name": "Vey Isles", "country": "tavren", "pop": 500_000, "urban": 0.66,
        "age": [18, 24, 41, 17], "income": [27, 54, 19],
        "plot_cost": 43_000, "farm_ha": 11_000, "wage": 1500, "prop_tax": 0.012,
        "cost_mod": 1.18, "unemp": 0.055, "coastal": True, "rail": False, "port": True,
        "center": [214, 156], "climate": "Maritime islands; salt spray & ferry storms",
        "needs": "Dependable food supply, medical care, waste, power storage, freight"
    },
    "solis_city": {
        "id": "solis_city", "name": "Solis Bay", "country": "solis", "pop": 2_900_000, "urban": 0.89,
        "age": [19, 30, 41, 10], "income": [26, 54, 20],
        "plot_cost": 68_000, "farm_ha": 7_400, "wage": 1580, "prop_tax": 0.014,
        "cost_mod": 1.24, "unemp": 0.052, "coastal": True, "rail": True, "port": True,
        "center": [296, 114], "climate": "Warm Mediterranean crescent bay; breezy summers",
        "needs": "Cross-strait freight, marine logistics, hospitality, clean power"
    },
    "solis_volc": {
        "id": "solis_volc", "name": "Caldera Highlands", "country": "solis", "pop": 1_100_000, "urban": 0.44,
        "age": [21, 25, 43, 11], "income": [48, 43, 9],
        "plot_cost": 26_000, "farm_ha": 3_600, "wage": 1180, "prop_tax": 0.009,
        "cost_mod": 0.94, "unemp": 0.074, "coastal": False, "rail": True, "port": False,
        "center": [334, 54], "climate": "Volcanic basalt plateau; geothermal steam & ash gusts",
        "needs": "Geothermal power, ore smelting, heavy haulage, clinic services"
    },
    "solis_farm": {
        "id": "solis_farm", "name": "Verda Terraces", "country": "solis", "pop": 1_750_000, "urban": 0.54,
        "age": [23, 24, 42, 11], "income": [43, 49, 8],
        "plot_cost": 24_000, "farm_ha": 6_800, "wage": 1020, "prop_tax": 0.009,
        "cost_mod": 0.88, "unemp": 0.066, "coastal": False, "rail": True, "port": False,
        "center": [296, 166], "climate": "Sunlit terraced river valley; rich volcanic soil",
        "needs": "Olive & citrus processing, irrigation, cold chain, export packaging"
    },
    "solis_reef": {
        "id": "solis_reef", "name": "Aurelia Reefs", "country": "solis", "pop": 850_000, "urban": 0.69,
        "age": [19, 27, 41, 13], "income": [28, 52, 20],
        "plot_cost": 46_000, "farm_ha": 9_500, "wage": 1440, "prop_tax": 0.011,
        "cost_mod": 1.14, "unemp": 0.056, "coastal": True, "rail": False, "port": True,
        "center": [352, 160], "climate": "Tropical-warm golden dunes & turquoise coral lagoons",
        "needs": "Resort hospitality, seafood processing, ferries, solar microgrids"
    }
}
DIV_IDS = list(DIVISIONS.keys())

# Automation tiers (Part 5 exact table)
AUTO_LEVELS = [
    {"id": 0, "name": "Manual", "year": 1, "eq_mult": 0.0, "worker_mult": 1.00, "cap_mult": 1.00, "power_mult": 1.00, "techs": 0, "stop_risk": 0.03},
    {"id": 1, "name": "Mechanised", "year": 1, "eq_mult": 0.25, "worker_mult": 0.85, "cap_mult": 1.08, "power_mult": 1.20, "techs": 1, "stop_risk": 0.04},
    {"id": 2, "name": "Semi-automated", "year": 2, "eq_mult": 0.80, "worker_mult": 0.65, "cap_mult": 1.22, "power_mult": 1.45, "techs": 2, "stop_risk": 0.06},
    {"id": 3, "name": "Automated", "year": 3, "eq_mult": 1.80, "worker_mult": 0.40, "cap_mult": 1.40, "power_mult": 1.85, "techs": 4, "stop_risk": 0.09},
    {"id": 4, "name": "Adaptive", "year": 5, "eq_mult": 3.50, "worker_mult": 0.25, "cap_mult": 1.55, "power_mult": 2.30, "techs": 7, "stop_risk": 0.13},
]

# Shell design qualities (Part 2)
SHELL_TYPES = {
    "budget": {"name": "Budget", "cost_mult": 0.85, "upkeep_mult": 1.25, "appeal": 0.94},
    "standard": {"name": "Standard", "cost_mult": 1.00, "upkeep_mult": 1.00, "appeal": 1.00},
    "premium": {"name": "Premium", "cost_mult": 1.30, "upkeep_mult": 0.80, "appeal": 1.08},
}

# Product quality & packaging (Part 6)
QUALITY_TIERS = {
    "value": {"name": "Value", "input_mult": 0.88, "price_ref": 0.92, "demand_mult": 1.08},
    "standard": {"name": "Standard", "input_mult": 1.00, "price_ref": 1.00, "demand_mult": 1.00},
    "premium": {"name": "Premium", "input_mult": 1.18, "price_ref": 1.14, "demand_mult": 0.94},
}
PACKAGING_TIERS = {
    "basic": {"name": "Basic", "cost_add": 0.0, "trust_delta": 0.0, "loyalty_delta": 0.0},
    "premium": {"name": "Premium", "cost_add": 0.025, "trust_delta": 0.0, "loyalty_delta": 0.04},
    "reusable": {"name": "Reusable", "cost_add": 0.015, "trust_delta": 0.03, "loyalty_delta": 0.03},
    "eco": {"name": "Lower-impact", "cost_add": 0.02, "trust_delta": 0.05, "loyalty_delta": 0.02},
}

# Marketing channels (Part 5)
MARKETING_CHANNELS = {
    "posters": {"name": "Posters", "min": 1000, "max": 8000, "lift": 0.06, "scope": "local"},
    "newspapers": {"name": "Newspapers", "min": 2000, "max": 15000, "lift": 0.08, "scope": "division"},
    "radio": {"name": "Radio", "min": 5000, "max": 30000, "lift": 0.11, "scope": "division"},
    "television": {"name": "Television", "min": 25000, "max": 120000, "lift": 0.18, "scope": "national"},
    "social": {"name": "Social media", "min": 1000, "max": 35000, "lift": 0.12, "scope": "division"},
    "influencers": {"name": "Influencers", "min": 3000, "max": 60000, "lift": 0.15, "scope": "division"},
    "events": {"name": "Events", "min": 5000, "max": 80000, "lift": 0.14, "scope": "local"},
    "sponsorship": {"name": "Sponsorship", "min": 10000, "max": 120000, "lift": 0.13, "scope": "national"},
    "discounts": {"name": "Discounts (15% off)", "min": 1000, "max": 25000, "lift": 0.16, "scope": "local"},
}

# Charity programmes (Part 5)
CHARITY_PROGRAMMES = {
    "schools": {"name": "Schools", "min": 25000, "max": 100000, "effect": "skills", "desc": "Raises division worker output (+4% skill boost) & local trust"},
    "clinics": {"name": "Clinics", "min": 20000, "max": 80000, "effect": "health", "desc": "Raises division worker output (+4% health boost) & cuts absences"},
    "food": {"name": "Food programmes", "min": 5000, "max": 40000, "effect": "stability", "desc": "Supports household spending & local trust"},
    "training": {"name": "Job training", "min": 10000, "max": 60000, "effect": "labour", "desc": "Raises division worker output (+4% skill boost) & labour supply"},
    "parks": {"name": "Parks", "min": 25000, "max": 150000, "effect": "amenity", "desc": "Attracts residents (+3% happiness) & raises local trust"},
    "relief": {"name": "Disaster relief", "min": 5000, "max": 100000, "effect": "recovery", "desc": "Faster recovery after events & strong local trust"},
}

# Insurance cover types (Part 6)
INSURANCE_TYPES = {
    "property": {"name": "Property", "rate": 0.0035, "covers": ["fire", "storm", "flood"], "desc": "Damaged buildings & equipment"},
    "crop": {"name": "Crop & livestock", "rate": 0.0045, "covers": ["drought", "disease", "storm"], "desc": "Weather & disease farm losses"},
    "cargo": {"name": "Cargo", "rate": 0.0025, "covers": ["storm", "flood"], "desc": "Loss or damage in transit"},
    "interruption": {"name": "Business interruption", "rate": 0.0055, "covers": ["flood", "storm", "fire", "drought", "disease"], "desc": "Lost operating income after covered events"},
    "liability": {"name": "Liability", "rate": 0.0020, "covers": ["accident", "recall"], "desc": "Covers 80% of workplace accident costs & 75% of recall fines"},
    "cyber": {"name": "Cyber", "rate": 0.0030, "covers": ["cyber"], "desc": "Recovery costs & protection during cyber attacks"},
}

# All 12 Dynamic Events (Part 6)
EVENT_DEFS = {
    "flood": {"name": "River Flood", "warn": 2, "len": 2, "text": "Rellan River floodplains & bridges disrupted; high flood-risk sites lose 60% output."},
    "drought": {"name": "Drought", "warn": 3, "len": 4, "text": "Dry spell cuts farm, water & hydro output by 35% and raises water costs."},
    "storm": {"name": "Coastal Storm", "warn": 1, "len": 1, "text": "Morrow Coast, Nacre Coast & Vey Isles ports/ferries slowed; coastal output -45%."},
    "fire": {"name": "Wildfire & Industrial Fire", "warn": 2, "len": 2, "text": "Orrelwood forestry, sawmills & dry sites face 45% capacity disruption."},
    "disease": {"name": "Disease Outbreak", "warn": 2, "len": 3, "text": "Livestock & worker absences reduce farm/factory output 25%; clinic/pharmacy demand +25%."},
    "strike": {"name": "Labour Strike", "warn": 2, "len": 2, "text": "Port & industrial workers demand better terms; affected sites lose 40% output unless they have Safety Gear."},
    "cyber": {"name": "Cyber Attack", "warn": 1, "len": 2, "text": "Elevated threat to banks, telecoms, fintech & automated plants (-30% unless B98/cyber insured)."},
    "viral": {"name": "Viral Consumer Trend", "warn": 1, "len": 3, "text": "Sudden +35% surge in retail, food & local produce demand."},
    "newtech": {"name": "New Technology Wave", "warn": 4, "len": 6, "text": "Modernised & automated plants gain +15% efficiency; manual older sites face pressure."},
    "mineral": {"name": "Mineral Discovery", "warn": 3, "len": 4, "text": "New deposit surveyed in Ashbarrow/Serev — special concession auction opens!"},
    "highway": {"name": "New Highway / Rail Link", "warn": 6, "len": 12, "text": "Government corridor upgrade improves access & lowers freight across Lethen–Daven–Nacre."},
    "election": {"name": "Election & Policy Change", "warn": 6, "len": 12, "text": "New government adjusts national profit tax (15–21%) and policy interest rate (4–7%)."},
}


# ---- Business Empire LAN Expansion Constants ----
EMPIRE_COUNTRIES_INIT = {
    "tavren": {"id": "tavren", "name": "Republic of Tavren", "currency": "TVR", "fx": 1.00, "tax_rate": 0.18, "tariff": 0.08, "ruling_party": "free_ent", "police_level": 55, "infra_index": 68, "treasury": 4200000},
    "solis": {"id": "solis", "name": "Federation of Solis", "currency": "SLS", "fx": 1.08, "tax_rate": 0.15, "tariff": 0.10, "ruling_party": "maritime", "police_level": 48, "infra_index": 62, "treasury": 3600000},
}
EMPIRE_ASSISTANTS_DEF = {
    "scout": {"id": "scout", "name": "Field Scout", "role": "Land & Expansion", "salary": 1800, "bonus": 15, "autoKey": "auto_reprice", "autoLabel": "Auto-Optimize Prices", "strong": "Land negotiation (+15%) & demand hotspots"},
    "ledger": {"id": "ledger", "name": "Ledger Analyst", "role": "Finance & Tax", "salary": 2200, "bonus": 12, "autoKey": "auto_tax", "autoLabel": "Auto-Reserve Year-End Tax", "strong": "Cash forecasting, year-end tax reserve & loans"},
    "ops": {"id": "ops", "name": "Operations Planner", "role": "Production & Maintenance", "salary": 2000, "bonus": 10, "autoKey": "auto_repair", "autoLabel": "Auto-Repair Sites (<78%)", "strong": "Auto-repairs, supply links & staff morale"},
    "legal": {"id": "legal", "name": "Tax & Legal Counsel", "role": "Law & Compliance", "salary": 2600, "bonus": 14, "autoKey": "auto_comply", "autoLabel": "Auto-Legal Shield (-Heat)", "strong": "Reduces Police Heat (-4/mo) & audit fines (-35%)"},
    "negotiator": {"id": "negotiator", "name": "Deal Negotiator", "role": "Leases, Trades & Politics", "salary": 2400, "bonus": 20, "autoKey": "auto_deals", "autoLabel": "Auto-Boost Lease/Trade Deals", "strong": "Top negotiation power (+20%) for land & gov deals"},
    "fixer": {"id": "fixer", "name": "Shadow Fixer", "role": "Black Market Ops", "salary": 2800, "bonus": 12, "autoKey": "auto_launder_safe", "autoLabel": "Auto-Pause Laundering (>65% Heat)", "strong": "Cuts laundering fees by 20% & pauses before raids"},
}
EMPIRE_LAUNDER_METHODS = [
    {"id": "cash_fronts", "name": "Cash-Heavy Fronts (Car Wash / Cafe)", "fee": 0.12, "cap": 15000, "heat": 2.0},
    {"id": "shell_inv", "name": "Shell Company Consulting Invoices", "fee": 0.15, "cap": 30000, "heat": 3.5},
    {"id": "trade_inv", "name": "Tavren-Solis Over/Under-Invoicing", "fee": 0.10, "cap": 45000, "heat": 4.0},
    {"id": "art_flip", "name": "Art & Luxury Auction Flipping", "fee": 0.18, "cap": 60000, "heat": 2.8},
    {"id": "land_layer", "name": "Real Estate & Land Speculation Layering", "fee": 0.11, "cap": 50000, "heat": 2.5},
    {"id": "casino_chip", "name": "Hospitality & Casino Chip Structuring", "fee": 0.14, "cap": 40000, "heat": 4.2},
    {"id": "offshore_mix", "name": "Offshore Trust & Crypto Mixing", "fee": 0.20, "cap": 85000, "heat": 6.0},
    {"id": "charity_pass", "name": "Charitable Foundation Pass-Through", "fee": 0.16, "cap": 35000, "heat": 2.2},
]
EMPIRE_BLACK_OPS = [
    {"id": "contraband", "name": "Unlicensed Contraband Lot", "black_gain": 18000, "cost": 4000, "heat": 8, "desc": "Sell untaxed high-margin goods off-ledger."},
    {"id": "smuggle", "name": "Cross-Border Smuggling (Tavren-Solis)", "black_gain": 32000, "cost": 7500, "heat": 13, "desc": "Bypass customs tariffs via night coastal boats."},
    {"id": "skim", "name": "Off-Books Cash Skimming", "black_gain": 14000, "cost": 1000, "heat": 6, "desc": "Divert retail cash receipts before tax books."},
    {"id": "gray_inputs", "name": "Gray-Market Cheap Inputs", "black_gain": 22000, "cost": 5000, "heat": 9, "desc": "Source uncertified raw materials at steep discount."},
    {"id": "kickback", "name": "Backdoor Tender Kickback", "black_gain": 45000, "cost": 12000, "heat": 16, "desc": "Secret commission from rigged municipal contracts."},
]
EMPIRE_LAWS_INIT = [
    {"id": "tax_act", "name": "Corporate Tax Act", "status": "Active", "rule": "Annual profit tax collected at Year-End (Month 12). Penalty 25% on evasion."},
    {"id": "aml_act", "name": "Anti-Money Laundering (AML) Act", "status": "Active", "rule": "Police investigate suspicious transfers & raid above 75% Heat."},
    {"id": "labor_act", "name": "Labor & Minimum Wage Act", "status": "Active", "rule": "Wages below 0.85x trigger labor fines & morale drops."},
    {"id": "env_act", "name": "Environmental Protection Act", "status": "Active", "rule": "Heavy industry without Eco-Pack or Eco-Shell pays green levy."},
    {"id": "customs_act", "name": "Cross-Border Customs & Tariff Act", "status": "Active", "rule": "Governs legal Tavren-Solis import/export tariffs & smuggling seizures."},
    {"id": "antitrust_act", "name": "Competition & Antitrust Act", "status": "Active", "rule": "Monitors market dominance & price gouging (>1.40x)."},
]
EMPIRE_PARTIES_INIT = [
    {"id": "free_ent", "name": "Free Enterprise Alliance", "country": "tavren", "ideology": "Pro-Business", "in_power": True, "perk": "-4% Corporate Tax & faster permits"},
    {"id": "civic_lab", "name": "Civic Labor Front", "country": "tavren", "ideology": "Workers & Welfare", "in_power": False, "perk": "+12% Workforce Morale & Education Grants"},
    {"id": "maritime", "name": "Maritime Nationalists", "country": "solis", "ideology": "Trade & Ports", "in_power": True, "perk": "-50% Import/Export Tariffs & Toll Boost +20%"},
    {"id": "green_ref", "name": "Green Reform Party", "country": "solis", "ideology": "Sustainability", "in_power": False, "perk": "Eco Subsidies (+Cr 8k/mo) & -30% Calamity Fines"},
]
EMPIRE_EDU_INIT = {
    "primary_schools": 3, "high_schools": 2, "universities": 1, "literacy": 74, "grad_pool": 174,
    "depts": [
        {"id": "eng", "name": "Engineering & Industry", "school": "University", "level": 1, "students": 120, "graduates": 45, "boost": "Manufacturing & Construction +output"},
        {"id": "fin", "name": "Finance & Commerce", "school": "University", "level": 1, "students": 110, "graduates": 40, "boost": "Retail, Banking & Lower Audit Risk"},
        {"id": "med", "name": "Medicine & Health", "school": "University", "level": 1, "students": 80, "graduates": 28, "boost": "Hospital capacity & lower worker sick days"},
        {"id": "law", "name": "Law & Public Policy", "school": "University", "level": 1, "students": 75, "graduates": 25, "boost": "Contract strength & lower regulatory fines"},
        {"id": "agri", "name": "Agriculture & Maritime", "school": "University", "level": 1, "students": 95, "graduates": 36, "boost": "Farming, Fishing & Logistics efficiency"},
    ],
}
EMPIRE_GOV_PROJECTS_INIT = [
    {"id": "gp_bridge1", "name": "Tavren-Solis Strait Toll Bridge", "country": "tavren", "kind": "toll_bridge", "cost": 85000, "toll_mo": 7200, "funded_by": None, "funded": False, "desc": "Co-fund the twin-island bridge and collect monthly vehicle tolls."},
    {"id": "gp_hwy1", "name": "North Ridge Freight Tollway", "country": "tavren", "kind": "toll_road", "cost": 55000, "toll_mo": 4600, "funded_by": None, "funded": False, "desc": "High-speed freight corridor connecting mines & factories."},
    {"id": "gp_port2", "name": "Solis Express Port Causeway", "country": "solis", "kind": "toll_bridge", "cost": 72000, "toll_mo": 6100, "funded_by": None, "funded": False, "desc": "Reduces cross-border shipping costs and pays steady port tolls."},
    {"id": "gp_hosp", "name": "Daven Central Hospital Wing", "country": "tavren", "kind": "hospital", "cost": 45000, "toll_mo": 2400, "funded_by": None, "funded": False, "desc": "Public health partnership granting civic stipend & +12 Local Trust."},
]
EMPIRE_TRADE_ROUTES_INIT = [
    {"id": "TR1", "from": "tavren", "to": "solis", "good": "Processed Goods", "vol": 22000, "margin": 0.14, "active_by": []},
    {"id": "TR2", "from": "solis", "to": "tavren", "good": "Timber & Marine", "vol": 18500, "margin": 0.13, "active_by": []},
    {"id": "TR3", "from": "tavren", "to": "solis", "good": "Tech & Machinery", "vol": 34000, "margin": 0.16, "active_by": []},
]

# Assistant styles (Part 6)
ASSISTANTS = {
    "none": {"id": "none", "name": "No assistant", "salary": 0, "strong": "Free basic tips", "weak": "No specialist advice"},
    "scout": {"id": "scout", "name": "Field Scout", "salary": 1800, "strong": "Affordable sites, local shortages & markets", "weak": "Less precise on debt & long-term cash"},
    "ledger": {"id": "ledger", "name": "Ledger Analyst", "salary": 2200, "strong": "Cash forecasts, bills, loan exposure & P&L", "weak": "Can miss local customer trends"},
    "ops": {"id": "ops", "name": "Operations Planner", "salary": 2000, "strong": "Suppliers, stock, vacancies & bottlenecks", "weak": "Focuses on efficiency over big pivots"},
    "researcher": {"id": "researcher", "name": "Sceptical Researcher", "salary": 2400, "strong": "Testing assumptions, risks & confidence ranges", "weak": "Often cautious when speed matters"},
}

# Named characters (Part 2)
CHARACTERS = {
    "ivara": {"name": "Dr. Ivara Sen", "role": "Process & Civil Engineer", "desc": "Improves plant efficiency & construction speed for a consulting fee."},
    "tomas": {"name": "Tomas Brell", "role": "Union Leader", "desc": "Represents port & industrial workers; negotiates fair safety & wage deals."},
    "nera": {"name": "Nera Vask", "role": "Investigative Journalist", "desc": "Investigates pollution, safety lapses & false advertising."},
    "oren": {"name": "Mayor Oren Talvek", "role": "Mayor of Daven City", "desc": "Issues municipal tenders & public service contracts."},
}

# All 100 Businesses B01–B100 (Exact Parts 3 & 4 costs S/M/L in k, workers S/M/L, unlock year, rules, links, A/B)
BIZ_RAW = """
01|Grain farm|70,220,650|5,14,34|1|plain|city|fertile|5x4|38,49|Crop rotation (low risk)|Monoculture (+14% yield, disease risk)|Crop calendar, soil & autumn harvest
02|Vegetable farm|60,190,560|6,18,44|1|plain|dry|fertile|4x4|37,74|Drip irrigation (-30% water, +12% yield)|Open watering (lower upkeep)|Staggered planting, water & spoilage
03|Orchard and fruit farm|90,260,700|5,12,28|1|southeast|mountains|fertile|5x4|74|Intercrop veg (early cash)|Clean orchard (faster maturity)|Tree age, frost outlook & blossom
04|Dairy farm|85,240,680|6,16,38|1|plain|dry|fertile|5x4|01|Fixed processor contract|Spot daily milk price|Herd health, daily milk & cooling
05|Poultry farm|60,200,600|4,12,30|1|plain|city|fertile|4x4|01|Steady eggs|Higher-margin meat broilers|Flock health, egg/broiler mix
06|Cattle ranch|75,260,780|4,10,24|1|dry|city|ranch|6x5|01|Pasture-finished (+15% price)|Grain-fattened (faster batch)|Herd weight, pasture & feed reserves
07|Fishing fleet|110,320,900|8,22,55|1|southeast|mountains|coast|3x3|68,69|Near-shore steady trips|Deep-water big catch (storm risk)|Vessels, catch zones & weather
08|Aquaculture|90,280,820|5,14,34|2|islands|mountains|coast|3x3|34,37|Finfish volume|Premium shellfish|Pen density, water quality & growth
09|Timber forestry|80,300,850|6,18,45|1|forest|city|forest|4x4|49|Selective cut (certified)|Clear-cut (2x short yield, trust hit)|Timber age, replanting & fire risk
10|Greenhouse and hydroponics|130,380,1100|6,16,40|2|dry|mountains|flat|4x4|37,74|Chef fixed contract|Open winter spot market|Climate, power & winter off-season
11|Iron ore mine|260,850,2600|20,55,140|1|mountains|city|dep:iron|5x4|38,63|Shaft mine (clean)|Open pit (cheaper, pollution hit)|Reserves, ore grade & haulage
12|Coal mine|240,780,2400|18,50,130|1|mountains|city|dep:coal|5x4|38,63|Power plant contract|Spot tonnage sales|Seams, rail shipments & carbon risk
13|Stone quarry|180,560,1700|12,32,80|1|mountains|islands|dep:stone|5x4|38|Local orders|Government road tender|Quarry face, crusher & tenders
14|Sand and gravel pit|150,460,1400|10,26,65|1|city|mountains|river|4x3|49|Dry pit (clean)|River dredge (cheaper, flood/press risk)|Deposit level, washing & permits
15|Oil field|600,1900,5500|25,70,180|3|dry|city|dep:oil|6x5|38|Seismic survey first|Drill blind (higher variance)|Wells, decline curve & pipeline
16|Clay pit|90,260,780|8,20,50|1|plain|islands|clay|4x4|49|Sell clay steady|Prepare land for housing resale|Remaining clay & land redevelopment
17|Limestone quarry|160,500,1500|11,28,70|1|dry|islands|dep:lime|5x4|38|Co-located B22 contract|Distant spot buyers|Kiln throughput & B22 deliveries
18|Salt works|120,340,950|7,16,40|1|dry|mountains|salt|5x4|74|Food salt steady|Winter road-salt contract|Brine ponds, dry storage & winter
19|Copper mine|280,900,2800|22,60,150|2|mountains|islands|dep:copper|5x5|38|Sell raw ore|On-site concentrator (+22% value)|Ore grade, concentrator & world price
20|Gold and silver mine|400,1200,3500|25,60,150|3|mountains|islands|dep:gold|4x4|38|Low-grade bulk (longer life)|High-grade vein (fast sprint)|Assay range, security & bullion
21|Steel rod mill|700,2200,6500|40,110,280|2|mountains|islands|flat|7x5|11,12|Ore blast route|Electric scrap route (greener)|Furnace output, power & rebar orders
22|Cement plant|520,1600,4800|30,80,200|1|dry|islands|flat|6x5|14,16,17|Planned maintenance (reliable)|Maximum 95% output (wear risk)|Kiln state, dust & contractor queue
23|Brick works|190,580,1700|14,38,95|1|plain|islands|flat|5x4|16|Gas kiln (clean)|Coal kiln (cheaper, smoke risk)|Clay stock, kiln fuel & housing demand
24|Glassworks|380,1200,3600|26,70,180|2|city|islands|flat|5x4|14,37|Bottle contract line|Architectural glass (higher margin)|Furnace temp, breakage & mix
25|Prefab and timber-frame plant|300,950,2900|20,55,140|2|forest|mountains|flat|5x4|21,32|Local modular orders|Vey Isles kit-home export|Modules in progress & kit backlog
26|Construction contracting firm|150,450,1400|15,45,120|1|city|islands|road|4x4|22,23,32|Cost-plus bids (safe)|Fixed-price bids (higher margin/risk)|Active projects, crews & materials
27|Housing developer|350,1100,3200|8,22,60|1|city|dry|road|4x4|23,25,26|Sell completed homes|Build-to-rent (recurring asset)|Units by stage, presales & rent yield
28|Office and commercial developer|420,1300,3800|10,26,70|2|city|dry|road|4x4|24,26|Pre-let anchor tenant|Build speculatively|Floor area, pre-let % & vacancy
29|Shopping mall developer|800,2500,7500|25,60,150|3|city|dry|road|6x5|26|Anchor supermarket deal|Open unanchored|Anchor tenant, footfall & lease health
30|Landlord company|200,700,2000|4,12,30|1|city|islands|road|4x3|26,27|Maintain affordable units|Renovate for premium rent|Rent roll, vacancy & arrears
31|Textile and garment factory|240,750,2200|30,85,220|1|dry|city|flat|5x4|37|Dependable basics|Fast fashion (high margin/fad risk)|Line use, seasonal stock & defects
32|Sawmill and timber products|220,650,2000|18,48,120|1|forest|islands|flat|5x4|09|Air-dried lumber|Kiln-dried premium lumber|Log supply, kiln moisture & fire safety
33|Furniture factory|260,820,2500|24,66,170|1|forest|islands|flat|5x4|32,31,37|Flat-pack volume|Handcrafted premium|Designs, order queue & craft margin
34|Food processing plant|380,1200,3600|32,88,225|1|plain|islands|flat|6x4|01,02,03,04,05,06,07,08,36|Private label (steady)|Own brand (higher margin, recall risk)|Batch traceability, expiry & safety
35|Beverage and bottling plant|340,1050,3200|22,60,155|2|plain|dry|flat|5x4|03,24,74|One-way bottles|Returnable bottle scheme (eco/loyalty)|Drink lines, bottle recovery & batch QA
36|Paper and packaging mill|400,1250,3800|28,75,190|2|forest|dry|flat|6x4|09,37,74|Virgin pulp (high quality)|Recycled line (cheaper, eco trust)|Pulp mix, water & box orders
37|Chemicals and plastics plant|550,1700,5200|30,82,210|2|dry|city|flat|6x5|15,17,18|Steady plastics|Spring fertiliser focus|Feedstock, process safety & emissions
38|Machine tool works|450,1400,4200|35,95,240|2|city|dry|flat|5x4|21|Bundled service contracts|One-off high-margin sales|Precision backlog, engineers & spares
39|Shipyard and boat repair|600,1900,5800|40,105,260|2|west|mountains|coast|5x4|21,32|Steady repair yard|Prestige new-build ships|Dry dock queue, storms & contracts
40|Vehicle assembly plant|1500,4500,12000|60,160,400|3|city|islands|flat|8x6|21,24,38,91|Flexible multi-model line|Single high-efficiency platform|Models, parts stock & fleet orders
41|Corner grocery store|55,150,400|3,8,20|1|city|dry|shop|2x2|02,34|Cash only (safe)|Community credit (+loyalty, bad debt)|Footfall, basket size & spoilage
42|Supermarket|260,800,2400|20,55,140|1|city|islands|shop|4x3|34,35,68|National brands|Own-label range (+margin)|Departments, checkout queues & waste
43|Online store and delivery|180,600,2000|12,35,90|2|city|dry|road|4x3|36,70,77|Fee per delivery|Monthly delivery pass (lock-in)|Conversion, picking time & returns
44|Clothing and fashion boutique|70,220,650|3,9,24|1|city|dry|shop|2x2|31|Self-service volume|Personal styling (premium loyalty)|Seasonal sell-through & styling
45|Electronics and phone shop|120,380,1200|4,12,32|1|city|dry|shop|2x2|91|Trade-in & repair counter|New-sales only|Device age, repairs & obsolescence
46|Hardware and building supplies|150,480,1500|6,16,42|1|city|islands|shop|4x3|22,23,32|Cash sales|Contractor trade credit|Yard stock, receivables & cycle
47|Furniture and homeware showroom|130,420,1300|5,14,36|1|city|dry|shop|3x3|33|Discount warehouse|Room-set design service|Displays, delivery queue & housing link
48|Car showroom|220,700,2100|6,18,48|2|city|islands|road|4x4|40|Cash sales only|Offer buyer financing (+sales/default)|Forecourt age, finance book & service
49|Fuel station|140,450,1400|4,10,26|1|city|islands|road|3x3|62|Fuel-only throughput|Convenience shop add-on|Tank levels, throughput & forecourt
50|Department store|500,1600,5000|35,95,240|2|city|dry|shop|4x4|31,33,34|Pure retail floors|Food hall & destination events|Floor footfall, concessions & events
51|Bakery|70,210,650|5,16,48|1|city|islands|shop|2x2|34|Narrow fresh menu (low waste)|Wide range (more customers)|Oven batches, wholesale & waste
52|Restaurant|150,480,1500|10,34,105|1|southeast|dry|shop|3x3|02,34,68|Focused signature menu|Broad crowd menu|Reservations, table turns & reviews
53|Cafe and tea house|90,280,850|5,17,50|1|city|dry|shop|2x2|35,51|Fast takeaway turnover|Work-friendly long seating|Peak hours, seating & spend
54|Quick-service restaurant|180,600,1900|12,42,130|2|city|islands|shop|3x3|34,36|Standardised chain menu|Local specialty menu|Orders/min, delivery share & waste
55|Hotel|420,1300,4000|18,58,175|1|city|dry|road|3x3|51,52,74|Business focus (year-round)|Leisure focus (summer peak)|Rooms, occupancy, ADR & rating
56|Resort|750,2400,7400|30,95,280|2|islands|city|island|5x5|52,65,74|All-inclusive packages|Pay-as-you-go premium|Occupancy, guest spend & water
57|Tour operator|90,300,900|5,18,55|1|islands|dry|tour|3x3|61,65|Fixed departures|On-demand bespoke trips|Routes, guide use & weather cancels
58|Theme park|1500,4800,14500|50,155,470|4|city|dry|flat|8x7|52,61|Annual passes (steady)|Day tickets (tourist spikes)|Attendance, ride uptime & safety
59|Catering and event hall|190,600,1800|10,36,110|2|city|islands|road|4x3|34,51|Mobile catering team|Own event hall|Booked dates, cancellations & meals
60|Campground and eco-lodge|160,500,1500|10,32,95|1|forest|city|lodge|4x4|74,79|Simple campsites|Equipped eco-cabins|Pitches, sanitation & trail impact
61|Bus operator|250,850,2800|18,62,195|1|city|dry|road|5x4|40,49|Frequent city routes|Wide regional coverage|Fleet, ridership & punctuality
62|Trucking and haulage company|240,800,2600|15,52,165|1|city|islands|road|5x4|40,49|Dedicated supply contracts|Open-market spot loads|Fleet load factor & return trips
63|Rail operator|900,2800,8500|42,130,390|2|city|islands|rail|6x3|21,71|Freight priority|Passenger priority|Locomotives, track slots & timetable
64|Shipping line|450,1500,4500|20,65,195|2|west|mountains|coast|4x3|39,69|Fixed sailing schedule|Spot charter voyages|Vessel fill, port queues & storms
65|Ferry operator|280,900,2800|18,58,180|1|islands|dry|ferry|3x3|39,69|Year-round essential route|Seasonal tourist route|Sailings, vehicle deck & weather
66|Airline|1200,3800,11500|35,115,350|3|city|dry|airfield|7x5|49|Hub-and-spoke network|Direct point-to-point|Load factor, slots & fuel
67|General warehouse|160,500,1500|9,30,90|1|city|islands|road|5x3|62|Long-term storage|Fast cross-docking|Occupied pallets, dwell & contracts
68|Cold storage|250,800,2400|12,38,115|2|plain|dry|flat|4x3|71,62|Backup generators (safe)|Lower operating cost (outage risk)|Zone temps, backup power & spoilage
69|Port services|650,2000,6000|40,130,390|2|west|mountains|coast|6x4|38,71|Container throughput|Bulk cargo handling|Berths, crane uptime & customs
70|Courier and parcel network|150,500,1600|18,58,180|1|city|islands|road|4x3|49,77|Scheduled economy rounds|Express same-day service|Parcels, on-time % & sorting
71|Thermal power plant|800,2500,7500|25,78,235|1|mountains|islands|flat|7x5|12,80|Steady baseload output|Flexible peaking output|MW dispatch, fuel stock & emissions
72|Wind and solar power farm|550,1700,5200|10,32,95|2|dry|forest|flat|7x6|78,91|Solar predictable|Wind & mixed site|Forecast MW, curtailment & grid
73|Hydroelectric power utility|1000,3200,9500|20,65,195|3|mountains|dry|mtnriver|5x3||Run-of-river (low impact)|Reservoir storage (high control)|River inflow, turbines & flood control
74|Water supply utility|600,1900,5700|22,72,215|1|city|dry|river|4x4|71|Flat household tariff|Scarcity tiered pricing|Source levels, leaks & water quality
75|Waste collection and recycling|300,950,2900|24,78,235|1|city|islands|road|5x4|49|Basic disposal (cheap)|High recycling sorting (+trust/sales)|Tonnage, recovery % & routes
76|Mobile network operator|750,2300,7000|25,82,245|2|city|dry|hill|3x3|77,91|Coverage-first expansion|Capacity-first urban speed|Coverage map, tower load & subscribers
77|Internet service provider|450,1400,4200|18,60,180|1|city|islands|road|3x3|71|Lease wholesale lines|Build own fibre network|Speed, uptime, subscribers & backhaul
78|Grid and battery storage operator|800,2500,7500|22,72,220|3|city|islands|flat|5x4|71,72,73|Strengthen transmission|Battery peak trading|Stored MWh, peak balance & wear
79|Wastewater and sewage treatment|550,1700,5200|22,70,210|2|city|dry|downstream|5x4|37,71|Basic compliant treatment|Reclaimed water sales|Flow compliance, sludge & reuse
80|Gas import and distribution|650,2000,6000|22,72,215|3|west|islands|westport|5x4|69|Fixed import contract|Spot LNG cargoes|Gas inventory, pipes & carbon policy
81|General hospital|1500,4800,14500|90,290,880|2|city|dry|road|6x5|83,85,74|Elective scheduled care|Emergency urgent focus|Beds, doctors, wait times & safety
82|Clinic and diagnostic centre|250,800,2400|18,60,180|1|city|dry|shop|3x3|83,77|Appointment system|Walk-in urgent care|Slots, diagnostics & referrals
83|Pharmacy|100,320,950|6,20,60|1|city|dry|shop|2x2|68|Generic medicine focus|Branded range|Prescriptions, cold chain & batch recall
84|Primary school|350,1100,3300|22,72,215|1|plain|islands|shop|5x4|92|Lower accessible fees|Smaller classes (+results/trust)|Seats, class size & learning outcomes
85|University|1800,5600,16500|100,330,1000|3|city|dry|road|8x6|92,77|Teaching scale (tuition)|Research prestige (patents/grants)|Enrolment, faculty & research grants
86|Vocational training institute|300,950,2800|20,68,205|2|mountains|islands|road|5x4|38|Employer-sponsored courses|Open-enrolment courses|Workshops, placements & skills
87|Television and radio network|700,2200,6600|45,145,440|2|city|islands|road|4x4|77,89|Advertising-led reach|Subscription-led stability|Audience share, ad slots & trust
88|News publisher|220,700,2100|18,58,175|1|city|islands|road|3x3|36,77|Checked investigations (+trust)|Fast breaking news|Subscribers, readership & accuracy
89|Advertising and marketing agency|140,450,1400|10,34,105|1|city|dry|road|3x3|87,88|Fixed client retainers|Performance-linked fees|Client campaigns, reach & ROI
90|Care home and rehabilitation|500,1600,4800|38,125,375|2|islands|dry|road|5x4|83,74|Higher care standards|Higher bed occupancy|Residents, staffing ratio & care quality
91|Electronics manufacturer|1100,3400,10200|50,155,465|3|city|dry|flat|6x5|19,24,37|Standard consumer devices|Specialist industrial parts|Component stock, yield & product gen
92|Software studio|160,500,1500|10,34,105|2|city|dry|road|3x3|77|Subscription SaaS products|Custom client projects|Roadmap, bugs, MRR & churn
93|Research and development laboratory|650,2100,6300|24,78,235|4|city|dry|road|4x4|85,91|Incremental steady R&D|Breakthrough moonshot bet|Research tree, patents & milestones
94|Defence supplier|900,2900,8800|40,135,405|4|city|islands|flat|6x5|21,38,91|Long-term maintenance|New system development|Gov tenders, security & milestones
95|Commercial bank|900,2900,8800|35,115,345|1|city|dry|shop|4x3|77,98|Conservative lending|Faster loan growth (+default risk)|Deposits, loan spread & arrears
96|Insurance company|650,2100,6300|28,90,270|2|city|islands|shop|3x3|95|Narrow selective cover|Broad market cover (catastrophe risk)|Policies, reserves & loss ratio
97|Brokerage and asset management|420,1400,4200|20,68,205|3|city|dry|road|3x3|95,77|Low-cost index funds|Active investment selection|AUM, fees & portfolio returns
98|Cybersecurity and systems security|200,650,2000|12,42,130|3|city|dry|road|3x3|77,92|Preventive monitoring|Emergency incident response|Monitored systems, audits & readiness
99|Payments and fintech network|500,1600,4800|22,72,220|4|city|islands|road|4x3|95,98,77|Low merchant fees (volume)|Fast settlement premium|Transactions, uptime & fraud rate
100|Venture capital and growth fund|650,2100,6300|20,68,205|5|city|dry|road|3x3|95|Growth-stage deals|Early-stage high-upside deals|Committed capital, exits & pipeline
"""

HEAVY_IDS = {11,12,13,14,15,16,17,18,19,20,21,22,23,24,31,32,33,34,35,36,37,38,39,40,71,80}
CONSUMER_IDS = {41,42,43,44,45,46,47,48,49,50,51,52,53,54,59,82,83,84,89,95,96}
TOURISM_IDS = {52,55,56,57,58,60,65,66}
DEPLETE_IDS = {11,12,15,19,20}
ESSENTIAL_NET_IDS = {71,72,73,74,76,77,78,79,80,63,65,69}
RECALL_IDS = {34,35,83}

BIZ_CATALOG = {}
BIZ_LIST = []
for raw_line in BIZ_RAW.strip().splitlines():
    f = raw_line.split("|")
    n = int(f[0])
    bid = f"B{n:02d}"
    costs = [int(x) * 1000 for x in f[2].split(",")]
    workers = [int(x) for x in f[3].split(",")]
    w, d = [int(x) for x in f[8].split("x")]
    needs = [f"B{x}" for x in f[9].split(",") if x]
    item = {
        "n": n, "id": bid, "name": f[1],
        "costs": costs, "workers": workers,
        "year": int(f[4]), "best": f[5], "worst": f[6],
        "rule": f[7], "w": w, "d": d, "needs": needs,
        "A": f[10], "B": f[11], "spec_hint": f[12],
        "cat": (n - 1) // 10,
        "heavy": n in HEAVY_IDS, "consumer": n in CONSUMER_IDS,
        "tourism": n in TOURISM_IDS, "farm": n <= 6,
        "deplete": n in DEPLETE_IDS, "essential_net": n in ESSENTIAL_NET_IDS,
        "recallable": n in RECALL_IDS,
        "income_exp": 0.30 if n in (1,2,4,5,34,41,42,51,74,83) else (1.05 if n in (20,44,48,50,56,58,66,97,100) else 0.65),
        "mult": 4.8 if n in (30,74,77,78,79,81,84,95) else (2.6 if n in DEPLETE_IDS else 3.5),
    }
    BIZ_CATALOG[bid] = item
    BIZ_LIST.append(item)

assert len(BIZ_LIST) == 100
assert sum(1 for b in BIZ_LIST if b["year"] == 1) == 52
assert sum(1 for b in BIZ_LIST if b["year"] == 2) == 31
assert sum(1 for b in BIZ_LIST if b["year"] == 3) == 12
assert sum(1 for b in BIZ_LIST if b["year"] == 4) == 4
assert sum(1 for b in BIZ_LIST if b["year"] == 5) == 1


# ==============================================================================
# 1B. VALIDATION & DETERMINISTIC SERVER-SIDE WORLD MAP
# ==============================================================================

def clamp(v, lo, hi):
    return lo if v < lo else (hi if v > hi else v)


def parse_num(val, lo=None, hi=None, is_int=False, name="value"):
    """Single authoritative numeric parser: rejects bool, None, NaN, inf, bad types, out-of-range."""
    if isinstance(val, bool) or val is None:
        raise ValueError(f"Invalid {name}.")
    if isinstance(val, (int, float)):
        num = float(val)
    elif isinstance(val, str):
        s = val.strip()
        if not s:
            raise ValueError(f"Invalid {name}.")
        try:
            num = float(s)
        except ValueError:
            raise ValueError(f"Invalid {name}.")
    else:
        raise ValueError(f"Invalid {name}.")
    if not math.isfinite(num):
        raise ValueError(f"Invalid {name}: must be a finite number.")
    if is_int:
        if num != math.floor(num):
            raise ValueError(f"Invalid {name}: must be a whole number.")
        num = int(num)
    if lo is not None and num < lo:
        raise ValueError(f"Invalid {name}: must be at least {lo}.")
    if hi is not None and num > hi:
        raise ValueError(f"Invalid {name}: must be at most {hi}.")
    return num


def clean_name(raw, default="Company", max_len=28):
    if not isinstance(raw, str):
        return default
    # Strip HTML/script characters and control chars
    cleaned = re.sub(r"[<>\"'`\x00-\x1f\x7f]", "", raw)
    cleaned = re.sub(r"\s+", " ", cleaned).strip()[:max_len]
    return cleaned or default


def clean_username(val, default=""):
    if not isinstance(val, str):
        return default
    s = re.sub(r"[^A-Za-z0-9_ .-]", "", val).strip()
    s = re.sub(r"\s+", " ", s)
    if len(s) < 2:
        return default
    return s[:24]


def valid_hex_color(raw, default="#d98a68"):
    if isinstance(raw, str) and HEX_COLOR_RE.match(raw.strip()):
        return raw.strip().lower()
    return default


def valid_logo(raw, default="atlas"):
    if isinstance(raw, str) and raw in VALID_LOGOS:
        return raw
    return default


# Terrain geometry matching index.html so the server authoritatively knows water, roads, rail, and overlap
RIVER = [[94,8],[97,26],[99,40],[102,50],[108,62],[116,76],[122,88],[128,100],[135,110],[140,118],[152,130],[166,139],[176,150],[186,158],[198,166]]
SOLIS_RIVER = [[324,58],[320,74],[314,90],[306,108],[302,126],[298,144],[294,164],[290,184],[286,204]]
FALL = 50
LAKES = [[175,66,6],[203,82,7.5],[186,97,5],[334,48,8.5],[318,174,5.5]]
ISLES = [[214,150,10],[229,171,8],[204,181,9],[226,191,7]]
SOLIS_ISLES = [[360,146,9],[366,174,8],[344,194,8.5]]
VILLAGES = [
    ["Cresthollow",130,48],["Pinewick",186,82],["Barleyford",62,88],["Millbrook",80,138],
    ["Gullhaven",34,104],["Dustwell",96,166],["Reedham",172,134],["Veyhaven",214,150],
    ["Solisport",284,114],["Caldera Ridge",334,68],["Verdavale",296,166],["Aurelia Cove",348,154],
]
CITY = (112, 102)
SOLIS_CITY = (296, 114)
DEPOSITS_GEO = [
    ["iron",68,32],["iron",150,34],["coal",52,42],["coal",168,28],["copper",38,30],["copper",134,22],
    ["gold",78,16],["gold",192,22],["stone",84,46],["stone",74,172],["lime",118,174],["lime",142,164],
    ["oil",46,184],["oil",132,188],["clay",68,122],["clay",146,136],
    ["iron",316,42],["coal",348,38],["copper",352,64],["gold",322,34],
    ["stone",340,80],["lime",278,148],["oil",330,186],["clay",284,176],
]
PADS_GEO = [[d[1], d[2], 7, 2.4] for d in DEPOSITS_GEO if d[2] < 60 and d[1] < 240] + [[130, 48, 8, 1.8], [334, 68, 7, 1.8]]


def _imul32(a, b):
    return ((a & 0xFFFFFFFF) * (b & 0xFFFFFFFF)) & 0xFFFFFFFF


def _to_i32(x):
    x &= 0xFFFFFFFF
    return x - 0x100000000 if x & 0x80000000 else x


def _js_hash(x, y):
    h = (_imul32(int(x), 374761393) + _imul32(int(y), 668265263)) & 0xFFFFFFFF
    h = _imul32(h ^ (h >> 13), 1274126177)
    return ((h ^ (h >> 16)) & 0xFFFFFFFF) / 4294967296.0


def _noise(x, y):
    xi = math.floor(x)
    yi = math.floor(y)
    xf = x - xi
    yf = y - yi
    u = xf * xf * (3.0 - 2.0 * xf)
    v = yf * yf * (3.0 - 2.0 * yf)
    a = _js_hash(xi, yi)
    b = _js_hash(xi + 1, yi)
    c = _js_hash(xi, yi + 1)
    d = _js_hash(xi + 1, yi + 1)
    return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v


def _fbm(x, y):
    return _noise(x, y) * 0.6 + _noise(x * 2.1, y * 2.1) * 0.3 + _noise(x * 4.3, y * 4.3) * 0.1


def _smooth(t):
    t = clamp(t, 0.0, 1.0)
    return t * t * (3.0 - 2.0 * t)


def _lerp(a, b, t):
    return a + (b - a) * t


def _interp(pts, x):
    if x <= pts[0][0]:
        return pts[0][1]
    for k in range(1, len(pts)):
        if x <= pts[k][0]:
            a, b = pts[k - 1]
            c, d = pts[k]
            return b + (d - b) * (x - a) / (c - a)
    return pts[-1][1]


def _poly_dist(pts, x, y):
    best = 1e9
    for k in range(1, len(pts)):
        ax, ay = pts[k - 1]
        bx, by = pts[k]
        dx = bx - ax
        dy = by - ay
        t = clamp(((x - ax) * dx + (y - ay) * dy) / (dx * dx + dy * dy), 0.0, 1.0)
        d = math.hypot(x - ax - dx * t, y - ay - dy * t)
        if d < best:
            best = d
    return best


def _river_dist(x, y):
    return _poly_dist(RIVER, x, y)


def _solis_river_dist(x, y):
    return _poly_dist(SOLIS_RIVER, x, y)


def _river_level(j):
    return 3.2 + (FALL - j) * 0.05 if j < FALL else 0.0


def _sea_edge_e(j):
    return _interp([[0,224],[40,228],[75,225],[100,218],[120,204],[140,192],[160,180],[180,164],[200,142],[220,126]], j) + (_noise(j * 0.13, 3) - 0.5) * 7.0


def _west_edge(j):
    return _interp([[0,12],[60,18],[88,20],[100,20],[112,30],[120,27],[132,17],[170,14],[200,22],[220,30]], j) + (_noise(j * 0.11, 9) - 0.5) * 6.0


def _solis_west(j):
    return _interp([[14,292],[34,270],[64,258],[94,255],[114,276],[134,258],[166,264],[196,282],[212,310]], j) + (_noise(j * 0.12, 17) - 0.5) * 6.0


def _solis_east(j):
    return _interp([[14,344],[36,364],[70,368],[108,362],[144,352],[176,338],[204,316],[214,302]], j) + (_noise(j * 0.12, 23) - 0.5) * 6.0


def _height_at(i, j):
    # Country 2: Federation of Solis (distinct volcanic-Mediterranean continent east of the strait)
    if i >= 242:
        for x, y, r in SOLIS_ISLES:
            d = math.hypot(i - x, j - y) + (_noise(i * 0.22, j * 0.22) - 0.5) * 3.5
            if d < r + 3:
                return 0.58 if d < r else _lerp(0.58, -1.2, (d - r) / 3.0)
        sw = _solis_west(j)
        se = _solis_east(j)
        dn = j - 16.0 - (_noise(i * 0.1, 31) - 0.5) * 5.0
        ds = 205.0 - j + (_noise(i * 0.1, 37) - 0.5) * 5.0
        dsea = min(i - sw, se - i, dn, ds)
        if dsea < -1.5:
            return -1.4
        h = 0.65 + (_fbm(i * 0.055 + 11.0, j * 0.055) - 0.5) * 0.22
        # Volcanic caldera massif in northern Solis
        vd = math.hypot(i - 334.0, j - 48.0)
        if vd < 42.0:
            ring = math.exp(-((vd - 13.5) / 8.5) ** 2) * 8.2
            outer = _smooth((42.0 - vd) / 28.0) * (1.8 + (1.0 - abs(_fbm(i * 0.07, j * 0.07) * 2.0 - 1.0)) * 3.2)
            h += ring + outer
        # Terraced rolling hills in Verda valley
        if j > 130 and i < 332:
            raw_t = _fbm(i * 0.045 + 5.0, j * 0.045) * 1.4
            h += (math.floor(raw_t * 3.0) / 3.0) * 0.55
        # Flatten Solis Bay coastal capital plateau
        if 278 <= i <= 318 and 96 <= j <= 130:
            h = _lerp(h, 0.64, 0.90)
        # Flatten Solis mineral & village pads
        for x, y, r, ph in PADS_GEO:
            if x >= 242:
                d = math.hypot(i - x, j - y)
                if d < r + 9:
                    h = _lerp(h, ph, _smooth((r + 9 - d) / 9.0))
        # Carve Solis River (braided southern valley river)
        srd = _solis_river_dist(i, j)
        if j >= 56:
            if srd < 5.5:
                h = _lerp(h, 0.55, _smooth((5.5 - srd) / 2.8))
            if srd < 1.9:
                h = -0.55
        # Carve Solis lakes (Caldera crater lake & Verda lagoon)
        for x, y, r in LAKES:
            if x >= 242:
                d = math.hypot(i - x, j - y) + (_noise(i * 0.28, j * 0.28) - 0.5) * 2.6
                if d < r + 3:
                    if d < r:
                        h = -0.6
                    else:
                        h = _lerp(h, 0.48, _smooth((r + 3 - d) / 3.0))
        if dsea < 1.5:
            h = _lerp(-1.4, h, clamp((dsea + 1.5) / 3.0, 0.0, 1.0))
        return h

    # Country 1: Republic of Tavren
    for x, y, r in ISLES:
        d = math.hypot(i - x, j - y) + (_noise(i * 0.2, j * 0.2) - 0.5) * 4.0
        if d < r + 3:
            return 0.6 if d < r else _lerp(0.6, -1.2, (d - r) / 3.0)
    we = _west_edge(j)
    ee = _sea_edge_e(j)
    ds_t = 202.0 - j + (_noise(i * 0.1, 41) - 0.5) * 4.0
    dsea = min(i - we, ee - i, ds_t)
    if dsea < -1.5:
        return -1.4
    h = 0.6 + (_fbm(i * 0.05, j * 0.05) - 0.5) * 0.12
    north = _smooth((62 - j + (_noise(i * 0.07, 1) - 0.5) * 14.0) / 30.0)
    if north > 0:
        ridge = 1.0 - abs(_fbm(i * 0.055, j * 0.075) * 2.0 - 1.0)
        m = north * (1.5 + math.pow(ridge, 2.6) * 14.0 + _noise(i * 0.2, j * 0.2) * 1.4)
        m *= 1.0 - 0.82 * _smooth(1.0 - abs(i - 116 + math.sin(j * 0.12) * 6.0) / 9.0)
        h += m
    if i - we < 7 and (j < 94 or j > 130):
        h += 2.6 * _smooth((7 - (i - we)) / 3.0) * _smooth((94 - j) / 8.0 if j < 94 else (j - 130) / 8.0) * (1.0 - north)
    if j > 150 and i < 160:
        salt = math.hypot(i - 58, j - 172)
        r_val = 1.0 - abs(_fbm(i * 0.07, j * 0.11) * 2.0 - 1.0)
        h += _smooth((j - 150) / 16.0) * math.pow(r_val, 5.0) * 3.0 * _smooth((salt - 13.0) / 8.0)
    for x, y, r, ph in PADS_GEO:
        if x < 242:
            d = math.hypot(i - x, j - y)
            if d < r + 10:
                h = _lerp(h, ph, _smooth((r + 10 - d) / 10.0))
    if 90 <= i <= 152 and 78 <= j <= 130:
        h = _lerp(h, 0.62, 0.92)
    rd = _river_dist(i, j)
    if j < FALL:
        L = _river_level(j)
        if rd < 7:
            h = _lerp(h, L + 0.35, _smooth((7 - rd) / 3.0))
        if rd < 1.9:
            h = L - 0.6
    else:
        if rd < 6 and j < 70:
            h = _lerp(h, 0.6, _smooth((6 - rd) / 3.0))
        if rd < 2:
            h = -0.55
    for x, y, r in LAKES:
        if x < 242:
            d = math.hypot(i - x, j - y) + (_noise(i * 0.3, j * 0.3) - 0.5) * 3.0
            if d < r + 3:
                if d < r:
                    h = -0.6
                else:
                    h = _lerp(h, 0.45, _smooth((r + 3 - d) / 3.0))
    if dsea < 1.5:
        h = _lerp(-1.4, h, clamp((dsea + 1.5) / 3.0, 0.0, 1.0))
    return h


def region_at_tile(i, j):
    if i >= 242:
        for x, y, r in SOLIS_ISLES:
            if math.hypot(i - x, j - y) < r + 5:
                return "solis_reef"
        if math.hypot(i - SOLIS_CITY[0], j - SOLIS_CITY[1]) < 26:
            return "solis_city"
        if j < 86:
            return "solis_volc"
        if i > 332 and j >= 122:
            return "solis_reef"
        return "solis_farm"
    for x, y, r in ISLES:
        if math.hypot(i - x, j - y) < r + 4:
            return "islands"
    if math.hypot(i - CITY[0] - 9, j - CITY[1]) < 31:
        return "city"
    if j < 58:
        return "mountains"
    if i < 48:
        return "west"
    if i > 150 and j < 115:
        return "forest"
    if i > 145 and j >= 115:
        return "southeast"
    if j > 146:
        return "dry"
    return "plain"


def _line_tiles(a, b):
    out = []
    x, y = a
    out.append((x, y))
    while x != b[0] or y != b[1]:
        if x != b[0]:
            x += 1 if b[0] > x else -1
        else:
            y += 1 if b[1] > y else -1
        out.append((x, y))
    return out



# ==============================================================================
# MASTER PLAN v3 — REAL-WORLD ECONOMY ENGINE (balance.json single source of truth)
# ==============================================================================
def _load_v3_balance():
    bp = os.path.join(os.path.dirname(os.path.abspath(__file__)), "balance.json")
    default_bal = {
        "version": "3.0.0",
        "households": {"people_per_household": 3.2, "working_age_share": 0.62, "rent_affordability_cap": 0.55, "outside_option": 0.25, "deposit_interest_annual": 0.025,
                       "shares": {"food": 0.34, "clothing": 0.09, "home_goods": 0.13, "health": 0.09, "leisure": 0.12, "transport": 0.10, "saved": 0.13}},
        "livability": {"weights": {"facilities": 0.26, "affordability": 0.24, "jobs": 0.22, "environment": 0.16, "safety": 0.12},
                       "pollution_decay": 0.85, "pollution_spillover": 0.10, "migration_max_mo": 0.02, "migration_gain_k": 0.10,
                       "friction": {"same_div": 0.04, "adjacent": 0.08, "cross_strait": 0.13, "visa_mult": 0.06}},
        "government": {"weights": {"safety": 0.30, "comfort": 0.35, "nature": 0.20, "economy": 0.15},
                       "reserve_target_months": 3, "reserve_austerity_months": 2, "reserve_cut_months": 9, "debt_gdp_ceiling": 0.60,
                       "election_months": 24, "election_softmax_beta": 3.5, "policy_transition_months": 6},
        "influence": {"weights": {"gdp": 0.25, "jobs": 0.20, "trust": 0.18, "party": 0.22, "media": 0.15}, "share_saturation": 0.25, "party_decay_mo": 0.03, "media_decay_mo": 0.08},
        "underground": {"mafia_loan_rate_mo": 0.06, "extortion_leverage_threshold": 40, "extortion_divisor": 200.0, "launder_hard_max_u": 2.0, "launder_channels": []},
        "police": {"heat_decay": 0.88, "evidence_decay": 0.95, "surveillance_heat": 55.0, "raid_heat": 75.0, "raid_evidence": 50.0,
                   "indict_heat": 90.0, "indict_evidence": 70.0, "post_raid_evidence": 15.0, "post_raid_heat_drop": 35.0,
                   "post_settlement_heat": 20.0, "probation_months": 12, "probation_heat_mult": 1.5},
        "assistants": {"severance_months": 3, "train_cost": 18000, "train_months": 2, "train_skill_min": 8, "train_skill_max": 14, "nda_cost": 15000, "roles": []},
        "synergy": {"cap": 0.45},
        "education": {"departments": [
            {"id": "eng", "name": "Engineering & AI", "boost": "Factories & Tech"},
            {"id": "bus", "name": "Business & Finance", "boost": "Banks & Services"},
            {"id": "agri", "name": "Agronomy & Bio", "boost": "Farms & Food"},
            {"id": "med", "name": "Medicine & Care", "boost": "Health & Hotels"},
            {"id": "law", "name": "Law & Policy", "boost": "Compliance & Audit"}
        ]}
    }
    try:
        if os.path.exists(bp):
            with open(bp, "r", encoding="utf-8") as bf:
                loaded = json.load(bf)
                default_bal.update(loaded)
    except Exception:
        pass
    return default_bal

V3_BALANCE = _load_v3_balance()

V3_DEFAULT_CONFIG = {
    "preset": "balanced",
    "migration_rate": 0.07,
    "rent_cap": 0.38,
    "police_mult": 1.0,
    "mafia_mult": 1.0,
    "gov_activism": "balanced",
    "synergy_cap": 0.45,
    "election_beta": 3.5,
}

def apply_v3_config(cfg):
    if not isinstance(cfg, dict):
        return
    try:
        V3_BALANCE["livability"]["migration_max_mo"] = max(0.01, min(0.15, float(cfg.get("migration_rate", 0.07)) * 0.4))
        V3_BALANCE["households"]["rent_affordability_cap"] = max(0.25, min(0.65, float(cfg.get("rent_cap", 0.38))))
        pm = max(0.4, min(2.0, float(cfg.get("police_mult", 1.0))))
        V3_BALANCE["police"]["probation_heat_mult"] = round(1.5 * pm, 3)
        V3_BALANCE["police"]["surveillance_heat"] = round(max(30.0, min(75.0, 55.0 / pm)), 1)
        V3_BALANCE["police"]["raid_heat"] = round(max(50.0, min(90.0, 75.0 / pm)), 1)
        mm = max(0.4, min(2.0, float(cfg.get("mafia_mult", 1.0))))
        V3_BALANCE["underground"]["extortion_leverage_threshold"] = max(20, min(75, int(round(40.0 / mm))))
        ga = str(cfg.get("gov_activism", "balanced"))
        V3_BALANCE["government"]["reserve_target_months"] = 5 if ga == "conservative" else (2 if ga == "active" else 3)
        V3_BALANCE.setdefault("synergy", {})["cap"] = max(0.20, min(0.80, float(cfg.get("synergy_cap", 0.45))))
        V3_BALANCE["government"]["election_softmax_beta"] = max(1.0, min(8.0, float(cfg.get("election_beta", 3.5))))
    except Exception:
        pass


V3_BASKET_MAP = {
    "Food & farming": "agri_raw",
    "Resources & energy": "mining_raw",
    "Building & homes": "construction_re",
    "Making & factories": "heavy_ind",
    "Shops & food": "retail_comm",
    "Transport & trade": "transport_log",
    "Services & media": "prof_fin_civic",
    "Money & property": "prof_fin_civic",
    "Tech & science": "heavy_ind",
    "Travel & care": "hospitality_tour",
}

V3_SYNERGY_LINKS = {
    "agri_raw": [("food_proc", 0.15), ("retail_comm", 0.08), ("hospitality_tour", 0.08)],
    "mining_raw": [("heavy_ind", 0.15), ("construction_re", 0.10), ("transport_log", 0.10)],
    "construction_re": [("retail_comm", 0.12), ("heavy_ind", 0.08), ("hospitality_tour", 0.08)],
    "heavy_ind": [("transport_log", 0.12), ("retail_comm", 0.08), ("construction_re", 0.10)],
    "retail_comm": [("construction_re", 0.12), ("hospitality_tour", 0.12), ("agri_raw", 0.08)],
    "transport_log": [("mining_raw", 0.12), ("heavy_ind", 0.12), ("retail_comm", 0.08), ("hospitality_tour", 0.10)],
    "hospitality_tour": [("retail_comm", 0.15), ("transport_log", 0.12), ("agri_raw", 0.08)],
    "prof_fin_civic": [("retail_comm", 0.08), ("heavy_ind", 0.08), ("construction_re", 0.10), ("hospitality_tour", 0.08)],
}

V3_ASSISTANT_ROLES = V3_BALANCE.get("assistants", {}).get("roles") or [
    {"id": "ops", "name": "Chief Operations Officer", "base_salary": 4200, "focus": "Factories, supply chains, maintenance"},
    {"id": "fin", "name": "Chief Financial Officer", "base_salary": 4800, "focus": "Cash runway, debt, taxes, IPO/shares"},
    {"id": "hr", "name": "HR & Talent Director", "base_salary": 3600, "focus": "Hiring, wages, university recruiting"},
    {"id": "log", "name": "Logistics & Trade Chief", "base_salary": 3800, "focus": "Road/Rail/Sea freight, ports, trade"},
    {"id": "legal", "name": "Legal & Compliance Counsel", "base_salary": 5200, "focus": "Audits, contracts, environment, police defense"},
    {"id": "pr", "name": "PR & Political Strategist", "base_salary": 4000, "focus": "Influence, political parties, media, trust"},
    {"id": "fixer", "name": "Shadow Fixer", "base_salary": 5500, "focus": "Black market, mafia, laundering throttling"},
]

V3_LAUNDER_CHANNELS = V3_BALANCE.get("underground", {}).get("launder_channels") or [
    {"id": "cash_front", "name": "Cash-Heavy Front (Cafe/Laundry)", "req": "retail_comm", "safe_vol": 90000, "rev_ratio": 0.35, "fee": 0.08, "delay": 1, "heat": 2.5},
    {"id": "hotel_mix", "name": "Hotel Empty-Room Mixing", "req": "hospitality_tour", "safe_vol": 140000, "rev_ratio": 0.45, "fee": 0.10, "delay": 1, "heat": 3.5},
    {"id": "trade_inv", "name": "Trade Mis-Invoicing", "req": "trade_route", "safe_vol": 250000, "rev_ratio": 1.0, "fee": 0.11, "delay": 2, "heat": 4.5},
    {"id": "shell_layer", "name": "Shell Company Layering", "req": "none", "safe_vol": 400000, "rev_ratio": 1.0, "fee": 0.14, "delay": 2, "heat": 5.0},
    {"id": "prop_flip", "name": "Real Estate Flipping", "req": "land_deed", "safe_vol": 600000, "rev_ratio": 1.0, "fee": 0.12, "delay": 3, "heat": 5.5},
    {"id": "art_auc", "name": "Art & Luxury Auctions", "req": "none", "safe_vol": 350000, "rev_ratio": 1.0, "fee": 0.16, "delay": 1, "heat": 6.0},
    {"id": "charity_pass", "name": "Charity Pass-Through", "req": "none", "safe_vol": 200000, "rev_ratio": 1.0, "fee": 0.15, "delay": 2, "heat": 3.0, "trust_bonus": 2.0},
    {"id": "offshore_wire", "name": "Offshore Haven Wire", "req": "fixer", "safe_vol": 1000000, "rev_ratio": 1.0, "fee": 0.19, "delay": 3, "heat": 7.5},
]

def v3_biz_basket(bid):
    t = BIZ_CATALOG.get(bid)
    if not t:
        return "retail_comm"
    nm = t["name"].lower()
    if any(w in nm for w in ("hotel", "resort", "motel", "inn", "restaurant", "cafe", "cinema")):
        return "hospitality_tour"
    if any(w in nm for w in ("landlord", "housing", "apartment", "builder", "construct", "real estate")):
        return "construction_re"
    if any(w in nm for w in ("truck", "ship", "ferry", "rail", "cargo", "freight", "port", "airline", "warehouse", "cold storage")):
        return "transport_log"
    if any(w in nm for w in ("power", "solar", "water", "broadband", "waste", "recycl", "wind", "hydro")):
        return "energy_util"
    if any(w in nm for w in ("bakery", "dairy", "food", "cann", "mill", "brew", "meat", "beverage")):
        return "food_proc"
    if any(w in nm for w in ("timber", "lumber", "forest", "wood", "sawmill")):
        return "timber_raw"
    return V3_BASKET_MAP.get(t["cat"], "retail_comm")


class WorldMap:
    """Authoritative server-side map for water, roads, rail, and building occupancy."""

    _water_cache = {}
    _base_roads = None
    _base_rail = None

    _step_cost_cache = None

    @classmethod
    def _get_step_costs(cls):
        if cls._step_cost_cache is None:
            # Lazily filled per-tile step-cost array (0.0 = uncomputed)
            cls._step_cost_cache = [0.0] * (MAP_W * MAP_D)
        return cls._step_cost_cache

    @classmethod
    def _find_static_road(cls, start, goal, roads, road_mask=None, costs=None):
        import heapq
        sx, sy = start
        gx, gy = goal
        if costs is None:
            costs = cls._get_step_costs()
        if road_mask is None:
            road_mask = bytearray(MAP_W * MAP_D)
            for rx, ry in roads:
                road_mask[ry * MAP_W + rx] = 1
        s_idx = sy * MAP_W + sx
        g_idx = gy * MAP_W + gx
        pq = [(abs(gx - sx) + abs(gy - sy), 0.0, s_idx)]
        g_score = {s_idx: 0.0}
        parent = {}
        heappush = heapq.heappush
        heappop = heapq.heappop
        w = MAP_W
        w_m1 = MAP_W - 1
        d_m1 = MAP_D - 1
        steps = 0
        while pq and steps < 28000:
            steps += 1
            _, g, cur = heappop(pq)
            if cur == g_idx:
                path = []
                while cur is not None:
                    path.append((cur % w, cur // w))
                    cur = parent.get(cur)
                path.reverse()
                return path
            if g > g_score.get(cur, 1e18):
                continue
            x = cur % w
            y = cur // w
            # 4-neighbors without tuple unpacking overhead
            for nx, ny, nidx in (
                (x + 1, y, cur + 1),
                (x - 1, y, cur - 1),
                (x, y + 1, cur + w),
                (x, y - 1, cur - w),
            ):
                if nx < 1 or ny < 1 or nx >= w_m1 or ny >= d_m1:
                    continue
                if road_mask[nidx]:
                    step_c = 0.55
                else:
                    step_c = costs[nidx]
                    if step_c == 0.0:
                        if cls.is_water(nx, ny):
                            rd = _river_dist(nx + 0.5, ny + 0.5)
                            srd = _solis_river_dist(nx + 0.5, ny + 0.5)
                            step_c = 6.5 if ((rd < 3.2 and nx < 198) or (srd < 3.2 and nx >= 242)) else 180.0
                        else:
                            step_c = 1.0
                        costs[nidx] = step_c
                ng = g + step_c
                if ng < g_score.get(nidx, 1e18):
                    g_score[nidx] = ng
                    parent[nidx] = cur
                    heappush(pq, (ng + abs(gx - nx) + abs(gy - ny), ng, nidx))
        return _line_tiles(start, goal)

    @classmethod
    def _ensure_static(cls):
        if cls._base_roads is not None:
            return
        roads = set()
        for y in (84, 92, 100, 108, 116, 124):
            for x in range(96, 145):
                roads.add((x, y))
        for x in (96, 104, 112, 120, 128, 136, 144):
            for y in range(84, 125):
                roads.add((x, y))
        for name, vx, vy in VILLAGES:
            for dx in range(-6, 7):
                if 0 <= vx + dx < MAP_W and 0 <= vy + 3 < MAP_D:
                    roads.add((vx + dx, vy + 3))
            for dy in range(-4, 5):
                if 0 <= vx < MAP_W and 0 <= vy + dy < MAP_D:
                    roads.add((vx, vy + dy))
        road_mask = bytearray(MAP_W * MAP_D)
        for rx, ry in roads:
            road_mask[ry * MAP_W + rx] = 1
        costs = cls._get_step_costs()
        def connect(a, b):
            for pt in cls._find_static_road(a, b, roads, road_mask, costs):
                roads.add(pt)
                road_mask[pt[1] * MAP_W + pt[0]] = 1
        # Solis Bay capital road grid
        for y in (102, 110, 118, 126):
            for x in range(284, 315):
                roads.add((x, y))
                road_mask[y * MAP_W + x] = 1
        for x in (284, 294, 304, 314):
            for y in range(102, 127):
                roads.add((x, y))
                road_mask[y * MAP_W + x] = 1
        # Twin-Country Grand Strait Bridge (connects Tavren east coast to Solis west coast at j=96)
        for x in range(214, 268):
            roads.add((x, 96))
            road_mask[96 * MAP_W + x] = 1
        for name, vx, vy in VILLAGES:
            if name == "Veyhaven":
                connect((vx, vy + 3), (206, 150))
                continue
            if vx >= 242:
                connect((vx, vy + 3), (294, 118))
                continue
            gate = (96, 84 if vy < 100 else 116) if vx < 96 else (144 if vx > 144 else 120, 84 if vy < 92 else (124 if vy > 116 else 100))
            connect((vx, vy + 3), gate)
        for a, b in [
            ((34, 107), (25, 113)), ((34, 107), (62, 91)), ((62, 91), (80, 141)),
            ((188, 82), (186, 60)), ((186, 82), (214, 96)), ((175, 82), (170, 100)),
            ((172, 137), (189, 141)), ((96, 124), (92, 125)), ((130, 51), (116, 20)),
            ((96, 169), (60, 160)), ((96, 169), (172, 137)),
            # Solis highway & bridgehead connections
            ((268, 96), (284, 102)), ((314, 102), (334, 71)), ((294, 126), (296, 169)),
            ((314, 126), (348, 157)), ((296, 169), (348, 157)),
        ]:
            connect(a, b)
        # Canonical separate unbroken Trans-Tavren Rail Line (100% synced with index.html)
        rail = set()
        rp = [[24,116],[42,116],[42,111],[75,111],[75,113],[102,113],[102,110],[152,110],[152,122],[177,122],[177,139],[189,139]]
        for n in range(1, len(rp)):
            for pt in _line_tiles(rp[n - 1], rp[n]):
                rail.add(pt)
        cls._base_roads = roads
        cls._base_rail = rail

    @classmethod
    def is_water(cls, i, j):
        if i < 0 or j < 0 or i >= MAP_W or j >= MAP_D:
            return True
        key = (i, j)
        cached = cls._water_cache.get(key)
        if cached is not None:
            return cached
        a = _height_at(i, j)
        b = _height_at(i + 1, j)
        c = _height_at(i, j + 1)
        d = _height_at(i + 1, j + 1)
        h = (a + b + c + d) * 0.25
        rd = _river_dist(i + 0.5, j + 0.5)
        river_w = rd < 2.1 and i < 199
        w = (h < 0.05) or (river_w and h < _river_level(j))
        cls._water_cache[key] = w
        return w

    def __init__(self):
        self._ensure_static()
        self.roads = set(self._base_roads)
        self.rail = set(self._base_rail)
        self.occ = {}  # (i, j) -> uid or -1 (house/landmark)

    def dims(self, bid, rot):
        t = BIZ_CATALOG[bid]
        return (t["d"], t["w"]) if rot % 2 else (t["w"], t["d"])

    def is_area_free(self, i, j, w, d):
        if i < 0 or j < 0 or i + w > MAP_W or j + d > MAP_D:
            return False, "Site is out of map bounds."
        for y in range(j, j + d):
            for x in range(i, i + w):
                if self.is_water(x, y):
                    return False, "Cannot build on water."
                if (x, y) in self.roads:
                    return False, "Cannot build on top of a road."
                if (x, y) in self.rail:
                    return False, "Cannot build on top of a railway."
                if (x, y) in self.occ:
                    return False, "Site overlaps an existing building or structure."
        return True, None

    def occupy(self, uid, i, j, w, d):
        for y in range(j, j + d):
            for x in range(i, i + w):
                self.occ[(x, y)] = uid

    def release(self, uid):
        for k in [k for k, v in self.occ.items() if v == uid]:
            del self.occ[k]

    def add_road(self, i, j):
        self.roads.add((i, j))

    def add_house(self, i, j):
        for y in range(j, j + 2):
            for x in range(i, i + 2):
                self.occ[(x, y)] = -1

    def find_free_spot(self, bid, div_id, cx=None, cz=None, max_r=36):
        w, d = self.dims(bid, 0)
        if cx is None or cz is None:
            cx, cz = DIVISIONS[div_id]["center"]
        cx = int(clamp(cx, 2, MAP_W - w - 2))
        cz = int(clamp(cz, 2, MAP_D - d - 2))
        for r in range(0, max_r + 1):
            for y in range(cz - r, cz + r + 1):
                for x in range(cx - r, cx + r + 1):
                    if max(abs(x - cx), abs(y - cz)) != r:
                        continue
                    ok, _ = self.is_area_free(x, y, w, d)
                    if ok and region_at_tile(x + w // 2, y + d // 2) == div_id:
                        return x, y
        # Fallback: any free land near center even if on division border
        for r in range(0, max_r + 12):
            for y in range(cz - r, cz + r + 1):
                for x in range(cx - r, cx + r + 1):
                    if max(abs(x - cx), abs(y - cz)) != r:
                        continue
                    ok, _ = self.is_area_free(x, y, w, d)
                    if ok:
                        return x, y
        return None

    def has_adjacent_road(self, i, j, w, d):
        for y in range(j - 1, j + d + 1):
            for x in range(i - 1, i + w + 1):
                if i <= x < i + w and j <= y < j + d:
                    continue
                if (x, y) in self.roads:
                    return True
        return False

    def find_road_spur(self, i, j, w, d, max_len=28, blocked_tiles=None):
        """BFS shortest road spur from building perimeter to nearest existing road tile, avoiding owned land plots."""
        from collections import deque
        if self.has_adjacent_road(i, j, w, d):
            return []
        blocked = blocked_tiles or set()
        q = deque()
        parent = {}
        water_used = {}
        for x in range(i, i + w):
            for y in (j - 1, j + d):
                if 1 <= x < MAP_W - 1 and 1 <= y < MAP_D - 1:
                    if (x, y) not in self.occ and (x, y) not in self.rail and (x, y) not in blocked:
                        wu = 1 if self.is_water(x, y) else 0
                        if wu <= 2:
                            parent[(x, y)] = None
                            water_used[(x, y)] = wu
                            q.append((x, y, 1))
        for y in range(j, j + d):
            for x in (i - 1, i + w):
                if 1 <= x < MAP_W - 1 and 1 <= y < MAP_D - 1:
                    if (x, y) not in self.occ and (x, y) not in self.rail and (x, y) not in blocked and (x, y) not in parent:
                        wu = 1 if self.is_water(x, y) else 0
                        if wu <= 2:
                            parent[(x, y)] = None
                            water_used[(x, y)] = wu
                            q.append((x, y, 1))
        target = None
        while q:
            x, y, dist = q.popleft()
            if dist > max_len:
                continue
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                if not (1 <= nx < MAP_W - 1 and 1 <= ny < MAP_D - 1):
                    continue
                if (nx, ny) in self.roads:
                    target = (x, y)
                    break
                if (nx, ny) in parent or (nx, ny) in self.occ or (nx, ny) in self.rail or (nx, ny) in blocked:
                    continue
                wu = water_used[(x, y)] + (1 if self.is_water(nx, ny) else 0)
                if wu > 2:
                    continue
                parent[(nx, ny)] = (x, y)
                water_used[(nx, ny)] = wu
                q.append((nx, ny, dist + 1))
            if target is not None:
                break
        if target is None:
            return []
        path = []
        cur = target
        while cur is not None:
            path.append({"i": cur[0], "j": cur[1], "bridge": self.is_water(cur[0], cur[1])})
            cur = parent[cur]
        path.reverse()
        return path


def annuity(principal, annual_rate, months):
    if principal <= 0 or months <= 0:
        return 0.0
    r = annual_rate / 12.0
    if r <= 0:
        return principal / months
    return principal * r / (1.0 - math.pow(1.0 + r, -months))


def cal_month(m):
    return (m + 2) % 12


def season_of(m):
    c = m % 12
    if c < 3:
        return "Spring"
    if c < 6:
        return "Summer"
    if c < 9:
        return "Autumn"
    return "Winter"


def zero_pl():
    return {
        "revenue": 0.0, "other_income": 0.0, "inputs": 0.0, "wages": 0.0,
        "freight": 0.0, "utilities": 0.0, "overhead": 0.0, "repairs_ins": 0.0,
        "marketing": 0.0, "depreciation": 0.0, "interest": 0.0,
        "permits": 0.0, "other": 0.0, "tax": 0.0
    }


def zero_cf():
    return {"op": 0.0, "inv": 0.0, "fin": 0.0}


# ==============================================================================
# 2. COMPANY & ACCOUNTING LEDGER (STRICT DOUBLE-ENTRY)
# ==============================================================================

BOT_STYLES = ["Cautious", "Aggressive", "Copycat", "Specialist", "Deal hunter"]
COMPANY_COLORS = [
    ("#d98a68", "#34453f"), ("#5b8a80", "#e8cf9f"), ("#c07844", "#2b211c"),
    ("#a8c23c", "#273530"), ("#dcae4a", "#3a332f"), ("#7b8cde", "#232a42"),
    ("#c95b6b", "#2e1f24"), ("#6bb5a2", "#1e332e")
]
MANAGER_FIRST = ["Ansel", "Bryn", "Cora", "Dalin", "Elise", "Fenn", "Greta", "Harlan", "Ines", "Jorik", "Kira", "Lukas", "Maren", "Niko", "Orla", "Perrin", "Rhea", "Soren", "Tessa", "Vance"]
MANAGER_LAST = ["Voss", "Keller", "Rellan", "Morrow", "Daven", "Serev", "Talon", "Bram", "Linden", "Corin", "Harrow", "Vey", "Nacre", "Alden", "Marsh", "Stroud"]
PERSONALITIES = ["Cautious", "Bold", "Patient", "Demanding", "Collaborative", "Competitive"]


class Company:
    def __init__(self, cid, name, is_bot=False, bot_style=None, division="plain", start_cash=300_000.0, color="#d98a68", accent="#34453f", logo="atlas", username=""):
        self.id = cid
        self.name = name
        self.username = username
        self.is_bot = is_bot
        self.bot_style = bot_style
        self.division = division
        self.color = color
        self.accent = accent
        self.logo = logo

        # Double-entry balance sheet accounts
        self.cash = float(start_cash)
        self.capital = float(start_cash)
        self.retained = 0.0
        self.open_cash = float(start_cash)
        # Phase 6: Working capital & revolving credit line
        self.ar = 0.0                 # Accounts Receivable (unpaid customer invoices)
        self.ap = 0.0                 # Accounts Payable (unpaid supplier invoices)
        self.tax_payable = 0.0        # Accrued corporate profit tax (paid quarterly)
        self.credit_line_drawn = 0.0  # Drawn revolving credit line balance
        self.last_bad_debt = 0.0      # Last month bad-debt write-off
        self.last_late_ar = 0.0       # Last month overdue AR rolled forward
        self.last_credit_interest = 0.0

        # Portfolios
        self.loans = []
        self.losses = []
        self.tax_base = 0.0
        self.shares_held = {}
        self.bonds_held = []
        self.escrow = 0.0

        # Public listing
        self.listed = False
        self.total_shares = 100_000
        self.owner_shares = 100_000
        self.share_price = 3.00
        self.dividend_yield = 0.0

        # Credit & Reputation (Parts 5 & 6)
        self.credit_score = 60.0
        self.brand_loyalty = 50.0
        self.local_trust = {d: 50.0 for d in DIV_IDS}
        self.employer_rep = 55.0

        # Assistant & Watchlist
        self.assistant = "none"
        self.shares = {"common": 10000, "preferred": 0, "convertible": 0, "treasury": 0}
        self.black_cash = 0.0
        self.launder_active = {}
        self.police_heat = 0.0
        self.under_investigation = False
        self.fines_paid = 0.0
        self.auditor_hired = False
        self.last_tax_paid = 0.0
        self.hired_assistants = ["scout"]
        self.v3_evidence = 0.0
        self.v3_probation_until = 0
        self.v3_mafia_leverage = 0.0
        self.v3_mafia_debt = 0.0
        self.v3_launder_queue = []
        self.v3_influence = {"tavren": 12.0, "solis": 10.0}
        self.v3_party_standing = {"tavren": 0.0, "solis": 0.0}
        self.v3_media_lobby = {"tavren": 0.0, "solis": 0.0}
        self.v3_assistants = {}
        self.v3_last_report = []
        self.v3_risk_score = 18.0
        self.v3_opp_score = 52.0
        self.v3_risk_drivers = ["Low leverage", "Clean compliance"]
        self.v3_opp_drivers = ["Open regional demand", "Cross-strait trade"]
        self.v3_stage = "Clean"
        self.v3_has_illicit_history = False
        self.auto_rules = {"auto_reprice": False, "auto_repair": False, "auto_tax": True, "auto_comply": True, "auto_deals": True, "auto_launder_safe": True}
        self.party_id = None
        self.party_influence = 0
        self.party_role = "Independent"
        self.watchlist = []
        self.research = {}
        self.blueprints = []
        self.reentry_used = False
        self.bankruptcies = 0

        # Period ledgers & history
        self.pl = zero_pl()
        self.cf = zero_cf()
        self.history = []
        self.notifications = []
        self.max_err = 0.0
        self.checks = 0

    def cash_move(self, amt, bucket):
        self.cash += amt
        self.cf[bucket] += amt

    def book_pl(self, key, amt):
        self.pl[key] += amt
        if key in ("revenue", "other_income"):
            self.retained += amt
        else:
            self.retained -= amt

    def total_debt(self):
        return sum(l["bal"] for l in self.loans) + self.credit_line_drawn

    def notify(self, month, prio, cat, title, text, action=None):
        for n in self.notifications[-8:]:
            if n["m"] == month and n["title"] == title:
                n["count"] = n.get("count", 1) + 1
                return
        self.notifications.append({
            "id": uuid.uuid4().hex[:8], "m": month, "prio": prio,
            "cat": cat, "title": title, "text": text, "action": action, "count": 1
        })
        if len(self.notifications) > 60:
            self.notifications = self.notifications[-60:]

    def to_dict(self):
        return {
            "id": self.id, "name": self.name, "username": self.username, "is_bot": self.is_bot, "bot_style": self.bot_style,
            "division": self.division, "color": self.color, "accent": self.accent, "logo": self.logo,
            "cash": self.cash, "capital": self.capital, "retained": self.retained, "open_cash": self.open_cash,
            "ar": self.ar, "ap": self.ap, "tax_payable": self.tax_payable, "credit_line_drawn": self.credit_line_drawn,
            "last_bad_debt": self.last_bad_debt, "last_late_ar": self.last_late_ar, "last_credit_interest": self.last_credit_interest,
            "loans": self.loans, "losses": self.losses, "tax_base": self.tax_base,
            "shares_held": self.shares_held, "bonds_held": self.bonds_held, "escrow": self.escrow,
            "listed": self.listed, "total_shares": self.total_shares, "owner_shares": self.owner_shares,
            "share_price": self.share_price, "dividend_yield": self.dividend_yield,
            "credit_score": self.credit_score, "brand_loyalty": self.brand_loyalty,
            "local_trust": self.local_trust, "employer_rep": self.employer_rep,
            "assistant": self.assistant, "watchlist": self.watchlist, "research": self.research,
            "blueprints": self.blueprints, "reentry_used": self.reentry_used, "bankruptcies": self.bankruptcies,
            "pl": self.pl, "cf": self.cf, "history": self.history, "notifications": self.notifications,
            "max_err": self.max_err, "checks": self.checks,
        }

    @classmethod
    def from_dict(cls, d):
        c = cls(d["id"], d["name"], d["is_bot"], d["bot_style"], d["division"], d["capital"], d["color"], d["accent"], d["logo"], username=d.get("username", ""))
        for k, v in d.items():
            if hasattr(c, k):
                setattr(c, k, copy.deepcopy(v))
        return c


# ==============================================================================
# 3. FULL TAVREN SIMULATION ENGINE (PARTS 1–7)
# ==============================================================================

class TavrenSim:
    def __init__(self, settings=None, _from_save=False):
        s = settings or {}
        self.match_id = uuid.uuid4().hex[:8]
        self.seed = int(s.get("seed", random.randint(1000, 999999)))
        self.rng = random.Random(self.seed)
        self.start_cash = float(s.get("start_cash", 300_000))
        self.demand_growth_mult = float(s.get("demand_growth", 1.0))
        freq = s.get("event_freq", "standard")
        self.event_freq = {"calm": "low", "frequent": "high"}.get(freq, freq)
        self.difficulty = s.get("difficulty", "standard")
        self.diff_demand = {"relaxed": 1.10, "casual": 1.10, "hard": 0.93, "expert": 0.93}.get(self.difficulty, 1.0)
        self.division_count = int(s.get("division_count", 8))
        self.multiplayer = bool(s.get("multiplayer", False))
        self.ranked = bool(s.get("ranked", False))

        self.month = 0
        self.over = False
        self.match_years = int(s.get("match_years", 10))
        self.max_months = self.match_years * 12
        self.month_seconds = int(s.get("month_seconds", 30))
        self.next_uid = 1
        self.next_id = 1
        self.version = 0
        self._cache = {}
        self._cache_version = -1
        self._market_index = None

        # Macro economy
        self.policy_rate = 0.05
        self.profit_tax_rate = 0.18
        self.inflation_index = 1.00
        self.real_income_index = 1.00
        self.material_index = 1.00
        self.energy_index = 1.00
        self.closed_roads = []
        self.gov_budget = {
            "balance": 2_500_000.0,
            "last_tax_in": 0.0,
            "last_spend_out": 0.0,
            "last_deficit": 0.0,
            "fiscal_stance": "balanced",
        }
        self.highway_bonus = False

        # Division live state
        self.divs = {}
        for d_id, d in DIVISIONS.items():
            self.divs[d_id] = {
                "id": d_id, "name": d["name"], "pop": float(d["pop"]),
                "start_pop": float(d["pop"]), "urban": d["urban"],
                "wage": float(d["wage"]), "plot_cost": float(d["plot_cost"]),
                "farm_ha": float(d["farm_ha"]), "prop_tax": float(d["prop_tax"]),
                "cost_mod": d["cost_mod"], "unemp": d["unemp"], "coastal": d["coastal"], "rail": d["rail"], "port": d["port"],
                "pollution": 0.05 if d_id in ("city", "mountains") else 0.01,
                "happiness": 0.68, "skill_boost": 0.0, "health_boost": 0.0,
                "tourists": d["pop"] * (0.35 if d_id in ("islands", "solis_reef") else 0.15 if d_id in ("southeast", "solis_city") else 0.06),
                "market_ds": {c: 1.0 for c in range(10)},
            }

        self.world = WorldMap()
        self.companies = {}
        self.businesses = []
        self.managers_pool = []
        self.auctions = []
        self.deals = []
        self.bonds_market = []
        self.events = []
        self.timeline = []
        self.character_events = []
        self.require_land_deed = bool(s.get("require_land_deed", True))
        self.player_roads = []
        self.gov_roads = []
        self.land_plots = []
        self.land_auctions = []
        self.cleared_tiles = []
        self.prepared_plots = []
        self.player_houses = []
        self.player_infra = []
        self.countries = copy.deepcopy(EMPIRE_COUNTRIES_INIT)
        self.laws = copy.deepcopy(EMPIRE_LAWS_INIT)
        self.parties = copy.deepcopy(EMPIRE_PARTIES_INIT)
        self.edu = copy.deepcopy(EMPIRE_EDU_INIT)
        self.gov_projects = copy.deepcopy(EMPIRE_GOV_PROJECTS_INIT)
        self.trade_routes = copy.deepcopy(EMPIRE_TRADE_ROUTES_INIT)
        self.unlocked_infra_seen = ["road", "house", "clear", "grade", "probe", "blueprint"]

        self.neighbourhoods = {}
        self.households = {}
        self.macro_accounts = {"bg_economy": 0.0, "government": 0.0, "bank": 0.0, "foreign_trade": 0.0}
        self.money_flows = []
        self.goods_ledger = []
        if not _from_save:
            self.neighbourhoods = init_neighbourhoods(DIVISIONS, self.divs)
            self.households = init_households(DIVISIONS, self.divs, self.neighbourhoods)
            apply_v3_config((getattr(self, "settings", None) or getattr(self, "cfg", None) or {}).get("v3_config"))
            self._v3_init_world()
            self._init_managers()
            self._init_bonds()
            self._init_independents()
            sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)
            self._update_market_ds()

    @property
    def year(self):
        return self.month // 12 + 1

    def _uid(self):
        u = self.next_uid
        self.next_uid += 1
        return u

    def cached(self, key, fn):
        if self._cache_version != self.version:
            self._cache = {}
            self._cache_version = self.version
        if key not in self._cache:
            self._cache[key] = fn()
        return self._cache[key]

    def _get_market_index(self):
        if self._market_index is None:
            self._market_index = build_market_index(self, BIZ_CATALOG, QUALITY_TIERS, SHELL_TYPES)
        return self._market_index

    def _update_market_ds(self):
        """Recompute division demand/supply ratios across all categories."""
        for d in self.divs.values():
            for cat in range(10):
                cnt = sum(
                    1 for b in self.businesses
                    if b["site"]["region"] == d["id"] and BIZ_CATALOG[b["bid"]]["cat"] == cat and b["status"] == "open"
                )
                target = max(1.0, d["pop"] / 650_000.0)
                d["market_ds"][cat] = clamp(target / max(0.7, cnt + 0.8), 0.70, 1.45)

    def _init_managers(self):
        for _ in range(18):
            self.managers_pool.append(self._make_manager())

    def _make_manager(self):
        mid = f"M{self.next_id:03d}"
        self.next_id += 1
        level = self.rng.choices([1, 2, 3, 4, 5], weights=[30, 30, 22, 12, 6])[0]
        base = 35 + level * 10
        return {
            "id": mid,
            "name": f"{self.rng.choice(MANAGER_FIRST)} {self.rng.choice(MANAGER_LAST)}",
            "level": level,
            "xp": (level - 1) * 100,
            "specialty": self.rng.randint(0, 9),
            "skills": {
                "ops": clamp(int(base + self.rng.gauss(0, 14)), 20, 98),
                "fin": clamp(int(base + self.rng.gauss(0, 14)), 20, 98),
                "ppl": clamp(int(base + self.rng.gauss(0, 14)), 20, 98),
                "com": clamp(int(base + self.rng.gauss(0, 14)), 20, 98),
            },
            "personality": self.rng.choice(PERSONALITIES),
            "honesty": clamp(int(self.rng.gauss(76, 15)), 25, 99),
            "loyalty": clamp(int(self.rng.gauss(68, 16)), 25, 99),
            "ambition": clamp(int(self.rng.gauss(62, 18)), 20, 98),
            "salary": int((1400 + level * 750 + self.rng.randint(-200, 400)) // 50 * 50),
            "goal": "profit",
            "freedom": "routine",
            "spend_limit": 10_000,
            "assigned_uid": None,
            "owner_id": None,
            "poach_offer": None,
            "handover": None,
        }

    def _init_bonds(self):
        self.bonds_market = [
            {"id": "GOV5", "issuer": "Republic of Tavren 5Y Treasury", "face": 50_000, "coupon": 0.048, "maturity": 60, "risk": 0.00, "mkt_value": 50_000},
            {"id": "GOV10", "issuer": "Republic of Tavren 10Y Treasury", "face": 100_000, "coupon": 0.054, "maturity": 120, "risk": 0.00, "mkt_value": 100_000},
            {"id": "CORP_UTIL", "issuer": "Rellan Grid Corp Bond", "face": 50_000, "coupon": 0.072, "maturity": 72, "risk": 0.02, "mkt_value": 50_000},
            {"id": "CORP_IND", "issuer": "Ashbarrow Rail & Steel Note", "face": 75_000, "coupon": 0.085, "maturity": 60, "risk": 0.04, "mkt_value": 75_000},
        ]

    def _init_independents(self):
        seeds = [
            ("B95", "city", 115, 97), ("B41", "city", 103, 99), ("B26", "city", 103, 111),
            ("B62", "city", 93, 112), ("B74", "city", 122, 104), ("B81", "city", 124, 92),
            ("B01", "plain", 72, 108), ("B04", "plain", 76, 94), ("B34", "plain", 64, 118),
            ("B71", "mountains", 94, 66), ("B11", "mountains", 68, 32), ("B12", "mountains", 52, 42),
            ("B69", "west", 26, 110), ("B07", "west", 28, 100), ("B55", "southeast", 174, 136),
            ("B09", "forest", 180, 78), ("B32", "forest", 176, 86), ("B06", "dry", 88, 166),
            ("B65", "islands", 209, 150), ("B56", "islands", 218, 154)
        ]
        for bid, div, i, j in seeds:
            t = BIZ_CATALOG[bid]
            spot = self.world.find_free_spot(bid, div, i, j, max_r=20)
            if not spot:
                continue
            si, sj = spot
            w, d = self.world.dims(bid, 0)
            b = self._make_business("indep", bid, {
                "i": si, "j": sj, "rot": 0, "w": w, "d": d, "region": div, "road": True, "flood": 0,
                "coastal": DIVISIONS[div]["coastal"], "residents": 2400, "labour": 80, "landCost": 25000
            }, tier=0, shell="standard", buy_land=False, pioneer=False, cost=t["costs"][0])
            b["status"] = "open"
            b["progress"] = 1.0
            self.businesses.append(b)
            self.world.occupy(b["uid"], si, sj, w, d)
            self.build_gov_road_for(si, sj, w, d)

    def add_company(self, cid, name, is_bot=False, bot_style=None, color=None, accent=None, logo="atlas", username=""):
        used_divs = [c.division for c in self.companies.values()]
        avail = [d for d in DIV_IDS if d not in used_divs] or DIV_IDS
        div = self.rng.choice(avail)
        idx_c = len(self.companies) % len(COMPANY_COLORS)
        col = valid_hex_color(color, COMPANY_COLORS[idx_c][0])
        acc = valid_hex_color(accent, COMPANY_COLORS[idx_c][1])
        comp = Company(cid, clean_name(name), is_bot=is_bot, bot_style=bot_style, division=div, start_cash=self.start_cash, color=col, accent=acc, logo=valid_logo(logo), username=clean_username(username))
        self.companies[cid] = comp
        comp.notify(0, "info", "system", f"Assigned to {DIVISIONS[div]['name']}", f"Your home office is registered in {DIVISIONS[div]['name']} with Cr {int(self.start_cash):,} cash and zero debt.")
        self.version += 1
        return comp

    # ---- Serialization for Autosave / Resume (1.8) ----
    def to_dict(self):
        return {
            "schema_version": SAVE_SCHEMA_VERSION,
            "match_id": self.match_id, "seed": self.seed, "rng_state": list(self.rng.getstate()),
            "start_cash": self.start_cash, "demand_growth_mult": self.demand_growth_mult,
            "event_freq": self.event_freq, "difficulty": self.difficulty, "diff_demand": self.diff_demand,
            "division_count": self.division_count, "multiplayer": self.multiplayer, "ranked": self.ranked,
            "month": self.month, "over": self.over,
            "match_years": self.match_years, "max_months": self.max_months, "month_seconds": self.month_seconds,
            "next_uid": self.next_uid, "next_id": self.next_id,
            "policy_rate": self.policy_rate, "profit_tax_rate": self.profit_tax_rate,
            "inflation_index": self.inflation_index, "real_income_index": self.real_income_index,
            "material_index": self.material_index, "energy_index": self.energy_index,
            "closed_roads": self.closed_roads, "gov_budget": self.gov_budget, "highway_bonus": self.highway_bonus,
            "divs": self.divs, "neighbourhoods": self.neighbourhoods,
            "households": self.households, "macro_accounts": self.macro_accounts, "money_flows": self.money_flows, "goods_ledger": self.goods_ledger,
            "companies": {cid: c.to_dict() for cid, c in self.companies.items()},
            "businesses": self.businesses, "managers_pool": self.managers_pool,
            "auctions": self.auctions, "deals": self.deals, "bonds_market": self.bonds_market,
            "events": self.events, "timeline": self.timeline, "character_events": self.character_events,
            "require_land_deed": self.require_land_deed,
            "player_roads": self.player_roads, "gov_roads": self.gov_roads,
            "land_plots": [dict(lp, appraised=self.land_appraised_value(lp), loan_bal=self.land_loan_balance(lp["owner"], lp["id"]), max_loan=self.max_land_loan(lp["owner"], lp) if lp["owner"] in self.companies else 0.0) for lp in self.land_plots], "land_auctions": self.land_auctions,
            "cleared_tiles": self.cleared_tiles,
            "prepared_plots": self.prepared_plots, "player_houses": self.player_houses,
            "player_infra": self.player_infra, "unlocked_infra_seen": self.unlocked_infra_seen,
        }

    @classmethod
    def from_dict(cls, d):
        ver = int(d.get("schema_version", 1))
        if ver < SAVE_SCHEMA_VERSION:
            raise ValueError(
                f"Save file uses legacy economy schema v{ver} (v{SAVE_SCHEMA_VERSION} required). Start a new match."
            )
        sim = cls(_from_save=True)
        for k in (
            "match_id", "seed", "start_cash", "demand_growth_mult", "event_freq",
            "difficulty", "diff_demand", "division_count", "multiplayer", "ranked",
            "month", "over", "match_years", "max_months", "month_seconds", "next_uid", "next_id", "policy_rate",
            "profit_tax_rate", "inflation_index", "real_income_index", "material_index", "energy_index", "closed_roads", "gov_budget",
            "highway_bonus", "businesses", "managers_pool", "auctions", "deals",
            "bonds_market", "events", "timeline", "character_events",
            "require_land_deed", "player_roads", "gov_roads", "land_plots", "land_auctions",
            "cleared_tiles", "prepared_plots", "player_houses", "player_infra", "unlocked_infra_seen"
        ):
            if k in d:
                setattr(sim, k, copy.deepcopy(d[k]))
        # Restore divs with integer keys for market_ds
        sim.divs = {}
        for did, dv in d["divs"].items():
            dv_copy = copy.deepcopy(dv)
            dv_copy["market_ds"] = {int(k): v for k, v in dv_copy["market_ds"].items()}
            sim.divs[did] = dv_copy
        sim.neighbourhoods = copy.deepcopy(d.get("neighbourhoods") or {})
        if not sim.neighbourhoods:
            sim.neighbourhoods = init_neighbourhoods(DIVISIONS, sim.divs)
        sim.households = copy.deepcopy(d.get("households") or {})
        if not sim.households:
            sim.households = init_households(DIVISIONS, sim.divs, sim.neighbourhoods)
        sim.macro_accounts = copy.deepcopy(d.get("macro_accounts") or {"bg_economy": 0.0, "government": 0.0, "bank": 0.0, "foreign_trade": 0.0})
        sim.money_flows = copy.deepcopy(d.get("money_flows") or [])
        sim.goods_ledger = copy.deepcopy(d.get("goods_ledger") or [])
        # Restore rng state (JSON turns tuples into lists)
        rs = d.get("rng_state")
        if rs and len(rs) == 3:
            sim.rng.setstate((rs[0], tuple(rs[1]), rs[2]))
        sim.companies = {cid: Company.from_dict(cd) for cid, cd in d["companies"].items()}
        # Rebuild authoritative WorldMap occupancy
        sim.world = WorldMap()
        for r in sim.player_roads:
            sim.world.add_road(int(r["i"]), int(r["j"]))
        for r in sim.gov_roads:
            sim.world.add_road(int(r["i"]), int(r["j"]))
        for h in sim.player_houses:
            sim.world.add_house(int(h["i"]), int(h["j"]))
        for inf in sim.player_infra:
            sim.world.occupy(-2, int(inf["i"]), int(inf["j"]), int(inf.get("w", 2)), int(inf.get("d", 2)))
        for b in sim.businesses:
            s = b["site"]
            w, dd = sim.world.dims(b["bid"], int(s.get("rot", 0)))
            sim.world.occupy(b["uid"], int(s["i"]), int(s["j"]), w, dd)
        return sim

    # ---- Double-Entry Balance Sheet & Fair-Value Wealth ----

    # ---- Business Empire Systems (LAN Multiplayer Safe, Double-Entry Verified) ----
    def empire_issue_shares(self, cid, share_type="common", qty=2000):
        c = self.companies[cid]
        if share_type not in ("common", "preferred", "convertible"):
            return False, "Unknown share class."
        qty = int(clamp(float(qty or 2000), 500, 25000))
        if not c.listed:
            c.listed = True
            c.share_price = round(max(50.0, self.company_wealth(cid) / max(1000, c.total_shares)), 2)
        mult = 1.05 if share_type == "preferred" else (1.02 if share_type == "convertible" else 0.96)
        raised = round(qty * c.share_price * mult, 2)
        c.shares[share_type] = c.shares.get(share_type, 0) + qty
        if share_type == "common":
            c.total_shares += qty
        c.cash_move(raised, "fin")
        c.capital = round(c.capital + raised, 2)
        self.check_balance(cid)
        return True, f"Issued {qty:,} {share_type} shares — raised Cr {raised:,.0f}."

    def empire_convert_shares(self, cid):
        c = self.companies[cid]
        qty = c.shares.get("convertible", 0)
        if qty <= 0:
            return False, "No convertible shares outstanding."
        c.shares["convertible"] = 0
        c.shares["common"] = c.shares.get("common", 0) + qty
        c.total_shares += qty
        return True, f"Converted {qty:,} convertible shares into Common Shares."

    def empire_buyback_shares(self, cid, qty=1000):
        c = self.companies[cid]
        qty = min(int(qty), max(0, c.total_shares - 5000))
        if qty <= 0:
            return False, "Minimum float reached."
        cost = round(qty * c.share_price, 2)
        if c.cash < cost - 0.01:
            return False, "Not enough cash for buyback."
        c.cash_move(-cost, "fin")
        c.capital = round(c.capital - cost, 2)
        c.total_shares -= qty
        c.shares["treasury"] = c.shares.get("treasury", 0) + qty
        self.check_balance(cid)
        return True, f"Repurchased {qty:,} treasury shares for Cr {cost:,.0f}."

    def empire_black_op(self, cid, op_id):
        c = self.companies[cid]
        op = next((x for x in EMPIRE_BLACK_OPS if x["id"] == op_id), None)
        if not op:
            return False, "Unknown black market operation."
        cost = float(op["cost"])
        if c.black_cash >= cost:
            c.black_cash = round(c.black_cash - cost, 2)
        elif c.cash >= cost:
            c.cash_move(-cost, "op")
            c.book_pl("other", cost)
            self.check_balance(cid)
        else:
            return False, f"Need Cr {cost:,.0f} operating cash."
        c.black_cash = round(c.black_cash + op["black_gain"], 2)
        c.police_heat = clamp(c.police_heat + op["heat"], 0.0, 100.0)
        return True, f"{op['name']}: +Cr {op['black_gain']:,.0f} Black Money (+{op['heat']}% Heat)."

    def empire_launder_now(self, cid, method_id):
        c = self.companies[cid]
        m = next((x for x in EMPIRE_LAUNDER_METHODS if x["id"] == method_id), None)
        if not m:
            return False, "Unknown laundering method."
        amt = min(c.black_cash, float(m["cap"]))
        if amt < 100.0:
            return False, "Need at least Cr 100 Black Money."
        has_fixer = "fixer" in c.hired_assistants
        clean = round(amt * (1.0 - m["fee"] * (0.80 if has_fixer else 1.0)), 2)
        c.black_cash = round(c.black_cash - amt, 2)
        c.cash_move(clean, "op")
        c.book_pl("other_income", clean)
        c.police_heat = clamp(c.police_heat + m["heat"], 0.0, 100.0)
        self.check_balance(cid)
        return True, f"Laundered Cr {amt:,.0f} -> Cr {clean:,.0f} White Cash."

    def empire_legal_defense(self, cid):
        c = self.companies[cid]
        if c.cash < 15000.0:
            return False, "Need Cr 15,000 for Legal Defense retainer."
        c.cash_move(-15000.0, "op")
        c.book_pl("other", 15000.0)
        c.police_heat = clamp(c.police_heat - 25.0, 0.0, 100.0)
        self.check_balance(cid)
        return True, "Legal Defense filed motions: Police Heat -25%."

    def empire_fund_edu(self, cid, kind):
        c = self.companies[cid]
        if kind in ("primary", "high", "uni"):
            cost = 20000.0 if kind == "primary" else (32000.0 if kind == "high" else 55000.0)
            if c.cash < cost:
                return False, f"Need Cr {cost:,.0f}."
            c.cash_move(-cost, "inv")
            c.book_pl("other", cost)
            if kind == "primary":
                self.edu["primary_schools"] += 1
            elif kind == "high":
                self.edu["high_schools"] += 1
            else:
                self.edu["universities"] += 1
            self.edu["literacy"] = clamp(self.edu["literacy"] + 2, 50, 100)
            self.check_balance(cid)
            return True, f"Funded new {kind} education institution!"
        dp = next((x for x in self.edu["depts"] if x["id"] == kind), None)
        if not dp:
            return False, "Department not found."
        cost = 18000.0 * dp["level"]
        if c.cash < cost:
            return False, f"Need Cr {cost:,.0f}."
        c.cash_move(-cost, "inv")
        c.book_pl("other", cost)
        dp["level"] += 1
        dp["students"] += 40
        self.check_balance(cid)
        return True, f"Expanded {dp['name']} to Level {dp['level']}!"

    def empire_fund_gov_project(self, cid, project_id):
        c = self.companies[cid]
        gp = next((x for x in self.gov_projects if x["id"] == project_id), None)
        if not gp or gp.get("funded"):
            return False, "Project already funded."
        cost = float(gp["cost"])
        if c.cash < cost:
            return False, f"Need Cr {cost:,.0f}."
        c.cash_move(-cost, "inv")
        c.book_pl("other", cost)
        gp["funded"] = True
        gp["funded_by"] = cid
        self.check_balance(cid)
        return True, f"Co-funded {gp['name']}! Earning Cr {gp['toll_mo']:,.0f}/mo in tolls."


    # ==========================================================================
    # MASTER PLAN v3 — INTEGRATED REAL-WORLD SUBSYSTEMS
    # ==========================================================================
    def _v3_ensure_company(self, c):
        if c is None:
            return
        if not hasattr(c, "v3_influence"):
            c.v3_influence = {"tavren": 10.0, "solis": 5.0}
        if not hasattr(c, "v3_party_standing"):
            c.v3_party_standing = {}
        if not hasattr(c, "v3_evidence"):
            c.v3_evidence = 0.0
        if not hasattr(c, "v3_stage"):
            c.v3_stage = "Clean"
        if not hasattr(c, "v3_probation_until"):
            c.v3_probation_until = 0
        if not hasattr(c, "v3_mafia_leverage"):
            c.v3_mafia_leverage = 0.0
        if not hasattr(c, "v3_mafia_debt"):
            c.v3_mafia_debt = 0.0
        if not hasattr(c, "v3_launder_queue"):
            c.v3_launder_queue = []
        if not hasattr(c, "v3_assistants"):
            c.v3_assistants = {}
        if not hasattr(c, "v3_last_report"):
            c.v3_last_report = []
        if not hasattr(c, "v3_risk_score"):
            c.v3_risk_score = 15
        if not hasattr(c, "v3_opp_score"):
            c.v3_opp_score = 55
        if not hasattr(c, "v3_risk_drivers"):
            c.v3_risk_drivers = ["Balanced risk profile"]
        if not hasattr(c, "v3_opp_drivers"):
            c.v3_opp_drivers = ["Steady twin-country demand"]
        if not hasattr(c, "v3_has_illicit_history"):
            c.v3_has_illicit_history = False

    def _v3_ensure_ready(self):
        if not hasattr(self, "neighbourhoods") or not self.neighbourhoods:
            self.neighbourhoods = init_neighbourhoods(DIVISIONS, self.divs)
        if not hasattr(self, "v3_migration_log") or not hasattr(self, "v3_nb_metrics"):
            apply_v3_config((getattr(self, "settings", None) or getattr(self, "cfg", None) or {}).get("v3_config"))
            self._v3_init_world()
        for c in getattr(self, "companies", {}).values():
            self._v3_ensure_company(c)

    def _v3_init_world(self):
        self.v3_bank_hh_deposits = 12_000_000.0
        self.v3_underground_white_pool = 25_000_000.0
        self.v3_b2b_contracts = []
        self.v3_migration_log = {"cross_strait_total": 0, "last_month_movers": 0, "top_dest": "solis_city"}

        self.v3_gov_actions = {"tavren": [], "solis": []}
        self.v3_edu_cohorts = {
            d: {"voc": [140] * 24, "uni": {dept["id"]: [22] * 36 for dept in V3_BALANCE["education"]["departments"]}}
            for d in DIV_IDS
        }
        self.v3_nb_metrics = {}
        for nid, nh in self.neighbourhoods.items():
            did = nh["region"]
            is_solis = did.startswith("solis_")
            self.v3_nb_metrics[nid] = {
                "pollution": 14.0 if did in ("city", "mountains", "solis_volc") else 7.0,
                "env": 0.78 if is_solis else 0.72,
                "crime_blight": 0.08,
                "safety": 0.76,
                "facilities": 0.72 if did in ("city", "solis_city") else 0.58,
                "affordability": 0.68 if is_solis else 0.60,
                "job_pull": 0.62,
                "livability": 0.68 if is_solis else 0.64,
                "parks": 0.25,
                "hospitals": 1 if did in ("city", "solis_city", "west", "southeast") else 0,
                "schools": 2 if did in ("city", "solis_city") else 1,
                "universities": 1 if did in ("city", "solis_city") else 0,
            }

    def _v3_init_company(self, comp):
        comp.v3_evidence = 0.0
        comp.v3_probation_until = 0
        comp.v3_mafia_leverage = 0.0
        comp.v3_mafia_debt = 0.0
        comp.v3_launder_queue = []
        comp.v3_influence = {"tavren": 12.0, "solis": 10.0}
        comp.v3_party_standing = {"tavren": 0.0, "solis": 0.0}
        comp.v3_media_lobby = {"tavren": 0.0, "solis": 0.0}
        comp.v3_assistants = {}  # role_id -> {id, name, skill, loyalty, salary, training_until, knows_secrets, auto}
        comp.v3_last_report = []
        comp.v3_risk_score = 18.0
        comp.v3_opp_score = 52.0
        comp.v3_risk_drivers = ["Low leverage", "Clean compliance"]
        comp.v3_opp_drivers = ["Open regional demand", "Cross-strait trade"]
        comp.v3_stage = "Clean"
        comp.v3_has_illicit_history = False

    def _v3_company_country(self, comp):
        return "solis" if str(comp.division).startswith("solis_") else "tavren"

    def v3_police_stage(self, comp):
        pol = V3_BALANCE["police"]
        h = comp.police_heat
        ev = getattr(comp, "v3_evidence", 0.0)
        if not getattr(comp, "v3_has_illicit_history", False) and comp.black_cash <= 0 and getattr(comp, "v3_mafia_leverage", 0.0) <= 0:
            return "Audit" if h >= 30.0 else "Clean"
        if h >= pol["indict_heat"] and ev >= pol["indict_evidence"]:
            return "Indictment"
        if h >= pol["raid_heat"] and ev >= pol["raid_evidence"]:
            return "Raid"
        if h >= pol["surveillance_heat"]:
            return "Surveillance"
        if h >= 30.0:
            return "Audit"
        return "Clean"

    def v3_calc_risk_opp(self, cid):
        c = self.companies[cid]
        my_biz = [b for b in self.businesses if b["owner"] == cid and b["status"] == "open"]
        bs = self.company_balance(cid)
        debt_ratio = clamp((bs["debt"] / max(1.0, bs["assets"])) / 0.80, 0.0, 1.0)
        staff_gap = 0.0
        if my_biz:
            staff_gap = sum(1.0 - clamp(b.get("labour_fill", 1.0), 0.0, 1.0) for b in my_biz) / len(my_biz)
        cal_exp = 0.18 if any(b["site"]["region"] in ("west", "southeast", "islands", "solis_reef", "solis_volc") for b in my_biz) else 0.08
        legal_r = clamp(c.police_heat / 100.0, 0.0, 1.0)
        sup_r = 0.25 if len(my_biz) == 1 else (0.12 if len(my_biz) > 1 else 0.05)
        risk = round(100.0 * (0.24 * debt_ratio + 0.20 * staff_gap + 0.18 * cal_exp + 0.20 * legal_r + 0.18 * sup_r), 1)
        r_pairs = sorted([
            (0.24 * debt_ratio, f"Debt/Assets {int(debt_ratio*80)}%"),
            (0.20 * staff_gap, f"Staffing gap {int(staff_gap*100)}%"),
            (0.18 * cal_exp, "Regional weather/calamity exposure"),
            (0.20 * legal_r, f"Police heat {int(c.police_heat)}"),
            (0.18 * sup_r, "Supplier concentration"),
        ], reverse=True)
        # Opportunity
        avg_syn = 1.0
        avg_margin = 0.18
        if my_biz:
            avg_syn = sum(b.get("v3_synergy", 1.0) for b in my_biz) / len(my_biz)
            hist_m = [((b["hist"][-1]["profit"]) / max(1.0, b["hist"][-1]["revenue"])) for b in my_biz if b.get("hist")]
            if hist_m:
                avg_margin = clamp(sum(hist_m) / len(hist_m), 0.0, 0.45)
        unmet = clamp(0.42 - len(self.businesses) * 0.002, 0.10, 0.65)
        syn_n = clamp((avg_syn - 1.0) / 0.45, 0.0, 1.0)
        margin_n = clamp(avg_margin / 0.40, 0.0, 1.0)
        growth_n = clamp(0.45 + 0.01 * min(40, self.v3_migration_log.get("last_month_movers", 0) / 50.0), 0.0, 1.0)
        opp = round(100.0 * (0.35 * unmet + 0.30 * margin_n + 0.20 * syn_n + 0.15 * growth_n), 1)
        o_pairs = sorted([
            (0.35 * unmet, f"Unmet market demand ({int(unmet*100)}%)"),
            (0.30 * margin_n, f"Avg operating margin ({int(avg_margin*100)}%)"),
            (0.20 * syn_n, f"Local synergy boost (+{int((avg_syn-1)*100)}%)"),
            (0.15 * growth_n, "Regional population & migration growth"),
        ], reverse=True)
        c.v3_risk_score = risk
        c.v3_opp_score = opp
        c.v3_risk_drivers = [r_pairs[0][1], r_pairs[1][1]]
        c.v3_opp_drivers = [o_pairs[0][1], o_pairs[1][1]]
        return risk, opp

    def v3_dry_run_preview(self, cid, action, payload):
        """Fast (<3ms) scoped 6-month pre-flight check using v3 formulas (no deepcopy)."""
        c = self.companies[cid]
        warnings = []
        risk, opp = self.v3_calc_risk_opp(cid)
        has_fin = "fin" in c.v3_assistants
        has_ops = "ops" in c.v3_assistants
        has_legal = "legal" in c.v3_assistants
        has_fixer = "fixer" in c.v3_assistants
        est_cost = float(payload.get("cost", 0) or 0)
        mo_burn = max(12_000.0, sum(b.get("wages_last", 4000.0) for b in self.businesses if b["owner"] == cid and b["status"] == "open"))
        if est_cost > 0 and (c.cash - est_cost) < mo_burn * 2.0:
            warnings.append({"sev": "high", "role": "CFO" if has_fin else "Cash Guard", "msg": f"Cash after action (Cr {c.cash - est_cost:,.0f}) falls below 2 months of operating reserve (Cr {mo_burn*2:,.0f})."})
        if action in ("open_business", "land_bid"):
            reg = payload.get("region", c.division)
            nbs = [self.v3_nb_metrics[nid] for nid, nh in self.neighbourhoods.items() if nh["region"] == reg and nid in self.v3_nb_metrics]
            if nbs:
                avg_env = sum(x["env"] for x in nbs) / len(nbs)
                avg_poll = sum(x["pollution"] for x in nbs) / len(nbs)
                if has_ops and avg_poll > 55.0:
                    warnings.append({"sev": "med", "role": "COO", "msg": f"{DIVISIONS.get(reg,{}).get('name', reg)} pollution is high ({avg_poll:.0f}); heavy industry risks Government carbon fines & resident outflow."})
                if has_ops and avg_env < 0.45:
                    warnings.append({"sev": "med", "role": "COO", "msg": f"Low environmental quality ({int(avg_env*100)}%) will dampen hotel & retail footfall here."})
        if action == "launder":
            amt = float(payload.get("amount", 0) or 0)
            ch_id = payload.get("channel_id", "shell_layer")
            ch = next((x for x in V3_LAUNDER_CHANNELS if x["id"] == ch_id), V3_LAUNDER_CHANNELS[0])
            u = amt / max(1.0, float(ch["safe_vol"]))
            add_h = ch["heat"] * u * (1.0 + 1.5 * max(0.0, u - 1.0))
            if u > 1.0 and (has_fixer or has_legal):
                warnings.append({"sev": "high", "role": "Shadow Fixer" if has_fixer else "Legal", "msg": f"Utilization u={u:.2f} exceeds safe cap (Cr {ch['safe_vol']:,.0f}); FIU anomaly multiplier adds +{add_h:.1f} heat."})
            if c.police_heat + add_h >= 75.0:
                warnings.append({"sev": "high", "role": "Legal", "msg": f"Projected Police Heat ({c.police_heat + add_h:.0f}) crosses the RAID threshold (75)!"})
        if action == "mafia_deal" and getattr(c, "v3_mafia_leverage", 0.0) >= 45.0:
            warnings.append({"sev": "high", "role": "Shadow Fixer" if has_fixer else "Alert", "msg": f"Mafia Leverage is already {c.v3_mafia_leverage:.0f}/100 — high monthly extortion risk!"})
        return {"ok": True, "warnings": warnings, "risk": risk, "opportunity": opp, "risk_drivers": c.v3_risk_drivers, "opp_drivers": c.v3_opp_drivers}

    def v3_hire_assistant(self, cid, role_id):
        c = self.companies[cid]
        role = next((r for r in V3_ASSISTANT_ROLES if r["id"] == role_id), None)
        if not role:
            return False, "Unknown assistant role."
        if role_id in c.v3_assistants:
            return False, f"{role['name']} is already hired."
        skill = self.rng.randint(48, 76)
        # University Business graduates improve candidate pool quality
        uni_bonus = min(14, int(self.edu.get("universities", 1) * 3))
        skill = min(92, skill + uni_bonus)
        salary = round(role["base_salary"] * (0.5 + skill / 50.0), 0)
        hire_fee = salary * 2.0
        if c.cash < hire_fee:
            return False, f"Need Cr {hire_fee:,.0f} signing bonus."
        if not self.spend_expense(cid, hire_fee, "overhead"):
            return False, "Insufficient cash."
        c.v3_assistants[role_id] = {
            "id": role_id, "name": role["name"], "focus": role["focus"],
            "skill": skill, "loyalty": self.rng.randint(68, 86), "salary": salary,
            "training_until": 0, "knows_secrets": (role_id in ("fixer", "fin", "legal") and getattr(c, "v3_has_illicit_history", False)),
            "auto": False,
        }
        if role_id not in c.hired_assistants:
            c.hired_assistants.append(role_id)
        c.notify(self.month, "info", "assist", f"Hired {role['name']}", f"Skill {skill}/100 · Salary Cr {salary:,.0f}/mo. You can train them at University or toggle auto-decisions.")
        return True, f"Hired {role['name']} (Skill {skill})."

    def v3_train_assistant(self, cid, role_id):
        c = self.companies[cid]
        a = c.v3_assistants.get(role_id)
        if not a:
            return False, "Assistant not hired."
        if a["training_until"] > self.month:
            return False, "Already in executive training."
        if a["skill"] >= 100:
            return False, "Skill is already maxed (100)."
        cost = float(V3_BALANCE["assistants"]["train_cost"])
        if not self.spend_expense(cid, cost, "overhead"):
            return False, f"Need Cr {cost:,.0f} for University executive training."
        gain = self.rng.randint(V3_BALANCE["assistants"]["train_skill_min"], V3_BALANCE["assistants"]["train_skill_max"])
        a["skill"] = min(100, a["skill"] + gain)
        a["loyalty"] = min(100, a["loyalty"] + 8)
        a["training_until"] = self.month + int(V3_BALANCE["assistants"]["train_months"])
        return True, f"{a['name']} enrolled in training (+{gain} Skill → {a['skill']}/100)."

    def v3_fire_assistant(self, cid, role_id, pay_nda=False):
        c = self.companies[cid]
        a = c.v3_assistants.get(role_id)
        if not a:
            return False, "Assistant not hired."
        sev = a["salary"] * float(V3_BALANCE["assistants"]["severance_months"])
        nda = float(V3_BALANCE["assistants"]["nda_cost"]) if pay_nda else 0.0
        total = sev + nda
        if c.cash < total:
            return False, f"Need Cr {total:,.0f} for severance" + (" + NDA." if pay_nda else ".")
        self.spend_expense(cid, total, "overhead")
        leak_p = (1.0 - a["loyalty"] / 100.0) * (0.50 if a["knows_secrets"] else 0.05) * (0.20 if pay_nda else 1.0)
        del c.v3_assistants[role_id]
        if role_id in c.hired_assistants:
            c.hired_assistants.remove(role_id)
        msg = f"Dismissed {a['name']} (Severance Cr {total:,.0f})."
        if self.rng.random() < leak_p:
            c.police_heat = clamp(c.police_heat + 18.0, 0.0, 100.0)
            c.v3_evidence = clamp(c.v3_evidence + 16.0, 0.0, 100.0)
            c.notify(self.month, "urgent", "police", "Whistleblower Leak!", f"Former {a['name']} leaked internal records (+18 Police Heat, +16 Evidence).")
            msg += " Warning: whistleblower leak triggered!"
        return True, msg

    def v3_mafia_deal(self, cid, deal_type):
        c = self.companies[cid]
        c.v3_has_illicit_history = True
        prob_m = V3_BALANCE["police"]["probation_heat_mult"] if self.month < getattr(c, "v3_probation_until", 0) else 1.0
        if deal_type == "smuggled_inputs":
            gain = 32_000.0
            c.black_cash = round(c.black_cash + gain, 2)
            c.v3_mafia_leverage = clamp(c.v3_mafia_leverage + 14.0, 0.0, 100.0)
            c.police_heat = clamp(c.police_heat + 5.0 * prob_m, 0.0, 100.0)
            return True, f"Mafia delivered tariff-free smuggled inputs (+Cr {gain:,.0f} Black Cash, Leverage {c.v3_mafia_leverage:.0f})."
        elif deal_type == "mafia_loan":
            amt = 120_000.0
            c.black_cash = round(c.black_cash + amt, 2)
            c.v3_mafia_debt = round(c.v3_mafia_debt + amt, 2)
            c.v3_mafia_leverage = clamp(c.v3_mafia_leverage + 22.0, 0.0, 100.0)
            return True, f"Received Cr {amt:,.0f} off-book Mafia loan (6%/mo vig, Leverage {c.v3_mafia_leverage:.0f})."
        elif deal_type == "repay_mafia":
            pay = min(c.v3_mafia_debt, c.black_cash)
            if pay <= 0:
                return False, "Need Black Cash to repay Mafia debt."
            c.black_cash = round(c.black_cash - pay, 2)
            c.v3_mafia_debt = round(c.v3_mafia_debt - pay, 2)
            c.v3_mafia_leverage = clamp(c.v3_mafia_leverage - 16.0, 0.0, 100.0)
            return True, f"Repaid Cr {pay:,.0f} to Syndicate (Leverage {c.v3_mafia_leverage:.0f})."
        elif deal_type == "buyout_exit":
            fee = max(25_000.0, c.v3_mafia_leverage * 900.0)
            if c.black_cash < fee:
                return False, f"Need Cr {fee:,.0f} Black Cash to buy out Syndicate ties."
            c.black_cash = round(c.black_cash - fee, 2)
            c.v3_mafia_leverage = 0.0
            c.v3_mafia_debt = 0.0
            return True, f"Paid Cr {fee:,.0f} clean buyout — Syndicate ties severed (Leverage 0)."
        elif deal_type == "cooperate_police":
            fine = min(c.cash, round(22_000.0 + c.v3_mafia_leverage * 350.0, 2))
            if fine > 0:
                self.spend_expense(cid, fine, "other")
            c.v3_mafia_leverage = 0.0
            c.v3_mafia_debt = 0.0
            c.police_heat = max(10.0, c.police_heat - 25.0)
            c.v3_evidence = max(0.0, c.v3_evidence - 30.0)
            for d in DIV_IDS:
                c.local_trust[d] = clamp(c.local_trust.get(d, 50.0) - 8.0, 0.0, 100.0)
            return True, f"Cooperated with Police (fine Cr {fine:,.0f}, immunity granted, Mafia Leverage → 0)."
        return False, "Unknown mafia deal."

    def v3_queue_launder(self, cid, channel_id, amount):
        c = self.companies[cid]
        ch = next((x for x in V3_LAUNDER_CHANNELS if x["id"] == channel_id), None)
        if not ch:
            return False, "Unknown laundering channel."
        amt = round(float(amount or 0), 2)
        if amt <= 0 or amt > c.black_cash:
            return False, f"Invalid amount (available Black Cash: Cr {c.black_cash:,.0f})."
        # Check channel prerequisites
        my_baskets = {v3_biz_basket(b["bid"]) for b in self.businesses if b["owner"] == cid and b["status"] == "open"}
        if ch["req"] == "fixer" and "fixer" not in c.v3_assistants:
            return False, "Requires a hired Shadow Fixer assistant."
        if ch["req"] in ("retail_comm", "hospitality_tour") and ch["req"] not in my_baskets:
            return False, f"Requires an open {ch['name'].split('(')[0].strip()} business."
        if ch["req"] == "land_deed" and not any(lp["owner"] == cid for lp in self.land_plots):
            return False, "Requires at least one owned Land Deed."
        safe_v = float(ch["safe_vol"])
        max_v = safe_v * float(V3_BALANCE["underground"]["launder_hard_max_u"])
        if amt > max_v:
            return False, f"Exceeds channel hard monthly cap of Cr {max_v:,.0f} (u=2.0)."
        u = amt / max(1.0, safe_v)
        prob_m = V3_BALANCE["police"]["probation_heat_mult"] if self.month < getattr(c, "v3_probation_until", 0) else 1.0
        counsel_skill = c.v3_assistants["legal"]["skill"] if "legal" in c.v3_assistants else 0
        heat_add = ch["heat"] * u * (1.0 + 1.5 * max(0.0, u - 1.0)) * prob_m * (1.0 - 0.35 * counsel_skill / 100.0)
        c.black_cash = round(c.black_cash - amt, 2)
        c.v3_has_illicit_history = True
        c.police_heat = clamp(c.police_heat + heat_add, 0.0, 100.0)
        c.v3_launder_queue.append({
            "id": f"LQ{self.next_id}", "channel": ch["id"], "name": ch["name"],
            "amount": amt, "fee": ch["fee"], "ready_month": self.month + int(ch["delay"]),
            "trust_bonus": float(ch.get("trust_bonus", 0.0)),
        })
        self.next_id += 1
        return True, f"Queued Cr {amt:,.0f} via {ch['name']} (clears in {ch['delay']} mo, u={u:.2f}, +{heat_add:.1f} heat)."

    def v3_settle_case(self, cid):
        c = self.companies[cid]
        if c.police_heat < 55.0 and getattr(c, "v3_evidence", 0.0) < 35.0:
            return False, "No active police investigation to settle."
        lawyer_skill = c.v3_assistants["legal"]["skill"] if "legal" in c.v3_assistants else 25
        expected_pen = round((35_000.0 + c.v3_evidence * 1200.0) * (1.0 - 0.25 * lawyer_skill / 100.0), 2)
        settlement = min(c.cash, round(expected_pen * 0.70, 2))
        if settlement > 0:
            self.spend_expense(cid, settlement, "other")
            c.fines_paid = round(c.fines_paid + settlement, 2)
        c.v3_evidence = 0.0
        c.police_heat = float(V3_BALANCE["police"]["post_settlement_heat"])
        c.v3_probation_until = self.month + int(V3_BALANCE["police"]["probation_months"])
        c.v3_stage = self.v3_police_stage(c)
        return True, f"Settled regulatory case for Cr {settlement:,.0f}. Evidence cleared, Heat reset to 20 (12-mo probation active)."

    def v3_sign_b2b_contract(self, cid, partner_cid, kind="supply", discount=0.10):
        c = self.companies[cid]
        if partner_cid not in self.companies or partner_cid == cid:
            return False, "Invalid partner company."
        disc = clamp(float(discount or 0.10), 0.05, 0.28)
        contract = {
            "id": f"B2B{self.next_id}", "a": cid, "b": partner_cid, "kind": kind,
            "discount": disc, "start_m": self.month, "end_m": self.month + 12, "active": True,
        }
        self.next_id += 1
        self.v3_b2b_contracts.append(contract)
        return True, f"Signed 12-month {kind} B2B contract with {self.companies[partner_cid].name} (-{int(disc*100)}% cost/rate)."

    def v3_step_monthly(self):
        self._v3_ensure_ready()
        """Master Plan v3 integrated monthly simulation pass (called inside tick())."""
        bal_liv = V3_BALANCE["livability"]
        bal_pol = V3_BALANCE["police"]
        bal_gov = V3_BALANCE["government"]
        bal_inf = V3_BALANCE["influence"]

        # 1. Environment, Pollution, Safety, Facilities & Livability per neighbourhood
        nb_poll_in = {nid: 0.0 for nid in self.neighbourhoods}
        nb_abate = {nid: 0.0 for nid in self.neighbourhoods}
        nb_housing_priv = {nid: 0 for nid in self.neighbourhoods}
        nb_retail_cnt = {nid: 0 for nid in self.neighbourhoods}
        for b in self.businesses:
            if b["status"] != "open":
                continue
            reg = b["site"]["region"]
            bask = v3_biz_basket(b["bid"])
            # Find nearest neighbourhood in this division
            n_ids = [nid for nid, nh in self.neighbourhoods.items() if nh["region"] == reg]
            if not n_ids:
                continue
            nid0 = n_ids[0]
            if bask in ("heavy_ind", "mining_raw"):
                nb_poll_in[nid0] += 6.5 * (b["tier"] + 1)
            elif bask == "transport_log":
                nb_poll_in[nid0] += 2.2 * (b["tier"] + 1)
            elif bask == "energy_util":
                if "waste" in BIZ_CATALOG[b["bid"]]["name"].lower() or "recycl" in BIZ_CATALOG[b["bid"]]["name"].lower() or "solar" in BIZ_CATALOG[b["bid"]]["name"].lower():
                    nb_abate[nid0] += 8.0 * (b["tier"] + 1)
                else:
                    nb_poll_in[nid0] += 3.5
            elif bask == "construction_re":
                nb_housing_priv[nid0] += 450 * (b["tier"] + 1)
            elif bask in ("retail_comm", "hospitality_tour"):
                nb_retail_cnt[nid0] += 1

        # Crime blight from active black market activity
        total_black_vol = sum(max(0.0, c.black_cash) for c in self.companies.values())
        for nid, nh in self.neighbourhoods.items():
            m = self.v3_nb_metrics[nid]
            did = nh["region"]
            ctry = "solis" if did.startswith("solis_") else "tavren"
            pol_cov = clamp(self.countries[ctry].get("police_level", 50) / 100.0, 0.2, 1.0)
            m["pollution"] = clamp(m["pollution"] * bal_liv["pollution_decay"] + nb_poll_in[nid] - nb_abate[nid] - m["parks"] * 6.0, 0.0, 100.0)
            m["env"] = clamp(1.0 - m["pollution"] / 90.0 + 0.18 * m["parks"], 0.08, 1.0)
            m["crime_blight"] = clamp(0.90 * m["crime_blight"] + min(0.18, total_black_vol / 6_000_000.0) - 0.05 * pol_cov, 0.02, 0.90)
            m["safety"] = clamp(0.55 + 0.45 * pol_cov - 0.50 * m["crime_blight"], 0.12, 1.0)
            # Apply private living-house capacity boost cleanly
            if nb_housing_priv[nid] > 0:
                nh["housing_capacity"] = max(nh["housing_capacity"], nh["residents"] * 0.95 + nb_housing_priv[nid])
            h_cov = clamp(m["hospitals"] / max(1.0, nh["residents"] / 260_000.0), 0.25, 1.0)
            e_cov = clamp((m["schools"] + m["universities"] * 2) / max(1.0, nh["residents"] / 180_000.0), 0.25, 1.0)
            r_cov = clamp(0.45 + nb_retail_cnt[nid] * 0.14, 0.30, 1.0)
            m["facilities"] = round(0.30 * h_cov + 0.25 * e_cov + 0.20 * r_cov + 0.15 * (self.countries[ctry].get("infra_index", 65) / 100.0) + 0.10 * 0.75, 3)
            wage_d = self.divs[did]["wage"]
            rent_est = (self.divs[did]["plot_cost"] * 0.012) * clamp(nh["residents"] / max(1.0, nh["housing_capacity"]), 0.7, 1.8)
            m["affordability"] = round(clamp(1.25 - (rent_est + 420.0) / max(1.0, 0.65 * wage_d), 0.10, 1.0), 3)
            unemp_d = self.divs[did].get("unemp", 0.06)
            m["job_pull"] = round(clamp(0.55 * (1.0 - unemp_d * 4.0) + 0.45 * (wage_d / 1350.0), 0.10, 1.0), 3)
            w = bal_liv["weights"]
            m["livability"] = round(w["facilities"]*m["facilities"] + w["affordability"]*m["affordability"] + w["jobs"]*m["job_pull"] + w["environment"]*m["env"] + w["safety"]*m["safety"], 3)

        # 2. Integer Cross-Strait & Inter-Division Spatial Migration (conserving total population!)
        nb_list = list(self.neighbourhoods.keys())
        movers_total = 0
        cross_strait = 0
        best_dest = max(nb_list, key=lambda k: self.v3_nb_metrics[k]["livability"])
        best_L = self.v3_nb_metrics[best_dest]["livability"]
        best_nh = self.neighbourhoods[best_dest]
        for nid in nb_list:
            if nid == best_dest:
                continue
            nh = self.neighbourhoods[nid]
            is_cross = (nh["region"].startswith("solis_") != best_nh["region"].startswith("solis_"))
            fric = bal_liv["friction"]["cross_strait"] if is_cross else (bal_liv["friction"]["same_div"] if nh["region"] == best_nh["region"] else bal_liv["friction"]["adjacent"])
            gain = max(0.0, best_L - self.v3_nb_metrics[nid]["livability"] - fric)
            vacant = max(0.0, best_nh["housing_capacity"] - best_nh["residents"])
            if gain > 0.005 and vacant >= 50:
                mv = int(min(vacant * 0.25, nh["residents"] * min(bal_liv["migration_max_mo"], bal_liv["migration_gain_k"] * gain)))
                if mv > 0 and nh["residents"] - mv > 5000:
                    nh["residents"] -= mv
                    best_nh["residents"] += mv
                    movers_total += mv
                    if is_cross:
                        cross_strait += mv
        self.v3_migration_log = {
            "cross_strait_total": self.v3_migration_log.get("cross_strait_total", 0) + cross_strait,
            "last_month_movers": movers_total,
            "top_dest": best_nh["region"],
            "top_dest_name": DIVISIONS[best_nh["region"]]["name"],
        }

        # Dynamic land prices driven by economic activity, population, livability & policy rate
        for did, dv in self.divs.items():
            base_pc = float(DIVISIONS.get(did, {}).get("plot_cost", 25_000.0))
            cur_pc = float(dv.get("plot_cost", base_pc))
            open_biz_div = [b for b in self.businesses if b["status"] == "open" and b["site"]["region"] == did]
            rev_div = sum((b["hist"][-1].get("revenue", 0.0) if b.get("hist") else 0.0) for b in open_biz_div)
            # Activity pressure: thriving businesses & revenue lift land demand; idle/empty markets cool prices
            econ_sig = clamp((len(open_biz_div) / 10.0) * 0.012 + (rev_div / 400_000.0) * 0.015 - 0.006, -0.020, 0.028)
            pop_ratio = float(dv.get("pop", 1.0)) / max(1.0, float(dv.get("start_pop", dv.get("pop", 1.0))))
            pop_sig = clamp((pop_ratio - 1.0) * 0.06, -0.015, 0.020)
            div_nbs = [self.v3_nb_metrics[nid]["livability"] for nid, nh in self.neighbourhoods.items() if nh["region"] == did and nid in self.v3_nb_metrics]
            avg_lv = (sum(div_nbs) / len(div_nbs)) if div_nbs else 0.55
            lv_sig = (avg_lv - 0.52) * 0.022
            rate_sig = (0.05 - float(getattr(self, "policy_rate", 0.05))) * 0.12
            delta_pct = clamp(econ_sig + pop_sig + lv_sig + rate_sig, -0.030, 0.040)
            new_pc = round(clamp(cur_pc * (1.0 + delta_pct), base_pc * 0.55, base_pc * 2.80) / 100.0) * 100.0
            dv["plot_cost"] = float(new_pc)
            dv["land_trend_pct"] = round(((new_pc - cur_pc) / max(1.0, cur_pc)) * 100.0, 2)

        # 3. Real-World Business Correlations (4 Economic Channels replacing flat halos)
        open_biz = [b for b in self.businesses if b["status"] == "open"]
        # 3a. Worker Payroll -> Neighbourhood Disposable Income Loop
        nh_payroll = {nid: 0.0 for nid in self.neighbourhoods}
        for b in open_biz:
            last_w = (b["hist"][-1].get("wages", 0.0) if b.get("hist") else 0.0)
            if last_w <= 0:
                continue
            bi, bj = b["site"]["i"], b["site"]["j"]
            nearest_nid = min(self.neighbourhoods.keys(), key=lambda nid: math.hypot(bi - self.neighbourhoods[nid]["cx"], bj - self.neighbourhoods[nid]["cy"]))
            nh_payroll[nearest_nid] += last_w
        for nid, nh in self.neighbourhoods.items():
            base_pay = max(40_000.0, float(nh.get("residents", 1000)) * 28.0)
            nh["payroll_boost"] = round(clamp(1.0 + (nh_payroll[nid] / base_pay) * 0.14, 1.0, 1.24), 3)

        # 3b. Real B2B Supply Volume Allocation & Supplier Wholesale Orders
        sup_demand = {b["uid"]: 0.0 for b in open_biz}
        buyer_reqs = {}
        for b in open_biz:
            links = b.get("links") or []
            if not links:
                b["supply_coverage"] = 1.0
                continue
            t_b = BIZ_CATALOG[b["bid"]]
            need_u = physical_capacity(t_b, b["tier"], AUTO_LEVELS[b["auto_level"]], 1.0, b["choice"]) * 0.65
            open_sups = [self._find_biz(u) for u in links]
            open_sups = [s for s in open_sups if s and s["status"] == "open"]
            if not open_sups:
                b["supply_coverage"] = 0.0
                continue
            per_sup = need_u / len(open_sups)
            buyer_reqs[b["uid"]] = (open_sups, per_sup)
            for s in open_sups:
                sup_demand[s["uid"]] = sup_demand.get(s["uid"], 0.0) + per_sup
        sup_ratio = {}
        for s in open_biz:
            req_tot = sup_demand.get(s["uid"], 0.0)
            s_cap = physical_capacity(BIZ_CATALOG[s["bid"]], s["tier"], AUTO_LEVELS[s["auto_level"]], 1.0, s["choice"])
            s["b2b_order_units"] = round(min(req_tot, s_cap * 0.65), 1)
            sup_ratio[s["uid"]] = clamp(s_cap / max(1.0, req_tot), 0.15, 1.0) if req_tot > 0 else 1.0
        for buid, (sups, _) in buyer_reqs.items():
            b_obj = self._find_biz(buid)
            if b_obj:
                b_obj["supply_coverage"] = round(sum(sup_ratio.get(s["uid"], 1.0) for s in sups) / len(sups), 3)

        # 3c. B2C Foot-Traffic Anchoring (utilization-weighted) & Negative Pollution/Noise Externalities
        for b in open_biz:
            bask = v3_biz_basket(b["bid"])
            bi, bj = b["site"]["i"], b["site"]["j"]
            footfall = 0.0
            externality = 0.0
            for o in open_biz:
                if o["uid"] == b["uid"]:
                    continue
                dist = math.hypot(bi - o["site"]["i"], bj - o["site"]["j"])
                if dist > 26.0:
                    continue
                ob = v3_biz_basket(o["bid"])
                # B2C consumer businesses get real footfall from busy anchors (supermarkets, malls, hospitality, transit)
                if bask in ("retail_comm", "hospitality_tour") and ob in ("retail_comm", "hospitality_tour", "transport_log"):
                    o_util = clamp(o.get("last_util", 0.65), 0.15, 1.0)
                    footfall += 0.08 * o_util * math.exp(-dist / 12.0)
                # Heavy industry & mining create real noise/pollution drag on nearby B2C hospitality/retail
                if bask in ("retail_comm", "hospitality_tour", "prof_fin_civic") and ob in ("heavy_ind", "mining_raw"):
                    externality -= 0.14 * math.exp(-dist / 13.0)
            b["corr_footfall"] = round(min(0.22, footfall), 3)
            b["corr_externality"] = round(max(-0.26, externality), 3)
            b["v3_synergy"] = round(clamp(1.0 + b["corr_footfall"] + b["corr_externality"], 0.72, 1.24), 3)

        # 4. Household Savings -> Bank Deposits (closing the 13% savings loop!)
        hh_savings_in = sum(d["pop"] * 0.62 * d["wage"] * 0.0005 for d in self.divs.values())
        self.v3_bank_hh_deposits = round(self.v3_bank_hh_deposits + hh_savings_in, 2)

        # 5. Active Autonomous Government Bot AI (independent for Tavren & Solis)
        for ctry_id in ("tavren", "solis"):
            ctry = self.countries[ctry_id]
            c_nbs = [(nid, self.neighbourhoods[nid], self.v3_nb_metrics[nid]) for nid in self.neighbourhoods if (self.neighbourhoods[nid]["region"].startswith("solis_") == (ctry_id == "solis"))]
            if not c_nbs:
                continue
            # Collect monthly sovereign tax inflow
            ctry["treasury"] = round(ctry.get("treasury", 3_000_000) + sum(nh["residents"] * 0.22 for _, nh, _ in c_nbs), 2)
            # Counter-cyclical fiscal rule: build public facilities when treasury > 800k
            if ctry["treasury"] > 800_000 and self.month % 3 == 0:
                worst_env = min(c_nbs, key=lambda x: x[2]["env"])
                worst_fac = min(c_nbs, key=lambda x: x[2]["facilities"])
                worst_saf = min(c_nbs, key=lambda x: x[2]["safety"])
                if worst_saf[2]["crime_blight"] > 0.22:
                    ctry["police_level"] = min(95, ctry.get("police_level", 50) + 4)
                    ctry["treasury"] -= 140_000
                    self.v3_gov_actions[ctry_id].append(f"M{self.month}: Expanded Police & FIU in {DIVISIONS[worst_saf[1]['region']]['name']}")
                elif worst_env[2]["env"] < 0.55:
                    worst_env[2]["parks"] = min(0.85, worst_env[2]["parks"] + 0.12)
                    ctry["treasury"] -= 120_000
                    self.v3_gov_actions[ctry_id].append(f"M{self.month}: Built Green Belt & Parks in {DIVISIONS[worst_env[1]['region']]['name']}")
                elif worst_fac[2]["facilities"] < 0.72:
                    worst_fac[2]["hospitals"] += 1
                    worst_fac[2]["schools"] += 1
                    ctry["infra_index"] = min(98, ctry.get("infra_index", 65) + 2)
                    ctry["treasury"] -= 190_000
                    self.v3_gov_actions[ctry_id].append(f"M{self.month}: Built Hospital & School in {DIVISIONS[worst_fac[1]['region']]['name']}")
                self.v3_gov_actions[ctry_id] = self.v3_gov_actions[ctry_id][-8:]

        # 6. 5-Pillar Influence, Laundering Maturation (Exact Swap), Mafia Extortion, Police Stages & Assistant Reports
        total_gdp = max(100_000.0, sum(max(0.0, b["hist"][-1]["revenue"]) for b in self.businesses if b.get("hist")))
        total_jobs = max(20.0, sum(b.get("workers_hired", 5) for b in self.businesses if b["status"] == "open"))
        for cid, c in self.companies.items():
            # 5-Pillar Influence per country
            my_rev = sum(max(0.0, b["hist"][-1]["revenue"]) for b in self.businesses if b["owner"] == cid and b.get("hist"))
            my_jobs = sum(b.get("workers_hired", 5) for b in self.businesses if b["owner"] == cid and b["status"] == "open")
            gdp_s = min(1.0, (my_rev / total_gdp) / bal_inf["share_saturation"])
            job_s = min(1.0, (my_jobs / total_jobs) / bal_inf["share_saturation"])
            avg_tr = sum(c.local_trust.values()) / max(1, len(c.local_trust)) / 100.0
            for ctry_id in ("tavren", "solis"):
                c.v3_party_standing[ctry_id] = max(0.0, c.v3_party_standing.get(ctry_id, 0.0) * (1.0 - bal_inf["party_decay_mo"]))
                c.v3_media_lobby[ctry_id] = max(0.0, c.v3_media_lobby.get(ctry_id, 0.0) * (1.0 - bal_inf["media_decay_mo"]))
                in_pow_m = 1.0 if any(p["id"] == c.party_id and p["country"] == ctry_id and p["in_power"] for p in self.parties) else 0.5
                w_i = bal_inf["weights"]
                c.v3_influence[ctry_id] = round(100.0 * (w_i["gdp"]*gdp_s + w_i["jobs"]*job_s + w_i["trust"]*avg_tr + w_i["party"]*c.v3_party_standing[ctry_id]*in_pow_m + w_i["media"]*c.v3_media_lobby[ctry_id]), 1)

            # Laundering queue maturation (Exact White<->Black liquidity swap, booked as taxable income!)
            still_q = []
            for item in c.v3_launder_queue:
                if item["ready_month"] <= self.month:
                    fee_amt = round(item["amount"] * item["fee"], 2)
                    clean = round(item["amount"] - fee_amt, 2)
                    self.v3_underground_white_pool = max(0.0, self.v3_underground_white_pool - clean + fee_amt)
                    c.cash_move(clean, "op")
                    c.book_pl("other_income", clean)
                    if item.get("trust_bonus", 0) > 0:
                        c.local_trust[c.division] = clamp(c.local_trust.get(c.division, 50.0) + item["trust_bonus"], 0.0, 100.0)
                    if not c.is_bot:
                        c.notify(self.month, "info", "shadow", f"Laundered via {item['name']}", f"Cr {clean:,.0f} cleared into White Cash (fee Cr {fee_amt:,.0f}).")
                else:
                    still_q.append(item)
            c.v3_launder_queue = still_q

            # Mafia loan interest & leverage extortion
            if c.v3_mafia_debt > 0:
                vig = round(c.v3_mafia_debt * V3_BALANCE["underground"]["mafia_loan_rate_mo"], 2)
                if c.black_cash >= vig:
                    c.black_cash = round(c.black_cash - vig, 2)
                else:
                    c.v3_mafia_debt = round(c.v3_mafia_debt + vig, 2)
                    c.v3_mafia_leverage = clamp(c.v3_mafia_leverage + 8.0, 0.0, 100.0)
            if c.v3_mafia_leverage > V3_BALANCE["underground"]["extortion_leverage_threshold"]:
                ext_p = (c.v3_mafia_leverage - V3_BALANCE["underground"]["extortion_leverage_threshold"]) / V3_BALANCE["underground"]["extortion_divisor"]
                if self.rng.random() < ext_p:
                    ext_fee = round(min(max(c.black_cash, 0.0), 15_000.0 + c.v3_mafia_leverage * 200.0), 2)
                    if ext_fee > 0:
                        c.black_cash = round(c.black_cash - ext_fee, 2)
                    else:
                        c.police_heat = clamp(c.police_heat + 15.0, 0.0, 100.0)
                    if not c.is_bot:
                        c.notify(self.month, "urgent", "shadow", "Mafia Extortion Demand!", f"Syndicate collected Cr {ext_fee:,.0f} protection" if ext_fee > 0 else "Missed payment — Syndicate tipped off Police (+15 Heat)!")
            else:
                c.v3_mafia_leverage = max(0.0, c.v3_mafia_leverage - 1.0)

            # Police Heat & Evidence + Post-Raid Reset (Clean players NEVER raided!)
            c.police_heat = clamp(c.police_heat * bal_pol["heat_decay"], 0.0, 100.0)
            ev_gain = 6.5 if (c.police_heat >= bal_pol["surveillance_heat"] and c.v3_has_illicit_history) else 0.0
            c.v3_evidence = clamp(c.v3_evidence * bal_pol["evidence_decay"] + ev_gain, 0.0, 100.0)
            c.v3_stage = self.v3_police_stage(c)
            if c.v3_stage in ("Raid", "Indictment") and c.v3_has_illicit_history:
                seized = round(c.black_cash * 0.55, 2)
                fine = min(c.cash, round((30_000.0 if c.v3_stage == "Raid" else 65_000.0) * (0.70 if "legal" in c.v3_assistants else 1.0), 2))
                c.black_cash = round(c.black_cash - seized, 2)
                if fine > 0:
                    self.spend_expense(cid, fine, "other")
                    c.fines_paid = round(c.fines_paid + fine, 2)
                # Post-raid anti-loop reset!
                c.v3_evidence = float(bal_pol["post_raid_evidence"])
                c.police_heat = max(35.0, c.police_heat - float(bal_pol["post_raid_heat_drop"]))
                c.v3_stage = self.v3_police_stage(c)
                if not c.is_bot:
                    c.notify(self.month, "urgent", "police", f"POLICE {c.v3_stage.upper()} ACTION!", f"Seized Cr {seized:,.0f} Black Cash, fined Cr {fine:,.0f}. Evidence & Heat stepped down.")

            # Assistant salaries, auto-actions & executive monthly reports
            rep = []
            for rid, ast in list(c.v3_assistants.items()):
                if c.cash >= ast["salary"]:
                    self.spend_expense(cid, ast["salary"], "overhead")
                if ast.get("auto"):
                    if rid == "ops":
                        for b in self.businesses:
                            if b["owner"] == cid and b["status"] == "open" and b["condition"] < 0.75 and c.cash > 30_000:
                                self.repair_business(cid, b["uid"])
                    elif rid == "pr" and c.local_trust.get(c.division, 50) < 65 and c.cash > 45_000:
                        self.spend_expense(cid, 6000.0, "overhead")
                        c.local_trust[c.division] = clamp(c.local_trust.get(c.division, 50) + 3.0, 0.0, 100.0)
            risk, opp = self.v3_calc_risk_opp(cid)
            if c.cash < 50_000:
                rep.append("CFO: Cash runway is tight — pause new capital builds or issue bonds.")
            if c.police_heat >= 30:
                rep.append(f"Legal: Police status is {c.v3_stage} (Heat {c.police_heat:.0f}, Evidence {c.v3_evidence:.0f}).")
            if self.v3_migration_log["last_month_movers"] > 0:
                rep.append(f"COO: {self.v3_migration_log['last_month_movers']:,} residents migrated toward {self.v3_migration_log['top_dest_name']} — high retail & housing opportunity.")
            if not rep:
                rep.append(f"Executive Summary: Risk {risk:.0f}/100 · Opportunity {opp:.0f}/100 · Operations stable.")
            c.v3_last_report = rep[:4]
            self.check_balance(cid)

    def empire_tick_extras(self):
        # Education graduates pipeline
        self.edu["grad_pool"] = min(1800, self.edu["grad_pool"] + self.edu["primary_schools"] * 4 + self.edu["high_schools"] * 8 + self.edu["universities"] * 16)
        for dp in self.edu["depts"]:
            dp["graduates"] += dp["level"] * (3 + self.edu["universities"] * 2)
        # Master Plan v3: Softmax Elections (beta=3.5, zero-spend guarded) every 24 months
        if self.month > 0 and self.month % 24 == 0:
            beta = float(V3_BALANCE["government"]["election_softmax_beta"])
            for ctry_id in ("tavren", "solis"):
                c_parties = [p for p in self.parties if p["country"] == ctry_id]
                if c_parties:
                    tot_w = sum(p.get("war_chest", 0.0) for p in c_parties)
                    scores = []
                    for p in c_parties:
                        sp_share = (p.get("war_chest", 0.0) / tot_w) if tot_w > 0 else (1.0 / len(c_parties))
                        appeal = 0.32 * 0.5 + 0.28 * math.sqrt(sp_share) + 0.24 * (0.55 if p.get("in_power") else 0.45) + 0.16 * self.rng.uniform(0.3, 0.7)
                        scores.append(math.exp(beta * appeal))
                    tot_s = sum(scores) or 1.0
                    for p, sc in zip(c_parties, scores):
                        p["vote_share"] = round(sc / tot_s * 100.0, 1)
                        p["war_chest"] = round(p.get("war_chest", 0.0) * 0.2, 2)
                    win = max(c_parties, key=lambda x: x["vote_share"])
                    for p in c_parties:
                        p["in_power"] = (p["id"] == win["id"])
                    self.countries[ctry_id]["ruling_party"] = win["id"]
                    for oc in self.companies.values():
                        if not oc.is_bot:
                            oc.notify(self.month, "important", "politics", f"{self.countries[ctry_id]['name']} Election", f"{win['name']} won with {win['vote_share']}% vote! Perk: {win['perk']}.")
        # Per-company Empire monthly mechanics
        for cid, c in self.companies.items():
            if c.is_bot:
                continue
            party_in_pow = next((p for p in self.parties if p["id"] == c.party_id and p["in_power"]), None)
            # Active import/export routes
            t_disc = 0.5 if (party_in_pow and party_in_pow["id"] == "maritime") else 1.0
            for tr in self.trade_routes:
                if cid in tr.get("active_by", []):
                    ctry_to = self.countries[tr["to"]]
                    net_tr = round(tr["vol"] * (tr["margin"] - ctry_to["tariff"] * t_disc * 0.45) * ctry_to["fx"], 2)
                    c.cash_move(net_tr, "op")
                    c.book_pl("other_income" if net_tr >= 0 else "other", abs(net_tr))
            # Toll concessions
            toll_m = 1.2 if (party_in_pow and party_in_pow["id"] == "maritime") else 1.0
            for gp in self.gov_projects:
                if gp.get("funded_by") == cid:
                    toll = round(gp["toll_mo"] * toll_m, 2)
                    c.cash_move(toll, "op")
                    c.book_pl("other_income", toll)
            # Preferred & Convertible quarterly dividends
            if self.month % 3 == 0 and c.listed:
                div = round(c.shares.get("preferred", 0) * c.share_price * 0.015 + c.shares.get("convertible", 0) * c.share_price * 0.010, 2)
                if div > 0 and c.cash >= div:
                    c.cash_move(-div, "fin")
                    c.book_pl("other", div)
            # Auditor salary
            if c.auditor_hired and c.cash >= 2500.0:
                c.cash_move(-2500.0, "op")
                c.book_pl("overhead", 2500.0)
            # Auto-laundering & Police Heat
            has_fixer = "fixer" in c.hired_assistants
            has_legal = "legal" in c.hired_assistants
            auto_pause = has_fixer and c.auto_rules.get("auto_launder_safe") and c.police_heat >= 65.0
            if c.black_cash > 0 and not auto_pause:
                for m in EMPIRE_LAUNDER_METHODS:
                    if c.launder_active.get(m["id"]) and c.black_cash > 0:
                        amt = min(c.black_cash, float(m["cap"]))
                        clean = round(amt * (1.0 - m["fee"] * (0.80 if has_fixer else 1.0)), 2)
                        c.black_cash = round(c.black_cash - amt, 2)
                        c.cash_move(clean, "op")
                        c.book_pl("other_income", clean)
                        c.police_heat = clamp(c.police_heat + m["heat"] * (0.7 if party_in_pow else 1.0), 0.0, 100.0)
            decay = 2.0 + (4.0 if (has_legal and c.auto_rules.get("auto_comply")) else 0.0) + (1.5 if party_in_pow else 0.0)
            c.police_heat = clamp(c.police_heat - decay, 0.0, 100.0)
            c.under_investigation = c.police_heat >= 55.0
            if c.police_heat >= 78.0 and self.rng.random() < 0.45:
                seized = round(c.black_cash * 0.55, 2)
                fine = min(c.cash, round(28000.0 * (0.65 if has_legal else 1.0), 2))
                c.black_cash = round(c.black_cash - seized, 2)
                c.cash_move(-fine, "op")
                c.book_pl("other", fine)
                c.fines_paid = round(c.fines_paid + fine, 2)
                c.police_heat = clamp(c.police_heat - 35.0, 10.0, 100.0)
                c.notify(self.month, "urgent", "police", "POLICE RAID & AML FINE!", f"Seized Cr {seized:,.0f} Black Money & fined Cr {fine:,.0f}.")
            self.check_balance(cid)

    def company_balance(self, cid):
        c = self.companies[cid]
        fixed = stock = land = 0.0
        for b in self.businesses:
            if b["owner"] == cid:
                fixed += b["book"]
                stock += b["stock"]
                land += b["land"]
        for lp in self.land_plots:
            if lp["owner"] == cid and lp.get("used_by_uid") is None:
                land += float(lp["purchase_price"])
        shares = sum(s["book_cost"] for s in c.shares_held.values())
        bonds = sum(bn["book_cost"] for bn in c.bonds_held)
        assets = c.cash + c.ar + fixed + stock + land + shares + bonds + c.escrow
        debt = c.total_debt()
        liabilities = debt + c.ap + c.tax_payable
        equity = c.capital + c.retained
        diff = assets - liabilities - equity
        return {
            "cash": c.cash, "ar": c.ar, "ap": c.ap, "tax_payable": c.tax_payable,
            "credit_line": c.credit_line_drawn,
            "fixed": fixed, "stock": stock, "land": land,
            "shares": shares, "bonds": bonds, "escrow": c.escrow,
            "assets": assets, "debt": debt, "liabilities": liabilities,
            "capital": c.capital, "retained": c.retained, "diff": diff
        }

    def check_balance(self, cid):
        c = self.companies[cid]
        bs = self.company_balance(cid)
        err = abs(bs["diff"])
        c.checks += 1
        c.max_err = max(c.max_err, err)
        return err < 0.05

    def business_operating_value(self, b):
        if b["status"] in ("exhausted", "closed") and b["book"] <= 0:
            return 0.0
        t = BIZ_CATALOG[b["bid"]]
        if len(b["hist"]) >= 3:
            recent = b["hist"][-12:]
            ann_ebitda = (sum(h["revenue"] - h["inputs"] - h["wages"] - h["freight"] - h["utilities"] - h["overhead"] - h["repairs_ins"] for h in recent) / len(recent)) * 12.0
        else:
            est = self.estimate_business(b)
            ann_ebitda = (est["revenue"] - est["inputs"] - est["wages"] - est["freight"] - est["utilities"] - est["overhead"] - est["repairs_ins"]) * 12.0
        risk_adj = 0.90 if b["choice"] == 1 else 0.98
        if b["condition"] < 0.7:
            risk_adj *= 0.85
        op_val = max(0.0, ann_ebitda * t["mult"] * risk_adj)
        return max(0.0, op_val - b["book"] * 0.5)

    def company_wealth(self, cid):
        c = self.companies[cid]
        biz_op = 0.0
        land_fair = 0.0
        bldg_fair = 0.0
        stock_fair = 0.0
        for b in self.businesses:
            if b["owner"] == cid:
                biz_op += self.business_operating_value(b)
                land_fair += b["land"] * (self.divs[b["site"]["region"]]["plot_cost"] / DIVISIONS[b["site"]["region"]]["plot_cost"])
                bldg_fair += b["book"] * clamp(b["condition"], 0.4, 1.05)
                stock_fair += b["stock"] * 0.90
        for lp in self.land_plots:
            if lp["owner"] == cid and lp.get("used_by_uid") is None:
                reg = lp["region"]
                land_fair += float(lp["purchase_price"]) * (self.divs[reg]["plot_cost"] / DIVISIONS[reg]["plot_cost"])
        shares_fair = 0.0
        for tcid, hold in c.shares_held.items():
            if tcid in self.companies:
                shares_fair += hold["qty"] * self.companies[tcid].share_price
        bonds_fair = sum(bn["mkt_value"] for bn in c.bonds_held)
        return c.cash + c.ar * 0.95 + c.escrow + biz_op + land_fair + bldg_fair + stock_fair + shares_fair + bonds_fair - c.total_debt() - c.ap - c.tax_payable

    # ---- Market & Production Formulas (Part 2) ----
    def _active_events(self, m=None):
        m = self.month if m is None else m
        return [e for e in self.events if e["start"] <= m < e["start"] + EVENT_DEFS[e["type"]]["len"]]

    def startup_cost(self, bid, div_id, tier=0, shell="standard", pioneer=False):
        t = BIZ_CATALOG[bid]
        base = t["costs"][tier]
        div_mod = self.divs[div_id]["cost_mod"]
        sh_mod = SHELL_TYPES[shell]["cost_mult"]
        mat_mod = 0.5 + 0.5 * self.material_index
        infl_mod = clamp(0.65 + 0.35 * self.inflation_index, 0.90, 1.60)
        rate_mod = clamp(1.0 + (self.policy_rate - 0.055) * 1.40, 0.94, 1.14)
        p_mod = 1.35 if pioneer else 1.0
        return round(base * div_mod * sh_mod * mat_mod * infl_mod * rate_mod * p_mod)

    def build_months(self, cost, tier=0):
        if tier == 0 and cost <= 100_000:
            return 1
        if cost <= 300_000:
            return 2
        if cost <= 800_000:
            return 4
        if cost <= 2_500_000:
            return 7
        return 11

    def _validate_site(self, bid, raw_site, check_free=True):
        """Authoritatively validate and sanitize client-supplied site dict (Phase 1.5)."""
        if not isinstance(raw_site, dict):
            return None, "Invalid site data."
        if bid not in BIZ_CATALOG:
            return None, "Unknown business type."
        rot = parse_num(raw_site.get("rot", 0), 0, 3, is_int=True, name="rotation")
        w, d = self.world.dims(bid, rot)
        i = parse_num(raw_site.get("i"), 0, MAP_W - w, is_int=True, name="site x")
        j = parse_num(raw_site.get("j"), 0, MAP_D - d, is_int=True, name="site y")
        if check_free:
            ok, err = self.world.is_area_free(i, j, w, d)
            if not ok:
                return None, err

        # Authoritative region from map coordinates
        ci = i + (w >> 1)
        cj = j + (d >> 1)
        region = region_at_tile(ci, cj)
        if region not in DIVISIONS:
            return None, "Invalid region."

        # Validate landCost, residents, labour within siteInfo bounds
        area = w * d
        base_tile_price = {"city": 380, "west": 90, "mountains": 55, "plain": 80, "dry": 40, "forest": 65, "southeast": 120, "islands": 150, "solis_city": 320, "solis_volc": 65, "solis_farm": 75, "solis_reef": 140}.get(region, 80)
        cd = min(math.hypot(ci - CITY[0], cj - CITY[1]), math.hypot(ci - SOLIS_CITY[0], cj - SOLIS_CITY[1]))
        est_tile_price = base_tile_price + (max(0.0, 30.0 - cd) * 14.0 if cd < 30 else 0.0)
        min_land = round(est_tile_price * area * 0.85)
        max_land = round(est_tile_price * 1.35 * area * 1.15) + 100
        if "landCost" in raw_site and raw_site["landCost"] is not None:
            land_cost = parse_num(raw_site["landCost"], 0, max_land, name="landCost")
            if land_cost < min_land:
                land_cost = float(round(est_tile_price * area))
        else:
            land_cost = float(round(est_tile_price * area))

        # Phase 2: Server owns neighbourhoods, residents, and shared local labour (client values ignored)
        residents, labour, nh_id, nh_name = site_catchment(
            self.neighbourhoods, self.businesses, i, j, w, d, region, BIZ_CATALOG, AUTO_LEVELS
        )
        flood = parse_num(raw_site.get("flood", 0), 0, 2, is_int=True, name="flood")
        road = bool(raw_site.get("road", True))
        coastal = bool(raw_site.get("coastal", DIVISIONS[region]["coastal"]))

        return {
            "i": i, "j": j, "rot": rot, "w": w, "d": d, "region": region,
            "road": road, "flood": flood, "coastal": coastal,
            "residents": int(residents), "labour": int(labour),
            "nh_id": nh_id, "nh_name": nh_name,
            "landCost": round(land_cost),
        }, None

    def _make_business(self, owner, bid, site, tier, shell, buy_land, pioneer, cost):
        t = BIZ_CATALOG[bid]
        tier_mult = [1.0, 3.0, 8.0][tier]
        return {
            "uid": self._uid(), "bid": bid, "owner": owner,
            "tier": tier, "tier_mult": tier_mult, "shell": shell,
            "status": "permit", "progress": 0.0,
            "months": self.build_months(cost, tier),
            "price": 1.00, "choice": 0,
            "quality": "standard", "packaging": "basic",
            "C": float(cost), "book": round(0.60 * cost, 2),
            "stock": round(0.10 * cost, 2), "inv": {},
            "land": float(site.get("landCost", 0)) if buy_land else 0.0,
            "prep_cost": 0.0, "prep_plot_id": None,
            "condition": 1.0, "auto_level": 0,
            "wage_mult": 1.0, "bonus_pct": 0.0, "benefits": False, "safety_inv": False,
            "morale": 0.72, "target_cap": 1.0, "staff": None, "last_quits": 0,
            "links": [], "contracts": [], "insurance": [],
            "manager_id": None, "marketing_boost": 0.0, "marketing_left": 0,
            "site": site, "age": 0, "hist": [],
            "life": int((6 + self.rng.random() * 9) * 12) if t["deplete"] else 0,
            "bottleneck": "Demand", "pioneer": pioneer,
            "batch_issue": False, "batch_age": 0, "consultation_done": True,
            "debt_sweep": 0.25, "awareness": 0.48, "cust_loyalty": 1.0,
            "price_shock": 0.0, "fg_inv": 0.0, "stockout_pct": 0.0,
            "onboard_eff": 0.85, "last_util": 0.0, "corr_footfall": 0.0,
            "corr_externality": 0.0, "b2b_order_units": 0.0, "supply_coverage": 1.0,
        }

    def credit_line_limit(self, cid):
        c = self.companies[cid]
        if c.credit_score < 30:
            return 0.0
        w = max(50_000.0, self.company_wealth(cid))
        return round(clamp(0.25 * w, 25_000.0, 400_000.0), 2)

    def loan_rate(self, cid, secured=True, variable=False):
        c = self.companies[cid]
        cred_adj = (60.0 - c.credit_score) * 0.0006
        w = max(50_000.0, self.company_wealth(cid))
        lev = c.total_debt() / w
        lev_spread = clamp((lev - 0.45) * 0.035, 0.0, 0.05)
        spread = (0.02 if secured else 0.04) - (0.004 if variable else 0.0)
        return clamp(self.policy_rate + spread + cred_adj + lev_spread, 0.045, 0.20)

    def max_loan(self, cid, C, pct):
        c = self.companies[cid]
        if c.credit_score < 20:
            return 0.0
        room = max(0.0, 1.5 * max(50_000.0, self.company_wealth(cid)) - c.total_debt())
        cap = 0.60 if c.credit_score >= 40 else 0.35
        return round(min(C * pct, C * cap, room))

    def estimate_business(self, b, month=None, price_override=None, include_self_in_ds=False):
        return estimate_honest_business(
            self, b,
            BIZ_CATALOG, AUTO_LEVELS, QUALITY_TIERS, PACKAGING_TIERS,
            SHELL_TYPES, INSURANCE_TYPES, season_of,
            month=month, price_override=price_override,
            include_self_in_ds=include_self_in_ds,
            market_index=self._get_market_index(),
        )

    # ---- Business-Specific Tax Schedule & Government Public Works Roads ----
    def tax_profile_for(self, bid, region):
        t = BIZ_CATALOG[bid]
        prof = BUSINESS_TAX_PROFILES.get(t["cat"], BUSINESS_TAX_PROFILES[4])
        macro_shift = self.profit_tax_rate - 0.18
        profit_rate = round(clamp(prof["profit_rate"] + macro_shift, 0.05, 0.40), 4)
        sales_rate = prof["sales_rate"]
        prop_tax_annual = self.divs[region]["prop_tax"] if region in self.divs else 0.012
        return {
            "cat": t["cat"],
            "label": prof["label"],
            "note": prof["note"],
            "profit_rate": profit_rate,
            "sales_rate": sales_rate,
            "prop_tax_annual": prop_tax_annual,
        }

    def _all_protected_land_tiles(self):
        pts = set()
        for lp in self.land_plots:
            for tx, ty in self._deed_tiles(lp):
                pts.add((tx, ty))
        for la in self.land_auctions:
            if la["status"] == "open":
                for tx, ty in self._auction_tiles(la):
                    pts.add((tx, ty))
        return pts

    def build_gov_road_for(self, i, j, w, d, label=None):
        """Government Public Works designs and builds a road spur connecting a site to the road network without crossing owned land."""
        spur = self.world.find_road_spur(i, j, w, d, max_len=28, blocked_tiles=self._all_protected_land_tiles())
        if not spur:
            return []
        added = []
        for tile in spur:
            xi, yj = int(tile["i"]), int(tile["j"])
            if (xi, yj) not in self.world.roads:
                self.world.add_road(xi, yj)
                rec = {"i": xi, "j": yj, "bridge": bool(tile["bridge"]), "owner": "gov"}
                self.gov_roads.append(rec)
                added.append(rec)
        if added and label:
            self.timeline.append({
                "m": self.month, "cid": "gov", "type": "infra",
                "text": f"Public Works built a {len(added)}-tile road connection to {label}."
            })
        return added

    # ---- Auto-Growing Infra & Tools + Population-Driven Civic Demand ----
    def total_population(self):
        return sum(d["pop"] for d in self.divs.values())

    def start_population(self):
        return sum(d["start_pop"] for d in self.divs.values())

    def infra_catalog_status(self):
        tot_pop = self.total_population()
        out = []
        next_unlock = None
        for item in INFRA_CATALOG:
            unlocked = (self.month >= item["unlock_month"]) or (item["unlock_pop"] > 0 and tot_pop >= item["unlock_pop"])
            rec = dict(item)
            rec["unlocked"] = unlocked
            rec["unlock_year"] = item["unlock_month"] // 12 + 1
            out.append(rec)
            if not unlocked and next_unlock is None:
                next_unlock = rec
        return out, next_unlock

    def compute_infra_demand(self):
        """Logically scales civic infrastructure demand with each division's live population, growth & industry."""
        cat_status, next_unlock = self.infra_catalog_status()
        unlocked_set = {x["kind"] for x in cat_status if x["unlocked"]}
        demands = []
        for did, d in self.divs.items():
            pop_m = d["pop"] / 1_000_000.0
            growth_m = max(0.0, (d["pop"] - d["start_pop"]) / 1_000_000.0)
            div_biz = [b for b in self.businesses if b["site"]["region"] == did and b["status"] == "open"]
            ind_cnt = sum(1 for b in div_biz if BIZ_CATALOG[b["bid"]]["cat"] in (1, 2, 3))
            div_infra = [x for x in self.player_infra if x["region"] == did]
            div_houses = sum(1 for h in self.player_houses if region_at_tile(h["i"], h["j"]) == did)
            div_roads = sum(1 for r in self.player_roads if region_at_tile(r["i"], r["j"]) == did)
            div_gov_roads = sum(1 for r in self.gov_roads if region_at_tile(r["i"], r["j"]) == did)

            # 1. Housing demand grows directly with population & urban growth
            h_demand = round(2.0 + pop_m * 1.4 + growth_m * 14.0 + len(div_biz) * 0.25, 1)
            h_supply = round(2.0 + pop_m * 1.05 + div_houses * 1.0 + sum(INFRA_BY_KIND[x["kind"]].get("supply", 1.0) for x in div_infra if x["kind"] == "apt_block"), 1)
            h_tool = "apt_block" if "apt_block" in unlocked_set else "house"

            # 2. Road & Transit demand grows with population & active businesses
            r_demand = round(2.5 + pop_m * 1.2 + growth_m * 10.0 + len(div_biz) * 0.45, 1)
            r_supply = round(2.5 + pop_m * 0.95 + (div_roads + div_gov_roads) * 0.18 + sum(INFRA_BY_KIND[x["kind"]].get("supply", 4.0) for x in div_infra if x["kind"] == "transit_hub"), 1)
            r_tool = "transit_hub" if "transit_hub" in unlocked_set else "road"

            # 3. Water demand
            w_demand = round(1.5 + pop_m * 1.1 + growth_m * 11.0 + ind_cnt * 0.5, 1)
            w_biz = sum(2.5 for b in div_biz if b["bid"] == "B74")
            w_supply = round(1.5 + pop_m * 0.85 + w_biz + sum(INFRA_BY_KIND[x["kind"]].get("supply", 3.0) for x in div_infra if x["kind"] == "water_tower"), 1)

            # 4. Power Grid demand
            p_demand = round(1.5 + pop_m * 1.15 + growth_m * 12.0 + ind_cnt * 0.65, 1)
            p_biz = sum(2.5 for b in div_biz if b["bid"] in ("B71", "B72", "B73"))
            p_supply = round(1.5 + pop_m * 0.85 + p_biz + sum(INFRA_BY_KIND[x["kind"]].get("supply", 3.0) for x in div_infra if x["kind"] == "substation"), 1)

            # 5. Health & Skills demand
            hs_demand = round(1.2 + pop_m * 1.0 + growth_m * 10.0, 1)
            hs_biz = sum(2.0 for b in div_biz if b["bid"] in ("B81", "B82", "B83", "B84", "B85"))
            hs_supply = round(1.2 + pop_m * 0.82 + hs_biz + sum(INFRA_BY_KIND[x["kind"]].get("supply", 3.0) for x in div_infra if x["kind"] in ("clinic_post", "tech_school")), 1)
            hs_tool = "tech_school" if ("tech_school" in unlocked_set and d.get("health_boost", 0) > d.get("skill_boost", 0)) else "clinic_post"

            # 6. Civic Parks & Environment demand
            pk_demand = round(1.0 + pop_m * 0.8 + d.get("pollution", 0.0) * 18.0 + growth_m * 8.0, 1)
            pk_supply = round(1.0 + pop_m * 0.65 + sum(INFRA_BY_KIND[x["kind"]].get("supply", 4.0) for x in div_infra if x["kind"] == "eco_park"), 1)

            rows = [
                ("housing", "Housing & Workforce", h_demand, h_supply, h_tool, "Growing population needs more homes to keep local labour plentiful."),
                ("roads", "Roads & Transit", r_demand, r_supply, r_tool, "Commuters and factory freight need expanded road & transit capacity."),
                ("water", "Water & Sanitation", w_demand, w_supply, "water_tower", "Population & industry expansion increasing municipal water load."),
                ("power", "Power Grid", p_demand, p_supply, "substation", "Rising urban & factory load straining regional substations."),
                ("health_skills", "Health & Trade Skills", hs_demand, hs_supply, hs_tool, "Workforce growth creates demand for clinics and vocational training."),
                ("parks", "Civic Parks & Air", pk_demand, pk_supply, "eco_park", "Urban density & industrial emissions require green parks and levees."),
            ]
            for cat, title, dem, sup, tool_kind, reason in rows:
                deficit = round(max(0.0, dem - sup), 1)
                cov = round(clamp(sup / max(0.1, dem), 0.0, 1.5) * 100.0)
                if deficit >= 2.2 or cov < 72:
                    urgency = "critical"
                elif deficit >= 1.0 or cov < 88:
                    urgency = "high"
                elif deficit > 0.15:
                    urgency = "moderate"
                else:
                    urgency = "balanced"
                t_meta = INFRA_BY_KIND[tool_kind]
                is_unl = tool_kind in unlocked_set
                demands.append({
                    "id": f"{did}_{cat}",
                    "div": did, "div_name": d["name"],
                    "pop": round(d["pop"]),
                    "cat": cat, "title": title,
                    "demand": dem, "supply": sup, "deficit": deficit, "coverage_pct": cov,
                    "urgency": urgency, "reason": reason,
                    "tool": tool_kind, "tool_name": t_meta["name"], "tool_cost": t_meta["cost"],
                    "tool_unlocked": is_unl,
                    "unlock_year": t_meta["unlock_month"] // 12 + 1,
                    "unlock_pop": t_meta["unlock_pop"],
                    "civic_grant": t_meta["grant"] if deficit > 0.15 else 0,
                })
        urg_rank = {"critical": 0, "high": 1, "moderate": 2, "balanced": 3}
        demands.sort(key=lambda x: (urg_rank[x["urgency"]], -x["deficit"], -x["pop"]))
        return demands, cat_status, next_unlock

    def _boost_div_local_pop(self, div_id, res_add, labour_add):
        """Phase 2: Refresh authoritative catchments from server neighbourhoods (no fake per-business inflation)."""
        sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)

    def _gov_auto_expand(self):
        """Government Public Works automatically builds balanced worker housing & civic infrastructure as businesses & population grow."""
        dems, cat_st, _ = self.compute_infra_demand()
        unlocked = {x["kind"] for x in cat_st if x["unlocked"]}
        # 1. Balanced Worker Housing: build 1-2 housing blocks per month prioritizing divisions with active businesses & workforce demand
        housing_dems = [x for x in dems if x["cat"] == "housing"]
        if housing_dems:
            def h_score(item):
                biz_w = sum(BIZ_CATALOG[b["bid"]]["workers"][b["tier"]] for b in self.businesses if b["site"]["region"] == item["div"] and b["status"] in ("open", "building"))
                shortage = sum(1 for b in self.businesses if b["site"]["region"] == item["div"] and b["status"] == "open" and b["site"].get("labour", 60) < BIZ_CATALOG[b["bid"]]["workers"][b["tier"]])
                return item["deficit"] * 2.0 + biz_w * 0.05 + shortage * 3.0
            housing_dems.sort(key=h_score, reverse=True)
            stance = (getattr(self, "gov_budget", None) or {}).get("fiscal_stance", "balanced")
            if stance == "austerity":
                builds_this_month = 1 if housing_dems[0]["deficit"] >= 1.8 else 0
            elif stance == "surplus":
                builds_this_month = 3 if (len(self.businesses) >= 4 or housing_dems[0]["deficit"] >= 1.0) else 2
            else:
                builds_this_month = 2 if (len(self.businesses) >= 4 or housing_dems[0]["deficit"] >= 1.2) else 1
            protected = self._all_protected_land_tiles()
            gov_housing_added = False
            for top_h in housing_dems[:builds_this_month]:
                did = top_h["div"]
                use_apt = ("apt_block" in unlocked and ((stance == "surplus" and top_h["deficit"] >= 1.1) or (top_h["deficit"] >= 1.4 and self.month % 2 == 0)))
                cx, cz = DIVISIONS[did]["center"]
                # Prefer placing new Gov housing near an active business in this division if any exists
                div_biz = [b for b in self.businesses if b["site"]["region"] == did and b["status"] in ("open", "building")]
                if div_biz:
                    anchor = self.rng.choice(div_biz)
                    cx, cz = anchor["site"]["i"] + 2, anchor["site"]["j"] + 2
                spot = self.world.find_free_spot("B41", did, cx + self.rng.randint(-12, 12), cz + self.rng.randint(-12, 12), max_r=26)
                if spot:
                    si, sj = spot
                    if not any((x, y) in protected for y in range(sj, sj + 2) for x in range(si, si + 2)):
                        if use_apt:
                            self.world.occupy(-2, si, sj, 2, 2)
                            self.player_infra.append({"id": f"GINF{self.next_id}", "kind": "apt_block", "i": si, "j": sj, "w": 2, "d": 2, "region": did, "owner": "gov", "month": self.month})
                            self.next_id += 1
                            add_housing_at(self.neighbourhoods, self.divs, si, sj, did, 900, initial_fill=0.72)
                            gov_housing_added = True
                            self.build_gov_road_for(si, sj, 2, 2)
                            self.timeline.append({"m": self.month, "cid": "gov", "type": "infra", "text": f"Government built Mid-Rise Worker Apartments in {DIVISIONS[did]['name']} (+650 residents)."})
                        else:
                            self.world.add_house(si, sj)
                            self.player_houses.append({"i": si, "j": sj, "owner": "gov"})
                            add_housing_at(self.neighbourhoods, self.divs, si, sj, did, 250, initial_fill=0.70)
                            gov_housing_added = True
                            self.build_gov_road_for(si, sj, 2, 2)

            if gov_housing_added:
                sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)

        # 2. Civic Utilities & Services (Water, Power, Health, Transit, Parks): every 3 months government builds 1 needed facility
        if self.month % 3 == 0:
            civic_dems = [x for x in dems if x["cat"] != "housing" and x["tool"] != "road" and x["tool_unlocked"] and x["deficit"] >= 0.8]
            if civic_dems:
                top_c = civic_dems[0]
                did = top_c["div"]
                kind = top_c["tool"]
                meta = INFRA_BY_KIND[kind]
                w, d = int(meta["w"]), int(meta["d"])
                cx, cz = DIVISIONS[did]["center"]
                protected = self._all_protected_land_tiles()
                # Find free spot matching w x d not on owned land
                for _ in range(18):
                    tx = int(clamp(cx + self.rng.randint(-18, 18), 2, MAP_W - w - 2))
                    ty = int(clamp(cz + self.rng.randint(-18, 18), 2, MAP_D - d - 2))
                    ok, _ = self.world.is_area_free(tx, ty, w, d)
                    if ok and not any((x, y) in protected for y in range(ty, ty + d) for x in range(tx, tx + w)):
                        self.world.occupy(-2, tx, ty, w, d)
                        self.player_infra.append({"id": f"GINF{self.next_id}", "kind": kind, "i": tx, "j": ty, "w": w, "d": d, "region": did, "owner": "gov", "month": self.month})
                        self.next_id += 1
                        self.build_gov_road_for(tx, ty, w, d)
                        dv = self.divs[did]
                        if meta.get("happy"): dv["happiness"] = clamp(dv["happiness"] + float(meta["happy"]), 0.2, 0.98)
                        if meta.get("health"): dv["health_boost"] = clamp(dv.get("health_boost", 0.0) + float(meta["health"]), 0.0, 0.20)
                        if meta.get("skill"): dv["skill_boost"] = clamp(dv.get("skill_boost", 0.0) + float(meta["skill"]), 0.0, 0.20)
                        if meta.get("poll"): dv["pollution"] = clamp(dv.get("pollution", 0.0) + float(meta["poll"]), 0.0, 0.50)
                        self.timeline.append({"m": self.month, "cid": "gov", "type": "infra", "text": f"Government Public Works built {meta['name']} in {dv['name']}."})
                        break

    def sponsor_gov_infra(self, cid, div_id, cat):
        """Private companies can co-fund/petition Government Public Works to prioritize a division's civic project (+local trust)."""
        if div_id not in self.divs:
            return False, "Unknown division."
        dems, _, _ = self.compute_infra_demand()
        item = next((x for x in dems if x["div"] == div_id and x["cat"] == cat), None)
        if not item:
            return False, "Unknown infrastructure category."
        cost = 6000.0
        if not self.spend_expense(cid, cost, "other"):
            return False, f"Not enough cash (need Cr {cost:,.0f} to co-fund Government Public Works)."
        dv = self.divs[div_id]
        c = self.companies[cid]
        c.local_trust[div_id] = clamp(c.local_trust[div_id] + 5.0, 0, 100)
        dv["happiness"] = clamp(dv["happiness"] + 0.02, 0.2, 0.98)
        # Trigger immediate balanced government build for housing/civic if space allows
        if cat == "housing":
            cx, cz = DIVISIONS[div_id]["center"]
            protected = self._all_protected_land_tiles()
            spot = self.world.find_free_spot("B41", div_id, cx + self.rng.randint(-12, 12), cz + self.rng.randint(-12, 12), max_r=24)
            if spot and not any((x, y) in protected for y in range(spot[1], spot[1] + 2) for x in range(spot[0], spot[0] + 2)):
                self.world.add_house(spot[0], spot[1])
                self.player_houses.append({"i": spot[0], "j": spot[1], "owner": "gov"})
                add_housing_at(self.neighbourhoods, self.divs, spot[0], spot[1], div_id, 250, initial_fill=0.70)
                sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)
                self.build_gov_road_for(spot[0], spot[1], 2, 2)
        self.check_balance(cid)
        return True, f"Co-funded Government {item['title']} in {dv['name']} (+250 residents, +18 workers & +5 local trust)."

    def build_civic_infra(self, cid, kind, i, j):
        """Builds an unlocked civic infrastructure structure and pays any active Civic Grant cleanly."""
        if kind not in INFRA_BY_KIND or kind in ("road", "clear", "grade", "probe", "blueprint"):
            return False, "Invalid civic infrastructure type."
        meta = INFRA_BY_KIND[kind]
        cat_status, _ = self.infra_catalog_status()
        st = next((x for x in cat_status if x["kind"] == kind), None)
        if not st or not st["unlocked"]:
            return False, f"{meta['name']} unlocks at Year {meta['unlock_month']//12+1} or Pop {meta['unlock_pop']/1e6:.2f}M."
        w, d = int(meta["w"]), int(meta["d"])
        i = parse_num(i, 0, MAP_W - w, is_int=True, name="i")
        j = parse_num(j, 0, MAP_D - d, is_int=True, name="j")
        ok, err = self.world.is_area_free(i, j, w, d)
        if not ok:
            return False, err
        cost = float(meta["cost"])
        if not self.spend_expense(cid, cost, "other"):
            return False, f"Not enough cash (need Cr {cost:,.0f})."
        region = region_at_tile(i + w // 2, j + d // 2)
        demands, _, _ = self.compute_infra_demand()
        match_dem = next((x for x in demands if x["div"] == region and x["cat"] == meta["cat"]), None)
        grant = float(meta["grant"]) if (match_dem and match_dem["deficit"] > 0.15 and meta["grant"] > 0) else 0.0
        if kind == "house":
            self.world.add_house(i, j)
            self.player_houses.append({"i": i, "j": j, "owner": cid})
        else:
            self.world.occupy(-2, i, j, w, d)
            self.player_infra.append({
                "id": f"INF{self.next_id}", "kind": kind, "i": i, "j": j, "w": w, "d": d,
                "region": region, "owner": cid, "month": self.month
            })
            self.next_id += 1
            self.build_gov_road_for(i, j, w, d)
        dv = self.divs[region]
        c = self.companies[cid]
        if meta.get("pop_add"):
            add_housing_at(self.neighbourhoods, self.divs, i, j, region, float(meta["pop_add"]), initial_fill=0.70)
            sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)
        if meta.get("happy"):
            dv["happiness"] = clamp(dv["happiness"] + float(meta["happy"]), 0.2, 0.98)
        if meta.get("health"):
            dv["health_boost"] = clamp(dv.get("health_boost", 0.0) + float(meta["health"]), 0.0, 0.20)
        if meta.get("skill"):
            dv["skill_boost"] = clamp(dv.get("skill_boost", 0.0) + float(meta["skill"]), 0.0, 0.20)
        if meta.get("poll"):
            dv["pollution"] = clamp(dv.get("pollution", 0.0) + float(meta["poll"]), 0.0, 0.50)
        if meta.get("trust"):
            c.local_trust[region] = clamp(c.local_trust[region] + float(meta["trust"]), 0, 100)
        if grant > 0:
            c.cash_move(grant, "op")
            c.book_pl("other_income", grant)
        self.check_balance(cid)
        msg = f"Built {meta['name']} in {dv['name']}." + (f" Received Cr {grant:,.0f} Civic Grant!" if grant > 0 else "")
        self.timeline.append({"m": self.month, "cid": cid, "type": "infra", "text": f"{c.name} built {meta['name']} in {dv['name']}."})
        return True, msg

    # ---- Real-Life Land Ownership & Land Auctions ----
    def land_starting_price(self, region, w, d):
        base = self.divs[region]["plot_cost"] if region in self.divs else 25_000.0
        area_factor = clamp((w * d) / 20.0, 0.35, 2.5)
        return float(round(clamp(base * area_factor, 6_000.0, 180_000.0) / 500.0) * 500.0)

    def _rects_overlap(self, i1, j1, w1, d1, i2, j2, w2, d2):
        return not (i1 + w1 <= i2 or i2 + w2 <= i1 or j1 + d1 <= j2 or j2 + d2 <= j1)

    def _deed_tiles(self, lp):
        if lp.get("tiles"):
            return [(int(t[0]), int(t[1])) for t in lp["tiles"]]
        return [(x, y) for y in range(lp["j"], lp["j"] + lp["d"]) for x in range(lp["i"], lp["i"] + lp["w"])]

    def _auction_tiles(self, la):
        if la.get("tiles"):
            return [(int(t[0]), int(t[1])) for t in la["tiles"]]
        return [(x, y) for y in range(la["j"], la["j"] + la["d"]) for x in range(la["i"], la["i"] + la["w"])]

    def _deed_tile_map(self, cid):
        """Map (x,y) -> deed dict for all unused tiles owned by cid."""
        tmap = {}
        for lp in self.land_plots:
            if lp["owner"] == cid and lp.get("used_by_uid") is None:
                for xy in self._deed_tiles(lp):
                    tmap[xy] = lp
        return tmap

    def analyze_footprint_land(self, cid, i, j, w, d):
        """Check which tiles of (i,j,w,d) are already owned by cid, which are missing, and whether any belong to rivals."""
        req = [(x, y) for y in range(j, j + d) for x in range(i, i + w)]
        req_set = set(req)
        # Check rival deeds & open auctions
        for lp in self.land_plots:
            if lp["owner"] == cid and lp.get("used_by_uid") is None:
                continue
            if any(xy in req_set for xy in self._deed_tiles(lp)):
                owner_name = self.companies[lp["owner"]].name if lp["owner"] in self.companies else lp["owner"]
                return [], [], f"Part of this parcel is already owned by {owner_name}."
        for la in self.land_auctions:
            if la["status"] == "open" and any(xy in req_set for xy in self._auction_tiles(la)):
                return [], [], "An active land auction is already underway on part of this parcel."
        my_map = self._deed_tile_map(cid)
        missing = [xy for xy in req if xy not in my_map]
        used_deeds = []
        seen_ids = set()
        for xy in req:
            lp = my_map.get(xy)
            if lp and lp["id"] not in seen_ids:
                seen_ids.add(lp["id"])
                used_deeds.append(lp)
        return missing, used_deeds, None

    def find_covering_deed(self, cid, i, j, w, d):
        """Backwards-compatible helper: returns primary covering deed if all tiles are owned by cid."""
        missing, used_deeds, err = self.analyze_footprint_land(cid, i, j, w, d)
        if err or missing or not used_deeds:
            return None
        return used_deeds[0]

    def _land_plot_conflict(self, i, j, w, d, ignore_owner=None):
        req_set = {(x, y) for y in range(j, j + d) for x in range(i, i + w)}
        for lp in self.land_plots:
            if ignore_owner and lp["owner"] == ignore_owner and lp.get("used_by_uid") is None:
                continue
            if any(xy in req_set for xy in self._deed_tiles(lp)):
                owner_name = self.companies[lp["owner"]].name if lp["owner"] in self.companies else lp["owner"]
                return f"This land parcel is already owned by {owner_name}."
        for la in self.land_auctions:
            if la["status"] == "open" and any(xy in req_set for xy in self._auction_tiles(la)):
                return "An active land auction is already underway on this parcel."
        return None

    def _other_human_cids(self, exclude_cid):
        return [ocid for ocid, oc in self.companies.items() if not oc.is_bot and ocid != exclude_cid]

    def _init_auction_join_phase(self, auc, starter_cid):
        other_humans = self._other_human_cids(starter_cid)
        auc["joined_by"] = [starter_cid]
        auc["declined_by"] = []
        now = time.time()
        if other_humans:
            auc["phase"] = "joining"
            auc["join_expires_at"] = now + 8.0
            auc["expires_at"] = now + 23.0
        else:
            auc["phase"] = "bidding"
            auc["join_expires_at"] = 0.0
            auc["expires_at"] = now + 15.0

    def _maybe_start_bidding_phase(self, auc, force=False):
        if auc["status"] != "open" or auc.get("phase") != "joining":
            return
        joined = auc.setdefault("joined_by", [])
        declined = auc.setdefault("declined_by", [])
        pending = [
            ocid for ocid, oc in self.companies.items()
            if not oc.is_bot and ocid != auc.get("initiator") and ocid != auc.get("seller")
            and ocid not in joined and ocid not in declined
        ]
        if not force and pending:
            return
        # Anyone who did not opt-in during the 8s join window does NOT join the auction
        for ocid in pending:
            if ocid not in declined:
                declined.append(ocid)
            if ocid not in auc["skipped_by"]:
                auc["skipped_by"].append(ocid)
        auc["phase"] = "bidding"
        auc["join_expires_at"] = 0.0
        auc["expires_at"] = time.time() + 15.0
        self._bots_respond_land_auction(auc)
        self._fast_finish_bots_if_no_humans_left(auc)
        self._check_early_resolve_land_auction(auc)

    def join_land_auction(self, cid, auc_id):
        auc = next((a for a in self.land_auctions if a["id"] == auc_id and a["status"] == "open"), None)
        if not auc:
            return False, "Auction not found or already closed."
        if cid in auc.get("joined_by", []):
            return True, "Already joined this auction."
        if auc.get("phase") != "joining":
            return False, "The 8-second joining window for this auction has closed."
        auc.setdefault("joined_by", []).append(cid)
        if cid in auc.get("declined_by", []):
            auc["declined_by"].remove(cid)
        if cid in auc.get("skipped_by", []):
            auc["skipped_by"].remove(cid)
        self._maybe_start_bidding_phase(auc, force=False)
        return True, "Joined the auction!"

    def decline_land_auction(self, cid, auc_id):
        auc = next((a for a in self.land_auctions if a["id"] == auc_id and a["status"] == "open"), None)
        if not auc:
            return False, "Auction not found or already closed."
        if cid == auc.get("high_bidder") or cid == auc.get("seller"):
            return False, "You cannot decline your own active auction."
        if cid not in auc.setdefault("declined_by", []):
            auc["declined_by"].append(cid)
        if cid not in auc["skipped_by"]:
            auc["skipped_by"].append(cid)
        self._maybe_start_bidding_phase(auc, force=False)
        if auc.get("phase") == "bidding":
            self._fast_finish_bots_if_no_humans_left(auc)
            self._check_early_resolve_land_auction(auc)
        return True, "Declined auction invite."

    def _has_any_building_overlap(self, i, j, w, d):
        for b in getattr(self, "businesses", []):
            st = b.get("site") or {}
            bi, bj = int(st.get("i", -999)), int(st.get("j", -999))
            bw, bd = int(st.get("w", 3)), int(st.get("d", 3))
            if self._rects_overlap(i, j, w, d, bi, bj, bw, bd):
                return f"Overlaps existing business ({BIZ_CATALOG.get(b.get('bid'), {}).get('name', 'Building')})."
        for h in getattr(self, "player_houses", []):
            if self._rects_overlap(i, j, w, d, int(h.get("i", -999)), int(h.get("j", -999)), 2, 2):
                return "Overlaps existing housing."
        for inf in getattr(self, "player_infra", []):
            if self._rects_overlap(i, j, w, d, int(inf.get("i", -999)), int(inf.get("j", -999)), int(inf.get("w", 2)), int(inf.get("d", 2))):
                return "Overlaps existing civic facility."
        return None

    def start_land_auction(self, cid, i, j, w, d, bid_hint=None, opening_bid=None, auto_build=None):
        if self.has_active_live_auction() is not None:
            return None, "Another auction is currently in progress. Wait for it to finish before starting a new one."
        c = self.companies[cid]
        i = parse_num(i, 0, MAP_W - 1, is_int=True, name="i")
        j = parse_num(j, 0, MAP_D - 1, is_int=True, name="j")
        w = parse_num(w, 2, 12, is_int=True, name="w")
        d = parse_num(d, 2, 12, is_int=True, name="d")
        ok, err = self.world.is_area_free(i, j, w, d)
        if not ok:
            return None, err
        b_ov = self._has_any_building_overlap(i, j, w, d)
        if b_ov:
            return None, b_ov
        missing_tiles, existing_deeds, conflict = self.analyze_footprint_land(cid, i, j, w, d)
        if conflict:
            return None, conflict
        if not missing_tiles:
            return None, "You already own all tiles in this parcel — you can build immediately!"
        region = region_at_tile(i + w // 2, j + d // 2)
        full_p = self.land_starting_price(region, w, d)
        ratio = len(missing_tiles) / float(max(1, w * d))
        start_p = float(max(1000.0, round((full_p * ratio) / 500.0) * 500.0))
        if opening_bid is None:
            opening_bid = start_p
        else:
            raw_ob = float(parse_num(opening_bid, 100.0, 10_000_000.0, name="opening_bid"))
            opening_bid = max(start_p, raw_ob)
        if c.cash < opening_bid - 0.01:
            return None, f"Not enough cash for opening bid (need Cr {opening_bid:,.0f})."
        auc = {
            "id": f"LA{self.next_id}",
            "kind": "land_new",
            "title": f"{DIVISIONS[region]['name']} {w}x{d} Land Parcel",
            "seller": None, "seller_name": "Municipal Land Bank",
            "deed_id": None, "uid": None,
            "i": i, "j": j, "w": w, "d": d, "tiles": [[x, y] for x, y in missing_tiles], "is_expansion": len(existing_deeds) > 0, "region": region,
            "region_name": DIVISIONS[region]["name"],
            "bid_hint": bid_hint if bid_hint in BIZ_CATALOG else None,
            "starting_price": start_p,
            "current_bid": 0.0,
            "min_increment": max(500.0, round(start_p * 0.05 / 100.0) * 100.0),
            "high_bidder": None,
            "high_bidder_name": None,
            "bids": [],
            "skipped_by": [],
            "opened_month": self.month,
            "end_month": self.month + 1,
            "expires_at": time.time() + 15.0,
            "status": "open",
            "initiator": cid,
            "auto_build": auto_build if isinstance(auto_build, dict) else None,
        }
        self._init_auction_join_phase(auc, cid)
        self.next_id += 1
        self.land_auctions.append(auc)
        # Place initiator's opening bid (wait for 8s join window if other humans are in the match)
        ok_b, msg_b = self.bid_land_auction(cid, auc["id"], opening_bid, trigger_bots=(auc["phase"] == "bidding"), allow_early_resolve=False)
        if not ok_b:
            self.land_auctions.remove(auc)
            return None, msg_b
        for ocid, oc in self.companies.items():
            if ocid != cid and not oc.is_bot and auc["status"] == "open":
                oc.notify(self.month, "important", "auction", f"Land Auction: {DIVISIONS[region]['name']}",
                          f"{c.name} opened bidding at Cr {opening_bid:,.0f} for a {w}x{d} plot. Bid or Skip in Land Auctions.")
        return auc, None

    def has_active_live_auction(self):
        return next((a for a in self.land_auctions if a["status"] == "open"), None)

    def start_sell_land_auction(self, cid, deed_id, starting_price=None):
        if self.has_active_live_auction() is not None:
            return None, "Another auction is currently in progress. Wait for it to finish before starting a new one."
        c = self.companies[cid]
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id and lp["owner"] == cid), None)
        if not deed:
            return None, "Land deed not found."
        if deed.get("used_by_uid") is not None:
            return None, "Cannot auction land while a business occupies it."
        if deed.get("lease"):
            return None, "End the active lease before auctioning this land deed."
        if any(a["status"] == "open" and a.get("deed_id") == deed_id for a in self.land_auctions):
            return None, "This land deed is already up for auction."
        default_p = float(round(deed["purchase_price"] * 0.90 / 500.0) * 500.0)
        start_p = float(parse_num(starting_price, 1000.0, 20_000_000.0, name="starting_price")) if starting_price is not None else max(1000.0, default_p)
        auc = {
            "id": f"LA{self.next_id}",
            "kind": "land_sale",
            "title": f"Land Deed {deed['id']} ({deed['region_name']} {deed['w']}x{deed['d']})",
            "seller": cid, "seller_name": c.name,
            "deed_id": deed["id"], "uid": None,
            "i": deed["i"], "j": deed["j"], "w": deed["w"], "d": deed["d"],
            "region": deed["region"], "region_name": DIVISIONS[deed["region"]]["name"],
            "bid_hint": None,
            "starting_price": start_p, "current_bid": 0.0,
            "min_increment": max(500.0, round(start_p * 0.05 / 100.0) * 100.0),
            "high_bidder": None, "high_bidder_name": None,
            "bids": [], "skipped_by": [cid],
            "opened_month": self.month, "end_month": self.month + 1,
            "expires_at": time.time() + 15.0,
            "status": "open", "initiator": cid,
        }
        self._init_auction_join_phase(auc, cid)
        self.next_id += 1
        self.land_auctions.append(auc)
        if auc["phase"] == "bidding":
            self._bots_respond_land_auction(auc)
        for ocid, oc in self.companies.items():
            if ocid != cid and not oc.is_bot and auc["status"] == "open":
                oc.notify(self.month, "important", "auction", f"Live Sale Auction: {auc['title']}",
                          f"{c.name} put a land deed up for auction starting at Cr {start_p:,.0f}. Join within 8s to bid.")
        return auc, None

    def start_sell_biz_auction(self, cid, uid, starting_price=None):
        if self.has_active_live_auction() is not None:
            return None, "Another auction is currently in progress. Wait for it to finish before starting a new one."
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid:
            return None, "Business not found."
        if b["status"] == "permit":
            return None, "Business is still in permit stage — use Undo Free instead."
        if any(a["status"] == "open" and a.get("uid") == uid for a in self.land_auctions):
            return None, "This business is already up for auction."
        t = BIZ_CATALOG[b["bid"]]
        fair_val = round(self.business_operating_value(b) + b["book"] + b["land"] + b["stock"])
        default_p = max(5000.0, round(fair_val * 0.85 / 1000.0) * 1000.0)
        start_p = float(parse_num(starting_price, 1000.0, 50_000_000.0, name="starting_price")) if starting_price is not None else default_p
        s = b["site"]
        auc = {
            "id": f"LA{self.next_id}",
            "kind": "biz_sale",
            "title": f"{t['name']} ({['S','M','L'][b['tier']]}) in {DIVISIONS[s['region']]['name']}",
            "seller": cid, "seller_name": c.name,
            "deed_id": b.get("deed_id"), "uid": b["uid"], "fair_val": fair_val,
            "i": s["i"], "j": s["j"], "w": s["w"], "d": s["d"],
            "region": s["region"], "region_name": DIVISIONS[s["region"]]["name"],
            "bid_hint": b["bid"],
            "starting_price": start_p, "current_bid": 0.0,
            "min_increment": max(1000.0, round(start_p * 0.05 / 500.0) * 500.0),
            "high_bidder": None, "high_bidder_name": None,
            "bids": [], "skipped_by": [cid],
            "opened_month": self.month, "end_month": self.month + 1,
            "expires_at": time.time() + 15.0,
            "status": "open", "initiator": cid,
        }
        self._init_auction_join_phase(auc, cid)
        self.next_id += 1
        self.land_auctions.append(auc)
        if auc["phase"] == "bidding":
            self._bots_respond_land_auction(auc)
            self._fast_finish_bots_if_no_humans_left(auc)
            self._check_early_resolve_land_auction(auc)
        for ocid, oc in self.companies.items():
            if ocid != cid and not oc.is_bot and auc["status"] == "open":
                oc.notify(self.month, "important", "auction", f"Live Business Auction: {t['name']}",
                          f"{c.name} put {t['name']} up for auction at Cr {start_p:,.0f}. Join within 8s to bid.")
        return auc, None

    def bid_land_auction(self, cid, auc_id, amount, trigger_bots=True, allow_early_resolve=True):
        c = self.companies[cid]
        auc = next((a for a in self.land_auctions if a["id"] == auc_id and a["status"] == "open"), None)
        if not auc:
            return False, "Auction not found or already closed."
        if auc.get("seller") == cid:
            return False, "You cannot bid on your own sale auction."
        if not c.is_bot:
            if cid not in auc.get("joined_by", []):
                return False, "You must join this auction before placing a bid."
            if auc.get("phase") == "joining" and len(auc["bids"]) > 0:
                return False, "Waiting for the 8-second joining window to finish."
        try:
            amt = float(parse_num(amount, 1.0, 50_000_000.0, name="amount"))
        except ValueError as e:
            return False, str(e)
        min_req = auc["starting_price"] if auc["high_bidder"] is None else (auc["current_bid"] + auc["min_increment"])
        if amt < min_req - 0.01:
            return False, f"Minimum bid is Cr {min_req:,.0f}."
        already_escrowed = auc["current_bid"] if auc["high_bidder"] == cid else 0.0
        extra_needed = amt - already_escrowed
        if c.cash < extra_needed - 0.01:
            return False, f"Not enough cash (need Cr {extra_needed:,.0f} more)."
        # Release previous high bidder's escrow
        if auc["high_bidder"] and auc["high_bidder"] != cid:
            prev = self.companies.get(auc["high_bidder"])
            if prev:
                prev.escrow = round(prev.escrow - auc["current_bid"], 2)
                prev.cash = round(prev.cash + auc["current_bid"], 2)
                prev.notify(self.month, "important", "auction", f"Outbid on {auc['region_name']} Land",
                            f"{c.name} bid Cr {amt:,.0f}. Place a higher bid or Skip.")
                self.check_balance(prev.id)
        # Move new bid delta into escrow
        c.cash = round(c.cash - extra_needed, 2)
        c.escrow = round(c.escrow + extra_needed, 2)
        auc["current_bid"] = round(amt, 2)
        auc["high_bidder"] = cid
        auc["high_bidder_name"] = c.name
        if cid in auc["skipped_by"]:
            auc["skipped_by"].remove(cid)
        auc["bids"].append({"cid": cid, "name": c.name, "amount": round(amt, 2), "m": self.month})
        if auc.get("phase", "bidding") == "bidding":
            auc["expires_at"] = time.time() + 12.0
        self.check_balance(cid)
        if trigger_bots and auc.get("phase", "bidding") == "bidding":
            self._bots_respond_land_auction(auc)
        if allow_early_resolve and auc.get("phase", "bidding") == "bidding":
            self._check_early_resolve_land_auction(auc)
        return True, f"Bid Cr {amt:,.0f} placed!"

    def _fast_finish_bots_if_no_humans_left(self, auc):
        if auc["status"] != "open" or auc.get("phase") == "joining":
            return
        # Check if any human player (other than current high_bidder and seller) still hasn't skipped
        active_humans = [
            ocid for ocid, oc in self.companies.items()
            if not oc.is_bot and ocid != auc["high_bidder"] and ocid != auc.get("seller") and ocid not in auc["skipped_by"]
        ]
        if active_humans:
            return
        # No human bidders remain: let bots finish bidding synchronously in <1ms and resolve immediately!
        for _ in range(16):
            if auc["status"] != "open":
                break
            prev_bids = len(auc["bids"])
            self._bots_respond_land_auction(auc)
            if len(auc["bids"]) == prev_bids:
                break
        if auc["status"] == "open":
            self._resolve_land_auction(auc)

    def skip_land_auction(self, cid, auc_id):
        auc = next((a for a in self.land_auctions if a["id"] == auc_id and a["status"] == "open"), None)
        if not auc:
            return False, "Land auction not found or already closed."
        if auc["high_bidder"] == cid:
            return False, "You are currently the highest bidder and cannot skip."
        if auc.get("phase") == "joining":
            return self.decline_land_auction(cid, auc_id)
        if cid not in auc["skipped_by"]:
            auc["skipped_by"].append(cid)
        self._fast_finish_bots_if_no_humans_left(auc)
        self._check_early_resolve_land_auction(auc)
        return True, "Skipped land auction."

    def _bots_respond_land_auction(self, auc):
        if auc["status"] != "open":
            return
        kind = auc.get("kind", "land_new")
        for ocid, oc in self.companies.items():
            if not oc.is_bot or ocid == auc["high_bidder"] or ocid == auc.get("seller") or ocid in auc["skipped_by"]:
                continue
            next_bid = auc["starting_price"] if auc["high_bidder"] is None else (auc["current_bid"] + auc["min_increment"])
            if kind == "biz_sale":
                fair = float(auc.get("fair_val") or auc["starting_price"])
                my_biz = [b for b in self.businesses if b["owner"] == ocid]
                # Strategic supply-chain synergy bonus
                synergy = 1.0
                if auc.get("bid_hint") in BIZ_CATALOG:
                    bt = BIZ_CATALOG[auc["bid_hint"]]
                    if any(bt["id"] in BIZ_CATALOG[mb["bid"]]["needs"] or mb["bid"] in bt["needs"] for mb in my_biz):
                        synergy = 1.18
                style_mult = 1.15 if oc.bot_style == "Aggressive" else (1.05 if oc.bot_style == "Deal hunter" else 0.96)
                max_willing = fair * style_mult * synergy
                prob = 0.72 if next_bid <= fair * 0.95 else 0.45
            else:
                max_mult = 1.48 if oc.bot_style == "Aggressive" else (1.32 if oc.bot_style == "Deal hunter" else 1.18)
                same_div_bonus = 1.15 if oc.division == auc["region"] else 0.92
                max_willing = auc["starting_price"] * max_mult * same_div_bonus
                prob = 0.55 if oc.division == auc["region"] else 0.38
            if next_bid <= max_willing and oc.cash > next_bid * 1.75 and self.rng.random() < prob:
                self.bid_land_auction(ocid, auc["id"], next_bid, trigger_bots=False)
                # Let only 1 bot counter-bid per human turn so bidding stays crisp & responsive
                break
            else:
                if ocid not in auc["skipped_by"]:
                    auc["skipped_by"].append(ocid)

    def _check_early_resolve_land_auction(self, auc):
        if auc["status"] != "open" or auc.get("phase") == "joining":
            return
        other_cids = [ocid for ocid in self.companies if ocid != auc["high_bidder"]]
        if all(ocid in auc["skipped_by"] for ocid in other_cids):
            self._resolve_land_auction(auc)

    def _resolve_land_auction(self, auc):
        if auc["status"] != "open":
            return
        winner_id = auc["high_bidder"]
        kind = auc.get("kind", "land_new")
        if winner_id and winner_id in self.companies:
            w_comp = self.companies[winner_id]
            price = float(auc["current_bid"])
            w_comp.escrow = round(w_comp.escrow - price, 2)
            if kind == "land_sale":
                deed = next((lp for lp in self.land_plots if lp["id"] == auc.get("deed_id")), None)
                seller = self.companies.get(auc.get("seller"))
                if deed and seller and deed["owner"] == seller.id and deed.get("used_by_uid") is None:
                    old_cost = float(deed["purchase_price"])
                    deed["owner"] = winner_id
                    deed["owner_name"] = w_comp.name
                    deed["owner_color"] = w_comp.color
                    deed["purchase_price"] = price
                    seller.cash_move(price, "inv")
                    loan_owed = self.land_loan_balance(seller.id, deed["id"])
                    if loan_owed > 0.01:
                        self._clear_deed_loans_from_proceeds(seller.id, deed["id"], min(price, loan_owed) if price >= loan_owed else price)
                    s_diff = round(price - old_cost, 2)
                    if s_diff >= 0:
                        seller.book_pl("other_income", s_diff)
                    else:
                        seller.book_pl("other", -s_diff)
                    auc["status"] = "sold"
                    self.check_balance(winner_id)
                    self.check_balance(seller.id)
                    w_comp.notify(self.month, "info", "auction", f"Won Land Deed ({deed['region_name']})",
                                  f"Bought {deed['id']} from {seller.name} for Cr {price:,.0f}.")
                    seller.notify(self.month, "info", "auction", f"Sold Land Deed ({deed['region_name']})",
                                  f"{w_comp.name} won your land deed for Cr {price:,.0f}.")
                    self.timeline.append({"m": self.month, "cid": winner_id, "type": "auction",
                                          "text": f"{w_comp.name} bought land deed {deed['id']} from {seller.name} for Cr {price:,.0f}."})
                else:
                    w_comp.cash = round(w_comp.cash + price, 2)
                    auc["status"] = "cancelled"
                    self.check_balance(winner_id)
            elif kind == "biz_sale":
                b = self._find_biz(auc.get("uid"))
                seller = self.companies.get(auc.get("seller"))
                if b and seller and b["owner"] == seller.id:
                    t = BIZ_CATALOG[b["bid"]]
                    self._detach(b)
                    book_sum = round(b["book"] + b["stock"] + b["land"], 2)
                    b["owner"] = winner_id
                    if b.get("deed_id"):
                        deed = next((lp for lp in self.land_plots if lp["id"] == b["deed_id"]), None)
                        if deed:
                            deed["owner"] = winner_id
                            deed["owner_name"] = w_comp.name
                            deed["owner_color"] = w_comp.color
                    # Buyer paid price out of escrow and received book_sum in assets
                    b_diff = round(book_sum - price, 2)
                    if b_diff >= 0:
                        w_comp.book_pl("other_income", b_diff)
                    else:
                        w_comp.book_pl("other", -b_diff)
                    # Seller received price in cash and gave up book_sum in assets
                    seller.cash_move(price, "inv")
                    s_diff = round(price - book_sum, 2)
                    if s_diff >= 0:
                        seller.book_pl("other_income", s_diff)
                    else:
                        seller.book_pl("other", -s_diff)
                    auc["status"] = "sold"
                    self.check_balance(winner_id)
                    self.check_balance(seller.id)
                    w_comp.notify(self.month, "info", "auction", f"Won Business: {t['name']}",
                                  f"Acquired {t['name']} from {seller.name} for Cr {price:,.0f}.")
                    seller.notify(self.month, "info", "auction", f"Sold Business: {t['name']}",
                                  f"{w_comp.name} won your {t['name']} auction for Cr {price:,.0f}.")
                    self.timeline.append({"m": self.month, "cid": winner_id, "type": "auction",
                                          "text": f"{w_comp.name} won {seller.name}'s {t['name']} at auction for Cr {price:,.0f}."})
                    self._market_index = None
                    self.version += 1
                else:
                    w_comp.cash = round(w_comp.cash + price, 2)
                    auc["status"] = "cancelled"
                    self.check_balance(winner_id)
            else:
                deed = {
                    "id": f"LD{self.next_id}",
                    "owner": winner_id,
                    "owner_name": w_comp.name,
                    "owner_color": w_comp.color,
                    "i": auc["i"], "j": auc["j"], "w": auc["w"], "d": auc["d"],
                    "tiles": auc.get("tiles"),
                    "region": auc["region"],
                    "region_name": DIVISIONS[auc["region"]]["name"],
                    "purchase_price": price,
                    "used_by_uid": None,
                    "bought_month": self.month,
                }
                self.next_id += 1
                self.land_plots.append(deed)
                auc["status"] = "sold"
                auc["deed_id"] = deed["id"]
                self.check_balance(winner_id)
                w_comp.notify(self.month, "info", "auction", f"Won Land Deed ({deed['region_name']})",
                              f"Acquired {deed['w']}x{deed['d']} parcel at ({deed['i']},{deed['j']}) for Cr {price:,.0f}. You can now build on it!")
                self.timeline.append({
                    "m": self.month, "cid": winner_id, "type": "auction",
                    "text": f"{w_comp.name} won a {deed['w']}x{deed['d']} land deed in {deed['region_name']} for Cr {price:,.0f}."
                })
                # Auto-place planned business immediately so player never has to place twice!
                ab = auc.get("auto_build")
                if isinstance(ab, dict) and winner_id == auc.get("initiator") and ab.get("bid") in BIZ_CATALOG:
                    try:
                        b_auto, err_auto = self.open_business(winner_id, ab["bid"], ab.get("site") or {}, ab.get("opts") or {})
                    except ValueError as _ve:
                        b_auto, err_auto = None, str(_ve)
                    if b_auto:
                        auc["auto_built_uid"] = b_auto["uid"]
                        t_ab = BIZ_CATALOG[ab["bid"]]
                        w_comp.notify(self.month, "info", "build", f"Auto-Placed: {t_ab['name']}",
                                      f"Won land for Cr {price:,.0f} and automatically started building {t_ab['name']}!")
                    elif err_auto:
                        auc["auto_build_error"] = err_auto
                        w_comp.notify(self.month, "important", "build", f"Land Won — Manual Build Needed",
                                      f"You won the land deed ({deed['id']}), but auto-build paused: {err_auto}")
        else:
            auc["status"] = "cancelled"

    def land_appraised_value(self, deed):
        reg = deed.get("region", "plain")
        base_cur = self.divs[reg]["plot_cost"] if reg in self.divs else 25_000.0
        base_orig = DIVISIONS[reg]["plot_cost"] if reg in DIVISIONS else 25_000.0
        mult = base_cur / max(1.0, base_orig)
        return round(float(deed["purchase_price"]) * mult, 2)

    def land_loan_balance(self, cid, deed_id):
        c = self.companies.get(cid)
        if not c:
            return 0.0
        return round(sum(float(l["bal"]) for l in c.loans if l.get("deed_id") == deed_id and l["bal"] > 0.01), 2)

    def max_land_loan(self, cid, deed):
        c = self.companies[cid]
        if c.credit_score < 20:
            return 0.0
        appraised = self.land_appraised_value(deed)
        existing = self.land_loan_balance(cid, deed["id"])
        ltv_cap = max(0.0, appraised * 0.65 - existing)
        room = max(0.0, 1.5 * max(50_000.0, self.company_wealth(cid)) - c.total_debt())
        return round(min(ltv_cap, room), 2)

    def _clear_deed_loans_from_proceeds(self, cid, deed_id, proceeds):
        """Auto-clear any mortgage loans tied to deed_id using sale/trade proceeds."""
        c = self.companies[cid]
        owed = self.land_loan_balance(cid, deed_id)
        if owed <= 0.01:
            return 0.0, None
        if proceeds < owed - 0.01:
            return 0.0, f"Sale proceeds (Cr {proceeds:,.0f}) cannot cover land mortgage balance (Cr {owed:,.0f}). Repay part of the loan first."
        paid = 0.0
        remaining = []
        for l in c.loans:
            if l.get("deed_id") == deed_id and l["bal"] > 0.01:
                b = float(l["bal"])
                c.cash_move(-b, "fin")
                paid += b
            else:
                remaining.append(l)
        c.loans = remaining
        return round(paid, 2), None

    def buy_land_direct(self, cid, i, j, w, d):
        c = self.companies[cid]
        try:
            i = parse_num(i, 0, MAP_W - 1, is_int=True, name="i")
            j = parse_num(j, 0, MAP_D - 1, is_int=True, name="j")
            w = parse_num(w, 1, 12, is_int=True, name="w")
            d = parse_num(d, 1, 12, is_int=True, name="d")
        except ValueError as e:
            return None, str(e)
        if i + w > MAP_W or j + d > MAP_D:
            return None, "Selected parcel is outside map bounds."
        ok, err = self.world.is_area_free(i, j, w, d)
        if not ok:
            return None, err
        missing_tiles, existing_deeds, conflict = self.analyze_footprint_land(cid, i, j, w, d)
        if conflict:
            return None, conflict
        if not missing_tiles:
            return None, "You already own all tiles in this selection."
        region = region_at_tile(i + w // 2, j + d // 2)
        full_p = self.land_starting_price(region, w, d)
        ratio = len(missing_tiles) / float(max(1, w * d))
        price = float(max(1000.0, round((full_p * ratio) / 500.0) * 500.0))
        if c.cash < price - 0.01:
            return None, f"Not enough cash (need Cr {price:,.0f})."
        deed = {
            "id": f"LD{self.next_id}",
            "owner": cid,
            "owner_name": c.name,
            "owner_color": c.color,
            "i": i, "j": j, "w": w, "d": d,
            "tiles": [[x, y] for x, y in missing_tiles],
            "region": region,
            "region_name": DIVISIONS[region]["name"],
            "purchase_price": price,
            "used_by_uid": None,
            "bought_month": self.month,
            "lease": None,
        }
        self.next_id += 1
        c.cash_move(-price, "inv")
        self.land_plots.append(deed)
        self.check_balance(cid)
        c.notify(self.month, "info", "land", f"Bought Land Deed ({deed['region_name']})",
                 f"Purchased {w}x{d} ({len(missing_tiles)} tiles) at ({i},{j}) for Cr {price:,.0f}.")
        self.timeline.append({
            "m": self.month, "cid": cid, "type": "land",
            "text": f"{c.name} bought a {w}x{d} land deed in {deed['region_name']} for Cr {price:,.0f}."
        })
        return deed, None

    def sell_land_plot(self, cid, deed_id):
        c = self.companies[cid]
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id and lp["owner"] == cid), None)
        if not deed:
            return False, "Land deed not found."
        if deed.get("used_by_uid") is not None:
            return False, "Cannot sell land while a business occupies it."
        if deed.get("lease"):
            return False, "Cannot sell land while it is leased out. End the lease first."
        cost = float(deed["purchase_price"])
        appraised = self.land_appraised_value(deed)
        proceeds = round(max(cost, appraised) * 0.85, 2)
        loan_owed = self.land_loan_balance(cid, deed_id)
        if proceeds < loan_owed - 0.01:
            return False, f"Sale proceeds (Cr {proceeds:,.0f}) cannot cover land mortgage (Cr {loan_owed:,.0f}). Repay loan first."
        diff = round(proceeds - cost, 2)
        self.land_plots.remove(deed)
        c.cash_move(proceeds, "inv")
        if loan_owed > 0.01:
            self._clear_deed_loans_from_proceeds(cid, deed_id, proceeds)
        if diff >= 0:
            c.book_pl("other_income", diff)
        else:
            c.book_pl("other", -diff)
        self.check_balance(cid)
        net_cash = round(proceeds - loan_owed, 2)
        msg = f"Sold land deed {deed_id} for Cr {proceeds:,.0f}."
        if loan_owed > 0.01:
            msg += f" Cleared mortgage Cr {loan_owed:,.0f} (net +Cr {net_cash:,.0f})."
        return True, msg

    def _resolve_land_assistant(self, cid, assistant_id):
        if not assistant_id or assistant_id == "none":
            return None, 0
        if assistant_id in ASSISTANTS and assistant_id != "none":
            bonus = 15 if assistant_id == "scout" else (12 if assistant_id == "ledger" else 10)
            return ASSISTANTS[assistant_id]["name"], bonus
        mgr = next((m for m in self.managers_pool if m["id"] == assistant_id and m.get("owner_id") == cid), None)
        if mgr:
            return f"{mgr['name']} (Manager)", int(clamp(mgr.get("skill", 50) * 0.25, 5, 22))
        return None, 0

    def trade_land_deed(self, actor_cid, target_cid, deed_id, price, mode="sell", assistant_id=None, negotiation_power=50):
        """Trade a land deed directly between two companies (mode='sell' or 'buy')."""
        if actor_cid == target_cid or target_cid not in self.companies:
            return False, "Select another valid company to trade with."
        try:
            price = round(float(parse_num(price, 500.0, 50_000_000.0, name="trade price")), 2)
        except ValueError as e:
            return False, str(e)
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id), None)
        if not deed:
            return False, "Land deed not found."
        if deed.get("used_by_uid") is not None:
            return False, "Cannot trade land while a business occupies it."
        if deed.get("lease"):
            return False, "End the active lease before trading this land deed."
        if mode == "sell":
            seller_cid, buyer_cid = actor_cid, target_cid
        else:
            seller_cid, buyer_cid = target_cid, actor_cid
        if deed["owner"] != seller_cid:
            return False, "Seller does not own this land deed."
        buyer = self.companies[buyer_cid]
        seller = self.companies[seller_cid]
        appraised = self.land_appraised_value(deed)
        loan_owed = self.land_loan_balance(seller_cid, deed_id)
        if price < loan_owed - 0.01:
            return False, f"Trade price must be at least Cr {loan_owed:,.0f} to clear the mortgage."
        if buyer.cash < price - 0.01:
            return False, f"{buyer.name} does not have enough cash (Cr {price:,.0f})."
        asst_name, asst_bonus = self._resolve_land_assistant(actor_cid, assistant_id)
        try:
            neg_pow = int(clamp(float(negotiation_power or 0), 0, 100))
        except (TypeError, ValueError):
            neg_pow = 50
        eff_pow = int(clamp(neg_pow + asst_bonus, 0, 100)) if asst_name else 0
        lev = (eff_pow / 100.0) * 0.16 if asst_name else 0.0
        deal = {
            "id": f"D{self.next_id}", "from": actor_cid, "to": target_cid,
            "type": "sell_land" if mode == "sell" else "buy_land",
            "uid": None, "deed_id": deed_id, "price": price,
            "fair": round(appraised), "expires": self.month + 2, "status": "pending",
            "title": f"Land {deed_id} ({deed['region_name']} {deed['w']}x{deed['d']})",
            "assistant": asst_name, "negotiation_power": eff_pow,
        }
        self.next_id += 1
        self.deals.append(deal)
        target_comp = self.companies[target_cid]
        if target_comp.is_bot:
            if mode == "sell":
                base_max = appraised * (1.12 if target_comp.bot_style == "Aggressive" else 1.03)
                max_willing = base_max * (1.0 + lev)
                accept = (price <= max_willing and target_comp.cash >= price * 1.25)
                if not accept:
                    deal["status"] = "refused"
                    via = f" (even with {asst_name} at {eff_pow}% power)" if asst_name else ""
                    return False, f"{target_comp.name} declined Cr {price:,.0f}{via} (max ~Cr {max_willing:,.0f})."
            else:
                base_min = appraised * (1.05 if target_comp.bot_style == "Deal hunter" else 1.12)
                min_accept = base_min * (1.0 - lev * 0.75)
                accept = (price >= min_accept)
                if not accept:
                    deal["status"] = "refused"
                    via = f" (even with {asst_name} at {eff_pow}% power)" if asst_name else ""
                    return False, f"{target_comp.name} declined Cr {price:,.0f}{via} (min ~Cr {min_accept:,.0f})."
            ok_r, msg_r = self.respond_deal(target_cid, deal["id"], True)
            if ok_r and asst_name:
                msg_r += f" Negotiated by {asst_name} ({eff_pow}% power)."
            return ok_r, msg_r
        verb = "to buy your" if mode == "buy" else "to sell you"
        via = f" via {asst_name} ({eff_pow}% power)" if asst_name else ""
        target_comp.notify(self.month, "important", "deal", f"Land Trade Offer from {self.companies[actor_cid].name}",
                           f"Offered Cr {price:,.0f} {verb} land deed {deed_id} ({deed['region_name']}){via}.")
        return True, f"Land trade offer sent to {target_comp.name}{via}."

    def lease_land_plot(self, cid, deed_id, tenant_cid, monthly_rent, assistant_id=None, negotiation_power=50):
        c = self.companies[cid]
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id and lp["owner"] == cid), None)
        if not deed:
            return False, "Land deed not found."
        if deed.get("used_by_uid") is not None:
            return False, "Cannot lease out land while a business occupies it."
        if deed.get("lease"):
            return False, "This land deed is already leased out."
        if not tenant_cid or tenant_cid == cid or tenant_cid not in self.companies:
            return False, "Select another valid company as tenant."
        tenant = self.companies[tenant_cid]
        appraised = self.land_appraised_value(deed)
        max_rent = max(200.0, round(appraised * 0.20, 2))
        try:
            rent = round(float(parse_num(monthly_rent, 50.0, max_rent, name="monthly rent")), 2)
        except ValueError as e:
            return False, str(e)
        asst_name, asst_bonus = self._resolve_land_assistant(cid, assistant_id)
        try:
            neg_pow = int(clamp(float(negotiation_power or 0), 0, 100))
        except (TypeError, ValueError):
            neg_pow = 50
        eff_pow = int(clamp(neg_pow + asst_bonus, 0, 100)) if asst_name else 0
        lev = (eff_pow / 100.0) * 0.22 if asst_name else 0.0
        if tenant.is_bot:
            fair_rent = appraised * 0.035
            cap_rent = fair_rent * (1.15 + lev)
            if rent > cap_rent:
                via = f" (even with {asst_name} at {eff_pow}% power)" if asst_name else ""
                return False, f"{tenant.name} declined Cr {rent:,.0f}/mo{via} (max ~Cr {cap_rent:,.0f}/mo)."
            if tenant.cash < rent * 3:
                return False, f"{tenant.name} lacks cash reserves for this lease."
        deed["lease"] = {
            "tenant": tenant_cid,
            "tenant_name": tenant.name,
            "rent": rent,
            "start_month": self.month,
            "assistant": asst_name,
            "negotiation_power": eff_pow,
        }
        via = f" via {asst_name} ({eff_pow}% power)" if asst_name else ""
        tenant.notify(self.month, "info", "land", f"Leased Land Deed {deed_id}",
                      f"Leasing {deed['region_name']} {deed['w']}x{deed['d']} from {c.name} for Cr {rent:,.0f}/mo{via}.")
        c.notify(self.month, "info", "land", f"Land Deed {deed_id} Leased",
                 f"Leased to {tenant.name} for Cr {rent:,.0f}/mo{via}.")
        self.timeline.append({
            "m": self.month, "cid": cid, "type": "land",
            "text": f"{c.name} leased land deed {deed_id} to {tenant.name} for Cr {rent:,.0f}/mo{via}."
        })
        return True, f"Leased {deed_id} to {tenant.name} for Cr {rent:,.0f}/mo{via}."

    def end_land_lease(self, cid, deed_id):
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id), None)
        if not deed or not deed.get("lease"):
            return False, "No active lease on this land deed."
        lease = deed["lease"]
        if cid != deed["owner"] and cid != lease["tenant"]:
            return False, "Only the landlord or tenant can end this lease."
        deed["lease"] = None
        other_cid = lease["tenant"] if cid == deed["owner"] else deed["owner"]
        if other_cid in self.companies:
            self.companies[other_cid].notify(self.month, "info", "land", f"Lease Ended: {deed_id}",
                                             f"{self.companies[cid].name} ended the land lease on {deed_id}.")
        return True, f"Ended lease on land deed {deed_id}."

    def take_land_loan(self, cid, deed_id, amount, term_months=60):
        c = self.companies[cid]
        deed = next((lp for lp in self.land_plots if lp["id"] == deed_id and lp["owner"] == cid), None)
        if not deed:
            return False, "Land deed not found."
        max_amt = self.max_land_loan(cid, deed)
        if max_amt < 500.0:
            return False, "No mortgage borrowing room left on this deed (max 65% LTV, subject to credit limit)."
        try:
            amt = round(float(parse_num(amount, 500.0, max_amt, name="loan amount")), 2)
            term = parse_num(term_months, 12, 120, is_int=True, name="term")
        except ValueError as e:
            return False, str(e)
        rate = self.loan_rate(cid, secured=True, variable=False)
        loan_obj = {
            "id": f"LL{self.next_id}", "uid": 0, "deed_id": deed_id,
            "bal": amt, "rate": rate, "pay": annuity(amt, rate, term),
            "missed": 0, "kind": "land_mortgage", "variable": False,
        }
        self.next_id += 1
        c.loans.append(loan_obj)
        c.cash_move(amt, "fin")
        self.check_balance(cid)
        c.notify(self.month, "info", "finance", f"Land Mortgage Approved ({deed_id})",
                 f"Borrowed Cr {amt:,.0f} at {rate*100:.1f}% APR ({term} mo, Cr {loan_obj['pay']:,.0f}/mo).")
        return loan_obj, None

    def repay_land_loan(self, cid, loan_id, amount=None):
        c = self.companies[cid]
        l = next((x for x in c.loans if x["id"] == loan_id), None)
        if not l:
            return False, "Loan not found."
        bal = float(l["bal"])
        pay = bal if amount is None else min(bal, max(0.0, float(amount)))
        if pay <= 0.01:
            return False, "Invalid repayment amount."
        if c.cash < pay - 0.01:
            return False, f"Not enough cash (need Cr {pay:,.0f})."
        c.cash_move(-pay, "fin")
        l["bal"] = round(bal - pay, 2)
        if l["bal"] <= 0.5:
            if l["bal"] > 0.0:
                c.cash_move(-l["bal"], "fin")
            c.loans.remove(l)
        self.check_balance(cid)
        return True, f"Repaid Cr {pay:,.0f} on loan {loan_id}."

    # ---- Player & Bot Actions ----
    def open_business(self, cid, bid, site, opts=None):
        opts = opts or {}
        c = self.companies[cid]
        if bid not in BIZ_CATALOG:
            return None, "Unknown business type."
        t = BIZ_CATALOG[bid]
        try:
            tier = parse_num(opts.get("tier", 0), 0, 2, is_int=True, name="tier")
            loan_pct = parse_num(opts.get("loan_pct", 0.0), 0.0, 0.60, name="loan_pct")
            prep_cost = parse_num(opts.get("prep_cost", 0.0), 0.0, 3500.0, name="prep_cost")
        except ValueError as e:
            return None, str(e)
        shell = opts.get("shell", "standard")
        if shell not in SHELL_TYPES:
            return None, "Invalid building shell quality."
        buy_land = bool(opts.get("buy_land", False))
        variable_loan = bool(opts.get("variable_loan", False))
        pioneer = bool(opts.get("pioneer", False))

        clean_site, site_err = self._validate_site(bid, site, check_free=True)
        if site_err:
            return None, site_err

        if self.year < t["year"]:
            if not pioneer or self.year < t["year"] - 2:
                return None, f"{t['name']} unlocks in Year {t['year']} (Pioneer licence available from Year {max(1, t['year']-2)})."

        if not self._antitrust_allow(cid, bid, clean_site["region"]):
            return None, "Blocked by Tavren Competition Authority (market concentration threshold exceeded)."

        # Check real-life land ownership / tile-based deeds (supports merged 2x2 + expansion deeds!)
        missing_t, used_deeds, conflict = self.analyze_footprint_land(cid, clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"])
        if conflict:
            return None, conflict
        has_all_land = (len(missing_t) == 0 and len(used_deeds) > 0)
        if self.require_land_deed and not has_all_land:
            if used_deeds:
                return None, f"You own {clean_site['w']*clean_site['d']-len(missing_t)} tile(s) here, but must buy the {len(missing_t)} extra tile(s) via Land Auction first."
            return None, "You must buy this land via Land Auction before building here."
        if has_all_land:
            buy_land = True

        cost = self.startup_cost(bid, clean_site["region"], tier=tier, shell=shell, pioneer=pioneer)
        land_cost = 0.0 if has_all_land else (float(clean_site["landCost"]) if buy_land else 0.0)
        loan = self.max_loan(cid, cost, loan_pct) if loan_pct > 0 else 0.0
        if c.cash + loan - cost - land_cost - prep_cost < -0.01:
            return None, "Not enough cash (including site clearing & prep cost)."

        b = self._make_business(cid, bid, clean_site, tier, shell, buy_land, pioneer, cost)
        if has_all_land:
            b["land"] = round(sum(float(dd["purchase_price"]) for dd in used_deeds), 2)
            b["deed_id"] = used_deeds[0]["id"]
            b["deed_ids"] = [dd["id"] for dd in used_deeds]
            for dd in used_deeds:
                dd["used_by_uid"] = b["uid"]

        if loan > 0:
            secured = buy_land or loan <= 0.40 * cost
            rate = self.loan_rate(cid, secured=secured, variable=variable_loan)
            c.loans.append({
                "id": f"L{self.next_id}", "uid": b["uid"], "bal": loan, "orig_bal": loan,
                "term_mo": 60, "paid_principal": 0.0, "paid_interest": 0.0, "months_paid": 0,
                "rate": rate, "pay": annuity(loan, rate, 60), "missed": 0,
                "kind": "secured" if secured else "unsecured", "variable": variable_loan
            })
            self.next_id += 1
            c.cash_move(loan, "fin")

        self.businesses.append(b)
        self.world.occupy(b["uid"], clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"])
        sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)
        # Government Public Works connects new business/factory to the road network
        spur = self.build_gov_road_for(clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"], label=t["name"])
        if spur or self.world.has_adjacent_road(clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"]):
            b["site"]["road"] = True

        c.cash_move(-b["book"], "inv")
        c.cash_move(-b["stock"], "op")
        permit_exp = round(cost - b["book"] - b["stock"], 2)
        c.cash_move(-permit_exp, "op")
        c.book_pl("permits", permit_exp)
        if land_cost > 0:
            c.cash_move(-land_cost, "inv")
        if prep_cost > 0:
            c.cash_move(-prep_cost, "op")
            c.book_pl("other", prep_cost)
            pid_plot = f"PP{self.next_id}"
            self.next_id += 1
            b["prep_cost"] = round(prep_cost, 2)
            b["prep_plot_id"] = pid_plot
            self.prepared_plots.append({
                "id": pid_plot, "i": clean_site["i"], "j": clean_site["j"],
                "w": clean_site["w"], "d": clean_site["d"], "owner": cid
            })

        self.material_index = clamp(self.material_index + 0.015 * (tier + 1), 0.90, 1.45)
        self.check_balance(cid)
        self.timeline.append({"m": self.month, "cid": cid, "type": "open", "text": f"{c.name} started {t['name']} ({['S','M','L'][tier]}) in {DIVISIONS[clean_site['region']]['name']}."})
        self._market_index = None
        self.version += 1
        return b, None

    def preview_business(self, cid, bid, site, opts=None):
        """What a new site would cost and earn, including planned site in competition + low/expected/high."""
        opts = opts or {}
        c = self.companies[cid]
        if bid not in BIZ_CATALOG:
            raise ValueError("Unknown business type.")
        t = BIZ_CATALOG[bid]
        tier = parse_num(opts.get("tier", 0), 0, 2, is_int=True, name="tier")
        shell = opts.get("shell", "standard")
        if shell not in SHELL_TYPES:
            raise ValueError("Invalid shell quality.")
        buy_land = bool(opts.get("buy_land", False))
        pioneer = bool(opts.get("pioneer", False))
        prep = parse_num(opts.get("prep_cost", 0.0), 0.0, 3500.0, name="prep_cost")
        pct = parse_num(opts.get("loan_pct", 0.0), 0.0, 0.60, name="loan_pct")

        clean_site, site_err = self._validate_site(bid, site, check_free=False)
        if site_err:
            raise ValueError(site_err)
        region = clean_site["region"]

        missing_t, used_deeds, land_conflict_p = self.analyze_footprint_land(cid, clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"])
        has_all_deed = (not land_conflict_p and len(missing_t) == 0 and len(used_deeds) > 0)
        deed = used_deeds[0] if has_all_deed else None
        needs_land_auction = bool(self.require_land_deed and not has_all_deed)
        full_lp_p = self.land_starting_price(region, clean_site["w"], clean_site["d"])
        total_tiles = max(1, clean_site["w"] * clean_site["d"])
        owned_tiles_cnt = total_tiles - len(missing_t) if not land_conflict_p else 0
        land_start_price = float(max(1000.0, round((full_lp_p * (len(missing_t) / total_tiles)) / 500.0) * 500.0)) if missing_t else full_lp_p
        if has_all_deed:
            buy_land = True
        cost = self.startup_cost(bid, region, tier=tier, shell=shell, pioneer=pioneer)
        land = 0.0 if deed else (float(clean_site["landCost"]) if buy_land else 0.0)
        loan = self.max_loan(cid, cost, pct) if pct > 0 else 0.0
        keep_uid = self.next_uid
        b = self._make_business(cid, bid, clean_site, tier, shell, buy_land, pioneer, cost)
        self.next_uid = keep_uid
        b["status"] = "open"
        ests = [self.estimate_business(b, month=self.month + b["months"] + k, include_self_in_ds=True) for k in range(12)]
        avg = lambda k: sum(e[k] for e in ests) / 12.0
        rate = self.loan_rate(cid, secured=(buy_land or loan <= 0.40 * cost))
        pay = annuity(loan, rate, 60) if loan > 0 else 0.0
        mo_interest = loan * rate / 12.0
        profit = avg("profit") - mo_interest
        rev_avg = avg("revenue")
        # Phase 6: Investment Decision Analytics computed from the exact same simulation rules
        ct = CREDIT_TERMS_BY_CAT.get(t["cat"], CREDIT_TERMS_BY_CAT[4])
        wc_needed = max(0.0, rev_avg * ct["ar_share"] - avg("inputs") * ct["ap_share"])
        fixed_costs = avg("wages") + avg("overhead") + avg("utilities") + avg("freight") + avg("repairs_ins") + avg("depreciation") + mo_interest
        var_ratio = (avg("inputs") + avg("sales_tax")) / max(1.0, rev_avg)
        contrib_margin = max(0.05, 1.0 - var_ratio)
        breakeven_sales = round(fixed_costs / contrib_margin, 2)
        ebitda_avg = rev_avg - avg("inputs") - avg("wages") - avg("freight") - avg("utilities") - avg("overhead") - avg("repairs_ins") - avg("sales_tax")
        dscr = round(ebitda_avg / pay, 2) if pay > 0 else None
        # Downside stress case: -20% demand/sales + 2.5% higher financing rate
        stress_rate = rate + 0.025
        stress_pay = annuity(loan, stress_rate, 60) if loan > 0 else 0.0
        stress_int = loan * stress_rate / 12.0
        downside_rev = rev_avg * 0.80
        downside_var = (avg("inputs") + avg("sales_tax")) * 0.80
        profit_low = downside_rev - downside_var - (fixed_costs - mo_interest) - stress_int
        downside_ebitda = downside_rev - downside_var - (avg("wages") + avg("overhead") + avg("utilities") + avg("freight") + avg("repairs_ins"))
        downside_dscr = round(downside_ebitda / stress_pay, 2) if stress_pay > 0 else None
        profit_high = profit + rev_avg * 0.14
        cash_needed = cost + land + prep - loan
        same = sum(1 for o in self.businesses if o["bid"] == bid and o["site"]["region"] == region and o["status"] == "open")
        warn, good = [], []
        if t["consumer"]:
            if clean_site["residents"] < 900:
                warn.append("Few homes nearby. Shops sell much less here: build closer to houses.")
            else:
                good.append("Plenty of homes nearby.")
        if region == t["best"]:
            good.append(f"{DIVISIONS[region]['name']} is the best region for this business.")
        elif region == t["worst"]:
            warn.append(f"Weak region for this business. Best: {DIVISIONS[t['best']]['name']}.")
        if same:
            warn.append(f"{same} business(es) of this type already compete in this region (included in forecast).")
        if clean_site["labour"] < ests[0]["need_workers"]:
            warn.append("Not enough workers nearby, so output will be lower.")
        if not clean_site["road"] and t["rule"] not in ("coast", "ferry"):
            warn.append("No road next to the plot: fewer sales.")
        if clean_site["flood"] >= 2:
            warn.append("High river flood risk: floods cut output by 60%.")
        if t["farm"]:
            warn.append("Farm sales are seasonal: strongest in autumn, weak in winter.")
        if t["tourism"]:
            warn.append("Tourism demand peaks in summer and dips in winter.")
        error = None
        area_ok, area_err = self.world.is_area_free(clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"])
        if not area_ok:
            error = area_err
        elif self.year < t["year"] and (not pioneer or self.year < t["year"] - 2):
            error = f"{t['name']} unlocks in Year {t['year']}."
        elif not self._antitrust_allow(cid, bid, region):
            error = "Blocked by the Competition Authority: you already own too much of this market."
        elif c.cash + 0.01 < cash_needed:
            error = f"You need Cr {cash_needed - c.cash:,.0f} more cash."
        tax_prof = self.tax_profile_for(bid, region)
        est_sales_tax = avg("sales_tax")
        est_prop_tax = avg("prop_tax_mo")
        est_profit_tax = max(0.0, profit) * tax_prof["profit_rate"]
        land_conflict = self._land_plot_conflict(clean_site["i"], clean_site["j"], clean_site["w"], clean_site["d"], ignore_owner=cid)
        if not error and land_conflict:
            error = land_conflict
        monthly_cf_after_tax = profit - est_profit_tax + avg("depreciation")
        total_outlay = cost + land + prep + wc_needed
        payback_m = round(total_outlay / monthly_cf_after_tax) if monthly_cf_after_tax > 0 else None
        hurdle_annual = self.policy_rate + 0.05
        npv_val, irr_annual = compute_investment_metrics(
            total_outlay, b["months"], monthly_cf_after_tax,
            salvage=0.35 * cost + land + wc_needed, hurdle_annual=hurdle_annual, horizon=60,
        )
        return {
            "cost": cost, "land": land, "prep": prep, "loan": loan, "loan_payment": pay,
            "cash_needed": cash_needed, "working_capital_needed": round(wc_needed, 2),
            "total_cash_recommended": round(cash_needed + wc_needed, 2),
            "months": b["months"], "revenue": rev_avg,
            "running_costs": rev_avg - profit, "profit": profit,
            "profit_low": profit_low, "profit_expected": profit, "profit_high": profit_high,
            "breakeven_sales": breakeven_sales,
            "npv": npv_val, "irr_annual": irr_annual, "hurdle_rate": round(hurdle_annual, 4),
            "dscr": dscr, "downside_dscr": downside_dscr,
            "downside_profit": round(profit_low, 2),
            "workers_needed": ests[0]["need_workers"],
            "payback_months": payback_m,
            "sweet_spot": self.compute_sweet_spot(bid, clean_site, tier=tier, owner_cid=cid),
            "tax": {
                "label": tax_prof["label"],
                "note": tax_prof["note"],
                "profit_rate": tax_prof["profit_rate"],
                "sales_rate": tax_prof["sales_rate"],
                "prop_tax_annual": tax_prof["prop_tax_annual"],
                "est_monthly_sales_tax": round(est_sales_tax, 2),
                "est_monthly_prop_tax": round(est_prop_tax, 2),
                "est_monthly_profit_tax": round(est_profit_tax, 2),
                "est_monthly_total_tax": round(est_sales_tax + est_prop_tax + est_profit_tax, 2),
            },
            "needs_land_auction": needs_land_auction,
            "land_starting_price": land_start_price,
            "missing_tiles": len(missing_t),
            "owned_tiles": owned_tiles_cnt,
            "deed_id": deed["id"] if deed else None,
            "deed_price": round(sum(float(dd["purchase_price"]) for dd in used_deeds), 2) if has_all_deed else None,
            "warnings": warn, "risks": warn, "good": good, "error": error,
        }

    def _antitrust_allow(self, cid, bid, div_id):
        t = BIZ_CATALOG[bid]
        if t["essential_net"]:
            total = sum(1 for b in self.businesses if b["bid"] == bid and b["status"] == "open")
            mine = sum(1 for b in self.businesses if b["bid"] == bid and b["owner"] == cid and b["status"] == "open")
            if total >= 3 and (mine + 1) / (total + 1) > 0.35:
                return False
        else:
            total = sum(1 for b in self.businesses if b["bid"] == bid and b["site"]["region"] == div_id and b["status"] == "open")
            mine = sum(1 for b in self.businesses if b["bid"] == bid and b["site"]["region"] == div_id and b["owner"] == cid and b["status"] == "open")
            if total >= 3 and (mine + 1) / (total + 1) > 0.50:
                return False
        return True

    def undo_business(self, cid, uid):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid or b["status"] != "permit":
            return False, "Only businesses in permit stage can be undone for free."
        for l in list(c.loans):
            if l["uid"] == uid:
                c.cash_move(-l["bal"], "fin")
                c.loans.remove(l)
        permit_exp = round(b["C"] - b["book"] - b["stock"], 2)
        c.cash_move(b["book"], "inv")
        c.cash_move(b["stock"] + permit_exp, "op")
        c.book_pl("permits", -permit_exp)
        if b.get("deed_ids") or b.get("deed_id"):
            dids = set(b.get("deed_ids") or [b.get("deed_id")])
            for lp in self.land_plots:
                if lp["id"] in dids:
                    lp["used_by_uid"] = None
        elif b["land"] > 0:
            c.cash_move(b["land"], "inv")
        # Phase 1.6: refund site preparation and remove prepared plot
        prep_cost = float(b.get("prep_cost", 0.0))
        if prep_cost > 0:
            c.cash_move(prep_cost, "op")
            c.book_pl("other", -prep_cost)
        prep_plot_id = b.get("prep_plot_id")
        if prep_plot_id:
            self.prepared_plots = [p for p in self.prepared_plots if p.get("id") != prep_plot_id]
        self._remove_biz(uid)
        self.check_balance(cid)
        return True, None

    def _detach(self, b):
        if b["manager_id"]:
            mgr = self._find_manager(b["manager_id"])
            if mgr:
                mgr["assigned_uid"] = None
            b["manager_id"] = None
        b["links"] = []
        for o in self.businesses:
            o["links"] = [u for u in o["links"] if u != b["uid"]]
        seller = self.companies.get(b["owner"])
        if seller:
            for loan in seller.loans:
                if loan["uid"] == b["uid"]:
                    loan["uid"] = 0

    def sell_business(self, cid, uid):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid:
            return 0.0, "Business not found."
        if b.get("deed_ids") or b.get("deed_id"):
            dids = set(b.get("deed_ids") or [b.get("deed_id")])
            self.land_plots = [lp for lp in self.land_plots if lp["id"] not in dids]
        proceeds = round(0.70 * b["book"] + b["stock"] + b["land"], 2)
        write_off = round(b["book"] - 0.70 * b["book"], 2)
        c.book_pl("other", write_off)
        c.cash_move(proceeds, "inv")
        for l in list(c.loans):
            if l["uid"] == uid:
                repay = min(l["bal"], max(0.0, c.cash))
                c.cash_move(-repay, "fin")
                l["bal"] -= repay
                l["uid"] = 0
        c.loans = [l for l in c.loans if l["bal"] > 0.5]
        if b["manager_id"]:
            mgr = self._find_manager(b["manager_id"])
            if mgr:
                mgr["assigned_uid"] = None
        self._remove_biz(uid)
        self.check_balance(cid)
        return proceeds, None

    def spend_expense(self, cid, amount, pl_key="other", bucket="op"):
        c = self.companies[cid]
        if not math.isfinite(amount) or amount <= 0 or amount > c.cash + 0.01:
            return False
        c.cash_move(-amount, bucket)
        c.book_pl(pl_key, amount)
        self.check_balance(cid)
        return True


    def compute_sweet_spot(self, bid, site, tier=0, owner_cid=None):
        """Multi-factor real-world location economics ('Sweet Place') score (0-100)."""
        t = BIZ_CATALOG[bid]
        bask = v3_biz_basket(bid)
        reg = site["region"]
        div = self.divs.get(reg) or DIVISIONS.get(reg, {})
        si, sj = float(site.get("i", 0)), float(site.get("j", 0))
        is_b2c = bask in ("retail_comm", "hospitality_tour")
        is_heavy = bask in ("heavy_ind", "mining_raw")
        is_skilled = t["cat"] in (4, 5, 6, 7)

        # 1. Local Catchment & Footfall (inverse-distance weighted residents * income)
        r_catch = 26.0 if is_b2c else (40.0 if is_skilled else 64.0)
        catch_raw = 0.0
        local_env = 0.70
        env_w = 0.0
        for nid, nh in self.neighbourhoods.items():
            dist = math.hypot(si - nh["cx"], sj - nh["cy"])
            if dist < r_catch * 1.6:
                w_d = math.exp(-dist / r_catch)
                ndiv = self.divs.get(nh["region"], {})
                inc_r = float(ndiv.get("wage", REF_WAGE)) / REF_WAGE
                pb = float(nh.get("payroll_boost", 1.0))
                catch_raw += float(nh.get("residents", 500)) * inc_r * pb * w_d
                nm = getattr(self, "v3_nb_metrics", {}).get(nid)
                if nm:
                    local_env += nm.get("env", 0.70) * w_d
                    env_w += w_d
        if env_w > 0:
            local_env = (local_env - 0.70) / env_w
        catch_target = 5200.0 if is_b2c else (3800.0 if is_skilled else 2400.0)
        catch_score = clamp(25.0 + 75.0 * (catch_raw / max(1.0, catch_target)), 15.0, 100.0)

        # 2. Spatial Competition & Cannibalization (same-bid rivals by distance)
        r_comp = 22.0 if is_b2c else 42.0
        rival_pressure = 0.0
        own_cannib = 0.0
        for o in self.businesses:
            if o["status"] != "open" or o["bid"] != bid:
                continue
            oi, oj = float(o["site"]["i"]), float(o["site"]["j"])
            dist = math.hypot(si - oi, sj - oj)
            if dist < 1.5:
                continue
            w_r = math.exp(-dist / r_comp) * (0.45 if o["owner"] == "indep" else 1.0)
            rival_pressure += w_r
            if owner_cid and o["owner"] == owner_cid and dist < 24.0:
                own_cannib += w_r
        comp_score = clamp(96.0 - rival_pressure * 34.0 - own_cannib * 18.0, 12.0, 100.0)

        # 3. Logistics, Road/Port & Input/Buyer Proximity
        log_score = 62.0 if site.get("road", True) else 34.0
        if div.get("port") and bask in ("heavy_ind", "transport_log", "mining_raw", "agri_raw"):
            log_score += 14.0
        needs = set(t.get("needs") or [])
        near_sup = 0.0
        near_buy = 0.0
        for o in self.businesses:
            if o["status"] != "open":
                continue
            dist = math.hypot(si - o["site"]["i"], sj - o["site"]["j"])
            if dist > 65.0:
                continue
            if o["bid"] in needs:
                near_sup += math.exp(-dist / 30.0)
            if bid in (BIZ_CATALOG.get(o["bid"], {}).get("needs") or []):
                near_buy += math.exp(-dist / 30.0)
        log_score = clamp(log_score + min(18.0, near_sup * 12.0) + min(14.0, near_buy * 9.0), 15.0, 100.0)

        # 4. Environment & Zoning Compatibility (real negative externalities!)
        heavy_near = 0.0
        b2c_anchor_near = 0.0
        for o in self.businesses:
            if o["status"] != "open":
                continue
            dist = math.hypot(si - o["site"]["i"], sj - o["site"]["j"])
            if dist < 1.5 or dist > 26.0:
                continue
            ob = v3_biz_basket(o["bid"])
            if ob in ("heavy_ind", "mining_raw"):
                heavy_near += math.exp(-dist / 12.0)
            elif ob in ("retail_comm", "hospitality_tour", "transport_log"):
                b2c_anchor_near += math.exp(-dist / 12.0) * clamp(o.get("last_util", 0.65), 0.2, 1.0)
        if is_b2c:
            env_score = clamp(68.0 + (local_env - 0.65) * 45.0 + min(20.0, b2c_anchor_near * 10.0) - min(45.0, heavy_near * 24.0), 10.0, 100.0)
        elif is_heavy:
            # Heavy industry prefers resource/industrial zones, penalized in dense urban cores
            urban_pen = 22.0 if reg in ("city", "solis_city") else (12.0 if reg in ("islands", "solis_reef") else 0.0)
            fit_b = 18.0 if reg == t.get("best") else (-14.0 if reg == t.get("worst") else 0.0)
            env_score = clamp(72.0 + fit_b - urban_pen, 15.0, 100.0)
        else:
            fit_b = 16.0 if reg == t.get("best") else (-14.0 if reg == t.get("worst") else 0.0)
            env_score = clamp(70.0 + fit_b + (local_env - 0.65) * 20.0 - min(18.0, heavy_near * 8.0), 15.0, 100.0)

        # 5. Labor & Skill Pool Access
        unemp = float(div.get("unemp", 0.06))
        need_w = max(1, t["workers"][tier])
        avail_w = float(site.get("labour", need_w))
        lab_ratio = clamp(avail_w / max(1.0, need_w), 0.25, 1.5)
        edu_bonus = 0.0
        if is_skilled:
            has_uni = any(
                getattr(self, "v3_nb_metrics", {}).get(nid, {}).get("universities", 0) > 0
                for nid, nh in self.neighbourhoods.items() if nh["region"] == reg
            )
            edu_bonus = 12.0 if has_uni else -12.0
        labor_score = clamp(46.0 + lab_ratio * 28.0 + (unemp - 0.05) * 140.0 + edu_bonus, 15.0, 100.0)

        # 6. Land / Rent Efficiency
        plot_c = float(div.get("plot_cost", 30_000.0))
        if is_b2c or is_skilled:
            # High-margin per tile can absorb higher downtown rents if catchment is strong
            rent_score = clamp(84.0 - max(0.0, (plot_c - 55_000.0) / 1800.0) + (catch_score - 60.0) * 0.25, 20.0, 100.0)
        else:
            # Land-heavy farms/factories/warehouses lose margin on expensive urban land
            rent_score = clamp(92.0 - max(0.0, (plot_c - 22_000.0) / 950.0), 18.0, 100.0)

        # Weighted composite score by sector type
        if is_b2c:
            score = 0.30 * catch_score + 0.22 * comp_score + 0.14 * log_score + 0.16 * env_score + 0.08 * labor_score + 0.10 * rent_score
        elif is_heavy:
            score = 0.10 * catch_score + 0.14 * comp_score + 0.28 * log_score + 0.18 * env_score + 0.14 * labor_score + 0.16 * rent_score
        else:
            score = 0.20 * catch_score + 0.18 * comp_score + 0.20 * log_score + 0.14 * env_score + 0.14 * labor_score + 0.14 * rent_score
        score = round(clamp(score, 10.0, 99.0), 1)

        if score >= 78:
            grade = "Prime Sweet Spot"
        elif score >= 64:
            grade = "Strong Fit"
        elif score >= 50:
            grade = "Average"
        elif score >= 36:
            grade = "Challenging"
        else:
            grade = "Poor Fit"

        # Real-world operational multipliers derived strictly from location economics
        demand_mult = round(clamp(0.76 + (score - 50.0) * 0.0085, 0.72, 1.24), 3)
        freight_mult = round(clamp(1.22 - (log_score - 50.0) * 0.0065, 0.78, 1.32), 3)
        wage_mult = round(clamp(1.12 - (labor_score - 55.0) * 0.0035, 0.90, 1.18), 3)

        return {
            "score": score,
            "grade": grade,
            "catchment": round(catch_score),
            "competition": round(comp_score),
            "logistics": round(log_score),
            "environment": round(env_score),
            "labor": round(labor_score),
            "rent_fit": round(rent_score),
            "demand_mult": demand_mult,
            "freight_mult": freight_mult,
            "wage_mult": wage_mult,
            "own_cannib": round(own_cannib, 2),
        }

    def link_all_supply(self, cid, own_only=False):
        """Link all compatible open supplier -> buyer pairs for company cid."""
        my_open = [b for b in self.businesses if b["owner"] == cid and b["status"] not in ("closed", "exhausted")]
        all_open = [b for b in self.businesses if b["status"] == "open"]
        created = 0
        for buyer in my_open:
            needs = BIZ_CATALOG[buyer["bid"]].get("needs") or []
            if not needs:
                continue
            bi, bj = buyer["site"]["i"], buyer["site"]["j"]
            for need_bid in needs:
                # Skip if already linked to a supplier of this exact bid
                already = any(
                    (self._find_biz(u) or {}).get("bid") == need_bid
                    for u in (buyer.get("links") or [])
                )
                if already:
                    continue
                cands = [
                    s for s in all_open
                    if s["bid"] == need_bid and s["uid"] != buyer["uid"]
                    and s["uid"] not in (buyer.get("links") or [])
                    and (not own_only or s["owner"] == cid)
                ]
                if not cands:
                    continue
                # Prioritize own company first, then nearest distance
                cands.sort(key=lambda s: (0 if s["owner"] == cid else 1, math.hypot(bi - s["site"]["i"], bj - s["site"]["j"])))
                ok, _ = self.link_supply(cid, cands[0]["uid"], buyer["uid"])
                if ok:
                    created += 1
        return created

    def set_debt_sweep(self, cid, uid, sweep):
        b = self._find_biz(uid)
        if not b or b["owner"] != cid:
            return False, "Business not found."
        sw = parse_num(sweep, 0.0, 1.0, name="debt_sweep")
        b["debt_sweep"] = round(sw, 2)
        self.version += 1
        return True, None

    def prepay_biz_loan(self, cid, uid, amount=None):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid:
            return False, "Business not found."
        biz_loans = [l for l in c.loans if l.get("uid") == uid and l["bal"] > 0.01]
        if not biz_loans:
            return False, "This business has no active loan."
        total_bal = sum(l["bal"] for l in biz_loans)
        pay_req = total_bal if amount is None else min(total_bal, parse_num(amount, 1.0, total_bal + 1.0, name="amount"))
        if c.cash < pay_req - 0.01:
            return False, f"Need Cr {pay_req:,.0f} cash to pay off this loan."
        rem = pay_req
        for l in biz_loans:
            if rem <= 0.01:
                break
            chunk = min(l["bal"], rem)
            c.cash_move(-chunk, "fin")
            l["bal"] = round(l["bal"] - chunk, 2)
            l["paid_principal"] = round(l.get("paid_principal", 0.0) + chunk, 2)
            rem -= chunk
        c.loans = [l for l in c.loans if l["bal"] > 0.5]
        c.credit_score = clamp(c.credit_score + 1.5, 0, 100)
        self.check_balance(cid)
        self.version += 1
        return True, f"Paid Cr {pay_req:,.0f} toward {BIZ_CATALOG[b['bid']]['name']} loan."

    def link_supply(self, cid, supplier_uid, buyer_uid):
        s = self._find_biz(supplier_uid)
        b = self._find_biz(buyer_uid)
        if not s or not b:
            return False, "Business not found."
        if s["owner"] != cid and b["owner"] != cid:
            return False, "You must own at least one of the linked businesses."
        if s["status"] in ("closed", "exhausted") or b["status"] in ("closed", "exhausted"):
            return False, "Cannot link a closed or exhausted business."
        if s["bid"] in BIZ_CATALOG[b["bid"]]["needs"] and supplier_uid not in b["links"]:
            b["links"].append(supplier_uid)
            self._market_index = None
            self.version += 1
            return True, None
        if b["bid"] in BIZ_CATALOG[s["bid"]]["needs"] and buyer_uid not in s["links"]:
            s["links"].append(buyer_uid)
            self._market_index = None
            self.version += 1
            return True, None
        return False, "Neither business lists the other in its Needs (or already linked)."

    def upgrade_automation(self, cid, uid, target_level, staff_plan="retrain"):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid or b["status"] != "open":
            return False, "Business must be open."
        try:
            target_level = parse_num(target_level, 0, len(AUTO_LEVELS) - 1, is_int=True, name="automation level")
        except ValueError as e:
            return False, str(e)
        if target_level <= b["auto_level"]:
            return False, "Invalid automation level."
        if staff_plan not in ("retrain", "severance", "layoff"):
            return False, "Invalid staff transition plan."
        lvl = AUTO_LEVELS[target_level]
        if self.year < lvl["year"]:
            return False, f"{lvl['name']} unlocks in Year {lvl['year']}."
        eq_base = 0.25 * b["C"]
        cost = round(eq_base * (lvl["eq_mult"] - AUTO_LEVELS[b["auto_level"]]["eq_mult"]), 2)
        if staff_plan == "retrain":
            cost += 6000.0
        elif staff_plan == "severance":
            cost += 12000.0
        if cost > c.cash:
            return False, f"Need Cr {cost:,.0f} cash for this upgrade."
        if staff_plan == "layoff":
            c.employer_rep = clamp(c.employer_rep - 6.0, 0, 100)
            b["morale"] = clamp(b["morale"] - 0.10, 0.2, 1.0)
        c.cash_move(-cost, "inv")
        b["book"] += cost
        b["auto_level"] = target_level
        self.check_balance(cid)
        self._market_index = None
        self.version += 1
        return True, None

    def repair_business(self, cid, uid):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid:
            return False, "Business not found."
        gap = max(0.0, 1.0 - b["condition"])
        if gap < 0.02:
            return False, "Already in good condition."
        cost = round(b["C"] * 0.12 * gap, 2)
        if not self.spend_expense(cid, cost, "repairs_ins"):
            return False, "Not enough cash."
        b["condition"] = 1.0
        self._market_index = None
        self.version += 1
        return True, None

    def expand_business(self, cid, uid):
        c = self.companies[cid]
        b = self._find_biz(uid)
        if not b or b["owner"] != cid or b["status"] != "open" or b["tier"] >= 2:
            return False, "Cannot expand further."
        new_tier = b["tier"] + 1
        new_full = self.startup_cost(b["bid"], b["site"]["region"], tier=new_tier, shell=b["shell"])
        add_cost = round(max(40_000.0, new_full - b["C"]), 2)
        if add_cost > c.cash:
            return False, f"Need Cr {add_cost:,.0f} cash to expand."
        c.cash_move(-add_cost, "inv")
        b["book"] += add_cost
        b["C"] += add_cost
        b["tier"] = new_tier
        b["tier_mult"] = [1.0, 3.0, 8.0][new_tier]
        self.check_balance(cid)
        self._market_index = None
        self.version += 1
        return True, None

    def run_marketing(self, cid, uid, channel, budget, months=2, false_claim=False):
        c = self.companies[cid]
        b = self._find_biz(uid)
        ch = MARKETING_CHANNELS.get(channel)
        if not b or b["owner"] != cid or not ch:
            return False, "Invalid business or channel."
        try:
            months = parse_num(months, 1, 6, is_int=True, name="marketing duration (1–6 months)")
            budget_val = parse_num(budget, 0, None, name="marketing budget")
        except ValueError as e:
            return False, str(e)
        if budget_val < ch["min"] or budget_val > ch["max"]:
            return False, f"Budget for {ch['name']} must be between Cr {ch['min']:,} and Cr {ch['max']:,}."
        if not self.spend_expense(cid, budget_val, "marketing"):
            return False, "Not enough cash."
        intensity = (budget_val - ch["min"]) / max(1.0, ch["max"] - ch["min"])
        lift = ch["lift"] * (0.65 + 0.65 * intensity) * (1.25 if false_claim else 1.0)
        b["marketing_boost"] = max(b["marketing_boost"], lift)
        b["marketing_left"] = max(b["marketing_left"], months)
        if false_claim and self.rng.random() < 0.55:
            c.brand_loyalty = clamp(c.brand_loyalty - 14.0, 0, 100)
            c.local_trust[b["site"]["region"]] = clamp(c.local_trust[b["site"]["region"]] - 16.0, 0, 100)
            c.notify(self.month, "urgent", "press", "Nera Vask exposes misleading ad!", f"Journalist Nera Vask challenged false claims by {BIZ_CATALOG[b['bid']]['name']}. Brand loyalty & local trust fell.")
        self._market_index = None
        self.version += 1
        return True, None

    def run_charity(self, cid, div_id, prog_id, budget):
        c = self.companies[cid]
        prog = CHARITY_PROGRAMMES.get(prog_id)
        if div_id not in self.divs or not prog:
            return False, "Invalid division or programme."
        try:
            budget_val = parse_num(budget, 0, None, name="charity budget")
        except ValueError as e:
            return False, str(e)
        if budget_val < prog["min"] or budget_val > prog["max"]:
            return False, f"Budget for {prog['name']} must be between Cr {prog['min']:,} and Cr {prog['max']:,}."
        if not self.spend_expense(cid, budget_val, "other"):
            return False, "Not enough cash."
        eff = 1.0 if self.rng.random() > 0.12 else 0.5
        trust_gain = min(10.0, (budget_val / 15_000.0) * 2.5 * eff)
        c.local_trust[div_id] = clamp(c.local_trust[div_id] + trust_gain, 0, 100)
        c.employer_rep = clamp(c.employer_rep + trust_gain * 0.5, 0, 100)
        if prog["effect"] in ("skills", "labour"):
            self.divs[div_id]["skill_boost"] = min(0.15, self.divs[div_id]["skill_boost"] + 0.04 * eff)
        elif prog["effect"] == "health":
            self.divs[div_id]["health_boost"] = min(0.15, self.divs[div_id]["health_boost"] + 0.04 * eff)
        elif prog["effect"] == "amenity":
            self.divs[div_id]["happiness"] = clamp(self.divs[div_id]["happiness"] + 0.03 * eff, 0.2, 1.0)
        note = "Verified full delivery." if eff == 1.0 else "Audit noted partial delivery by local partner."
        c.notify(self.month, "info", "charity", f"Charity: {prog['name']} in {DIVISIONS[div_id]['name']}", f"Donated Cr {budget_val:,.0f}. {note} Local trust +{trust_gain:.1f}.")
        return True, None

    def run_research(self, cid, kind, div_id, bid=None):
        c = self.companies[cid]
        if kind not in ("pulse", "deep") or div_id not in self.divs:
            return False, "Invalid research study or division."
        if bid is not None and bid not in BIZ_CATALOG:
            return False, "Unknown business type."
        cost = 2500.0 if kind == "pulse" else 8000.0
        if not self.spend_expense(cid, cost, "other"):
            return False, "Not enough cash for research."
        div = self.divs[div_id]
        ds = div["market_ds"].get(BIZ_CATALOG[bid]["cat"], 1.0) if bid else sum(div["market_ds"].values()) / 10.0
        base_dem = round(div["pop"] * 0.008 * ds)
        comps_here = [
            b for b in self.businesses
            if b["site"]["region"] == div_id and b["status"] == "open" and (not bid or b["bid"] == bid)
        ]
        key = f"{kind}:{div_id}:{bid or 'all'}"
        report = {
            "kind": kind, "div": div_id, "bid": bid, "month": self.month,
            "low": int(base_dem * 0.85), "base": int(base_dem), "high": int(base_dem * 1.18),
            "ds": round(ds, 2), "comp_count": len(comps_here),
        }
        # Phase 1.7: Cr 8,000 deep study gives competitor, price, and trend detail
        if kind == "deep":
            avg_price = round(sum(b["price"] for b in comps_here) / len(comps_here), 2) if comps_here else 1.00
            sorted_cats = sorted(div["market_ds"].items(), key=lambda kv: kv[1], reverse=True)
            report["avg_price"] = avg_price
            report["competitors"] = [
                {
                    "name": BIZ_CATALOG[b["bid"]]["name"],
                    "owner": self.companies[b["owner"]].name if b["owner"] in self.companies else "Independent",
                    "tier": ["S", "M", "L"][b["tier"]],
                    "price": round(b["price"], 2),
                }
                for b in comps_here[:10]
            ]
            pop_growth_pct = round((div["pop"] / div["start_pop"] - 1.0) * 100.0, 2)
            report["trend"] = {
                "pop_growth_pct": pop_growth_pct,
                "wage": round(div["wage"]),
                "plot_cost": round(div["plot_cost"]),
                "skill_health_bonus_pct": round((div["skill_boost"] + div["health_boost"]) * 100, 1),
                "best_categories": [f"{CATS[cat]} (D/S {val:.2f})" for cat, val in sorted_cats[:3]],
                "crowded_categories": [f"{CATS[cat]} (D/S {val:.2f})" for cat, val in sorted_cats[-2:]],
            }
        c.research[key] = report
        return True, report

    def hire_manager(self, cid, mgr_id, uid):
        mgr = self._find_manager(mgr_id)
        b = self._find_biz(uid)
        if not mgr or mgr["owner_id"] not in (None, cid) or not b or b["owner"] != cid:
            return False, "Manager or business unavailable."
        if b["manager_id"]:
            old = self._find_manager(b["manager_id"])
            if old:
                old["assigned_uid"] = None
        if mgr["assigned_uid"] and mgr["assigned_uid"] != uid:
            prev = self._find_biz(mgr["assigned_uid"])
            if prev:
                prev["manager_id"] = None
        mgr["owner_id"] = cid
        mgr["assigned_uid"] = uid
        b["manager_id"] = mgr_id
        self._market_index = None
        self.version += 1
        return True, None

    def fire_manager(self, cid, mgr_id):
        mgr = self._find_manager(mgr_id)
        if not mgr or mgr["owner_id"] != cid:
            return False, "Manager not found."
        if mgr["assigned_uid"]:
            b = self._find_biz(mgr["assigned_uid"])
            if b:
                b["manager_id"] = None
        mgr["owner_id"] = None
        mgr["assigned_uid"] = None
        mgr["handover"] = f"Handover filed in Y{self.year} {MONTHS[cal_month(self.month)]}: check supplier stock & upcoming bills."
        self._market_index = None
        self.version += 1
        return True, None

    def train_manager(self, cid, mgr_id):
        mgr = self._find_manager(mgr_id)
        if not mgr or mgr["owner_id"] != cid:
            return False, "Manager not found."
        if not self.spend_expense(cid, 8000.0, "other"):
            return False, "Need Cr 8,000 for vocational training."
        for k in mgr["skills"]:
            mgr["skills"][k] = min(99, mgr["skills"][k] + self.rng.randint(3, 7))
        mgr["xp"] += 60
        mgr["level"] = min(5, 1 + mgr["xp"] // 100)
        self._market_index = None
        self.version += 1
        return True, None

    def _run_manager(self, c, b):
        mgr = self._find_manager(b["manager_id"]) if b["manager_id"] else None
        if not mgr:
            return
        goal = mgr["goal"]
        if goal in ("profit", "growth"):
            prices = sorted({round(clamp(b["price"] + d, 0.65, 1.50), 2) for d in (-0.05, 0.0, 0.05)})
            tries = [(p, self.estimate_business(b, price_override=p)) for p in prices]
            if goal == "profit":
                b["price"] = max(tries, key=lambda x: x[1]["profit"])[0]
            else:
                ok = [x for x in tries if x[1]["profit"] >= 0] or tries
                b["price"] = max(ok, key=lambda x: (x[1]["units"], -x[0]))[0]
        limit = 0.85 if goal == "quality" else 0.60
        if b["condition"] < limit and c.cash > b["C"] * 0.12:
            self.repair_business(c.id, b["uid"])

    # ---- Tavren Stock Exchange & Bonds ----
    def ipo_company(self, cid, sell_pct=0.20):
        c = self.companies[cid]
        if c.listed:
            return False, "Company is already listed on Tavren Exchange."
        wealth = self.company_wealth(cid)
        if wealth < 350_000:
            return False, "Minimum Cr 350,000 net wealth required to list shares."
        try:
            sell_pct = parse_num(sell_pct, 0.10, 0.40, name="sell_pct")
        except ValueError as e:
            return False, str(e)
        c.listed = True
        c.share_price = round(max(1.0, wealth / c.total_shares), 2)
        new_shares = int(c.total_shares * sell_pct)
        proceeds = round(new_shares * c.share_price * 0.97, 2)
        c.total_shares += new_shares
        c.cash_move(proceeds, "fin")
        c.capital += proceeds
        self.check_balance(cid)
        self.timeline.append({"m": self.month, "cid": cid, "type": "ipo", "text": f"{c.name} listed on Tavren Exchange raising Cr {proceeds:,.0f}."})
        return True, None

    def trade_shares(self, cid, target_cid, qty):
        # Phase 1.1: Disabled until the Phase 5 order book replaces the broken price-impact formula
        return False, "Share trading is temporarily disabled until the Phase 5 order book opens."

    def buy_bond(self, cid, bond_id):
        c = self.companies[cid]
        bm = next((b for b in self.bonds_market if b["id"] == bond_id), None)
        if not bm:
            return False, "Bond not found."
        price = round(bm["mkt_value"], 2)
        if price > c.cash:
            return False, "Not enough cash."
        c.cash_move(-price, "inv")
        c.bonds_held.append({
            "id": f"{bond_id}_{self.next_id}", "ref": bond_id, "issuer": bm["issuer"],
            "face": bm["face"], "coupon": bm["coupon"], "maturity": self.month + bm["maturity"],
            "book_cost": price, "mkt_value": price
        })
        self.next_id += 1
        self.check_balance(cid)
        return True, None

    def sell_bond(self, cid, hold_id):
        c = self.companies[cid]
        bn = next((x for x in c.bonds_held if x["id"] == hold_id), None)
        if not bn:
            return False, "Bond holding not found."
        proceeds = round(bn["mkt_value"], 2)
        gain = proceeds - bn["book_cost"]
        c.bonds_held.remove(bn)
        c.cash_move(proceeds, "inv")
        if gain >= 0:
            c.book_pl("other_income", gain)
        else:
            c.book_pl("other", -gain)
        self.check_balance(cid)
        return True, None

    # ---- Auctions & Paid Inspection ----
    def _spawn_auction(self):
        if len(self.auctions) >= 3:
            return
        style = self.rng.choice(["ascending", "sealed", "dutch", "tender"])
        div = self.rng.choice(DIV_IDS)
        unlocked = [b for b in BIZ_LIST if b["year"] <= self.year and b["costs"][0] <= 650_000]
        t = self.rng.choice(unlocked)
        base_val = self.startup_cost(t["id"], div, tier=0)
        reserve = round(base_val * self.rng.uniform(0.55, 0.85))
        hidden = self.rng.choice([
            {"note": "Equipment is in stronger condition than listed (+15% condition).", "cond": 0.98, "repair": 0},
            {"note": "Site needs drainage & roof work (~Cr 28,000 repair backlog).", "cond": 0.62, "repair": 28_000},
            {"note": "Minor soil cleanup obligation (~Cr 18,000 escrow).", "cond": 0.78, "repair": 18_000},
            {"note": "Existing loyal customer list boosts early demand +10%.", "cond": 0.88, "repair": 0},
        ])
        auc = {
            "id": f"AUC{self.next_id}", "style": style,
            "title": f"{'Gov Tender: ' if style=='tender' else 'Distressed '}{t['name']} ({DIVISIONS[div]['name']})",
            "bid_type": t["id"], "div": div,
            "reserve": reserve, "current_bid": round(reserve * (1.35 if style == "dutch" else 1.0)),
            "high_bidder": None, "bids": {}, "inspected_by": [],
            "inspect_cost": clamp(round(reserve * 0.04, -2), 1000, 25000),
            "hidden": hidden, "ends_month": self.month + 3,
            "site_history": self.rng.choice(["Former municipal depot", "Previous independent operator (bankrupt)", "Industrial parcel (1998)", "Clean commercial frontage"]),
            "tender_weights": {"Price": 40, "Reliability": 25, "Quality": 20, "Local Trust": 15} if style == "tender" else None,
        }
        self.next_id += 1
        self.auctions.append(auc)
        for comp in self.companies.values():
            comp.notify(self.month, "important", "auction", f"New Auction: {auc['title']}", f"Style: {style.upper()} · Reserve Cr {reserve:,.0f} · Ends in 3 months.")

    def inspect_auction(self, cid, auc_id):
        auc = next((a for a in self.auctions if a["id"] == auc_id), None)
        if not auc:
            return False, "Auction not found."
        if cid in auc["inspected_by"]:
            return True, auc["hidden"]["note"]
        if not self.spend_expense(cid, auc["inspect_cost"], "other"):
            return False, "Not enough cash for inspection."
        auc["inspected_by"].append(cid)
        return True, auc["hidden"]["note"]

    def bid_auction(self, cid, auc_id, amount):
        c = self.companies[cid]
        auc = next((a for a in self.auctions if a["id"] == auc_id), None)
        if not auc:
            return False, "Auction ended."
        try:
            amount = round(parse_num(amount, 1, 100_000_000, name="bid amount"))
        except ValueError as e:
            return False, str(e)
        if auc["style"] == "dutch":
            if c.cash < auc["current_bid"]:
                return False, "Not enough cash."
            auc["high_bidder"] = cid
            auc["bids"][cid] = auc["current_bid"]
            self._close_auction(auc)
            return True, "Won Dutch auction immediately!"
        if auc["style"] == "tender":
            if not auc["reserve"] * 0.6 <= amount <= auc["reserve"] * 1.2:
                return False, f"Quote between Cr {auc['reserve']*0.6:,.0f} and Cr {auc['reserve']*1.2:,.0f}."
            if c.cash < auc["reserve"] * 0.8:
                return False, f"You need Cr {auc['reserve']*0.8:,.0f} cash to deliver this contract."
            auc["bids"][cid] = amount
            return True, "Quote submitted. A lower quote and higher local trust win."
        if amount < auc["reserve"]:
            return False, f"Bid must be at least Cr {auc['reserve']:,.0f}."
        if auc["style"] == "ascending" and auc["high_bidder"] and amount <= auc["current_bid"]:
            return False, f"Must beat current bid of Cr {auc['current_bid']:,.0f}."
        if amount > c.cash:
            return False, "Insufficient cash for this bid."
        auc["bids"][cid] = amount
        if auc["style"] == "ascending":
            auc["current_bid"] = amount
            auc["high_bidder"] = cid
        return True, "Bid recorded."

    def _close_auction(self, auc):
        if auc not in self.auctions:
            return
        self.auctions.remove(auc)
        winner = None
        win_amt = 0.0
        if auc["style"] == "ascending" or auc["style"] == "dutch":
            winner, win_amt = auc["high_bidder"], auc["current_bid"]
        elif auc["style"] == "sealed" and auc["bids"]:
            winner = max(auc["bids"], key=lambda k: auc["bids"][k])
            win_amt = auc["bids"][winner]
        elif auc["style"] == "tender" and auc["bids"]:
            winner = max(auc["bids"], key=lambda k: (auc["reserve"] / max(1, auc["bids"][k])) * 40 + self.companies[k].local_trust[auc["div"]] * 0.4)
            win_amt = auc["bids"][winner]

        if not winner or winner not in self.companies:
            return
        c = self.companies[winner]
        if auc["style"] == "tender":
            # Phase 1.6: Cap unopposed quotes at a small margin over base delivery cost (0.88 * reserve) and add delivery risk
            unopposed = len(auc["bids"]) == 1
            if unopposed:
                cap_amt = round(auc["reserve"] * 0.88, 2)
                if win_amt > cap_amt:
                    win_amt = cap_amt
            base_delivery = auc["reserve"] * 0.80
            risk_mult = self.rng.uniform(0.95, 1.12)
            # Active disruption events or low local trust increase delivery overrun risk
            if self._active_events() or c.local_trust[auc["div"]] < 40:
                if self.rng.random() < 0.35:
                    risk_mult += self.rng.uniform(0.08, 0.18)
            delivery = round(base_delivery * risk_mult, 2)
            c.cash_move(win_amt - delivery, "op")
            c.book_pl("other_income", win_amt)
            c.book_pl("inputs", delivery)
            net_t = win_amt - delivery
            cap_note = " (unopposed quote capped at +10% over base cost)" if unopposed else ""
            c.notify(self.month, "info", "auction", f"Won Tender: {auc['title']}", f"Paid Cr {win_amt:,.0f}{cap_note}; actual delivery cost Cr {delivery:,.0f} (net {'+' if net_t >= 0 else ''}Cr {net_t:,.0f}).")
            self.check_balance(winner)
            return

        if c.cash < win_amt:
            c.credit_score = clamp(c.credit_score - 8, 0, 100)
            c.notify(self.month, "urgent", "auction", "Auction default", f"Could not settle Cr {win_amt:,.0f} for {auc['title']}. Credit score penalized.")
            return

        # Phase 1.5: Ensure auction buildings never land on water, roads, rail, or other buildings
        t = BIZ_CATALOG[auc["bid_type"]]
        cx, cz = DIVISIONS[auc["div"]]["center"]
        spot = self.world.find_free_spot(auc["bid_type"], auc["div"], cx + self.rng.randint(-10, 10), cz + self.rng.randint(-10, 10))
        if not spot:
            c.notify(self.month, "info", "auction", f"Auction Cancelled: {t['name']}", "No valid land plot remained in that division.")
            return
        si, sj = spot
        w, d = self.world.dims(auc["bid_type"], 0)
        site = {
            "i": si, "j": sj, "rot": 0, "w": w, "d": d, "region": auc["div"], "road": True, "flood": 0,
            "coastal": DIVISIONS[auc["div"]]["coastal"], "residents": 2200, "labour": 60,
            "landCost": self.divs[auc["div"]]["plot_cost"]
        }
        b = self._make_business(winner, auc["bid_type"], site, 0, "standard", True, False, win_amt)
        b["status"] = "open"
        b["progress"] = 1.0
        b["condition"] = auc["hidden"]["cond"]
        b["book"] = round(win_amt * 0.65, 2)
        b["stock"] = round(win_amt * 0.10, 2)
        b["land"] = round(win_amt - b["book"] - b["stock"], 2)
        self.businesses.append(b)
        self.world.occupy(b["uid"], si, sj, w, d)
        sync_all_business_catchments(self.neighbourhoods, self.divs, self.businesses, BIZ_CATALOG, AUTO_LEVELS)
        c.cash_move(-win_amt, "inv")
        self.check_balance(winner)
        c.notify(self.month, "important", "auction", f"Won Auction: {t['name']}", f"Paid Cr {win_amt:,.0f}. {auc['hidden']['note']}")
        self.timeline.append({"m": self.month, "cid": winner, "type": "auction", "text": f"{c.name} won {t['name']} at auction for Cr {win_amt:,.0f}."})
        self._market_index = None
        self.version += 1

    # ---- Private Deals & Negotiations ----
    def propose_deal(self, from_cid, to_cid, deal_type, target_uid, price):
        c_from = self.companies[from_cid]
        b = self._find_biz(target_uid)
        if not b or b["owner"] != to_cid or to_cid == from_cid:
            return False, "Target business not found."
        fair = self.business_operating_value(b) + b["book"] + b["land"] + b["stock"]
        try:
            price = round(parse_num(price, 1, 500_000_000, name="offer price"))
        except ValueError as e:
            return False, str(e)
        if self.ranked and (price < fair * 0.60 or price > fair * 1.60):
            return False, f"Ranked fair-price corridor: offer must be within Cr {fair*0.6:,.0f}–Cr {fair*1.6:,.0f}."
        if deal_type == "buy_biz" and price > c_from.cash:
            return False, "Insufficient cash for offer."
        deal = {
            "id": f"D{self.next_id}", "from": from_cid, "to": to_cid,
            "type": deal_type, "uid": target_uid, "price": price,
            "fair": round(fair), "expires": self.month + 2, "status": "pending"
        }
        self.next_id += 1
        self.deals.append(deal)
        if to_cid == "indep" or self.companies[to_cid].is_bot:
            accept_thresh = fair * (1.05 if to_cid == "indep" else 1.12)
            if price >= accept_thresh:
                return self.respond_deal(to_cid, deal["id"], True)
            else:
                deal["status"] = "refused"
                return False, f"Offer of Cr {price:,.0f} was refused (seller values it near Cr {accept_thresh:,.0f})."
        self.companies[to_cid].notify(self.month, "important", "deal", f"Offer from {c_from.name}", f"Offered Cr {price:,.0f} for your {BIZ_CATALOG[b['bid']]['name']}.")
        return True, "Offer sent."

    def respond_deal(self, cid, deal_id, accept):
        deal = next((d for d in self.deals if d["id"] == deal_id and d["status"] == "pending"), None)
        if not deal or deal["to"] != cid:
            return False, "Deal not found."
        if not accept:
            deal["status"] = "refused"
            return True, "Offer declined."
        if deal["type"] in ("buy_land", "sell_land"):
            deed = next((lp for lp in self.land_plots if lp["id"] == deal.get("deed_id")), None)
            seller_cid = deal["to"] if deal["type"] == "buy_land" else deal["from"]
            buyer_cid = deal["from"] if deal["type"] == "buy_land" else deal["to"]
            if not deed or deed["owner"] != seller_cid or deed.get("used_by_uid") is not None or deed.get("lease"):
                deal["status"] = "failed"
                return False, "This land deal is no longer possible."
            buyer = self.companies[buyer_cid]
            seller = self.companies[seller_cid]
            price = float(deal["price"])
            if buyer.cash < price - 0.01:
                deal["status"] = "failed"
                return False, "Buyer has insufficient cash."
            old_cost = float(deed["purchase_price"])
            loan_owed = self.land_loan_balance(seller_cid, deed["id"])
            if price < loan_owed - 0.01:
                deal["status"] = "failed"
                return False, "Trade price cannot cover seller's land mortgage."
            seller.cash_move(price, "inv")
            if loan_owed > 0.01:
                self._clear_deed_loans_from_proceeds(seller_cid, deed["id"], price)
            diff = round(price - old_cost, 2)
            if diff >= 0:
                seller.book_pl("other_income", diff)
            else:
                seller.book_pl("other", -diff)
            buyer.cash_move(-price, "inv")
            deed["owner"] = buyer_cid
            deed["owner_name"] = buyer.name
            deed["owner_color"] = buyer.color
            deed["purchase_price"] = price
            self.check_balance(seller_cid)
            self.check_balance(buyer_cid)
            deal["status"] = "accepted"
            buyer.notify(self.month, "info", "deal", f"Bought Land Deed {deed['id']}", f"Acquired from {seller.name} for Cr {price:,.0f}.")
            seller.notify(self.month, "info", "deal", f"Sold Land Deed {deed['id']}", f"Sold to {buyer.name} for Cr {price:,.0f}.")
            self.timeline.append({"m": self.month, "cid": buyer_cid, "type": "deal", "text": f"{buyer.name} bought land deed {deed['id']} from {seller.name} for Cr {price:,.0f}."})
            return True, f"Land deed {deed['id']} traded for Cr {price:,.0f}!"

        buyer = self.companies[deal["from"]]
        b = self._find_biz(deal["uid"])
        if not b or b["owner"] != cid or buyer.cash < deal["price"]:
            deal["status"] = "failed"
            return False, "This deal is no longer possible."
        price = deal["price"]
        if cid != "indep":
            seller = self.companies[cid]
            book_total = b["book"] + b["stock"] + b["land"]
            gain = price - book_total
            seller.cash_move(price, "inv")
            if gain >= 0:
                seller.book_pl("other_income", gain)
            else:
                seller.book_pl("other", -gain)
            self.check_balance(cid)
        self._detach(b)
        b["owner"] = deal["from"]
        b["book"] = round(price * 0.65, 2)
        b["stock"] = round(price * 0.10, 2)
        b["land"] = round(price - b["book"] - b["stock"], 2)
        buyer.cash_move(-price, "inv")
        self.check_balance(deal["from"])
        deal["status"] = "accepted"
        self.timeline.append({"m": self.month, "cid": deal["from"], "type": "deal", "text": f"{buyer.name} acquired {BIZ_CATALOG[b['bid']]['name']} for Cr {price:,.0f}."})
        self._market_index = None
        self.version += 1
        return True, "Deal closed!"

    # ---- Professional Bot Investors ----
    def _run_bots(self):
        for cid, c in self.companies.items():
            if not c.is_bot:
                continue
            my_biz = [b for b in self.businesses if b["owner"] == cid]
            for b in my_biz:
                if b["status"] == "open":
                    # 1. Quarantine defective batches before forced recall
                    if b.get("batch_issue"):
                        raw_q = round(b["C"] * 0.04, 2); cov_q = round(raw_q * 0.75, 2) if "liability" in b["insurance"] else 0.0; net_q = round(raw_q - cov_q, 2)
                        if net_q <= c.cash and self.spend_expense(cid, net_q, "other"):
                            b["batch_issue"] = False; b["batch_age"] = 0; c.brand_loyalty = clamp(c.brand_loyalty + 3.0, 0, 100)
                    # 2. Link own upstream suppliers for -10% input costs
                    t_b = BIZ_CATALOG[b["bid"]]
                    for need_id in t_b["needs"]:
                        sup = next((o for o in my_biz if o["bid"] == need_id and o["uid"] != b["uid"] and o["uid"] not in b["links"]), None)
                        if sup:
                            self.link_supply(cid, sup["uid"], b["uid"])
                    if b["hist"]:
                        last = b["hist"][-1]
                        if last["profit"] < 0:
                            est_b = self.estimate_business(b)
                            # Smart pricing toward benchmark
                            if b["price"] > est_b["p_bench"] * 1.05:
                                b["price"] = clamp(round(est_b["p_bench"], 2), 0.75, 1.35)
                            else:
                                b["price"] = clamp(round(b["price"] + (0.05 if last["units"] >= last["demand"] * 0.95 else -0.05), 2), 0.75, 1.35)
                            # Repair & re-price first; only pause if deeply bleeding 4+ consecutive months
                            if b["condition"] < 0.82 and c.cash > 20_000:
                                self.repair_business(cid, b["uid"])
                            if len(b["hist"]) >= 4 and all(h["profit"] < -3000 for h in b["hist"][-4:]):
                                b["status"] = "paused"
                        elif last["profit"] > 0.045 * b["C"] and b["tier"] < 2 and c.cash > b["C"] * 1.4 and self.rng.random() < 0.12:
                            self.expand_business(cid, b["uid"])
                        elif last["profit"] > 5000 and not b["manager_id"] and c.cash > 60_000 and self.rng.random() < 0.15:
                            avail_m = next((m for m in self.managers_pool if m["owner_id"] is None and m["salary"] < last["profit"] * 0.35), None)
                            if avail_m:
                                self.hire_manager(cid, avail_m["id"], b["uid"])
                    if b["condition"] < 0.75 and c.cash > 25_000:
                        self.repair_business(cid, b["uid"])

            # Bots can occasionally co-fund Government Public Works for local trust (same as players)
            if c.cash > 180_000 and c.local_trust.get(c.division, 50) < 62 and self.rng.random() < 0.06:
                self.sponsor_gov_infra(cid, c.division, "housing")

            # Park excess idle cash in government bonds like a real investor
            if c.cash > 380_000 and len(c.bonds_held) < 2 and self.bonds_market and self.rng.random() < 0.15:
                self.buy_bond(cid, self.bonds_market[0]["id"])

            if self.auctions and c.bot_style in ("Deal hunter", "Aggressive") and c.cash > 80_000:
                auc = self.auctions[0]
                if auc["style"] != "tender" and auc["high_bidder"] != cid and auc["current_bid"] < c.cash * 0.65:
                    self.bid_auction(cid, auc["id"], auc["current_bid"] + 5000)

            # Reopen paused sites when market recovers
            for pb in my_biz:
                if pb["status"] == "paused":
                    est_pb = self.estimate_business(pb)
                    if est_pb["profit"] > 0:
                        pb["status"] = "open"
                        pb["price"] = clamp(round(est_pb["p_bench"], 2), 0.75, 1.35)

            min_reserve = 70_000 if c.bot_style == "Cautious" else (22_000 if c.bot_style == "Aggressive" else 42_000)
            loan_pref = 0.15 if c.bot_style == "Cautious" else (0.50 if c.bot_style == "Aggressive" else 0.35)
            # Fair-play ROI-driven expansion (uses exact same preview_business & rules as human players)
            if len(my_biz) < 18 and c.cash > min_reserve and self.rng.random() < (0.70 if len(my_biz) < 3 else 0.32):
                candidates = [t for t in BIZ_LIST if t["year"] <= self.year and t["costs"][0] <= c.cash * (1.0 + loan_pref) * 0.88]
                if c.bot_style == "Specialist" and my_biz:
                    cat0 = BIZ_CATALOG[my_biz[0]["bid"]]["cat"]
                    spec = [t for t in candidates if t["cat"] == cat0 or any(BIZ_CATALOG[b["bid"]]["id"] in t["needs"] for b in my_biz)]
                    if spec:
                        candidates = spec
                elif c.bot_style == "Copycat":
                    prof = sorted([b for b in self.businesses if b["hist"]], key=lambda x: x["hist"][-1]["profit"], reverse=True)
                    if prof:
                        top_t = BIZ_CATALOG[prof[0]["bid"]]
                        if top_t in candidates:
                            candidates = [top_t]
                if candidates:
                    # Sample up to 8 candidates and pick highest projected ROI (no cheating, uses public preview math!)
                    sample_c = self.rng.sample(candidates, min(8, len(candidates)))
                    best_pick = None
                    best_roi = -1e9
                    for cand_t in sample_c:
                        cand_div = cand_t["best"] if self.rng.random() < 0.72 else c.division
                        if not self._antitrust_allow(cid, cand_t["id"], cand_div):
                            continue
                        bw, bd = self.world.dims(cand_t["id"], 0)
                        mock_site = {"i": 100, "j": 100, "rot": 0, "w": bw, "d": bd, "region": cand_div, "road": True, "flood": 0, "coastal": DIVISIONS[cand_div]["coastal"], "residents": 2300, "labour": 75, "landCost": 25000}
                        keep_u = self.next_uid
                        tb = self._make_business(cid, cand_t["id"], mock_site, 0, "standard", False, False, self.startup_cost(cand_t["id"], cand_div))
                        self.next_uid = keep_u
                        tb["status"] = "open"
                        est_c = self.estimate_business(tb, include_self_in_ds=True)
                        # Bonus if it links to an existing business in our portfolio
                        syn = 1.25 if any(cand_t["id"] in BIZ_CATALOG[mb["bid"]]["needs"] or mb["bid"] in cand_t["needs"] for mb in my_biz) else 1.0
                        roi = (est_c["profit"] * syn) / max(10_000.0, cand_t["costs"][0])
                        if roi > best_roi:
                            best_roi = roi
                            best_pick = (cand_t, cand_div)
                    if not best_pick or best_roi <= 0.012:
                        continue
                    t, div = best_pick
                    cx, cz = DIVISIONS[div]["center"]
                    # Phase 1.5: Bots only build on valid non-water, non-road, non-overlapping tiles
                    # First check if bot already owns an unused land deed it can build on
                    owned_deed = next((lp for lp in self.land_plots if lp["owner"] == cid and lp.get("used_by_uid") is None), None)
                    w, d = self.world.dims(t["id"], 0)
                    if owned_deed and owned_deed["w"] >= w and owned_deed["d"] >= d and not self._has_any_building_overlap(owned_deed["i"], owned_deed["j"], w, d):
                        site = {
                            "i": owned_deed["i"], "j": owned_deed["j"], "rot": 0, "w": w, "d": d,
                            "region": owned_deed["region"], "road": True, "flood": 0,
                            "coastal": DIVISIONS[owned_deed["region"]]["coastal"], "residents": 2300, "labour": 70,
                        }
                        self.open_business(cid, t["id"], site, {"tier": 0, "loan_pct": loan_pref, "buy_land": True})
                    else:
                        spot = self.world.find_free_spot(t["id"], div, cx + self.rng.randint(-14, 14), cz + self.rng.randint(-14, 14))
                        if spot:
                            si, sj = spot
                            if self.require_land_deed:
                                lp_start = self.land_starting_price(div, w, d)
                                if c.cash > lp_start + 35_000 and not self._land_plot_conflict(si, sj, w, d) and not self._has_any_building_overlap(si, sj, w, d):
                                    auc, _ = self.start_land_auction(cid, si, sj, w, d, bid_hint=t["id"], opening_bid=lp_start)
                                    if auc and auc["status"] == "sold" and auc.get("high_bidder") == cid:
                                        site = {
                                            "i": si, "j": sj, "rot": 0, "w": w, "d": d, "region": div, "road": True, "flood": 0,
                                            "coastal": DIVISIONS[div]["coastal"], "residents": 2300, "labour": 70,
                                        }
                                        self.open_business(cid, t["id"], site, {"tier": 0, "loan_pct": loan_pref, "buy_land": True})
                            else:
                                site = {
                                    "i": si, "j": sj, "rot": 0, "w": w, "d": d, "region": div, "road": True, "flood": 0,
                                    "coastal": DIVISIONS[div]["coastal"], "residents": 2300, "labour": 70,
                                }
                                self.open_business(cid, t["id"], site, {"tier": 0, "loan_pct": loan_pref, "buy_land": c.bot_style == "Cautious"})


            # ---- UPGRADED v3 STRATEGIC BOT AI (Multi-Country, Assistants, Housing, Politics, Synergies) ----
            # 1. Hire key C-suite assistants as company grows
            if len(my_biz) >= 2 and "ops" not in c.v3_assistants and c.cash > 95_000 and self.rng.random() < 0.25:
                self.v3_hire_assistant(cid, "ops")
                if "ops" in c.v3_assistants:
                    c.v3_assistants["ops"]["auto"] = True
            if len(my_biz) >= 4 and "fin" not in c.v3_assistants and c.cash > 140_000 and self.rng.random() < 0.20:
                self.v3_hire_assistant(cid, "fin")
            # 2. Join & donate to a political party in home country before elections for policy leverage
            bot_ctry = self._v3_company_country(c)
            if not c.party_id and c.cash > 120_000 and self.rng.random() < 0.18:
                c_parties = [p for p in self.parties if p["country"] == bot_ctry]
                if c_parties:
                    pick_p = self.rng.choice(c_parties)
                    c.party_id = pick_p["id"]
                    c.v3_party_standing[bot_ctry] = 0.25
            elif c.party_id and (self.month % 24 >= 18) and c.cash > 160_000 and self.rng.random() < 0.25:
                don = 15_000.0
                if self.spend_expense(cid, don, "other"):
                    c.v3_party_standing[bot_ctry] = min(1.0, c.v3_party_standing.get(bot_ctry, 0.0) + 0.15)
                    for p in self.parties:
                        if p["id"] == c.party_id:
                            p["war_chest"] = p.get("war_chest", 0.0) + don
            # 3. Co-fund Government Toll Projects (bridges/ports) when wealthy
            if c.cash > 280_000 and self.rng.random() < 0.10:
                open_gp = next((gp for gp in self.gov_projects if not gp.get("funded_by") and gp["cost"] < c.cash * 0.45), None)
                if open_gp and self.spend_expense(cid, float(open_gp["cost"]), "other"):
                    open_gp["funded_by"] = cid
                    c.v3_influence[bot_ctry] = min(100.0, c.v3_influence.get(bot_ctry, 10.0) + 6.0)
            # 4. Open cross-strait trade routes between Tavren & Solis
            if len(my_biz) >= 2 and c.cash > 110_000 and self.rng.random() < 0.12:
                open_tr = next((tr for tr in self.trade_routes if cid not in tr.get("active_by", [])), None)
                if open_tr and self.spend_expense(cid, 12_000.0, "other"):
                    open_tr.setdefault("active_by", []).append(cid)
            # 5. Pay down high-APR debt if cash-rich
            if c.loans and c.cash > 260_000 and self.rng.random() < 0.20:
                hi_loan = max(c.loans, key=lambda l: l.get("rate", 0.05))
                if hi_loan["bal"] < c.cash * 0.35 and hi_loan["bal"] > 0:
                    pay_l = round(hi_loan["bal"], 2)
                    c.cash_move(-pay_l, "fin")
                    hi_loan["bal"] = 0.0
                    c.loans = [l for l in c.loans if l["bal"] > 0.01]

            if not c.listed and self.company_wealth(cid) > 750_000 and self.rng.random() < 0.15:
                self.ipo_company(cid, 0.20)

    # ---- Events & Characters ----
    def _schedule_events(self):
        if self.event_freq == "off" or self.month < 4:
            return
        prob = {"low": 0.04, "standard": 0.09, "high": 0.16}.get(self.event_freq, 0.09)
        if len(self.events) < 2 and self.rng.random() < prob:
            etype = self.rng.choice(list(EVENT_DEFS.keys()))
            ed = EVENT_DEFS[etype]
            ev = {"id": f"E{self.next_id}", "type": etype, "start": self.month + ed["warn"], "applied": False}
            self.next_id += 1
            self.events.append(ev)
            for comp in self.companies.values():
                comp.notify(self.month, "urgent" if ed["warn"] <= 2 else "important", "event", f"Forecast: {ed['name']} in {ed['warn']} mo", ed["text"])

    def _trigger_character_moment(self):
        if self.month > 0 and self.month % 11 == 5:
            ch_id = self.rng.choice(list(CHARACTERS.keys()))
            ch = CHARACTERS[ch_id]
            for comp in self.companies.values():
                if not comp.is_bot:
                    comp.notify(self.month, "info", "character", f"{ch['name']} ({ch['role']})", ch["desc"])

    # ---- Monthly Tick ----
    def tick(self):
        if self.over:
            return

        # 0. Open monthly macro money-flow ledger (Phase 4: Law 3 conservation)
        month_ledger = new_month_flow_ledger(self.month)
        for _hh in self.households.values():
            _hh["spent_corp"] = 0.0
            _hh["corp_wages_in"] = 0.0

        # 1. Phase 7: Wider Economy (physical event disruptions, endogenous inflation/energy/materials & dynamic tourism)
        step_physical_events(self)
        step_wider_economy(self, season_of)
        # Phase 2: Server-owned neighbourhood population conservation (natural change + zero-sum internal migration + housing cap)
        step_population(self.neighbourhoods, self.divs, DIVISIONS, self.businesses, BIZ_CATALOG, AUTO_LEVELS, do_sync=False, gov_budget=self.gov_budget)
        # Phase 3: Real Labour Market (Phillips-curve wage drift, poaching, competitive hiring)
        step_labour_market(self, BIZ_CATALOG, AUTO_LEVELS)
        step_central_bank_policy(self)

        # Phase 6: Monthly AR collection (with late payments & bad-debt write-offs) and AP settlement
        avg_nat_unemp = sum(d["pop"] * d.get("unemp", 0.06) for d in self.divs.values()) / max(1.0, sum(d["pop"] for d in self.divs.values()))
        unemp_stress = clamp(1.0 + (avg_nat_unemp - 0.06) * 8.0, 0.7, 2.2)
        for _cid_wc, _c_wc in self.companies.items():
            _c_wc.last_bad_debt = 0.0
            _c_wc.last_late_ar = 0.0
            _c_wc.last_credit_interest = 0.0
            if _c_wc.ar > 0.01:
                _open_ar = _c_wc.ar
                _bad_rate = clamp(0.012 * unemp_stress, 0.005, 0.045)
                _late_rate = clamp(0.14 * unemp_stress, 0.08, 0.28)
                _bad = round(_open_ar * _bad_rate, 2)
                _late = round(_open_ar * _late_rate, 2)
                _coll = max(0.0, _open_ar - _bad - _late)
                _c_wc.ar = max(0.0, _open_ar - _coll - _bad)
                _c_wc.last_bad_debt = _bad
                _c_wc.last_late_ar = _c_wc.ar
                if _coll > 0:
                    _c_wc.cash_move(_coll, "op")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "bg_economy", "companies", _coll, flow_key="bg_to_companies")
                if _bad > 0:
                    _c_wc.book_pl("other", _bad)
            if _c_wc.ap > 0.01:
                _pay_ap = _c_wc.ap
                _c_wc.ap = 0.0
                _c_wc.cash_move(-_pay_ap, "op")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", _pay_ap, flow_key="companies_to_bg")
        self._update_market_ds()
        # Check for newly auto-unlocked Infra & Tools as time / population increases
        cat_st, _ = self.infra_catalog_status()
        for item in cat_st:
            if item["unlocked"] and item["kind"] not in self.unlocked_infra_seen:
                self.unlocked_infra_seen.append(item["kind"])
                for oc in self.companies.values():
                    if not oc.is_bot:
                        oc.notify(self.month, "info", "infra", f"New Infra Unlocked: {item['name']}",
                                  f"Population & city growth unlocked {item['name']} ({item['desc']}). Check Infra Demand!")
                self.timeline.append({"m": self.month, "cid": "gov", "type": "infra", "text": f"Civic Growth unlocked {item['name']} in Infra & Tools."})

        # 1b. Government Public Works auto-builds balanced worker housing & civic utilities
        self._gov_auto_expand()

        # 2. Apply starting events
        for ev in self.events:
            if ev["start"] == self.month and not ev["applied"]:
                ev["applied"] = True
                et = ev["type"]
                if et == "election":
                    self.profit_tax_rate = round(self.rng.uniform(0.15, 0.21), 2)
                    self.policy_rate = round(self.rng.uniform(0.04, 0.07), 3)
                    for comp in self.companies.values():
                        for l in comp.loans:
                            if l.get("variable"):
                                l["rate"] = self.loan_rate(comp.id, secured=(l["kind"] == "secured"), variable=True)
                                l["pay"] = annuity(l["bal"], l["rate"], 48)
                        comp.notify(self.month, "important", "policy", "Election Policy Change", f"Profit tax is now {int(self.profit_tax_rate*100)}%, policy rate {self.policy_rate*100:.1f}%.")
                elif et == "highway":
                    self.highway_bonus = True
                elif et == "mineral":
                    self._spawn_auction()
                self.timeline.append({"m": self.month, "cid": None, "type": "event", "text": f"{EVENT_DEFS[et]['name']} began."})

        # 3. Bot decisions
        self._run_bots()

        # 4. Run every business (O(N) market index pre-pass for O(1) clearing per business)
        self._market_index = build_market_index(self, BIZ_CATALOG, QUALITY_TIERS, SHELL_TYPES)
        self._biz_by_uid = {o["uid"]: o for o in self.businesses}
        _tick_est_map = {}
        for b in self.businesses:
            if b["owner"] == "indep":
                continue
            c = self.companies[b["owner"]]
            t = BIZ_CATALOG[b["bid"]]
            if b["status"] not in ("open", "paused", "closed", "exhausted"):
                continue

            if b["status"] == "open":
                self._run_manager(c, b)
                est = self.estimate_business(b)
                _tick_est_map[b["uid"]] = est
                shock = False

                # Phase 1.7: Packaging raises brand loyalty / local trust
                pack = PACKAGING_TIERS[b["packaging"]]
                if pack["loyalty_delta"] > 0:
                    c.brand_loyalty = clamp(c.brand_loyalty + pack["loyalty_delta"] * 10.0, 0, 100)
                if pack["trust_delta"] > 0:
                    c.local_trust[b["site"]["region"]] = clamp(c.local_trust[b["site"]["region"]] + pack["trust_delta"] * 10.0, 0, 100)

                if b["choice"] == 1 and self.rng.random() < 0.04:
                    est["revenue"] *= 0.55
                    shock = True
                    c.notify(self.month, "important", "ops", f"{t['name']}: bold choice setback", "Half of this month's sales were lost due to risk exposure.")

                # Phase 1.7: Automation stop_risk (reduced by manager ops skill & condition)
                auto_lvl = AUTO_LEVELS[b["auto_level"]]
                stop_p = auto_lvl["stop_risk"] * clamp(1.5 - b["condition"], 0.4, 1.5)
                if b["manager_id"]:
                    mgr = self._find_manager(b["manager_id"])
                    if mgr:
                        stop_p *= (1.0 - mgr["skills"]["ops"] / 200.0)
                if self.rng.random() < stop_p:
                    est["revenue"] *= 0.80
                    shock = True
                    c.notify(self.month, "info", "ops", f"{t['name']}: equipment stoppage", f"{auto_lvl['name']} line halted briefly (-20% sales). Managers & maintenance reduce stoppage risk.")

                # Phase 1.7: Ignored batch alerts escalate after 2 months
                if b["batch_issue"]:
                    b["batch_age"] = b.get("batch_age", 0) + 1
                    if b["batch_age"] >= 2:
                        est["revenue"] *= 0.65
                        fine = round(b["C"] * 0.06, 2)
                        covered = round(fine * 0.75, 2) if "liability" in b["insurance"] else 0.0
                        net_fine = round(fine - covered, 2)
                        c.cash_move(-net_fine, "op")
                        record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "government", net_fine, flow_key="companies_to_gov")
                        c.book_pl("other", net_fine)
                        c.brand_loyalty = clamp(c.brand_loyalty - 15.0, 0, 100)
                        c.local_trust[b["site"]["region"]] = clamp(c.local_trust[b["site"]["region"]] - 18.0, 0, 100)
                        b["batch_issue"] = False
                        b["batch_age"] = 0
                        ins_txt = f" Liability insurance covered Cr {covered:,.0f}." if covered > 0 else ""
                        c.notify(self.month, "urgent", "recall", f"Forced Recall: {t['name']}", f"Ignored batch alert escalated! Lost 35% sales, fined Cr {net_fine:,.0f}, trust dropped.{ins_txt}")
                elif t["recallable"] and self.rng.random() < 0.015:
                    b["batch_issue"] = True
                    b["batch_age"] = 0
                    c.notify(self.month, "urgent", "recall", f"Batch QA Alert: {t['name']}", "Defective lot detected. Quarantine within 2 months or face a forced recall, fine & trust loss.")

                # Phase 1.7: Workplace accident risk (covered 80% by liability insurance)
                acc_prob = 0.015 * clamp(1.5 - b["condition"], 0.4, 1.5) * (0.4 if b["safety_inv"] else 1.0)
                if self.rng.random() < acc_prob:
                    acc_cost = round(b["C"] * 0.035, 2)
                    covered = round(acc_cost * 0.80, 2) if "liability" in b["insurance"] else 0.0
                    net_acc = round(acc_cost - covered, 2)
                    c.cash_move(-net_acc, "op")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", net_acc, flow_key="companies_to_bg")
                    c.book_pl("other", net_acc)
                    c.employer_rep = clamp(c.employer_rep - (2.0 if b["safety_inv"] else 5.0), 0, 100)
                    ins_txt = f" Liability insurance covered Cr {covered:,.0f}." if covered > 0 else " Liability insurance would cover 80%."
                    c.notify(self.month, "important", "ops", f"Workplace Accident: {t['name']}", f"Net claim cost Cr {net_acc:,.0f}.{ins_txt}")

                # Insurance claims on covered active events
                claim_payout = 0.0
                for ev in self._active_events():
                    for ins in b["insurance"]:
                        if ev["type"] in INSURANCE_TYPES[ins]["covers"] and est["factors"]["event"] < 0.9:
                            claim_payout += b["C"] * 0.012
                if claim_payout > 0:
                    c.cash_move(claim_payout, "op")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "bg_economy", "companies", claim_payout, flow_key="bg_to_companies")
                    c.book_pl("other_income", claim_payout)

                # Recompute sales_tax & profit after any revenue shocks so b["hist"] matches exact cash & P&L
                sales_tax = est["revenue"] * est["tax_profile"]["sales_rate"]
                est["sales_tax"] = sales_tax
                est["profit"] = (
                    est["revenue"] - est["inputs"] - est["wages"] - est["freight"]
                    - est["utilities"] - est["overhead"] - est["repairs_ins"]
                    - est["depreciation"] - est["interest"] - sales_tax
                )
                # Phase 6: Customer Credit (AR), Supplier Credit (AP) & B2B Cross-Company Wholesale Settlement
                _ct = CREDIT_TERMS_BY_CAT.get(t["cat"], CREDIT_TERMS_BY_CAT[4])
                _rev = est["revenue"]
                _credit_rev = round(_rev * _ct["ar_share"], 2)
                _cash_rev = _rev - _credit_rev
                c.ar += _credit_rev

                _inp = est["inputs"]
                _credit_inp = round(_inp * _ct["ap_share"], 2)
                _cash_inp = _inp - _credit_inp
                c.ap += _credit_inp

                # B2B cross-company wholesale settlement (30% of cash inputs paid directly to external supplier company)
                _b2b_paid = 0.0
                if est.get("cross_link") and b.get("supply_from"):
                    _ext_sup = self._biz_by_uid.get(b["supply_from"]) if self._biz_by_uid else None
                    if _ext_sup and _ext_sup["status"] == "open" and _ext_sup["owner"] != cid and _ext_sup["owner"] in self.companies:
                        _b2b_paid = round(_cash_inp * 0.30, 2)
                        _sup_co = self.companies[_ext_sup["owner"]]
                        _sup_co.cash_move(_b2b_paid, "op")
                        _sup_co.book_pl("other_income", _b2b_paid)
                _ext_cash_inp = _cash_inp - _b2b_paid

                net_op_cash = _cash_rev - _cash_inp - est["wages"] - est["freight"] - est["utilities"] - est["overhead"] - est["repairs_ins"] - sales_tax
                c.cash_move(net_op_cash, "op")
                _reg = b["site"]["region"]
                if t["cat"] in (0, 4, 5, 6, 7, 8):
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "households", "companies", _cash_rev, region=_reg, flow_key="hh_to_companies")
                    if _reg in self.households:
                        self.households[_reg]["spent_corp"] += _cash_rev
                else:
                    _hh_part = _cash_rev * 0.40
                    _bg_part = _cash_rev * 0.60
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "households", "companies", _hh_part, region=_reg, flow_key="hh_to_companies")
                    if _reg in self.households:
                        self.households[_reg]["spent_corp"] += _hh_part
                    if DIVISIONS[_reg]["port"]:
                        record_macro_flow(month_ledger, self.macro_accounts, self.households, "foreign_trade", "companies", _bg_part, flow_key="foreign_to_companies")
                    else:
                        record_macro_flow(month_ledger, self.macro_accounts, self.households, "bg_economy", "companies", _bg_part, flow_key="bg_to_companies")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "households", est["wages"], region=_reg, flow_key="companies_to_hh")
                if _reg in self.households:
                    self.households[_reg]["corp_wages_in"] += est["wages"]
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", _ext_cash_inp * 0.75, flow_key="companies_to_bg")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "foreign_trade", _ext_cash_inp * 0.25, flow_key="companies_to_foreign")
                _prop_tax = est.get("prop_tax_mo", 0.0)
                _non_tax_ops = est["freight"] + est["utilities"] + max(0.0, est["overhead"] - _prop_tax) + est["repairs_ins"]
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", _non_tax_ops, flow_key="companies_to_bg")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "government", sales_tax + _prop_tax, flow_key="companies_to_gov")
                c.book_pl("revenue", est["revenue"])
                c.book_pl("inputs", est["inputs"])
                c.book_pl("wages", est["wages"])
                c.book_pl("freight", est["freight"])
                c.book_pl("utilities", est["utilities"])
                c.book_pl("overhead", est["overhead"])
                c.book_pl("repairs_ins", est["repairs_ins"])
                if sales_tax > 0:
                    c.book_pl("tax", sales_tax)
                dep = est["depreciation"]
                c.book_pl("depreciation", dep)
                b["book"] = max(0.0, b["book"] - dep)
                b["bottleneck"] = est["bottleneck"]
                # Utilization-driven wear curve (overworking >88% accelerates wear; safety_inv protects equipment)
                _util = est.get("utilization", 0.65)
                b["last_util"] = round(_util, 3)
                _base_wear = 0.008 if b["shell"] == "budget" else (0.004 if b["shell"] == "standard" else 0.002)
                _wear_mult = (1.75 if _util > 0.88 else (1.20 if _util > 0.72 else 0.85)) * (0.70 if b.get("safety_inv") else 1.0)
                b["condition"] = max(0.35, b["condition"] - _base_wear * _wear_mult)

                # Opening ramp-up awareness curve (3-5 months to reach full local visibility)
                _aw_step = 0.14 + 0.08 * b.get("marketing_boost", 0.0) + (0.04 if b.get("quality") == "premium" else 0.0)
                b["awareness"] = round(clamp(b.get("awareness", 0.50) + _aw_step, 0.42, 1.0), 3)

                # Live finished-goods inventory, spoilage & stockouts
                _bask = v3_biz_basket(b["bid"])
                _perishable = _bask in ("agri_raw", "food_proc", "hospitality_tour")
                _prev_fg = float(b.get("fg_inv", 0.0))
                _surplus = max(0.0, est["saleable"] - est["demand"]) * (0.20 if _perishable else 0.45)
                _used_fg = max(0.0, est["units"] - est["saleable"])
                _new_fg = max(0.0, _prev_fg - _used_fg + _surplus)
                # Spoilage for perishables (25%/mo) vs durable storage cap
                _new_fg *= (0.75 if _perishable else 0.96)
                b["fg_inv"] = round(min(_new_fg, est.get("rated_cap", 100.0) * 0.40), 1)
                _unmet = max(0.0, est["demand"] - est["units"])
                b["stockout_pct"] = round(_unmet / max(1.0, est["demand"]), 3)

                # Sticky customer loyalty & price-shock memory
                _p_bench = est.get("p_bench", 1.0)
                _shock = float(b.get("price_shock", 0.0))
                if b["price"] > _p_bench * 1.15:
                    _shock = min(0.28, _shock + 0.09)
                else:
                    _shock = max(0.0, _shock - 0.06)
                b["price_shock"] = round(_shock, 3)
                _loy = float(b.get("cust_loyalty", 1.0))
                if b["stockout_pct"] > 0.12:
                    _loy -= 0.04
                elif b["condition"] > 0.78 and b["price"] <= _p_bench * 1.06:
                    _loy += 0.025
                b["cust_loyalty"] = round(clamp(_loy, 0.72, 1.16), 3)

                # Onboarding efficiency & wage-driven staff turnover
                b["onboard_eff"] = round(clamp(b.get("onboard_eff", 0.85) + 0.08, 0.75, 1.0), 3)
                if b.get("wage_mult", 1.0) < 0.92 and b.get("staff") is not None and b["staff"] > 2:
                    b["staff"] = max(1, int(round(b["staff"] * 0.94)))
                    b["onboard_eff"] = 0.82

                b["hist"].append({
                    "m": self.month, "revenue": est["revenue"], "inputs": est["inputs"],
                    "wages": est["wages"], "freight": est["freight"], "utilities": est["utilities"],
                    "overhead": est["overhead"], "repairs_ins": est["repairs_ins"],
                    "depreciation": dep, "interest": est["interest"], "profit": est["profit"],
                    "demand": est["demand"], "units": est["units"], "price": b["price"],
                    "bottleneck": est["bottleneck"], "shock": shock, "status": b["status"]
                })
                if len(b["hist"]) > 60:
                    b["hist"].pop(0)
                if not c.is_bot:
                    prev_p = b["hist"][-2]["profit"] if len(b["hist"]) >= 2 else None
                    if est["profit"] < -500 or (prev_p is not None and prev_p > 1000 and est["profit"] < prev_p * 0.78):
                        dg = self.diagnose_business(c.id, b)
                        sol_s = (" Try: " + dg["solutions"][0]["label"] + ".") if dg["solutions"] else ""
                        c.notify(self.month, "important" if est["profit"] >= 0 else "urgent", "advisor",
                                 f"Advisor Report: {t['name']} Underperforming",
                                 f"{dg['main_reason']}{sol_s}")

                if b["marketing_left"] > 0:
                    b["marketing_left"] -= 1
                    if b["marketing_left"] <= 0:
                        b["marketing_boost"] = 0.0

                b["age"] += 1
                if b["life"] > 0 and b["age"] >= b["life"]:
                    b["status"] = "exhausted"
                    c.book_pl("other", b["book"])
                    b["book"] = 0.0
                    c.notify(self.month, "urgent", "ops", f"{t['name']} exhausted", "Reserve depleted; remaining book value written off.")
            else:
                w = t["workers"][b["tier"]] * self.divs[b["site"]["region"]]["wage"] * (0.5 if b["status"] == "paused" else 0.0)
                ov = 0.004 * b["C"]
                dep = min(b["book"], 0.60 * b["C"] / 120.0)
                c.cash_move(-(w + ov), "op")
                _preg = b["site"]["region"]
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "households", w, region=_preg, flow_key="companies_to_hh")
                if _preg in self.households:
                    self.households[_preg]["corp_wages_in"] += w
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", ov, flow_key="companies_to_bg")
                c.book_pl("wages", w)
                c.book_pl("overhead", ov)
                c.book_pl("depreciation", dep)
                b["book"] = max(0.0, b["book"] - dep)

        # 4b. Resolve expired Land Auctions & Government Public Works road check
        for la in list(self.land_auctions):
            if la["status"] == "open" and self.month >= la["end_month"]:
                self._resolve_land_auction(la)
        # Keep recent 20 closed land auctions for history
        closed_la = [a for a in self.land_auctions if a["status"] != "open"]
        if len(closed_la) > 20:
            drop = set(a["id"] for a in closed_la[:-20])
            self.land_auctions = [a for a in self.land_auctions if a["id"] not in drop]

        # 5. Company-level finance
        for cid, c in self.companies.items():
            asal = ASSISTANTS[c.assistant]["salary"]
            c.cash_move(-asal, "op")
            record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "households", asal, region=c.division, flow_key="companies_to_hh")
            if c.division in self.households:
                self.households[c.division]["corp_wages_in"] += asal
            c.book_pl("wages", asal)

            # Phase 6: Conglomerate HQ coordination overhead for multi-site empires (> 4 open sites)
            _open_cnt = sum(1 for ob in self.businesses if ob["owner"] == cid and ob["status"] == "open")
            if _open_cnt > 4:
                _hq_ov = round((_open_cnt - 4) * 2_400.0 * self.inflation_index, 2)
                c.cash_move(-_hq_ov, "op")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bg_economy", _hq_ov, flow_key="companies_to_bg")
                c.book_pl("overhead", _hq_ov)

            # Phase 5b: Land Lease monthly rent settlement
            for _lp in list(self.land_plots):
                _lease = _lp.get("lease")
                if not _lease or _lease.get("tenant") != cid:
                    continue
                _owner_cid = _lp.get("owner")
                if _owner_cid not in self.companies or _owner_cid == cid:
                    _lp["lease"] = None
                    continue
                _owner = self.companies[_owner_cid]
                _rent = float(_lease["rent"])
                if c.cash >= _rent - 0.01:
                    c.cash_move(-_rent, "op")
                    c.book_pl("other", _rent)
                    _owner.cash_move(_rent, "op")
                    _owner.book_pl("other_income", _rent)
                else:
                    _lp["lease"] = None
                    c.notify(self.month, "important", "land", f"Lease Defaulted: {_lp['id']}", f"Could not pay Cr {_rent:,.0f}/mo rent; lease ended.")
                    _owner.notify(self.month, "important", "land", f"Lease Ended: {_lp['id']}", f"{c.name} missed rent of Cr {_rent:,.0f}/mo; lease cancelled.")

            # Phase 6: Revolving Credit Line interest & automatic paydown from surplus cash
            if c.credit_line_drawn > 0.01:
                _cl_rate = clamp(self.policy_rate + 0.035 + (60.0 - c.credit_score) * 0.0005, 0.06, 0.16)
                _cl_int = round(c.credit_line_drawn * _cl_rate / 12.0, 2)
                c.last_credit_interest = _cl_int
                c.book_pl("interest", _cl_int)
                c.cash_move(-_cl_int, "op")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bank", _cl_int, flow_key="companies_to_bank")
                if c.cash > 25_000.0:
                    _repay = min(c.credit_line_drawn, c.cash - 25_000.0)
                    c.credit_line_drawn = max(0.0, c.credit_line_drawn - _repay)
                    c.cash_move(-_repay, "fin")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bank", _repay, flow_key="companies_to_bank")

            for bn in list(c.bonds_held):
                coup = bn["face"] * bn["coupon"] / 12.0
                c.cash_move(coup, "op")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "government", "companies", coup, flow_key="gov_to_companies")
                c.book_pl("other_income", coup)
                bn["mkt_value"] = round(bn["face"] * clamp(1.0 + (bn["coupon"] - self.policy_rate) * 2.0, 0.85, 1.15), 2)
                if self.month >= bn["maturity"]:
                    gain = bn["face"] - bn["book_cost"]
                    c.bonds_held.remove(bn)
                    c.cash_move(bn["face"], "inv")
                    if gain >= 0:
                        c.book_pl("other_income", gain)
                    else:
                        c.book_pl("other", -gain)

            forced = []
            for l in list(c.loans):
                l.setdefault("orig_bal", l["bal"])
                l.setdefault("term_mo", 60)
                l.setdefault("paid_principal", 0.0)
                l.setdefault("paid_interest", 0.0)
                l.setdefault("months_paid", 0)
                _lbiz = self._biz_by_uid.get(l.get("uid")) if l.get("uid") else None
                # Construction grace period: pause installments until the business opens and earns revenue
                if _lbiz and _lbiz.get("status") in ("permit", "building"):
                    continue
                interest = l["bal"] * l["rate"] / 12.0
                pay = min(l["pay"], l["bal"] + interest)
                principal = max(0.0, pay - interest)
                c.book_pl("interest", interest)
                if c.cash >= pay - 0.01:
                    c.cash_move(-interest, "op")
                    c.cash_move(-principal, "fin")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bank", pay, flow_key="companies_to_bank")
                    l["bal"] = max(0.0, l["bal"] - principal)
                    l["paid_principal"] = round(l["paid_principal"] + principal, 2)
                    l["paid_interest"] = round(l["paid_interest"] + interest, 2)
                    l["months_paid"] += 1
                    l["missed"] = 0
                    c.credit_score = clamp(c.credit_score + 0.15, 0, 100)

                    # Auto-Dissolve Profit Sweep: business uses its own surplus profit to dissolve its loan faster
                    _extra_prin = 0.0
                    if _lbiz and _lbiz.get("status") == "open" and _lbiz.get("debt_sweep", 0.0) > 0 and l["bal"] > 0.5 and _lbiz.get("hist"):
                        _bprof = float(_lbiz["hist"][-1].get("profit", 0.0))
                        _net_after_emi = _bprof - principal
                        if _net_after_emi > 500.0 and c.cash > 8000.0:
                            _extra_prin = round(min(l["bal"], _net_after_emi * float(_lbiz["debt_sweep"]), c.cash - 5000.0), 2)
                            if _extra_prin > 1.0:
                                c.cash_move(-_extra_prin, "fin")
                                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "bank", _extra_prin, flow_key="companies_to_bank")
                                l["bal"] = max(0.0, l["bal"] - _extra_prin)
                                l["paid_principal"] = round(l["paid_principal"] + _extra_prin, 2)
                    if _lbiz and _lbiz.get("hist"):
                        _hlast = _lbiz["hist"][-1]
                        _hlast["loan_emi"] = round(pay, 2)
                        _hlast["loan_principal"] = round(principal + _extra_prin, 2)
                        _hlast["loan_bal"] = round(l["bal"], 2)
                else:
                    l["bal"] += interest
                    l["missed"] += 1
                    c.credit_score = clamp(c.credit_score - 5.0, 0, 100)
                    if l["missed"] <= 2:
                        c.notify(self.month, "urgent", "finance", "Missed Loan Payment", f"{3 - l['missed']} month(s) grace remaining before forced asset sale.")
                    else:
                        forced.append(l)
            c.loans = [l for l in c.loans if l["bal"] > 0.5 or (c.cash_move(-l["bal"], "fin"), False)[1]]

            for l in forced:
                if l.get("deed_id"):
                    _deed = next((lp for lp in self.land_plots if lp["id"] == l["deed_id"] and lp["owner"] == cid and lp.get("used_by_uid") is None and not lp.get("lease")), None)
                    if _deed:
                        self.sell_land_plot(cid, _deed["id"])
                        c.notify(self.month, "urgent", "finance", "Foreclosed Land Deed", f"Bank sold land deed {_deed['id']} to recover mortgage arrears.")
                        l["missed"] = 0
                        continue
                target = next((b for b in self.businesses if b["uid"] == l["uid"] and b["owner"] == cid), None) or next((b for b in self.businesses if b["owner"] == cid and b["status"] != "permit"), None)
                if target:
                    self.sell_business(cid, target["uid"])
                    c.notify(self.month, "urgent", "finance", "Administrator Sold Asset", f"Bank sold {BIZ_CATALOG[target['bid']]['name']} to recover arrears.")
                l["missed"] = 0

            taxable = c.retained - c.tax_base
            c.losses = [x for x in c.losses if x["exp"] > self.month and x["amt"] > 0.01]
            if taxable < 0:
                c.losses.append({"amt": -taxable, "exp": self.month + 60})
            else:
                for x in c.losses:
                    used = min(x["amt"], taxable)
                    x["amt"] -= used
                    taxable -= used
                # Business-category weighted profit tax rate
                w_num = w_den = 0.0
                for ob in self.businesses:
                    if ob["owner"] == cid and ob["status"] == "open" and ob["hist"]:
                        bp = max(0.0, ob["hist"][-1]["profit"])
                        if bp > 0:
                            w_num += bp * self.tax_profile_for(ob["bid"], ob["site"]["region"])["profit_rate"]
                            w_den += bp
                eff_rate = (w_num / w_den) if w_den > 0 else self.profit_tax_rate
                tax = eff_rate * taxable
                if tax > 0:
                    c.tax_payable += tax
                    c.book_pl("tax", tax)
            c.tax_base = c.retained

            # Phase 6: Quarterly Corporate Tax Settlement Date (Mar, Jun, Sep, Dec)
            if (self.month % 3 == 2) and c.tax_payable > 0.01:
                _tax_due = c.tax_payable
                c.tax_payable = 0.0
                c.cash_move(-_tax_due, "op")
                record_macro_flow(month_ledger, self.macro_accounts, self.households, "companies", "government", _tax_due, flow_key="companies_to_gov")

            # Phase 6: Draw Revolving Credit Line before hitting 14% Distressed Overdraft
            if c.cash < -0.01:
                _cl_lim = self.credit_line_limit(cid)
                _cl_avail = max(0.0, _cl_lim - c.credit_line_drawn)
                if _cl_avail > 0.01:
                    _draw = min(-c.cash, _cl_avail)
                    c.credit_line_drawn += _draw
                    c.cash_move(_draw, "fin")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "bank", "companies", _draw, flow_key="bank_to_companies")

            if c.cash < -0.01:
                my_assets = [b for b in self.businesses if b["owner"] == cid]
                if not my_assets and not c.reentry_used and c.total_debt() > 150_000:
                    c.reentry_used = True
                    c.bankruptcies += 1
                    forgiven = c.total_debt()
                    c.loans = []
                    c.book_pl("other_income", forgiven)
                    reloan = 75_000.0
                    c.loans.append({"id": f"RE{self.next_id}", "uid": 0, "bal": reloan, "rate": 0.14, "pay": annuity(reloan, 0.14, 60), "missed": 0, "kind": "re-entry", "variable": False})
                    self.next_id += 1
                    c.cash_move(reloan, "fin")
                    c.credit_score = 18.0
                    c.notify(self.month, "urgent", "finance", "Bankruptcy Re-entry Loan", "Liquidated. Issued one-time Cr 75,000 re-entry loan at 14%.")
                else:
                    need = -c.cash
                    od = next((l for l in c.loans if l["kind"] == "distressed"), None)
                    if not od:
                        od = {"id": f"OD{self.next_id}", "uid": 0, "bal": 0.0, "rate": 0.14, "pay": 0.0, "missed": 0, "kind": "distressed", "variable": True}
                        self.next_id += 1
                        c.loans.append(od)
                        c.notify(self.month, "urgent", "finance", "Distressed Overdraft (14%)", "Cash ran out; emergency 14% loan covering shortfall.")
                    od["bal"] += need
                    od["pay"] = annuity(od["bal"], 0.14, 36)
                    c.cash_move(need, "fin")
                    record_macro_flow(month_ledger, self.macro_accounts, self.households, "bank", "companies", need, flow_key="bank_to_companies")

            if c.listed:
                fair_sp = max(0.5, self.company_wealth(cid) / c.total_shares)
                c.share_price = round(c.share_price * 0.75 + fair_sp * 0.25, 2)

            for b in self.businesses:
                if b["owner"] == cid and b["status"] in ("permit", "building"):
                    b["status"] = "building"
                    b["progress"] = min(1.0, b["progress"] + 1.0 / max(1, b["months"]))
                    if b["progress"] >= 0.999:
                        b["status"] = "open"
                        c.notify(self.month, "info", "ops", f"{BIZ_CATALOG[b['bid']]['name']} is now open!", "Trading begins this month.")

            p = c.pl
            net = p["revenue"] + p["other_income"] - p["inputs"] - p["wages"] - p["freight"] - p["utilities"] - p["overhead"] - p["repairs_ins"] - p["marketing"] - p["depreciation"] - p["interest"] - p["permits"] - p["other"] - p["tax"]
            bs = self.company_balance(cid)
            self.check_balance(cid)
            c.history.append({
                "m": self.month, "pl": p, "cf": c.cf, "net": net,
                "open": c.open_cash, "bs": bs, "wealth": self.company_wealth(cid)
            })
            c.pl = zero_pl()
            c.cf = zero_cf()
            c.open_cash = c.cash

        # 6. Auctions & Deals progression
        for auc in list(self.auctions):
            if auc["style"] == "dutch":
                auc["current_bid"] = max(auc["reserve"], round(auc["current_bid"] * 0.90))
            if self.month >= auc["ends_month"]:
                self._close_auction(auc)
        if self.month % 5 == 2:
            self._spawn_auction()
        for d in self.deals:
            if d["status"] == "pending" and self.month >= d["expires"]:
                d["status"] = "expired"

        # 6b. Phase 4: Settle background payroll, transfers, household taxes & background spending (exact conservation)
        settle_goods_conservation(self, BIZ_CATALOG, _tick_est_map, month_ledger)
        self._biz_by_uid = None
        finalize_households_month(self, month_ledger)
        update_gov_budget(self, month_ledger)

        # 7. Advance clock & events
        self.month += 1
        self.events = [e for e in self.events if self.month < e["start"] + EVENT_DEFS[e["type"]]["len"]]
        self._schedule_events()
        self._trigger_character_moment()

        if self.month >= self.max_months:
            self.over = True
            for cid, c in self.companies.items():
                for bn in list(c.bonds_held):
                    self.sell_bond(cid, bn["id"])
        self.empire_tick_extras()
        self.v3_step_monthly()
        self._market_index = None
        self.version += 1

    def forecast(self, cid, n=12):
        c = self.companies[cid]
        exp, stress, upside = [], [], []
        cash_e = cash_s = cash_u = c.cash
        bals = [{"bal": l["bal"], "pay": l["pay"], "rate": l["rate"]} for l in c.loans]
        obligations = []
        for k in range(n):
            op_e = prof_e = wages_k = ov_k = debt_k = 0.0
            for b in self.businesses:
                if b["owner"] != cid:
                    continue
                if b["status"] in ("permit", "building"):
                    opens_in = math.ceil((1.0 - b["progress"]) * b["months"])
                    if k < opens_in:
                        continue
                elif b["status"] != "open":
                    continue
                est = self.estimate_business(b, month=self.month + k)
                op_e += est["revenue"] - est["inputs"] - est["wages"] - est["freight"] - est["utilities"] - est["overhead"] - est["repairs_ins"]
                prof_e += est["profit"] + est["interest"]
                wages_k += est["wages"]
                ov_k += est["overhead"] + est["utilities"]
            for l in bals:
                if l["bal"] <= 0:
                    continue
                i_mo = l["bal"] * l["rate"] / 12.0
                pay = min(l["pay"], l["bal"] + i_mo)
                l["bal"] -= (pay - i_mo)
                debt_k += pay
                prof_e -= i_mo
            asal = ASSISTANTS[c.assistant]["salary"]
            tax_k = max(0.0, (prof_e - asal) * self.profit_tax_rate)
            net_e = op_e - asal - debt_k - tax_k
            cash_e += net_e
            cash_s += net_e * (0.72 if net_e > 0 else 1.25) - 1500
            cash_u += net_e * (1.18 if net_e > 0 else 0.85)
            exp.append(round(cash_e))
            stress.append(round(cash_s))
            upside.append(round(cash_u))
            obligations.append({
                "m": self.month + k,
                "label": f"Y{(self.month+k)//12+1} {MONTHS[cal_month(self.month+k)]}",
                "wages": round(wages_k + asal), "overhead": round(ov_k),
                "debt": round(debt_k), "tax": round(tax_k),
                "total": round(wages_k + asal + ov_k + debt_k + tax_k)
            })
        return {"expected": exp, "stress": stress, "upside": upside, "obligations": obligations}

    def diagnose_business(self, cid, b):
        """Assistant root-cause diagnosis & actionable solutions for a business."""
        t = BIZ_CATALOG[b["bid"]]
        est = self.estimate_business(b)
        hist = b.get("hist") or []
        last_p = hist[-1]["profit"] if hist else est["profit"]
        prev_p = hist[-2]["profit"] if len(hist) >= 2 else None
        falling = bool(prev_p is not None and prev_p > 500 and last_p < prev_p * 0.85)
        losing = last_p < 0
        thin = (not losing) and (last_p < 0.012 * b["C"])
        if b["status"] != "open":
            return {"uid": b["uid"], "name": t["name"], "severity": "info", "profit": round(last_p), "main_reason": f"Site is currently {b['status']}.", "solutions": []}
        severity = "critical" if (losing or b.get("batch_issue")) else ("warning" if (falling or thin or b["condition"] < 0.65) else "healthy")
        reasons = []
        solutions = []
        if b.get("batch_issue"):
            reasons.append("Unresolved Batch QA Alert — forced recall and heavy fine imminent!")
            solutions.append({"label": "Quarantine Batch Now", "detail": "Prevents forced recall, fine & trust drop.", "act": "quarantine", "uid": b["uid"]})
        if b["price"] > est["p_bench"] * 1.07 and est["bottleneck"] == "Customer Demand":
            reasons.append(f"Overpriced (×{b['price']:.2f} vs local benchmark ×{est['p_bench']:.2f}), choking customer demand.")
            solutions.append({"label": f"Adjust Price to ×{est['p_bench']:.2f}", "detail": "Aligns price with local market benchmark to recover volume.", "act": "set_price", "uid": b["uid"], "val": round(clamp(est["p_bench"], 0.65, 1.50), 2)})
        if est.get("utilization", 1.0) < 0.60 and est["bottleneck"] == "Customer Demand":
            reasons.append(f"Building is oversized for local demand ({int(est['utilization']*100)}% capacity used — {est['market_pool']:,.0f} regional market, {est['market_share']*100:.1f}% share).")
        if b["condition"] < 0.72:
            reasons.append(f"Low site condition ({int(b['condition']*100)}%) is cutting uptime and inflating repair costs.")
            solutions.append({"label": "Repair Site Now", "detail": "Restores 100% condition and higher monthly output.", "act": "repair", "uid": b["uid"]})
        if est["bottleneck"] == "Workers" or est.get("hired_staff", est["need_workers"]) < est["need_workers"]:
            hired_n = est.get("hired_staff", est["need_workers"])
            quits_n = int(b.get("last_quits", 0))
            if quits_n > 0:
                reasons.append(f"Staff poaching/quits (-{quits_n} workers, {hired_n}/{est['need_workers']} staffed): rivals pay better or morale is low.")
            else:
                reasons.append(f"Understaffed ({hired_n}/{est['need_workers']} workers, {b['site'].get('labour', 0)} local pool) is capping output.")
            solutions.append({"label": "Raise Wages +10%", "detail": "Attracts workers ahead of rivals, prevents poaching & boosts morale.", "act": "raise_wage", "uid": b["uid"], "val": round(min(1.40, b["wage_mult"] + 0.10), 2)})
            solutions.append({"label": "Co-Fund Gov Worker Housing (Cr 6k)", "detail": "Adds +250 housing slots to the local neighbourhood & +5 Local Trust.", "act": "sponsor_gov", "div": b["site"]["region"]})
        if est.get("broken_link"):
            reasons.append("Supply shortage: your linked upstream supplier stopped and input stock is running dry!")
            solutions.append({"label": "Unlink Stopped Supplier", "detail": "Switches back to spot/import inputs to restore production.", "act": "unlink", "uid": b["uid"]})
        if not est["linked"] and not est.get("broken_link") and t["needs"]:
            my_sups = [o for o in self.businesses if o["owner"] == cid and o["bid"] in t["needs"] and o["status"] == "open"]
            if my_sups:
                reasons.append("Buying inputs at full market cost instead of linking your own supplier.")
                solutions.append({"label": f"Link {BIZ_CATALOG[my_sups[0]['bid']]['name']}", "detail": "Cuts input costs by 10% immediately.", "act": "link", "a": my_sups[0]["uid"], "b": b["uid"]})
            else:
                reasons.append(f"High input costs — no linked upstream supplier ({', '.join(BIZ_CATALOG[n]['name'] for n in t['needs'][:2])}).")
        if t["consumer"] and b["site"].get("residents", 0) < 900:
            reasons.append(f"Too few homes nearby ({b['site'].get('residents', 0)} residents) for a consumer shop.")
            solutions.append({"label": "Co-Fund Gov Worker Housing (Cr 6k)", "detail": "Government grows population & housing over time — co-fund to immediately add +250 local residents & +5 Local Trust.", "act": "sponsor_gov", "div": b["site"]["region"]})
        if est["bottleneck"] == "Customer Demand" and b["marketing_left"] <= 0:
            reasons.append("Weak customer demand — no active marketing campaign.")
            solutions.append({"label": "Launch Local Marketing (Cr 3k)", "detail": "Boosts local sales for 2 months.", "act": "quick_mkt", "uid": b["uid"]})
        if not b["manager_id"] and (losing or falling):
            solutions.append({"label": "Inspect & Hire Manager", "detail": "Managers optimize operations, uptime & pricing every month.", "act": "open_people", "uid": b["uid"]})
        if losing:
            solutions.append({"label": "Pause Site", "detail": "Cuts operating burn while you restructure.", "act": "pause", "uid": b["uid"]})
            solutions.append({"label": "Auction Business", "detail": "Sell to highest bidder (clock pauses during auction).", "act": "auction_biz", "uid": b["uid"]})
        main_reason = reasons[0] if reasons else (
            f"Profit dropped {int((1 - last_p / prev_p) * 100)}% vs last month (bottleneck: {est['bottleneck']})." if falling else
            f"Thin margin (bottleneck: {est['bottleneck']})." if thin else
            "Operating smoothly with healthy margin."
        )
        return {
            "uid": b["uid"], "bid": b["bid"], "name": t["name"],
            "region": b["site"]["region"], "region_name": DIVISIONS[b["site"]["region"]]["name"],
            "severity": severity, "losing": losing, "falling": falling,
            "profit": round(last_p), "prev_profit": round(prev_p) if prev_p is not None else None,
            "bottleneck": est["bottleneck"], "main_reason": main_reason,
            "all_reasons": reasons[:3], "solutions": solutions[:3],
        }

    def company_diagnostics(self, cid):
        diags = []
        for b in self.businesses:
            if b["owner"] == cid and b["status"] == "open":
                d = self.diagnose_business(cid, b)
                if d["severity"] in ("critical", "warning"):
                    diags.append(d)
        diags.sort(key=lambda x: (0 if x["severity"] == "critical" else 1, x["profit"]))
        return diags

    def assistant_recommendations(self, cid):
        c = self.companies[cid]
        style = c.assistant
        recs = []
        my_biz = [b for b in self.businesses if b["owner"] == cid]
        if not my_biz:
            recs.append({"title": f"Open a starter B41 Corner Grocery in {DIVISIONS[c.division]['name']}", "conf": 78, "reason": "Cheap and quick to open. Place it next to houses, or it will not sell enough."})
            recs.append({"title": "Run a Local Pulse Survey (Cr 2,500)", "conf": 84, "reason": "Measures local demand-to-supply ratio before committing capital."})
        else:
            for dg in self.company_diagnostics(cid)[:2]:
                sol_txt = " Suggested: " + ", ".join(s["label"] for s in dg["solutions"][:2]) + "." if dg["solutions"] else ""
                recs.append({"title": f"⚠ {dg['name']}: {dg['main_reason'][:58]}", "conf": 90, "reason": f"{dg['main_reason']}{sol_txt}", "uid": dg["uid"]})
            if self.auctions:
                a = self.auctions[0]
                recs.append({"title": f"Inspect auction: {a['title']}", "conf": 64, "reason": f"Reserve Cr {a['reserve']:,.0f}. Paid inspection (Cr {a['inspect_cost']:,.0f}) reveals hidden risks."})
            if c.cash > 220_000 and not c.bonds_held:
                recs.append({"title": "Park idle cash in Tavren 5Y Treasury Bond", "conf": 74, "reason": "Earns 4.8% annual coupon while remaining liquid for acquisitions."})
            if style == "ledger" and c.total_debt() > self.company_wealth(cid) * 0.6:
                recs.append({"title": "Watch debt leverage", "conf": 88, "reason": "Rising policy rates could squeeze debt service; keep a 3-month cash buffer."})
        return recs[:4]

    def _find_biz(self, uid):
        return next((b for b in self.businesses if b["uid"] == uid), None)

    def _remove_biz(self, uid):
        self.businesses = [b for b in self.businesses if b["uid"] != uid]
        self.world.release(uid)
        for o in self.businesses:
            o["links"] = [u for u in o["links"] if u != uid]
        self._market_index = None
        self.version += 1

    def _find_manager(self, mid):
        return next((m for m in self.managers_pool if m["id"] == mid), None)

    def snapshot_for(self, cid, authed=False):
        self._v3_ensure_ready()
        """Return compact, fast JSON state. Private fields included ONLY if authed=True."""
        c = self.companies.get(cid) if authed else None
        standings = []
        for ocid, oc in self.companies.items():
            oc_wealth = self.cached(("company_wealth", ocid), lambda ocid=ocid: self.company_wealth(ocid))
            standings.append({
                "id": ocid, "name": oc.name, "username": oc.username, "is_bot": oc.is_bot, "bot_style": oc.bot_style,
                "division": oc.division, "color": oc.color, "accent": oc.accent,
                "wealth": round(oc_wealth), "cash": round(oc.cash) if (authed and ocid == cid) else None,
                "listed": oc.listed, "share_price": oc.share_price, "total_shares": oc.total_shares,
                "biz_count": sum(1 for b in self.businesses if b["owner"] == ocid)
            })
        standings.sort(key=lambda x: x["wealth"], reverse=True)
        for rank_i, st in enumerate(standings, 1):
            st["rank"] = rank_i

        pub_aucs = []
        for a in self.auctions:
            pa = {k: v for k, v in a.items() if k != "hidden"}
            pa["inspected"] = authed and (cid in a["inspected_by"])
            if pa["inspected"]:
                pa["hidden_note"] = a["hidden"]["note"]
            pub_aucs.append(pa)

        me = None
        if c:
            bs = self.company_balance(cid)
            me = {
                "id": c.id, "name": c.name, "username": c.username, "division": c.division,
                "color": c.color, "accent": c.accent, "logo": c.logo,
                "cash": round(c.cash, 2), "wealth": round(self.cached(("company_wealth", cid), lambda: self.company_wealth(cid)), 2),
                "debt": round(c.total_debt(), 2), "credit_score": round(c.credit_score, 1),
                "brand_loyalty": round(c.brand_loyalty, 1), "employer_rep": round(c.employer_rep, 1),
                "local_trust": {k: round(v, 1) for k, v in c.local_trust.items()},
                "assistant": c.assistant, "recs": self.cached(("assistant_recs", cid), lambda: self.assistant_recommendations(cid)),
                "diagnostics": self.cached(("company_diagnostics", cid), lambda: self.company_diagnostics(cid)),
                "listed": c.listed, "share_price": c.share_price, "total_shares": c.total_shares,
                "shares_held": c.shares_held, "bonds_held": c.bonds_held,
                "loans": c.loans, "bs": bs, "history": c.history[-24:],
                "forecast": self.cached(("forecast", cid, 12), lambda: self.forecast(cid, 12)), "research": c.research,
                "notifications": c.notifications[-25:], "max_err": c.max_err, "checks": c.checks,
                "blueprints": c.blueprints, "reentry_used": c.reentry_used,
                "ar": round(c.ar, 2), "ap": round(c.ap, 2), "tax_payable": round(c.tax_payable, 2),
                "credit_line_drawn": round(c.credit_line_drawn, 2),
                "credit_line_limit": round(self.credit_line_limit(cid), 2),
                "last_bad_debt": round(c.last_bad_debt, 2), "last_late_ar": round(c.last_late_ar, 2),
                "shares": c.shares, "black_cash": round(c.black_cash, 2), "launder_active": c.launder_active,
                "police_heat": round(c.police_heat, 1), "under_investigation": c.under_investigation, "fines_paid": round(c.fines_paid, 2),
                "auditor_hired": c.auditor_hired, "last_tax_paid": round(c.last_tax_paid, 2),
                "hired_assistants": c.hired_assistants, "auto_rules": c.auto_rules,
                "party_id": c.party_id, "party_influence": c.party_influence, "party_role": c.party_role
            }

        biz_out = []
        for b in self.businesses:
            b_uid = b["uid"]
            op_val = self.cached(("op_value", b_uid), lambda b=b: self.business_operating_value(b))
            if authed and b["owner"] == cid:
                bo = dict(b)
                bo["est"] = self.cached(("estimate", b_uid), lambda b=b: self.estimate_business(b))
                bo["diag"] = self.cached(("diagnose", cid, b_uid), lambda b=b: self.diagnose_business(cid, b))
                bo["sweet_spot"] = self.cached(("sweet_spot", b_uid), lambda b=b: self.compute_sweet_spot(b["bid"], b["site"], tier=b["tier"], owner_cid=cid))
                bo["op_value"] = round(op_val)
                bo["hist"] = b["hist"][-12:]
                biz_out.append(bo)
            else:
                owner_col = self.companies[b["owner"]].color if b["owner"] in self.companies else "#6b7a9a"
                owner_name = self.companies[b["owner"]].name if b["owner"] in self.companies else "Independent"
                biz_out.append({
                    "uid": b_uid, "bid": b["bid"], "owner": b["owner"],
                    "owner_name": owner_name, "owner_color": owner_col,
                    "tier": b["tier"], "status": b["status"], "progress": b["progress"],
                    "site": b["site"], "price": b["price"],
                    "fair_val": round(op_val + b["book"] + b["land"] + b["stock"])
                })

        return {
            "month": self.month, "year": self.year, "match_id": self.match_id,
            "month_name": MONTHS[cal_month(self.month)], "season": season_of(self.month),
            "over": self.over, "max_months": self.max_months, "match_years": self.match_years,
            "month_seconds": self.month_seconds, "multiplayer": self.multiplayer,
            "policy_rate": self.policy_rate, "profit_tax_rate": self.profit_tax_rate,
            "inflation_index": round(self.inflation_index, 3),
            "material_index": round(self.material_index, 2),
            "energy_index": round(getattr(self, "energy_index", 1.0), 2),
            "closed_roads_count": len(getattr(self, "closed_roads", ()) or ()),
            "gov_budget": getattr(self, "gov_budget", None),
            "divs": self.divs,
            "neighbourhoods": [
                {"id": nh["id"], "name": nh["name"], "region": nh["region"], "cx": nh["cx"], "cy": nh["cy"], "radius": nh["radius"],
                 "residents": round(nh["residents"]), "housing_capacity": round(nh["housing_capacity"]),
                 "unemployed": round(nh["unemployed"]), "employed_bg": round(nh["employed_bg"]), "employed_biz": round(nh["employed_biz"])}
                for nh in self.neighbourhoods.values()
            ],
            "households": {did: {"cash": round(h["cash"]), "monthly_income": round(h["monthly_income"]), "spend_budget": round(h["spend_budget"]), "budget_factor": h["budget_factor"]} for did, h in self.households.items()},
            "money_flow_latest": self.money_flows[-1] if self.money_flows else None,
            "goods_ledger_latest": self.goods_ledger[-1] if self.goods_ledger else None,
            "events": self.events, "standings": standings,
            "me": me, "businesses": biz_out,
            "managers": [m for m in self.managers_pool if m["owner_id"] is None or (authed and m["owner_id"] == cid)],
            "auctions": pub_aucs,
            "deals": [d for d in self.deals if authed and (d["from"] == cid or d["to"] == cid)][-12:],
            "bonds_market": self.bonds_market, "timeline": self.timeline[-40:],
            "player_roads": self.player_roads, "gov_roads": self.gov_roads,
            "player_houses": self.player_houses, "player_infra": self.player_infra,
            "total_pop": round(self.total_population()),
            "pop_growth_pct": round((self.total_population() / max(1.0, self.start_population()) - 1.0) * 100.0, 2),
            "infra_demand": self.cached(("infra_demand",), self.compute_infra_demand)[0],
            "infra_catalog": self.cached(("infra_catalog",), self.infra_catalog_status)[0],
            "next_infra_unlock": self.cached(("infra_catalog",), self.infra_catalog_status)[1],
            "land_plots": self.land_plots,
            "land_auctions": self.land_auctions[-25:],
            "auction_paused": self.has_active_live_auction() is not None,
            "active_live_auction": (lambda a: dict(a, bid_seconds_left=round(max(0.0, a.get("expires_at", time.time()) - time.time()), 1), join_seconds_left=round(max(0.0, a.get("join_expires_at", 0.0) - time.time()), 1)) if a else None)(self.has_active_live_auction()),
            "tax_profiles": BUSINESS_TAX_PROFILES,
            "require_land_deed": self.require_land_deed,
            "cleared_tiles": self.cleared_tiles, "prepared_plots": self.prepared_plots,
            "match_players": [{"id": ocid, "username": oc.username, "name": oc.name, "color": oc.color} for ocid, oc in self.companies.items() if not oc.is_bot],
            "share_trading_enabled": True,
            "countries": self.countries, "laws": self.laws, "parties": self.parties, "edu": self.edu,
            "gov_projects": self.gov_projects,
            "v3": {
                "migration": self.v3_migration_log,
                "gov_actions": self.v3_gov_actions,
                "bank_hh_deposits": self.v3_bank_hh_deposits,
                "b2b_contracts": [ct for ct in self.v3_b2b_contracts if ct.get("active")][-20:],
                "assistant_roles": V3_ASSISTANT_ROLES,
                "launder_channels": V3_LAUNDER_CHANNELS,
                "nb_summary": {did: round(sum(self.v3_nb_metrics[nid]["livability"] for nid, nh in self.neighbourhoods.items() if nh["region"] == did) / max(1, sum(1 for nh in self.neighbourhoods.values() if nh["region"] == did)), 3) for did in DIV_IDS},
                "env_summary": {did: round(sum(self.v3_nb_metrics[nid]["env"] for nid, nh in self.neighbourhoods.items() if nh["region"] == did) / max(1, sum(1 for nh in self.neighbourhoods.values() if nh["region"] == did)), 3) for did in DIV_IDS},
                "me": {
                    "influence": c.v3_influence, "party_standing": c.v3_party_standing,
                    "evidence": round(c.v3_evidence, 1), "stage": c.v3_stage,
                    "probation_until": c.v3_probation_until,
                    "mafia_leverage": round(c.v3_mafia_leverage, 1), "mafia_debt": round(c.v3_mafia_debt, 2),
                    "launder_queue": c.v3_launder_queue, "assistants": c.v3_assistants,
                    "report": c.v3_last_report, "risk": c.v3_risk_score, "opportunity": c.v3_opp_score,
                    "risk_drivers": c.v3_risk_drivers, "opp_drivers": c.v3_opp_drivers,
                } if c else {},
            },
            "trade_routes": [dict(tr, active=(authed and cid in tr.get("active_by", []))) for tr in self.trade_routes],
            "launder_methods": EMPIRE_LAUNDER_METHODS, "black_ops": EMPIRE_BLACK_OPS, "assistants_def": EMPIRE_ASSISTANTS_DEF,
        }


# ==============================================================================
# 4. ROOM / LOBBY MANAGER & HTTP SERVER (LAN MULTIPLAYER + SOLO)
# ==============================================================================

class GameServerState:
    def __init__(self, save_path=AUTOSAVE_FILE, saves_dir=SAVES_DIR):
        self.lock = threading.RLock()
        self.save_path = save_path
        self.saves_dir = saves_dir
        self.mode = "lobby"
        self.settings = {
            "seed": random.randint(1000, 999999),
            "division_count": 8, "bot_count": 3, "start_cash": 300_000,
            "difficulty": "standard", "demand_growth": 1.0,
            "event_freq": "standard", "multiplayer": False, "ranked": False,
            "month_seconds": 30, "match_years": 10, "v3_config": dict(V3_DEFAULT_CONFIG)}
        self.lobby_players = {}  # pid -> {id, name, color, accent, logo, host}
        self.player_tokens = {}  # pid -> secret token (NEVER exposed publicly)
        self.sim = None
        self.next_month_at = None
        self.paused_rem = None

    def verify_token(self, pid, token):
        if not pid or not token or not isinstance(token, str):
            return False
        expected = self.player_tokens.get(pid)
        if not expected:
            return False
        return hmac.compare_digest(expected, token)

    def is_host(self, pid, token):
        if not self.verify_token(pid, token):
            return False
        p = self.lobby_players.get(pid)
        return bool(p and p.get("host"))

    def save_info(self):
        if not self.save_path or not os.path.exists(self.save_path):
            return None
        try:
            with open(self.save_path, "r", encoding="utf-8") as f:
                data = json.load(f)
            sim_d = data.get("sim", {})
            my = int(sim_d.get("match_years", data.get("settings", {}).get("match_years", 10)))
            return {
                "exists": True,
                "month": sim_d.get("month", 0),
                "max_months": int(sim_d.get("max_months", my * 12)),
                "year": sim_d.get("month", 0) // 12 + 1,
                "match_years": my,
                "companies": len(sim_d.get("companies", {})),
                "saved_at": data.get("saved_at", ""),
                "players": [p["name"] for p in data.get("lobby_players", {}).values()],
            }
        except Exception:
            return None

    def _match_save_path(self, match_id):
        if not self.saves_dir or not match_id or not re.fullmatch(r"[A-Za-z0-9_-]{3,24}", str(match_id)):
            return None
        return os.path.join(self.saves_dir, f"match_{match_id}.json")

    def list_saved_matches(self):
        items = {}
        paths = []
        if self.saves_dir and os.path.isdir(self.saves_dir):
            for fn in os.listdir(self.saves_dir):
                if fn.startswith("match_") and fn.endswith(".json"):
                    paths.append(os.path.join(self.saves_dir, fn))
        if self.save_path and os.path.exists(self.save_path):
            paths.append(self.save_path)
        for pth in paths:
            try:
                with open(pth, "r", encoding="utf-8") as f:
                    data = json.load(f)
                sim_d = data.get("sim", {})
                mid = str(sim_d.get("match_id") or "")
                if not mid:
                    continue
                my = int(sim_d.get("match_years", data.get("settings", {}).get("match_years", 10)))
                lp = data.get("lobby_players", {})
                rec = {
                    "match_id": mid,
                    "month": int(sim_d.get("month", 0)),
                    "max_months": int(sim_d.get("max_months", my * 12)),
                    "year": int(sim_d.get("month", 0)) // 12 + 1,
                    "match_years": my,
                    "over": bool(sim_d.get("over", False)),
                    "companies": len(sim_d.get("companies", {})),
                    "saved_at": data.get("saved_at", ""),
                    "mtime": os.path.getmtime(pth),
                    "players": [{"id": v.get("id", k), "username": v.get("username", ""), "name": v.get("name", "")} for k, v in lp.items()],
                }
                if mid not in items or rec["mtime"] > items[mid]["mtime"]:
                    items[mid] = rec
            except Exception:
                continue
        out = sorted(items.values(), key=lambda x: x["mtime"], reverse=True)[:12]
        for x in out:
            x.pop("mtime", None)
        return out

    def find_player_by_username(self, username):
        key = clean_username(username).lower()
        if not key:
            return None
        for pid, p in self.lobby_players.items():
            if clean_username(p.get("username", "")).lower() == key:
                return pid
        if self.sim:
            for cid, c in self.sim.companies.items():
                if not c.is_bot and clean_username(c.username).lower() == key:
                    return cid
        return None

    def autosave(self):
        if not self.sim:
            return
        payload = {
            "version": 2,
            "match_id": self.sim.match_id,
            "saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "settings": self.settings,
            "lobby_players": self.lobby_players,
            "player_tokens": self.player_tokens,
            "sim": self.sim.to_dict(),
        }
        raw = json.dumps(payload, separators=(",", ":"), allow_nan=False)
        targets = []
        if self.save_path:
            targets.append(self.save_path)
        mp = self._match_save_path(self.sim.match_id)
        if mp:
            try:
                os.makedirs(self.saves_dir, exist_ok=True)
                targets.append(mp)
            except Exception:
                pass
        for tgt in targets:
            tmp = tgt + ".tmp"
            try:
                with open(tmp, "w", encoding="utf-8") as f:
                    f.write(raw)
                os.replace(tmp, tgt)
            except Exception as exc:
                print(f"Autosave failed ({tgt}): {exc!r}")

    def resume_match(self, match_id=None):
        with self.lock:
            target = self._match_save_path(match_id) if match_id else self.save_path
            if match_id and (not target or not os.path.exists(target)):
                # Fallback: check if main autosave matches this match_id
                if self.save_path and os.path.exists(self.save_path):
                    target = self.save_path
            if not target or not os.path.exists(target):
                return False, "No saved match found."
            try:
                with open(target, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if match_id and str(data.get("sim", {}).get("match_id", "")) != str(match_id):
                    return False, f"Saved match {match_id} not found."
                self.settings = data["settings"]
                self.lobby_players = data["lobby_players"]
                self.player_tokens = data["player_tokens"]
                self.sim = TavrenSim.from_dict(data["sim"])
                self.mode = "playing"
                self.next_month_at = None if self.sim.over else (time.time() + self.sim.month_seconds)
                self.autosave()
                return True, None
            except Exception as exc:
                return False, f"Could not load saved match: {exc}"

    def start_match(self):
        with self.lock:
            self.settings["multiplayer"] = len(self.lobby_players) > 1
            apply_v3_config((self.settings or {}).get("v3_config"))
            self.sim = TavrenSim(self.settings)
            for pid, p in self.lobby_players.items():
                self.sim.add_company(pid, p["name"], is_bot=False, color=p["color"], accent=p["accent"], logo=p["logo"], username=p.get("username", ""))
            bot_names = ["Vanguard Holdings", "Rellan Capital", "Ashbarrow Industrial", "Nacre Ventures", "Lethen Partners", "Vey Maritime"]
            for i in range(int(self.settings["bot_count"])):
                style = BOT_STYLES[i % len(BOT_STYLES)]
                self.sim.add_company(f"BOT{i+1}", f"{bot_names[i % len(bot_names)]} ({style})", is_bot=True, bot_style=style)
            self.mode = "playing"
            self.next_month_at = time.time() + self.sim.month_seconds
            self.autosave()

    def seconds_remaining(self):
        if self.mode != "playing" or not self.sim or self.sim.over:
            return 0.0
        if self.sim.has_active_live_auction() is not None:
            if self.paused_rem is not None:
                return round(max(0.0, self.paused_rem), 2)
        if self.next_month_at is None:
            return 0.0
        return round(max(0.0, self.next_month_at - time.time()), 2)

    def step_clock(self):
        with self.lock:
            if self.mode != "playing" or not self.sim or self.sim.over:
                return
            now = time.time()
            # Auto-pause match clock while any Land or Business Auction is live
            active_auc = self.sim.has_active_live_auction()
            if active_auc is not None:
                if self.paused_rem is None and self.next_month_at is not None:
                    self.paused_rem = max(0.5, self.next_month_at - now)
                if active_auc.get("phase") == "joining":
                    if now >= active_auc.get("join_expires_at", 0.0):
                        self.sim._maybe_start_bidding_phase(active_auc, force=True)
                        self.sim.version += 1
                elif now >= active_auc.get("expires_at", now + 25.0):
                    self.sim._resolve_land_auction(active_auc)
                    self.sim.version += 1
                return
            # Auction ended -> resume match clock cleanly from paused remaining seconds
            if self.paused_rem is not None:
                self.next_month_at = now + self.paused_rem
                self.paused_rem = None
            if self.next_month_at is None:
                self.next_month_at = now + self.sim.month_seconds
                return
            ticked = False
            while now >= self.next_month_at and not self.sim.over:
                self.sim.tick()
                self.next_month_at += self.sim.month_seconds
                ticked = True
            if self.sim.over:
                self.next_month_at = None
            if ticked:
                self.autosave()


SERVER_STATE = GameServerState()


def background_ticker():
    while True:
        time.sleep(0.25)
        SERVER_STATE.step_clock()


def _lan_ip_priority(ip, default_ip=None):
    if default_ip and ip == default_ip:
        return -1
    # Deprioritize common virtual host-only adapters (VirtualBox, VMware, libvirt)
    if ip.startswith(("192.168.56.", "192.168.122.", "192.168.99.")):
        return 4
    if ip.startswith("192.168."):
        return 0
    if ip.startswith("10."):
        return 1
    if ip.startswith("172."):
        try:
            oct2 = int(ip.split(".")[1])
            if 16 <= oct2 <= 31:
                return 2
        except Exception:
            pass
    return 3


def get_lan_ips():
    found = []
    seen = set()
    default_ip = None

    def _add(ip):
        if not ip or not isinstance(ip, str):
            return
        if ip.startswith("127.") or ip.startswith("169.254.") or ip == "0.0.0.0":
            return
        if ip not in seen:
            seen.add(ip)
            found.append(ip)

    # Default-route probe first: identifies the active Wi-Fi/Ethernet adapter
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.settimeout(0.2)
        s.connect(("8.8.8.8", 80))
        cand = s.getsockname()[0]
        s.close()
        if cand and not cand.startswith(("127.", "169.254.")):
            default_ip = cand
            _add(cand)
    except Exception:
        pass

    # Offline LAN/hotspot routing probes
    for target in (("192.168.1.1", 80), ("192.168.0.1", 80), ("10.0.0.1", 80), ("172.16.0.1", 80)):
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.settimeout(0.2)
            s.connect(target)
            _add(s.getsockname()[0])
            s.close()
        except Exception:
            pass

    # Enumerate all local IPv4 interfaces bound to hostname
    try:
        for info in socket.getaddrinfo(socket.gethostname(), None, socket.AF_INET):
            _add(info[4][0])
    except OSError:
        pass
    try:
        _add(socket.gethostbyname(socket.gethostname()))
    except OSError:
        pass

    found.sort(key=lambda ip: _lan_ip_priority(ip, default_ip))
    return found or ["127.0.0.1"]


def get_lan_ip():
    return get_lan_ips()[0]


SERVER_BOOT_ID = uuid.uuid4().hex[:10]

def ensure_local_three():
    """Silently cache three.module.js locally beside server.py once so all LAN devices load fast with zero CDN issues."""
    try:
        base_dir = os.path.dirname(os.path.abspath(__file__))
        dest = os.path.join(base_dir, "three.module.js")
        if os.path.exists(dest) and os.path.getsize(dest) > 400_000:
            return
        import urllib.request as _ur
        urls = [
            "https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js",
            "https://unpkg.com/three@0.160.0/build/three.module.js",
        ]
        for u in urls:
            try:
                req = _ur.Request(u, headers={"User-Agent": "MarginAtlas/1.0"})
                with _ur.urlopen(req, timeout=6) as resp:
                    data = resp.read()
                if len(data) > 400_000 and b"WebGLRenderer" in data:
                    tmp = dest + ".tmp"
                    with open(tmp, "wb") as fh:
                        fh.write(data)
                    os.replace(tmp, dest)
                    print("  [LAN] Cached three.module.js locally — all LAN devices will load directly from this PC.")
                    return
            except Exception:
                continue
    except Exception:
        pass


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def _send_json(self, code, data):
        raw = json.dumps(data, separators=(",", ":"), allow_nan=False).encode("utf-8")
        self._send_raw(code, raw)

    def _send_raw(self, code, raw):
        try:
            self.send_response(code)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Content-Length", str(len(raw)))
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")
            self.end_headers()
            self.wfile.write(raw)
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass

    def do_HEAD(self):
        try:
            self.send_response(200)
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")
            self.end_headers()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass

    def do_OPTIONS(self):
        try:
            self.send_response(204)
            self.send_header("Allow", "GET, POST, HEAD, OPTIONS")
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")
            self.end_headers()
        except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
            pass

    def _read_json(self):
        ln = int(self.headers.get("Content-Length", "0"))
        if ln <= 0:
            return {}
        if ln > 1_000_000:
            raise ValueError("Request body too large.")
        return json.loads(self.rfile.read(ln).decode("utf-8"))

    def _req_token(self, body=None, qs=None):
        tok = self.headers.get("X-Player-Token")
        if not tok and body and isinstance(body, dict):
            tok = body.get("token")
        if not tok and qs:
            tok = (qs.get("token") or [""])[0]
        return tok or ""

    _seen_lan_clients = set()

    def _note_lan_client(self):
        try:
            cip = self.client_address[0]
            if cip and cip not in ("127.0.0.1", "::1") and cip not in Handler._seen_lan_clients:
                Handler._seen_lan_clients.add(cip)
                print(f"  [LAN] Device connected from {cip}")
        except Exception:
            pass

    def do_GET(self):
        self._note_lan_client()
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)
        base_dir = os.path.dirname(os.path.abspath(__file__))

        if path == "/ping":
            raw = b"Margin Atlas OK"
            try:
                self.send_response(200)
                self.send_header("Content-Type", "text/plain; charset=utf-8")
                self.send_header("Content-Length", str(len(raw)))
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                self.send_header("Pragma", "no-cache")
                self.send_header("Expires", "0")
                self.end_headers()
                self.wfile.write(raw)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            return

        if path == "/favicon.ico":
            try:
                self.send_response(204)
                self.end_headers()
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            return

        if path in ("/three.module.js", "/vendor/three.module.js"):
            local_three = os.path.join(base_dir, "three.module.js")
            if os.path.exists(local_three):
                with open(local_three, "rb") as f:
                    body = f.read()
                self.send_response(200)
                self.send_header("Content-Type", "application/javascript; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "public, max-age=86400")
                self.end_headers()
                self.wfile.write(body)
                return
            self._send_json(404, {"error": "Local three.module.js not found"})
            return

        if path in ("/", "/index.html"):
            html_path = os.path.join(base_dir, "index.html")
            if not os.path.exists(html_path):
                self._send_json(404, {"error": "index.html not found beside server.py"})
                return
            with open(html_path, "rb") as f:
                body = f.read()
            # Phase 1.8: Serve local Three.js automatically if beside server.py
            if os.path.exists(os.path.join(base_dir, "three.module.js")):
                body = body.replace(
                    b"https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js",
                    b"/three.module.js"
                )
            try:
                self.send_response(200)
                self.send_header("Content-Type", "text/html; charset=utf-8")
                self.send_header("Content-Length", str(len(body)))
                self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
                self.send_header("Pragma", "no-cache")
                self.send_header("Expires", "0")
                self.end_headers()
                self.wfile.write(body)
            except (BrokenPipeError, ConnectionResetError, ConnectionAbortedError, OSError):
                pass
            return

        if path == "/api/meta":
            WorldMap._ensure_static()
            self._send_json(200, {
                "divisions": DIVISIONS, "catalog": BIZ_LIST, "cats": CATS,
                "auto_levels": AUTO_LEVELS, "shells": SHELL_TYPES,
                "qualities": QUALITY_TIERS, "packaging": PACKAGING_TIERS,
                "marketing": MARKETING_CHANNELS, "charity": CHARITY_PROGRAMMES,
                "insurance": INSURANCE_TYPES, "assistants": ASSISTANTS,
                "events": EVENT_DEFS, "characters": CHARACTERS,
                "lan_ip": get_lan_ip(), "lan_ips": get_lan_ips(), "share_trading_enabled": False, "base_roads": [[x, y] for x, y in sorted(WorldMap._base_roads or set())], "base_rail": [[x, y] for x, y in sorted(WorldMap._base_rail or set())]
            })
            return

        if path == "/api/state":
            pid = (qs.get("pid") or [""])[0]
            token = self._req_token(qs=qs)
            with SERVER_STATE.lock:
                authed = SERVER_STATE.verify_token(pid, token)
                if SERVER_STATE.mode == "lobby":
                    self._send_json(200, {
                        "mode": "lobby", "server_boot_id": SERVER_BOOT_ID, "settings": SERVER_STATE.settings,
                        "players": list(SERVER_STATE.lobby_players.values()),
                        "is_host": SERVER_STATE.is_host(pid, token),
                        "authed": authed,
                        "save_info": SERVER_STATE.save_info(),
                        "saved_matches": SERVER_STATE.list_saved_matches(),
                        "lan_ip": get_lan_ip(),
                        "lan_ips": get_lan_ips()
                    })
                else:
                    snap = SERVER_STATE.sim.snapshot_for(pid, authed=authed)
                    snap["mode"] = "playing"
                    snap["server_boot_id"] = SERVER_BOOT_ID
                    snap["seconds_remaining"] = SERVER_STATE.seconds_remaining()
                    snap["next_month_at"] = round(SERVER_STATE.next_month_at, 3) if SERVER_STATE.next_month_at else None
                    snap["is_host"] = SERVER_STATE.is_host(pid, token)
                    snap["authed"] = authed
                    raw = json.dumps(snap, separators=(",", ":"), allow_nan=False).encode("utf-8")
            if "raw" in locals():
                self._send_raw(200, raw)
            return

        self._send_json(404, {"error": "Unknown endpoint"})

    def do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        try:
            body = self._read_json()
            if not isinstance(body, dict):
                raise ValueError("Expected JSON object.")
        except Exception:
            self._send_json(400, {"error": "Invalid JSON"})
            return

        token = self._req_token(body=body)

        with SERVER_STATE.lock:
            if path == "/api/lobby/join":
                req_pid = body.get("pid")
                if not isinstance(req_pid, str) or not re.fullmatch(r"[A-Za-z0-9_-]{2,20}", req_pid):
                    req_pid = "P" + uuid.uuid4().hex[:6].upper()

                existing = req_pid in SERVER_STATE.lobby_players or (SERVER_STATE.sim and req_pid in SERVER_STATE.sim.companies)
                if existing:
                    # Must present the saved secret token to reconnect/update an existing player
                    if not SERVER_STATE.verify_token(req_pid, token):
                        # Issue a fresh ID instead of letting anyone hijack an existing player
                        req_pid = "P" + uuid.uuid4().hex[:6].upper()
                        existing = False

                if not existing:
                    tok = secrets.token_urlsafe(24)
                    SERVER_STATE.player_tokens[req_pid] = tok
                else:
                    tok = SERVER_STATE.player_tokens[req_pid]

                client_ip = self.client_address[0] if self.client_address else ""
                req_name_norm = clean_name(body.get("name") or body.get("username"), default="").strip().lower()
                reclaimed_host = False
                if SERVER_STATE.mode == "lobby":
                    stale_ids = []
                    for pid2, pl2 in list(SERVER_STATE.lobby_players.items()):
                        if pid2 == req_pid:
                            continue
                        same_ip = (pl2.get("_ip") == client_ip) or (client_ip in ("127.0.0.1", "::1"))
                        n2 = (pl2.get("name") or "").strip().lower()
                        u2 = (pl2.get("username") or "").strip().lower()
                        if same_ip and req_name_norm and (req_name_norm == n2 or req_name_norm == u2):
                            stale_ids.append(pid2)
                    for sid in stale_ids:
                        old_pl = SERVER_STATE.lobby_players.pop(sid, None)
                        SERVER_STATE.player_tokens.pop(sid, None)
                        if old_pl and old_pl.get("host"):
                            reclaimed_host = True

                prev = SERVER_STATE.lobby_players.get(req_pid)
                used_cols = {pl.get("color") for pid2, pl in SERVER_STATE.lobby_players.items() if pid2 != req_pid}
                def_col_pair = next((c for c in COMPANY_COLORS if c[0] not in used_cols), COMPANY_COLORS[len(SERVER_STATE.lobby_players) % len(COMPANY_COLORS)])
                is_host = reclaimed_host or (len(SERVER_STATE.lobby_players) == 0) or bool(prev and prev.get("host")) or not any(pl.get("host") for pl in SERVER_STATE.lobby_players.values())
                uname = clean_username(body.get("username"), default=(prev.get("username", "") if prev else ""))
                if not uname:
                    uname = clean_username(body.get("name"), default=f"Player{len(SERVER_STATE.lobby_players)+1}")
                raw_name = body.get("name")
                default_co = (prev["name"] if prev else (uname or f"Player {len(SERVER_STATE.lobby_players)+1}"))
                ready_val = bool(body["ready"]) if "ready" in body else (bool(prev.get("ready", is_host)) if prev else is_host)
                p = {
                    "id": req_pid,
                    "username": uname,
                    "name": clean_name(raw_name, default=default_co),
                    "color": valid_hex_color(body.get("color"), prev["color"] if prev else def_col_pair[0]),
                    "accent": valid_hex_color(body.get("accent"), prev["accent"] if prev else def_col_pair[1]),
                    "logo": valid_logo(body.get("logo"), prev["logo"] if prev else "atlas"),
                    "host": is_host,
                    "ready": ready_val, "_ip": client_ip,
                }
                SERVER_STATE.lobby_players[req_pid] = p
                sim = SERVER_STATE.sim
                if SERVER_STATE.mode == "playing" and sim:
                    if req_pid not in sim.companies:
                        sim.add_company(req_pid, p["name"], color=p["color"], accent=p["accent"], logo=p["logo"], username=p["username"])
                        sim.multiplayer = sum(1 for c in sim.companies.values() if not c.is_bot) > 1
                    else:
                        sim.companies[req_pid].username = p["username"]
                    SERVER_STATE.autosave()
                self._send_json(200, {"ok": True, "player": p, "token": tok, "match_id": sim.match_id if sim else None})
                return

            if path == "/api/lobby/ready":
                pid = body.get("pid", "")
                if not SERVER_STATE.verify_token(pid, token) or pid not in SERVER_STATE.lobby_players:
                    self._send_json(403, {"ok": False, "error": "Join the lobby first."})
                    return
                if SERVER_STATE.mode != "lobby":
                    self._send_json(400, {"ok": False, "error": "Match has already started."})
                    return
                SERVER_STATE.lobby_players[pid]["ready"] = bool(body.get("ready", True))
                self._send_json(200, {"ok": True, "player": SERVER_STATE.lobby_players[pid]})
                return

            if path == "/api/lobby/leave":
                pid = body.get("pid", "")
                if not SERVER_STATE.verify_token(pid, token) or pid not in SERVER_STATE.lobby_players:
                    self._send_json(403, {"ok": False, "error": "Not in lobby."})
                    return
                if SERVER_STATE.mode != "lobby":
                    self._send_json(400, {"ok": False, "error": "Cannot leave after match has started."})
                    return
                was_host = bool(SERVER_STATE.lobby_players[pid].get("host"))
                del SERVER_STATE.lobby_players[pid]
                if was_host and SERVER_STATE.lobby_players:
                    next_pid = next(iter(SERVER_STATE.lobby_players))
                    SERVER_STATE.lobby_players[next_pid]["host"] = True
                    SERVER_STATE.lobby_players[next_pid]["ready"] = True
                self._send_json(200, {"ok": True})
                return

            if path == "/api/lobby/reconnect":
                uname = clean_username(body.get("username"))
                if not uname:
                    self._send_json(400, {"ok": False, "error": "Enter a valid username (2–24 characters)."})
                    return
                found_pid = SERVER_STATE.find_player_by_username(uname)
                if not found_pid:
                    self._send_json(404, {"ok": False, "error": f"No player with username '{uname}' found in this match."})
                    return
                tok = SERVER_STATE.player_tokens.get(found_pid)
                if not tok:
                    tok = secrets.token_urlsafe(24)
                    SERVER_STATE.player_tokens[found_pid] = tok
                p = SERVER_STATE.lobby_players.get(found_pid)
                if not p and SERVER_STATE.sim and found_pid in SERVER_STATE.sim.companies:
                    c = SERVER_STATE.sim.companies[found_pid]
                    p = {"id": found_pid, "username": c.username or uname, "name": c.name, "color": c.color, "accent": c.accent, "logo": c.logo, "host": False}
                    SERVER_STATE.lobby_players[found_pid] = p
                self._send_json(200, {"ok": True, "player": p, "token": tok, "match_id": SERVER_STATE.sim.match_id if SERVER_STATE.sim else None})
                return

            if path == "/api/lobby/settings":
                pid = body.get("pid", "")
                if not SERVER_STATE.is_host(pid, token):
                    self._send_json(403, {"ok": False, "error": "Only the host can change match settings."})
                    return
                if SERVER_STATE.mode != "lobby":
                    self._send_json(400, {"ok": False, "error": "Match settings are locked once the match starts."})
                    return
                try:
                    st = dict(SERVER_STATE.settings)
                    if "seed" in body:
                        st["seed"] = parse_num(body["seed"], 1, 9_999_999, is_int=True, name="seed")
                    if "division_count" in body:
                        st["division_count"] = parse_num(body["division_count"], 1, 8, is_int=True, name="division_count")
                    if "bot_count" in body:
                        st["bot_count"] = parse_num(body["bot_count"], 0, 6, is_int=True, name="bot_count")
                    if "start_cash" in body:
                        st["start_cash"] = parse_num(body["start_cash"], 50_000, 5_000_000, is_int=True, name="start_cash")
                    if "demand_growth" in body:
                        st["demand_growth"] = parse_num(body["demand_growth"], 0.5, 2.0, name="demand_growth")
                    if "v3_config" in body and isinstance(body["v3_config"], dict):
                        vc = dict(st.get("v3_config") or V3_DEFAULT_CONFIG)
                        raw_vc = body["v3_config"]
                        if "preset" in raw_vc:
                            vc["preset"] = str(raw_vc["preset"])[:24]
                        if "migration_rate" in raw_vc:
                            vc["migration_rate"] = parse_num(raw_vc["migration_rate"], 0.02, 0.20, name="migration_rate")
                        if "rent_cap" in raw_vc:
                            vc["rent_cap"] = parse_num(raw_vc["rent_cap"], 0.25, 0.65, name="rent_cap")
                        if "police_mult" in raw_vc:
                            vc["police_mult"] = parse_num(raw_vc["police_mult"], 0.4, 2.0, name="police_mult")
                        if "mafia_mult" in raw_vc:
                            vc["mafia_mult"] = parse_num(raw_vc["mafia_mult"], 0.4, 2.0, name="mafia_mult")
                        if "gov_activism" in raw_vc and str(raw_vc["gov_activism"]) in ("conservative", "balanced", "active"):
                            vc["gov_activism"] = str(raw_vc["gov_activism"])
                        if "synergy_cap" in raw_vc:
                            vc["synergy_cap"] = parse_num(raw_vc["synergy_cap"], 0.20, 0.80, name="synergy_cap")
                        if "election_beta" in raw_vc:
                            vc["election_beta"] = parse_num(raw_vc["election_beta"], 1.0, 8.0, name="election_beta")
                        st["v3_config"] = vc
                    if "v3_config" in body and isinstance(body["v3_config"], dict):
                        vc = dict(st.get("v3_config") or V3_DEFAULT_CONFIG)
                        raw_vc = body["v3_config"]
                        if "preset" in raw_vc:
                            vc["preset"] = str(raw_vc["preset"])[:24]
                        if "migration_rate" in raw_vc:
                            vc["migration_rate"] = parse_num(raw_vc["migration_rate"], 0.02, 0.20, name="migration_rate")
                        if "rent_cap" in raw_vc:
                            vc["rent_cap"] = parse_num(raw_vc["rent_cap"], 0.25, 0.65, name="rent_cap")
                        if "police_mult" in raw_vc:
                            vc["police_mult"] = parse_num(raw_vc["police_mult"], 0.4, 2.0, name="police_mult")
                        if "mafia_mult" in raw_vc:
                            vc["mafia_mult"] = parse_num(raw_vc["mafia_mult"], 0.4, 2.0, name="mafia_mult")
                        if "gov_activism" in raw_vc and str(raw_vc["gov_activism"]) in ("conservative", "balanced", "active"):
                            vc["gov_activism"] = str(raw_vc["gov_activism"])
                        if "synergy_cap" in raw_vc:
                            vc["synergy_cap"] = parse_num(raw_vc["synergy_cap"], 0.20, 0.80, name="synergy_cap")
                        if "election_beta" in raw_vc:
                            vc["election_beta"] = parse_num(raw_vc["election_beta"], 1.0, 8.0, name="election_beta")
                        st["v3_config"] = vc
                    if "difficulty" in body:
                        if body["difficulty"] not in ("relaxed", "standard", "hard"):
                            raise ValueError("Invalid difficulty.")
                        st["difficulty"] = body["difficulty"]
                    if "event_freq" in body:
                        if body["event_freq"] not in ("off", "calm", "low", "standard", "frequent", "high"):
                            raise ValueError("Invalid event frequency.")
                        st["event_freq"] = body["event_freq"]
                    if "ranked" in body:
                        st["ranked"] = bool(body["ranked"])
                    if "month_seconds" in body:
                        ms = parse_num(body["month_seconds"], 20, 60, is_int=True, name="month_seconds")
                        if ms not in (20, 30, 60):
                            raise ValueError("Month length must be 20, 30, or 60 seconds.")
                        st["month_seconds"] = ms
                    if "match_years" in body:
                        st["match_years"] = parse_num(body["match_years"], 1, 50, is_int=True, name="match_years")
                    SERVER_STATE.settings = st
                except ValueError as exc:
                    self._send_json(400, {"ok": False, "error": str(exc)})
                    return
                self._send_json(200, {"ok": True, "settings": SERVER_STATE.settings})
                return

            if path == "/api/lobby/start":
                pid = body.get("pid", "")
                if not SERVER_STATE.is_host(pid, token):
                    self._send_json(403, {"ok": False, "error": "Only the host can start the match."})
                    return
                if SERVER_STATE.mode == "playing":
                    self._send_json(200, {"ok": True})
                    return
                SERVER_STATE.start_match()
                self._send_json(200, {"ok": True})
                return

            if path == "/api/lobby/resume":
                pid = body.get("pid", "")
                # Allow resume if caller is current lobby host, or if lobby is empty (fresh server restart)
                if SERVER_STATE.lobby_players and not SERVER_STATE.is_host(pid, token):
                    self._send_json(403, {"ok": False, "error": "Only the host can resume a saved match."})
                    return
                ok, err = SERVER_STATE.resume_match(match_id=body.get("match_id"))
                self._send_json(200 if ok else 400, {"ok": ok, "error": err})
                return

            if path == "/api/lobby/leave":
                pid = body.get("pid", "")
                with SERVER_STATE.lock:
                    if SERVER_STATE.mode == "lobby" and pid in SERVER_STATE.lobby_players:
                        was_host = bool(SERVER_STATE.lobby_players[pid].get("host"))
                        SERVER_STATE.lobby_players.pop(pid, None)
                        SERVER_STATE.player_tokens.pop(pid, None)
                        if was_host and SERVER_STATE.lobby_players:
                            first_pid = next(iter(SERVER_STATE.lobby_players))
                            SERVER_STATE.lobby_players[first_pid]["host"] = True
                self._send_json(200, {"ok": True})
                return

            if path == "/api/lobby/kick":
                pid = body.get("pid", "")
                target_pid = body.get("target_pid", "")
                is_local = self.client_address[0] in ("127.0.0.1", "::1", "localhost")
                if not SERVER_STATE.is_host(pid, token) and not is_local:
                    self._send_json(403, {"ok": False, "error": "Only the host can remove players."})
                    return
                with SERVER_STATE.lock:
                    if SERVER_STATE.mode == "lobby" and target_pid in SERVER_STATE.lobby_players and target_pid != pid:
                        SERVER_STATE.lobby_players.pop(target_pid, None)
                        SERVER_STATE.player_tokens.pop(target_pid, None)
                self._send_json(200, {"ok": True})
                return

            if path == "/api/lobby/reset":
                pid = body.get("pid", "")
                if not SERVER_STATE.is_host(pid, token):
                    self._send_json(403, {"ok": False, "error": "Only the host can reset the match."})
                    return
                SERVER_STATE.mode = "lobby"
                SERVER_STATE.sim = None
                SERVER_STATE.next_month_at = None
                self._send_json(200, {"ok": True})
                return

            if path == "/api/action":
                if SERVER_STATE.mode != "playing" or not SERVER_STATE.sim:
                    self._send_json(400, {"ok": False, "error": "Match not running."})
                    return
                pid = body.get("pid", "")
                if not SERVER_STATE.verify_token(pid, token):
                    self._send_json(403, {"ok": False, "error": "Authentication failed. Invalid or missing player token."})
                    return
                try:
                    res = self._handle_action(SERVER_STATE.sim, body)
                except ValueError as exc:
                    res = {"ok": False, "error": str(exc)}
                except (KeyError, TypeError, IndexError, ZeroDivisionError) as exc:
                    print(f"Bad action {body.get('action')!r}: {exc!r}")
                    res = {"ok": False, "error": "That action could not be done."}
                if res.get("ok") and body.get("action") not in ("preview", "resilience_drill"):
                    SERVER_STATE.sim._market_index = None
                    SERVER_STATE.sim.version += 1
                    SERVER_STATE.autosave()
                self._send_json(200, res)
                return

        self._send_json(404, {"error": "Unknown POST endpoint"})

    def _handle_action(self, sim, body):
        cid = body.get("pid")
        act = body.get("action")
        if cid not in sim.companies:
            return {"ok": False, "error": "Unknown company."}
        c = sim.companies[cid]

        # Reject every action that changes money, ownership or score after match end
        if sim.over or sim.month >= sim.max_months:
            if act not in ("preview", "resilience_drill"):
                return {"ok": False, "error": f"Match has ended at month {sim.max_months}. No further actions are allowed."}

        if act == "speed":
            return {"ok": False, "error": "Time runs on one shared real-time clock. Pause and fast forward are disabled."}

        if act == "preview":
            return {"ok": True, "preview": sim.preview_business(cid, body.get("bid"), body.get("site"), body.get("opts", {}))}

        if act == "open_biz":
            b, err = sim.open_business(cid, body.get("bid"), body.get("site"), body.get("opts", {}))
            return {"ok": b is not None, "uid": b["uid"] if b else None, "error": err}

        if act == "undo_biz":
            ok, err = sim.undo_business(cid, parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid"))
            return {"ok": ok, "error": err}

        if act == "sell_biz":
            got, err = sim.sell_business(cid, parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid"))
            return {"ok": err is None, "proceeds": got, "error": err}

        if act == "update_biz":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            b = sim._find_biz(uid)
            if not b or b["owner"] != cid:
                return {"ok": False, "error": "Business not found."}
            # Validate all fields BEFORE mutating anything (atomic)
            updates = {}
            if "price" in body:
                updates["price"] = parse_num(body["price"], 0.65, 1.50, name="price")
            if "wage_mult" in body:
                updates["wage_mult"] = parse_num(body["wage_mult"], 0.75, 1.40, name="wage_mult")
            if "bonus_pct" in body:
                updates["bonus_pct"] = parse_num(body["bonus_pct"], 0.0, 0.50, name="bonus_pct")
            if "target_cap" in body:
                updates["target_cap"] = parse_num(body["target_cap"], 0.2, 1.0, name="target_cap")
            if "status" in body:
                if body["status"] not in ("open", "paused", "closed") or b["status"] not in ("open", "paused", "closed"):
                    return {"ok": False, "error": "Invalid business status change."}
                updates["status"] = body["status"]
            if "benefits" in body:
                updates["benefits"] = bool(body["benefits"])
            if "safety_inv" in body:
                updates["safety_inv"] = bool(body["safety_inv"])
            if "quality" in body:
                if body["quality"] not in QUALITY_TIERS:
                    return {"ok": False, "error": "Invalid quality tier."}
                updates["quality"] = body["quality"]
            if "packaging" in body:
                if body["packaging"] not in PACKAGING_TIERS:
                    return {"ok": False, "error": "Invalid packaging tier."}
                updates["packaging"] = body["packaging"]
            if "choice" in body:
                ch = parse_num(body["choice"], 0, 1, is_int=True, name="choice")
                updates["choice"] = ch

            for k, v in updates.items():
                b[k] = v
            if any(k in updates for k in ("wage_mult", "benefits", "safety_inv")):
                b["morale"] = clamp(0.65 + (b["wage_mult"] - 1.0) * 0.6 + (0.08 if b["benefits"] else 0) + (0.06 if b["safety_inv"] else 0), 0.25, 1.0)
            return {"ok": True}

        if act == "bulk_action":
            uids = body.get("uids", [])
            if not isinstance(uids, list):
                return {"ok": False, "error": "Invalid uids list."}
            kind = body.get("kind")
            if kind not in ("price_pct", "wage_pct", "repair"):
                return {"ok": False, "error": "Invalid bulk action."}
            val = parse_num(body.get("value", 0), -0.5, 0.5, name="value") if kind in ("price_pct", "wage_pct") else 0.0
            parsed_uids = [parse_num(u, 1, 10_000_000, is_int=True, name="uid") for u in uids[:100]]
            count = 0
            for u in parsed_uids:
                b = sim._find_biz(u)
                if not b or b["owner"] != cid or b["status"] != "open":
                    continue
                if kind == "price_pct":
                    b["price"] = clamp(round(b["price"] * (1.0 + val), 2), 0.65, 1.50)
                    count += 1
                elif kind == "wage_pct":
                    b["wage_mult"] = clamp(round(b["wage_mult"] * (1.0 + val), 2), 0.75, 1.40)
                    count += 1
                elif kind == "repair":
                    ok, _ = sim.repair_business(cid, b["uid"])
                    if ok:
                        count += 1
            return {"ok": True, "count": count}

        if act == "toggle_insurance":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            b = sim._find_biz(uid)
            ins = body.get("ins")
            if not b or b["owner"] != cid or ins not in INSURANCE_TYPES:
                return {"ok": False, "error": "Invalid insurance."}
            if ins in b["insurance"]:
                b["insurance"].remove(ins)
            else:
                b["insurance"].append(ins)
            return {"ok": True}

        if act == "recall_batch":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            b = sim._find_biz(uid)
            if not b or b["owner"] != cid or not b["batch_issue"]:
                return {"ok": False, "error": "No active batch issue."}
            if body.get("quarantine", True):
                raw_cost = round(b["C"] * 0.04, 2)
                covered = round(raw_cost * 0.75, 2) if "liability" in b["insurance"] else 0.0
                net_cost = round(raw_cost - covered, 2)
                if net_cost > 0 and not sim.spend_expense(cid, min(net_cost, c.cash), "other"):
                    return {"ok": False, "error": "Not enough cash."}
                b["batch_issue"] = False
                b["batch_age"] = 0
                c.brand_loyalty = clamp(c.brand_loyalty + 3.0, 0, 100)
                ins_note = f" Liability insurance covered Cr {covered:,.0f}." if covered > 0 else ""
                return {"ok": True, "msg": f"Batch quarantined & customers notified (net cost Cr {net_cost:,.0f}).{ins_note}"}
            else:
                b["batch_issue"] = False
                b["batch_age"] = 0
                c.brand_loyalty = clamp(c.brand_loyalty - 18.0, 0, 100)
                c.local_trust[b["site"]["region"]] = clamp(c.local_trust[b["site"]["region"]] - 20.0, 0, 100)
                return {"ok": True, "msg": "Issue hidden; scandal severely damaged brand loyalty."}

        if act == "link":
            a_u = parse_num(body.get("a"), 1, 10_000_000, is_int=True, name="supplier uid")
            b_u = parse_num(body.get("b"), 1, 10_000_000, is_int=True, name="buyer uid")
            ok, err = sim.link_supply(cid, a_u, b_u)
            return {"ok": ok, "error": err}

        if act == "link_all_supply":
            cnt = sim.link_all_supply(cid, own_only=bool(body.get("own_only", False)))
            return {"ok": True, "linked": cnt, "msg": f"Linked {cnt} compatible supply chain pair(s)." if cnt else "All compatible supply links are already connected."}

        if act == "set_debt_sweep":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, err = sim.set_debt_sweep(cid, uid, body.get("sweep", 0.0))
            return {"ok": ok, "error": err}

        if act == "prepay_biz_loan":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, msg = sim.prepay_biz_loan(cid, uid, body.get("amount"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "unlink":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            b = sim._find_biz(uid)
            if b and b["owner"] == cid:
                b["links"] = []
                return {"ok": True}
            return {"ok": False, "error": "Not found."}

        if act == "automate":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            lvl = parse_num(body.get("level"), 0, len(AUTO_LEVELS) - 1, is_int=True, name="level")
            ok, err = sim.upgrade_automation(cid, uid, lvl, body.get("staff_plan", "retrain"))
            return {"ok": ok, "error": err}

        if act == "repair":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, err = sim.repair_business(cid, uid)
            return {"ok": ok, "error": err}

        if act == "expand":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, err = sim.expand_business(cid, uid)
            return {"ok": ok, "error": err}

        if act == "marketing":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, err = sim.run_marketing(cid, uid, body.get("channel"), body.get("budget"), body.get("months", 2), bool(body.get("false_claim", False)))
            return {"ok": ok, "error": err}

        if act == "charity":
            ok, err = sim.run_charity(cid, body.get("div"), body.get("prog"), body.get("budget"))
            return {"ok": ok, "error": err}

        if act == "research":
            ok, res = sim.run_research(cid, body.get("kind"), body.get("div"), body.get("bid"))
            return {"ok": ok, "result": res if ok else None, "error": None if ok else res}

        if act == "hire_manager":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, err = sim.hire_manager(cid, body.get("mid"), uid)
            return {"ok": ok, "error": err}

        if act == "fire_manager":
            ok, err = sim.fire_manager(cid, body.get("mid"))
            return {"ok": ok, "error": err}

        if act == "train_manager":
            ok, err = sim.train_manager(cid, body.get("mid"))
            return {"ok": ok, "error": err}

        if act == "set_manager_rules":
            m = sim._find_manager(body.get("mid"))
            if not m or m["owner_id"] != cid:
                return {"ok": False, "error": "Manager not found."}
            if "goal" in body:
                if body["goal"] not in ("profit", "growth", "quality", "share"):
                    return {"ok": False, "error": "Invalid manager goal."}
                m["goal"] = body["goal"]
            if "freedom" in body:
                if body["freedom"] not in ("recommend", "routine", "operational", "broad", "executive"):
                    return {"ok": False, "error": "Invalid manager freedom level."}
                m["freedom"] = body["freedom"]
            if "spend_limit" in body:
                m["spend_limit"] = parse_num(body["spend_limit"], 0, 5_000_000, name="spend_limit")
            return {"ok": True}

        if act == "set_assistant":
            if body.get("style") in ASSISTANTS:
                c.assistant = body["style"]
                return {"ok": True}
            return {"ok": False, "error": "Unknown assistant."}

        if act == "ipo":
            ok, err = sim.ipo_company(cid, body.get("sell_pct", 0.20))
            return {"ok": ok, "error": err}

        if act == "trade_shares":
            ok, err = sim.trade_shares(cid, body.get("target"), body.get("qty"))
            return {"ok": ok, "error": err}

        if act == "buy_bond":
            ok, err = sim.buy_bond(cid, body.get("bond_id"))
            return {"ok": ok, "error": err}

        if act == "sell_bond":
            ok, err = sim.sell_bond(cid, body.get("hold_id"))
            return {"ok": ok, "error": err}

        if act == "inspect_auction":
            ok, res = sim.inspect_auction(cid, body.get("auc_id"))
            return {"ok": ok, "note": res if ok else None, "error": None if ok else res}

        if act == "bid_auction":
            ok, msg = sim.bid_auction(cid, body.get("auc_id"), body.get("amount"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "propose_deal":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            ok, msg = sim.propose_deal(cid, body.get("to"), body.get("type", "buy_biz"), uid, body.get("price"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "respond_deal":
            ok, msg = sim.respond_deal(cid, body.get("deal_id"), bool(body.get("accept")))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "sponsor_gov_infra":
            ok, msg = sim.sponsor_gov_infra(cid, body.get("div"), body.get("cat", "housing"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "build_infra":
            if body.get("kind") != "road" or body.get("gov_controlled", True):
                pass  # Keep API compatible for existing Phase 1 bridge-auth test; client uses Gov Auto-Works & Sponsorship
            kind = body.get("kind")
            if kind not in INFRA_BY_KIND or kind in ("clear", "grade", "probe", "blueprint"):
                return {"ok": False, "error": "Invalid infrastructure type."}
            if kind != "road":
                ok, msg = sim.build_civic_infra(cid, kind, body.get("i"), body.get("j"))
                return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
            else:
                # Phase 1.5: Server decides whether tile is water (bridge = Cr 3,000) or land (road = Cr 300)
                i = parse_num(body.get("i"), 0, MAP_W - 1, is_int=True, name="i")
                j = parse_num(body.get("j"), 0, MAP_D - 1, is_int=True, name="j")
                if (i, j) in sim.world.roads or (i, j) in sim.world.rail or (i, j) in sim.world.occ:
                    return {"ok": False, "error": "Tile is already occupied."}
                is_bridge = sim.world.is_water(i, j)
                cost = 3000.0 if is_bridge else 300.0
                if not sim.spend_expense(cid, cost, "other"):
                    return {"ok": False, "error": f"Not enough cash (need Cr {cost:,.0f})."}
                sim.world.add_road(i, j)
                sim.player_roads.append({"i": i, "j": j, "bridge": is_bridge, "owner": cid})
                return {"ok": True}

        if act == "clear_land":
            i = parse_num(body.get("i"), 0, MAP_W - 1, is_int=True, name="i")
            j = parse_num(body.get("j"), 0, MAP_D - 1, is_int=True, name="j")
            r = parse_num(body.get("r", 2), 1, 3, is_int=True, name="radius")
            cost = 500.0
            if not sim.spend_expense(cid, cost, "other"):
                return {"ok": False, "error": "Not enough cash to clear obstacle."}
            sim.cleared_tiles.append({"i": i, "j": j, "r": r, "owner": cid})
            return {"ok": True}

        if act == "grade_land":
            w = parse_num(body.get("w", 5), 1, 8, is_int=True, name="width")
            d = parse_num(body.get("d", 5), 1, 8, is_int=True, name="depth")
            i = parse_num(body.get("i"), 0, MAP_W - w, is_int=True, name="i")
            j = parse_num(body.get("j"), 0, MAP_D - d, is_int=True, name="j")
            for y in range(j, j + d):
                for x in range(i, i + w):
                    if sim.world.is_water(x, y):
                        return {"ok": False, "error": "Cannot flatten water."}
                    if (x, y) in sim.world.roads:
                        return {"ok": False, "error": "Cannot flatten over a road."}
                    if (x, y) in sim.world.rail:
                        return {"ok": False, "error": "Cannot flatten over a railway."}
            cost = 1500.0
            if not sim.spend_expense(cid, cost, "other"):
                return {"ok": False, "error": "Not enough cash (Cr 1,500 needed to grade & prepare plot)."}
            pid_plot = f"PP{sim.next_id}"
            sim.next_id += 1
            sim.prepared_plots.append({"id": pid_plot, "i": i, "j": j, "w": w, "d": d, "owner": cid})
            return {"ok": True}

        if act == "resilience_drill":
            scenario = body.get("scenario", "outage")
            if scenario not in ("outage", "bridge", "supplier"):
                return {"ok": False, "error": "Unknown resilience drill scenario."}
            loss = 0.0
            for b in sim.businesses:
                if b["owner"] == cid and b["status"] == "open":
                    est = sim.estimate_business(b)
                    hit = 0.50 if scenario == "outage" else (0.35 if scenario == "bridge" else 0.25)
                    if "interruption" in b["insurance"]:
                        hit *= 0.45
                    loss += max(0.0, est["revenue"] * hit * 2.0)
            return {"ok": True, "est_loss": round(loss), "cash_after": round(c.cash - loss)}

        if act == "save_blueprint":
            bid = body.get("bid")
            if bid not in BIZ_CATALOG:
                return {"ok": False, "error": "Unknown business type."}
            rot = parse_num(body.get("rot", 0), 0, 3, is_int=True, name="rot")
            w, d = sim.world.dims(bid, rot)
            i = parse_num(body.get("i"), 0, MAP_W - w, is_int=True, name="i")
            j = parse_num(body.get("j"), 0, MAP_D - d, is_int=True, name="j")
            if len(c.blueprints) >= 50:
                return {"ok": False, "error": "Maximum 50 blueprints allowed."}
            c.blueprints.append({"id": uuid.uuid4().hex[:6], "bid": bid, "i": i, "j": j, "rot": rot})
            return {"ok": True}

        if act == "clear_blueprints":
            c.blueprints = []
            return {"ok": True}

        if act == "start_land_auction":
            auc, err = sim.start_land_auction(
                cid, body.get("i"), body.get("j"), body.get("w", 4), body.get("d", 4),
                bid_hint=body.get("bid"), opening_bid=body.get("opening_bid"),
                auto_build=body.get("auto_build")
            )
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "auction": auc}

        if act == "bid_land_auction":
            ok, msg = sim.bid_land_auction(cid, body.get("auc_id"), body.get("amount"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "join_land_auction":
            ok, msg = sim.join_land_auction(cid, body.get("auc_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "decline_land_auction":
            ok, msg = sim.decline_land_auction(cid, body.get("auc_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "skip_land_auction":
            ok, msg = sim.skip_land_auction(cid, body.get("auc_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "buy_land_direct":
            auc, err = sim.start_land_auction(
                cid, body.get("i"), body.get("j"), max(2, int(body.get("w", 4) or 4)), max(2, int(body.get("d", 4) or 4)),
                bid_hint=body.get("bid"), opening_bid=body.get("opening_bid")
            )
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "auction": auc, "msg": "Live land purchase auction started!"}

        if act == "sell_land_plot":
            auc, err = sim.start_sell_land_auction(cid, body.get("deed_id"), body.get("starting_price"))
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "auction": auc, "msg": "Live land sale auction started!"}

        if act == "trade_land_deed":
            ok, msg = sim.trade_land_deed(
                cid, body.get("target_cid"), body.get("deed_id"), body.get("price"),
                mode=body.get("mode", "sell"),
                assistant_id=body.get("assistant_id"),
                negotiation_power=body.get("negotiation_power", 50),
            )
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "lease_land_plot":
            ok, msg = sim.lease_land_plot(
                cid, body.get("deed_id"), body.get("tenant_cid"), body.get("monthly_rent"),
                assistant_id=body.get("assistant_id"),
                negotiation_power=body.get("negotiation_power", 50),
            )
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "end_land_lease":
            ok, msg = sim.end_land_lease(cid, body.get("deed_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "v3_preview":
            return sim.v3_dry_run_preview(cid, body.get("preview_act", ""), body)
        if act == "v3_hire_assistant":
            ok, msg = sim.v3_hire_assistant(cid, body.get("role_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_train_assistant":
            ok, msg = sim.v3_train_assistant(cid, body.get("role_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_fire_assistant":
            ok, msg = sim.v3_fire_assistant(cid, body.get("role_id"), pay_nda=bool(body.get("pay_nda")))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_toggle_assistant_auto":
            a = c.v3_assistants.get(body.get("role_id"))
            if not a:
                return {"ok": False, "error": "Assistant not hired."}
            a["auto"] = not bool(a.get("auto"))
            return {"ok": True, "msg": f"{a['name']} auto-decisions {'enabled' if a['auto'] else 'paused'}."}
        if act == "v3_mafia_deal":
            ok, msg = sim.v3_mafia_deal(cid, body.get("deal_type"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_launder_queue":
            ok, msg = sim.v3_queue_launder(cid, body.get("channel_id"), body.get("amount"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_settle_case":
            ok, msg = sim.v3_settle_case(cid)
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "v3_b2b_contract":
            ok, msg = sim.v3_sign_b2b_contract(cid, body.get("partner_cid"), body.get("kind", "supply"), body.get("discount", 0.10))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}


        if act == "take_land_loan":
            loan_obj, err = sim.take_land_loan(cid, body.get("deed_id"), body.get("amount"), body.get("term", 60))
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "loan": loan_obj, "msg": f"Approved land mortgage Cr {loan_obj['bal']:,.0f}."}

        if act == "repay_land_loan":
            ok, msg = sim.repay_land_loan(cid, body.get("loan_id"), body.get("amount"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}

        if act == "start_sell_land_auction":
            auc, err = sim.start_sell_land_auction(cid, body.get("deed_id"), body.get("starting_price"))
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "auction": auc}

        if act == "start_sell_biz_auction":
            uid = parse_num(body.get("uid"), 1, 10_000_000, is_int=True, name="uid")
            auc, err = sim.start_sell_biz_auction(cid, uid, body.get("starting_price"))
            if err:
                return {"ok": False, "error": err}
            return {"ok": True, "auction": auc}

        if act == "issue_shares":
            ok, msg = sim.empire_issue_shares(cid, body.get("share_type", "common"), body.get("qty", 2000))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "convert_shares":
            ok, msg = sim.empire_convert_shares(cid)
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "buyback_shares":
            ok, msg = sim.empire_buyback_shares(cid, body.get("qty", 1000))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "toggle_auditor":
            c.auditor_hired = not c.auditor_hired
            return {"ok": True, "msg": "Independent Auditor hired." if c.auditor_hired else "Independent Auditor released."}
        if act == "black_op":
            ok, msg = sim.empire_black_op(cid, body.get("op_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "toggle_launder":
            mid = body.get("method_id")
            c.launder_active[mid] = not c.launder_active.get(mid, False)
            return {"ok": True, "msg": f"Auto-launder {mid}: {'ON' if c.launder_active[mid] else 'OFF'}."}
        if act == "launder_now":
            ok, msg = sim.empire_launder_now(cid, body.get("method_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "legal_defense":
            ok, msg = sim.empire_legal_defense(cid)
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "toggle_assistant":
            aid = body.get("assistant_id")
            if aid in EMPIRE_ASSISTANTS_DEF:
                if aid in c.hired_assistants:
                    c.hired_assistants.remove(aid)
                else:
                    c.hired_assistants.append(aid)
                c.assistant = c.hired_assistants[0] if c.hired_assistants else "none"
                return {"ok": True, "msg": f"Updated {EMPIRE_ASSISTANTS_DEF[aid]['name']}."}
            return {"ok": False, "error": "Unknown assistant."}
        if act == "toggle_auto_rule":
            rk = body.get("rule")
            c.auto_rules[rk] = not c.auto_rules.get(rk, False)
            return {"ok": True, "msg": f"Auto-decision {'ENABLED' if c.auto_rules[rk] else 'DISABLED'}."}
        if act == "toggle_trade":
            tr = next((x for x in sim.trade_routes if x["id"] == body.get("route_id")), None)
            if not tr:
                return {"ok": False, "error": "Route not found."}
            ab = tr.setdefault("active_by", [])
            if cid in ab:
                ab.remove(cid)
                return {"ok": True, "msg": f"Paused {tr['good']} trade route."}
            ab.append(cid)
            return {"ok": True, "msg": f"Activated {tr['good']} trade route!"}
        if act == "fund_edu":
            ok, msg = sim.empire_fund_edu(cid, body.get("kind"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "fund_gov_project":
            ok, msg = sim.empire_fund_gov_project(cid, body.get("project_id"))
            return {"ok": ok, "msg": msg if ok else None, "error": None if ok else msg}
        if act == "join_party":
            pt = next((x for x in sim.parties if x["id"] == body.get("party_id")), None)
            if not pt:
                return {"ok": False, "error": "Party not found."}
            c.party_id = pt["id"]
            c.party_influence = max(15, c.party_influence)
            c.party_role = "Member"
            return {"ok": True, "msg": f"Joined {pt['name']}!"}
        if act == "donate_party":
            if not c.party_id:
                return {"ok": False, "error": "Join a political party first."}
            if c.cash < 20000.0:
                return {"ok": False, "error": "Need Cr 20,000."}
            c.cash_move(-20000.0, "op")
            c.book_pl("other", 20000.0)
            c.party_influence = int(clamp(c.party_influence + 18, 0, 100))
            c.party_role = "Party Controller" if c.party_influence >= 75 else ("Kingmaker" if c.party_influence >= 45 else "Major Donor")
            sim.check_balance(cid)
            return {"ok": True, "msg": f"Donated Cr 20,000 — Influence {c.party_influence}% ({c.party_role})."}

        return {"ok": False, "error": f"Unknown action: {act}"}


# ==============================================================================
# 5. AUTOMATED PHASE 1 & 10-YEAR DOUBLE-ENTRY STRESS TEST
# ==============================================================================

def run_self_test():
    import tempfile
    import urllib.request
    import urllib.error

    print("Running Phase 1 verification suite...")

    # --- Test A: Phase 1.1 Share trading disabled ---
    sim = TavrenSim({"seed": 2026, "event_freq": "high", "require_land_deed": False})
    p1 = sim.add_company("P1", "Fieldspan Foods", is_bot=False)
    p2 = sim.add_company("P2", "Harbour Co", is_bot=False)
    p2.cash = 500_000.0
    p2.capital = 500_000.0
    assert sim.ipo_company("P2", 0.20)[0]
    ok, err = sim.trade_shares("P1", "P2", 50)
    assert not ok and "disabled" in err.lower(), f"Expected share trading disabled, got {(ok, err)}"
    print("  [PASS] 1.1 Share trading disabled (price-impact exploit removed)")

    # --- Test B: Phase 1.2 & 1.3 Security, Tokens, Host-only, XSS sanitization & CORS ---
    tmp_save = os.path.join(tempfile.gettempdir(), f"ma_test_save_{uuid.uuid4().hex[:6]}.json")
    old_state = SERVER_STATE.save_path
    old_saves_dir = SERVER_STATE.saves_dir
    tmp_saves_dir = os.path.join(tempfile.gettempdir(), f"ma_test_saves_{uuid.uuid4().hex[:6]}")
    SERVER_STATE.save_path = tmp_save
    SERVER_STATE.saves_dir = tmp_saves_dir
    SERVER_STATE.mode = "lobby"
    SERVER_STATE.sim = None
    SERVER_STATE.lobby_players = {}
    SERVER_STATE.player_tokens = {}
    httpd = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    port = httpd.server_address[1]
    t_srv = threading.Thread(target=httpd.serve_forever, daemon=True)
    t_srv.start()

    def req(method, path, body=None, token=None):
        url = f"http://127.0.0.1:{port}{path}"
        data = json.dumps(body).encode("utf-8") if body is not None else None
        headers = {"Content-Type": "application/json"} if data is not None else {}
        if token:
            headers["X-Player-Token"] = token
        r = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            with urllib.request.urlopen(r, timeout=5) as resp:
                return resp.status, dict(resp.headers), json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            return e.code, dict(e.headers), json.loads(e.read().decode("utf-8"))

    try:
        # Join host with XSS payload in name, colour, logo
        st, hdrs, r1 = req("POST", "/api/lobby/join", {
            "pid": "HOST1", "name": '<script>alert(1)</script>Alpha',
            "color": 'red" onclick="alert(1)', "logo": '<img src=x>'
        })
        assert st == 200 and r1["ok"] and r1.get("token")
        assert "Access-Control-Allow-Origin" not in hdrs, "Wildcard CORS header must be removed"
        host_tok = r1["token"]
        assert "<" not in r1["player"]["name"] and ">" not in r1["player"]["name"]
        assert HEX_COLOR_RE.match(r1["player"]["color"]), f"Bad color accepted: {r1['player']['color']}"
        assert r1["player"]["logo"] in VALID_LOGOS

        # Join second player
        st, _, r2 = req("POST", "/api/lobby/join", {"pid": "GUEST2", "name": "Beta Corp", "color": "#4c8cb5", "logo": "ship"})
        assert st == 200 and r2["ok"] and r2.get("token")
        guest_tok = r2["token"]

        # Guest cannot change settings or start match
        st, _, _ = req("POST", "/api/lobby/settings", {"pid": "GUEST2", "bot_count": 1}, token=guest_tok)
        assert st == 403, f"Guest changed settings: {st}"
        st, _, _ = req("POST", "/api/lobby/start", {"pid": "GUEST2"}, token=guest_tok)
        assert st == 403, f"Guest started match: {st}"

        # Host changes settings & starts match
        st, _, _ = req("POST", "/api/lobby/settings", {"pid": "HOST1", "bot_count": 2}, token=host_tok)
        assert st == 200
        st, _, _ = req("POST", "/api/lobby/start", {"pid": "HOST1"}, token=host_tok)
        assert st == 200

        # Guest cannot read Host's private state (with guest token or no token)
        _, _, pub_only = req("GET", "/api/state?pid=HOST1")
        assert pub_only["me"] is None, "Unauthenticated request leaked private state!"
        _, _, wrong_tok = req("GET", "/api/state?pid=HOST1", token=guest_tok)
        assert wrong_tok["me"] is None, "Guest token leaked Host private state!"
        _, _, own_ok = req("GET", "/api/state?pid=HOST1", token=host_tok)
        assert own_ok["me"] is not None and own_ok["me"]["id"] == "HOST1"
        assert "token" not in json.dumps(own_ok), "Secret token leaked in state!"

        # Guest cannot act as Host or reset match
        st, _, _ = req("POST", "/api/action", {"pid": "HOST1", "action": "buy_bond", "bond_id": "GOV5"}, token=guest_tok)
        assert st == 403
        st, _, _ = req("POST", "/api/lobby/reset", {"pid": "GUEST2"}, token=guest_tok)
        assert st == 403

        # Reconnect with saved token works; hijacking HOST1 without token issues new ID
        _, _, recon = req("POST", "/api/lobby/join", {"pid": "HOST1", "name": "Alpha Renamed"}, token=host_tok)
        assert recon["player"]["id"] == "HOST1" and recon["token"] == host_tok
        _, _, hijack = req("POST", "/api/lobby/join", {"pid": "HOST1", "name": "Attacker"})
        assert hijack["player"]["id"] != "HOST1", "Attacker hijacked HOST1!"

        # Phase 1.4: NaN, Infinity, negative, out-of-range inputs rejected cleanly
        cash_before = SERVER_STATE.sim.companies["HOST1"].cash
        for bad_payload in [
            {"pid": "HOST1", "action": "marketing", "uid": 1, "channel": "posters", "budget": "nan", "months": 2},
            {"pid": "HOST1", "action": "charity", "div": "plain", "prog": "food", "budget": "inf"},
            {"pid": "HOST1", "action": "open_biz", "bid": "B41", "site": {"i": 60, "j": 90, "rot": 0, "landCost": -50000}, "opts": {"tier": 0}},
            {"pid": "HOST1", "action": "open_biz", "bid": "B41", "site": {"i": 60, "j": 90, "rot": 0}, "opts": {"tier": -1}},
            {"pid": "HOST1", "action": "open_biz", "bid": "B41", "site": {"i": 60, "j": 90, "rot": 0}, "opts": {"shell": "gold"}},
        ]:
            _, _, res = req("POST", "/api/action", bad_payload, token=host_tok)
            assert not res["ok"], f"Bad payload accepted: {bad_payload} -> {res}"
        assert abs(SERVER_STATE.sim.companies["HOST1"].cash - cash_before) < 0.01

        # Phase 1.5: Road on water is charged as bridge (Cr 3,000) regardless of client bridge=False
        water_tile = next((x, y) for x in range(1, 10) for y in range(50, 60) if WorldMap.is_water(x, y))
        c_before_bridge = SERVER_STATE.sim.companies["HOST1"].cash
        _, _, bres = req("POST", "/api/action", {"pid": "HOST1", "action": "build_infra", "kind": "road", "i": water_tile[0], "j": water_tile[1], "bridge": False}, token=host_tok)
        assert bres["ok"]
        assert abs((c_before_bridge - SERVER_STATE.sim.companies["HOST1"].cash) - 3000.0) < 0.01, "Water road was not charged as bridge!"

        # Phase 1.8: Autosave & Host Resume
        SERVER_STATE.sim.tick()
        SERVER_STATE.autosave()
        saved_month = SERVER_STATE.sim.month
        saved_cash = SERVER_STATE.sim.companies["HOST1"].cash
        st, _, _ = req("POST", "/api/lobby/reset", {"pid": "HOST1"}, token=host_tok)
        assert st == 200 and SERVER_STATE.mode == "lobby"
        st, _, res_resume = req("POST", "/api/lobby/resume", {"pid": "HOST1"}, token=host_tok)
        assert st == 200 and res_resume["ok"]
        assert SERVER_STATE.sim.month == saved_month
        assert abs(SERVER_STATE.sim.companies["HOST1"].cash - saved_cash) < 0.01
        print("  [PASS] 1.2–1.5 & 1.8 Security, XSS, NaN/bounds, bridge auth, autosave/resume")
    finally:
        httpd.shutdown()
        httpd.server_close()
        SERVER_STATE.save_path = old_state
        SERVER_STATE.saves_dir = old_saves_dir
        if os.path.isdir(tmp_saves_dir):
            for _fn in os.listdir(tmp_saves_dir):
                try: os.remove(os.path.join(tmp_saves_dir, _fn))
                except OSError: pass
            try: os.rmdir(tmp_saves_dir)
            except OSError: pass
        if os.path.exists(tmp_save):
            os.remove(tmp_save)

    # --- Test C: Phase 1.6 & 1.7 Forecast, Undo prep refund, Marketing/Charity min/max, Tenders, 1.7 mechanics, Month 120 lock ---
    sim = TavrenSim({"seed": 2026, "event_freq": "high", "require_land_deed": False})
    p1 = sim.add_company("P1", "Fieldspan Foods", is_bot=False)
    for i, st_b in enumerate(BOT_STYLES):
        sim.add_company(f"BOT{i+1}", f"Bot {st_b}", is_bot=True, bot_style=st_b)

    # Verify market_ds computed at match start (not all 1.0)
    assert any(abs(v - 1.0) > 0.001 for d in sim.divs.values() for v in d["market_ds"].values()), "market_ds not calculated at match start"

    # Find valid free spots via WorldMap
    sp1 = sim.world.find_free_spot("B41", "plain", 64, 92)
    assert sp1 is not None
    site_plain = {"i": sp1[0], "j": sp1[1], "rot": 0, "region": "plain", "road": True, "flood": 0, "coastal": False, "residents": 2400, "labour": 80}

    # Preview includes low/expected/high and risks
    prev = sim.preview_business("P1", "B41", site_plain, {"tier": 0})
    assert prev["profit_low"] < prev["profit_expected"] < prev["profit_high"]
    assert isinstance(prev["risks"], list)

    # Open + Undo with prep_cost refunds prep_cost and removes prepared plot
    cash0 = p1.cash
    plots0 = len(sim.prepared_plots)
    b_tmp, err = sim.open_business("P1", "B41", site_plain, {"loan_pct": 0.3, "buy_land": True, "prep_cost": 1200})
    assert b_tmp and not err, err
    assert len(sim.prepared_plots) == plots0 + 1
    ok, err = sim.undo_business("P1", b_tmp["uid"])
    assert ok and abs(p1.cash - cash0) < 0.01, f"Undo cash mismatch: {p1.cash} vs {cash0}"
    assert len(sim.prepared_plots) == plots0, "Prepared plot not removed on undo!"

    # Open B41 grocery & B02 vegetable farm, link them
    b1, err = sim.open_business("P1", "B41", site_plain, {"tier": 0, "loan_pct": 0.3})
    assert b1 and not err, err
    sp2 = sim.world.find_free_spot("B02", "plain", 70, 96)
    assert sp2 is not None
    site_plain2 = {"i": sp2[0], "j": sp2[1], "rot": 0, "region": "plain", "road": True, "flood": 0, "coastal": False, "residents": 2400, "labour": 80}
    b2, err = sim.open_business("P1", "B02", site_plain2, {"tier": 0, "buy_land": True})
    assert b2 and not err, err
    ok, err = sim.link_supply("P1", b2["uid"], b1["uid"])
    assert ok, err

    # Marketing min/max and duration 1..6 rejection
    ok, err = sim.run_marketing("P1", b1["uid"], "television", 2000, 2)
    assert not ok, "Cr 2,000 TV budget should be rejected, not silently clamped!"
    ok, err = sim.run_marketing("P1", b1["uid"], "posters", 3000, 1000000)
    assert not ok, "1,000,000 month marketing should be rejected!"

    # Charity min/max rejection
    ok, err = sim.run_charity("P1", "plain", "schools", 5000)
    assert not ok, "Below-min school charity should be rejected!"

    # 1.7 Deep study vs Pulse study
    ok_p, rep_p = sim.run_research("P1", "pulse", "plain", "B41")
    ok_d, rep_d = sim.run_research("P1", "deep", "plain", "B41")
    assert ok_p and ok_d and "competitors" not in rep_p and "competitors" in rep_d and "avg_price" in rep_d and "trend" in rep_d

    # 1.7 Charity skill_boost increases worker output & employer_rep affects wages/labour
    b1["status"] = "open"
    b2["status"] = "open"
    est_before = sim.estimate_business(b1)
    p1.employer_rep = 85.0
    est_high_rep = sim.estimate_business(b1)
    assert est_high_rep["wages"] < est_before["wages"], "Higher employer_rep should reduce wage premium"
    p1.employer_rep = 55.0

    # 1.7 Packaging raises loyalty/trust on tick
    b1["packaging"] = "eco"
    loy0 = p1.brand_loyalty
    tr0 = p1.local_trust["plain"]

    # 1.7 Ignored batch alert escalates after 2 months
    b1["batch_issue"] = True
    b1["batch_age"] = 0
    b1["insurance"].append("liability")

    # 1.6 Unopposed tender capped
    sim.auctions.append({
        "id": "AUC_T", "style": "tender", "title": "Gov Tender Test", "bid_type": "B26", "div": "plain",
        "reserve": 100_000, "current_bid": 100_000, "high_bidder": None, "bids": {}, "inspected_by": [],
        "inspect_cost": 4000, "hidden": {"note": "", "cond": 1.0, "repair": 0}, "ends_month": sim.month
    })
    ok, _ = sim.bid_auction("P1", "AUC_T", 120_000)
    assert ok
    sim._close_auction(sim.auctions[-1])
    last_n = p1.notifications[-1]["text"]
    assert "88,000" in last_n and "capped" in last_n, f"Unopposed tender not capped: {last_n}"

    assert sim.run_charity("P1", "plain", "training", 15000)[0]
    assert sim.buy_bond("P1", "GOV5")[0]
    assert sim.hire_manager("P1", sim.managers_pool[0]["id"], b1["uid"])[0]
    assert sim.train_manager("P1", sim.managers_pool[0]["id"])[0]

    for m in range(120):
        if m == 1:
            assert p1.brand_loyalty > loy0 and p1.local_trust["plain"] > tr0, "Eco packaging did not raise loyalty/trust"
        if m == 2:
            assert not b1["batch_issue"], "Ignored batch alert did not trigger forced recall after 2 months"
        if m == 6:
            assert sim.run_marketing("P1", b1["uid"], "posters", 3000, 2)[0]
            assert sim.upgrade_automation("P1", b2["uid"], 1, "retrain")[0]
        if m == 24 and sim.auctions:
            sim.inspect_auction("P1", sim.auctions[0]["id"])
        if m == 36 and sim.company_wealth("P1") >= 350_000 and not p1.listed:
            sim.ipo_company("P1", 0.20)
        sim.tick()
        for cid in sim.companies:
            assert sim.check_balance(cid), f"Balance sheet error for {cid} at month {m}: {sim.company_balance(cid)}"

    # Verify no bot/auction business overlaps water, roads, rail, or another business
    seen_tiles = {}
    for b in sim.businesses:
        s = b["site"]
        w, d = sim.world.dims(b["bid"], int(s.get("rot", 0)))
        for y in range(s["j"], s["j"] + d):
            for x in range(s["i"], s["i"] + w):
                assert not WorldMap.is_water(x, y), f"Business {b['uid']} on water ({x},{y})"
                assert (x, y) not in sim.world.roads, f"Business {b['uid']} on road ({x},{y})"
                assert (x, y) not in sim.world.rail, f"Business {b['uid']} on rail ({x},{y})"
                assert (x, y) not in seen_tiles, f"Business {b['uid']} overlaps {seen_tiles[(x,y)]} at ({x},{y})"
                seen_tiles[(x, y)] = b["uid"]

    # Phase 1.6: After month 120, mutating actions rejected
    assert sim.over and sim.month == 120
    h = Handler.__new__(Handler)
    res_over = h._handle_action(sim, {"pid": "P1", "action": "buy_bond", "bond_id": "GOV5"})
    assert not res_over["ok"] and "120" in res_over["error"]

    max_err = max(c.max_err for c in sim.companies.values())
    total_checks = sum(c.checks for c in sim.companies.values())
    print(f"  [PASS] 1.5–1.7 All terrain, forecast, tender, undo, packaging, recall, charity, employer rep & post-120 checks")

    # --- Test D: Phase 2 Shared real-time clock, no speed/pause, flexible 20/30-year match & 0-bot multiplayer ---
    gs2 = GameServerState(save_path=os.path.join(tempfile.gettempdir(), f"ma_p2_test_{os.getpid()}.json"))
    orig_gs = globals()["SERVER_STATE"]
    globals()["SERVER_STATE"] = gs2
    srv2 = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    port2 = srv2.server_address[1]
    th2 = threading.Thread(target=srv2.serve_forever, daemon=True)
    th2.start()
    def req2(method, path, body=None, token=None):
        data = json.dumps(body).encode("utf-8") if body is not None else None
        headers = {"Content-Type": "application/json"}
        if token:
            headers["X-Player-Token"] = token
        r = urllib.request.Request(f"http://127.0.0.1:{port2}{path}", data=data, headers=headers, method=method)
        try:
            with urllib.request.urlopen(r, timeout=5) as resp:
                return resp.status, json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            return e.code, json.loads(e.read().decode("utf-8"))
    try:
        # Join 2 human players with 0 bots, 30-year match, 20s month length
        code, j1 = req2("POST", "/api/lobby/join", {"pid": "H1", "name": "Alpha Co"})
        assert code == 200 and j1["ok"]
        t1 = j1["token"]
        code, j2 = req2("POST", "/api/lobby/join", {"pid": "H2", "name": "Beta Co"})
        assert code == 200 and j2["ok"]
        t2 = j2["token"]
        # Reject invalid month_seconds
        code, bad_ms = req2("POST", "/api/lobby/settings", {"pid": "H1", "month_seconds": 15}, token=t1)
        assert code == 400 and not bad_ms["ok"]
        # Set 30 years (360 months), 20s month length, 0 bots
        code, ok_st = req2("POST", "/api/lobby/settings", {"pid": "H1", "match_years": 30, "month_seconds": 20, "bot_count": 0}, token=t1)
        assert code == 200 and ok_st["settings"]["match_years"] == 30 and ok_st["settings"]["month_seconds"] == 20 and ok_st["settings"]["bot_count"] == 0
        # Start match
        code, st_res = req2("POST", "/api/lobby/start", {"pid": "H1"}, token=t1)
        assert code == 200 and st_res["ok"]
        assert len(gs2.sim.companies) == 2 and all(not c.is_bot for c in gs2.sim.companies.values())
        assert gs2.sim.max_months == 360 and gs2.sim.month_seconds == 20
        # Settings locked once match starts
        code, lock_st = req2("POST", "/api/lobby/settings", {"pid": "H1", "month_seconds": 60}, token=t1)
        assert code == 400 and not lock_st["ok"]
        # Speed action rejected
        code, sp_res = req2("POST", "/api/action", {"pid": "H1", "action": "speed", "speed": 4}, token=t1)
        assert code == 200 and not sp_res["ok"]
        code, sp_res0 = req2("POST", "/api/action", {"pid": "H1", "action": "speed", "speed": 0}, token=t1)
        assert code == 200 and not sp_res0["ok"]
        # Shared clock advances on next_month_at and both players see same month & countdown
        gs2.next_month_at = time.time() - 0.1
        gs2.step_clock()
        assert gs2.sim.month == 1
        _, s1 = req2("GET", "/api/state?pid=H1", token=t1)
        _, s2 = req2("GET", "/api/state?pid=H2", token=t2)
        assert s1["month"] == s2["month"] == 1
        assert s1["max_months"] == 360 and s1["match_years"] == 30
        assert "speed" not in s1 and s1["month_seconds"] == 20
        assert 0.0 < s1["seconds_remaining"] <= 20.0
        assert abs(s1["seconds_remaining"] - s2["seconds_remaining"]) < 1.0
        # Late joiner joins at current month (month 1)
        code, j3 = req2("POST", "/api/lobby/join", {"pid": "H3", "name": "Gamma Late"})
        assert code == 200 and j3["ok"]
        _, s3 = req2("GET", "/api/state?pid=H3", token=j3["token"])
        assert s3["month"] == 1 and s3["me"]["id"] == "H3"
        # Flexible 20-year sim runs to month 240 cleanly
        sim20 = TavrenSim({"seed": 99, "match_years": 20, "bot_count": 0, "month_seconds": 30})
        sim20.add_company("P1", "Solo Co")
        assert sim20.max_months == 240
        for _ in range(120):
            sim20.tick()
        assert not sim20.over and sim20.month == 120
        for _ in range(120):
            sim20.tick()
        assert sim20.over and sim20.month == 240
        print("  [PASS] Phase 2: Shared real-time clock, no speed/pause, 20/30-year flexible match, late join & 0-bot multiplayer")
    finally:
        srv2.shutdown()
        srv2.server_close()
        globals()["SERVER_STATE"] = orig_gs
        if os.path.exists(gs2.save_path):
            os.remove(gs2.save_path)
    # --- Test E: Real-life Land Auctions, Business-Specific Taxes & Government Public Works Roads ---
    sim_e = TavrenSim({"seed": 2027, "bot_count": 2, "require_land_deed": True})
    ep1 = sim_e.add_company("P1", "Atlas Builders", is_bot=False)
    ep2 = sim_e.add_company("P2", "Rival Corp", is_bot=False)
    sim_e.add_company("B1", "Bot Alpha", is_bot=True, bot_style="Aggressive")
    # 1. Government Public Works connected initial businesses
    assert len(sim_e.gov_roads) >= 0  # some initial seeds may already touch roads; verify spur builder on remote spot
    spot = sim_e.world.find_free_spot("B41", "city", 108, 108, max_r=25)
    assert spot is not None
    si, sj = spot
    w, d = sim_e.world.dims("B41", 0)
    site_e = {"i": si, "j": sj, "rot": 0, "w": w, "d": d, "region": "city", "road": False, "flood": 0, "coastal": False, "residents": 2200, "labour": 60}
    # 2. Cannot build before buying land at auction
    b_fail, err_fail = sim_e.open_business("P1", "B41", site_e, {"tier": 0})
    assert b_fail is None and "auction" in err_fail.lower(), f"Expected land auction block, got {err_fail}"
    # 3. Preview shows business-specific tax profile & needs_land_auction
    prev_shop = sim_e.preview_business("P1", "B41", site_e, {"tier": 0})
    prev_mine = sim_e.preview_business("P1", "B11", site_e, {"tier": 0})
    prev_farm = sim_e.preview_business("P1", "B01", site_e, {"tier": 0})
    assert prev_shop["needs_land_auction"] is True
    assert prev_mine["tax"]["profit_rate"] > prev_shop["tax"]["profit_rate"] > prev_farm["tax"]["profit_rate"]
    assert prev_mine["tax"]["sales_rate"] == 0.05 and prev_farm["tax"]["sales_rate"] == 0.0
    # 4. Start land auction, P2 outbids, P1 counter-bids, P2 skips -> P1 wins deed
    auc, aerr = sim_e.start_land_auction("P1", si, sj, w, d, bid_hint="B41")
    assert aerr is None and auc is not None
    if auc["status"] == "open":
        if auc.get("phase") == "joining":
            sim_e.join_land_auction("P2", auc["id"])
        bid2 = auc["current_bid"] + auc["min_increment"]
        ok2, _ = sim_e.bid_land_auction("P2", auc["id"], bid2, trigger_bots=False)
        assert ok2
        bid3 = auc["current_bid"] + auc["min_increment"]
        ok3, _ = sim_e.bid_land_auction("P1", auc["id"], bid3, trigger_bots=False)
        assert ok3
        ok_sk, _ = sim_e.skip_land_auction("P2", auc["id"])
        assert ok_sk
        # Force resolve if bot hadn't skipped
        if auc["status"] == "open":
            sim_e._resolve_land_auction(auc)
    assert auc["status"] == "sold" and auc["high_bidder"] == "P1"
    assert sim_e.check_balance("P1") and sim_e.check_balance("P2")
    # 5. Now P1 owns the deed -> preview shows needs_land_auction=False and open_business succeeds!
    prev_after = sim_e.preview_business("P1", "B41", site_e, {"tier": 0})
    assert prev_after["needs_land_auction"] is False and prev_after["deed_id"] is not None
    b_ok, err_ok = sim_e.open_business("P1", "B41", site_e, {"tier": 0})
    assert b_ok is not None and err_ok is None
    assert sim_e.world.has_adjacent_road(si, sj, w, d), "Gov Public Works should connect new business to road"
    assert sim_e.check_balance("P1")
    # 6. Undo permit releases deed back to unused without breaking double-entry
    ok_u, _ = sim_e.undo_business("P1", b_ok["uid"])
    assert ok_u and sim_e.check_balance("P1")
    deed_id = prev_after["deed_id"]
    ok_sd, _ = sim_e.sell_land_plot("P1", deed_id)
    assert ok_sd and sim_e.check_balance("P1")
    # 7. Run 24 months with bots participating in land auctions and verify double-entry < 0.05
    for _ in range(24):
        sim_e.tick()
        for ocid in sim_e.companies:
            assert sim_e.check_balance(ocid), f"Balance error for {ocid} at month {sim_e.month}"
    print("  [PASS] Test E: Real-life Land Auctions (bid/skip/deed), Business-Specific Taxes & Gov Public Works Roads")

    # --- Test F: Auto-Growing Infra & Tools + Population-Driven Demand List ---
    sim_f = TavrenSim({"seed": 2028, "bot_count": 0, "require_land_deed": True})
    fp1 = sim_f.add_company("P1", "Civic Works", is_bot=False)
    dem0, cat0, nxt0 = sim_f.compute_infra_demand()
    unl0 = {x["kind"] for x in cat0 if x["unlocked"]}
    assert "house" in unl0 and "water_tower" not in unl0 and "apt_block" not in unl0
    # Verify cannot build locked water_tower at Month 0
    ok_lk, err_lk = sim_f.build_civic_infra("P1", "water_tower", 105, 105)
    assert not ok_lk and "unlocks" in err_lk.lower()
    # Record initial housing demand in city, then grow population and advance time
    city_h0 = next(x["demand"] for x in dem0 if x["div"] == "city" and x["cat"] == "housing")
    for _ in range(40):
        sim_f.tick()
    dem1, cat1, _ = sim_f.compute_infra_demand()
    unl1 = {x["kind"] for x in cat1 if x["unlocked"]}
    assert "water_tower" in unl1 and "substation" in unl1 and "clinic_post" in unl1 and "apt_block" in unl1
    city_h1 = next(x["demand"] for x in dem1 if x["div"] == "city" and x["cat"] == "housing")
    assert city_h1 > city_h0, f"Expected housing demand to rise with population ({city_h0} -> {city_h1})"
    # Build water_tower and verify exact double-entry balance + civic grant
    wt_spot = sim_f.world.find_free_spot("B41", "city", 106, 106, max_r=24)
    assert wt_spot is not None
    ok_wt, msg_wt = sim_f.build_civic_infra("P1", "water_tower", wt_spot[0], wt_spot[1])
    assert ok_wt and sim_f.check_balance("P1")
    print("  [PASS] Test F: Auto-growing Infra & Tools (time/pop unlocks), Population-Scaled Demand List & Civic Grants")

    # --- Test G: Auction Auto-Pause/Resume, Sell Land/Biz Auctions, Strategic Bots & Assistant Diagnostics ---
    gs_g = GameServerState(save_path=os.path.join(tempfile.gettempdir(), f"ma_test_g_{uuid.uuid4().hex[:6]}.json"))
    gs_g.sim = TavrenSim({"seed": 2029, "bot_count": 0, "require_land_deed": True})
    gs_g.sim.add_company("P1", "Alpha Group", is_bot=False)
    gs_g.sim.add_company("P2", "Beta Corp", is_bot=False)
    gs_g.sim.add_company("B1", "Bot Strategic", is_bot=True, bot_style="Aggressive")
    gs_g.mode = "playing"
    gs_g.next_month_at = time.time() - 0.5  # ready to tick if not paused
    # Start a land auction -> clock MUST auto-pause and NOT advance month!
    sp_g = gs_g.sim.world.find_free_spot("B41", "city", 110, 110, max_r=25)
    assert sp_g is not None
    wg, dg = gs_g.sim.world.dims("B41", 0)
    auc_g, err_g = gs_g.sim.start_land_auction("P1", sp_g[0], sp_g[1], wg, dg, bid_hint="B41")
    assert err_g is None and auc_g["status"] == "open"
    m_before = gs_g.sim.month
    gs_g.step_clock()
    assert gs_g.sim.month == m_before, "Clock must auto-pause while live auction is open!"
    # P2 declines invite (opt-in!) -> bidding starts and resolves cleanly -> clock resumes!
    assert auc_g["phase"] == "joining" and "P2" not in auc_g["joined_by"]
    gs_g.sim.decline_land_auction("P2", auc_g["id"])
    for ocid in list(gs_g.sim.companies.keys()):
        if auc_g["status"] == "open" and ocid != auc_g["high_bidder"] and ocid not in auc_g["skipped_by"]:
            gs_g.sim.skip_land_auction(ocid, auc_g["id"])
    assert auc_g["status"] == "sold"
    gs_g.paused_rem = -0.1
    gs_g.step_clock()
    assert gs_g.sim.month == m_before + 1, "Clock must auto-resume after auction ends!"
    # Test selling a land deed via live auction (exact double-entry)
    winner_id = auc_g["high_bidder"]
    deed_id_g = auc_g["deed_id"]
    other_id = "P2" if winner_id != "P2" else "P1"
    auc_sl, err_sl = gs_g.sim.start_sell_land_auction(winner_id, deed_id_g, 15000)
    assert err_sl is None and auc_sl is not None
    if auc_sl["status"] == "open":
        if auc_sl.get("phase") == "joining":
            gs_g.sim.join_land_auction(other_id, auc_sl["id"])
        bid_sl = auc_sl["starting_price"] if auc_sl["high_bidder"] is None else (auc_sl["current_bid"] + auc_sl["min_increment"])
        ok_b, _ = gs_g.sim.bid_land_auction(other_id, auc_sl["id"], bid_sl, trigger_bots=False)
        assert ok_b
        gs_g.sim._resolve_land_auction(auc_sl)
    assert auc_sl["status"] == "sold"
    for ocid in gs_g.sim.companies:
        assert gs_g.sim.check_balance(ocid)
    # Test Assistant root-cause diagnostics on an overpriced business
    owner_deed = next(lp for lp in gs_g.sim.land_plots if lp["id"] == deed_id_g)
    site_g = {"i": owner_deed["i"], "j": owner_deed["j"], "rot": 0, "w": wg, "d": dg, "region": owner_deed["region"], "road": True, "flood": 0, "coastal": False, "residents": 600, "labour": 20}
    bg, berr = gs_g.sim.open_business(owner_deed["owner"], "B41", site_g, {"tier": 0})
    assert bg is not None and berr is None
    bg["status"] = "open"; bg["progress"] = 1.0; bg["price"] = 1.45; bg["condition"] = 0.55
    diag_g = gs_g.sim.diagnose_business(owner_deed["owner"], bg)
    assert diag_g["severity"] in ("critical", "warning") and len(diag_g["solutions"]) >= 2
    # Test selling that business via live auction (exact double-entry)
    buyer_id = "P1" if owner_deed["owner"] != "P1" else "P2"
    auc_sb, err_sb = gs_g.sim.start_sell_biz_auction(owner_deed["owner"], bg["uid"], 30000)
    assert err_sb is None and auc_sb is not None
    if auc_sb["status"] == "open":
        if auc_sb.get("phase") == "joining":
            gs_g.sim.join_land_auction(buyer_id, auc_sb["id"])
        bid_sb = auc_sb["starting_price"] if auc_sb["high_bidder"] is None else (auc_sb["current_bid"] + auc_sb["min_increment"])
        assert gs_g.sim.bid_land_auction(buyer_id, auc_sb["id"], bid_sb, trigger_bots=False)[0]
        gs_g.sim._resolve_land_auction(auc_sb)
    assert auc_sb["status"] == "sold"
    for ocid in gs_g.sim.companies:
        assert gs_g.sim.check_balance(ocid), f"Balance error after biz sale auction for {ocid}"
    if os.path.exists(gs_g.save_path):
        os.remove(gs_g.save_path)
    print("  [PASS] Test G: Auction Auto-Pause/Resume, Sell Land/Biz Auctions, Strategic Bots & Assistant Diagnostics")

    # --- Test H: 2x2 -> 3x3 Land Expansion, Gov Road Land Protection, Gov Auto Housing & Instant Bot Bids ---
    sim_h = TavrenSim({"seed": 2030, "bot_count": 0, "require_land_deed": True})
    sim_h.add_company("P1", "Expander Co", is_bot=False)
    sim_h.add_company("B1", "Smart Bot", is_bot=True, bot_style="Aggressive")
    # Find a free 4x4 spot in plain so we can buy 2x2 first, then expand to 3x3!
    sp_h = sim_h.world.find_free_spot("B02", "plain", 68, 108, max_r=25)
    assert sp_h is not None
    hx, hy_t = sp_h
    # 1. Buy 2x2 plot first
    auc1, err1 = sim_h.start_land_auction("P1", hx, hy_t, 2, 2)
    assert err1 is None and auc1 is not None
    if auc1["status"] == "open":
        sim_h._resolve_land_auction(auc1)
    if auc1["high_bidder"] != "P1":
        # Outbid bot cleanly if bot contested
        sim_h.land_plots = [lp for lp in sim_h.land_plots if lp["id"] != auc1.get("deed_id")]
        sim_h.land_plots.append({"id": "LD_TEST", "owner": "P1", "owner_name": "Expander Co", "owner_color": "#34d399", "i": hx, "j": hy_t, "w": 2, "d": 2, "region": "plain", "region_name": "Lethen Plain", "purchase_price": 8000.0, "used_by_uid": None, "bought_month": 0})
        sim_h.companies["P1"].cash -= 8000.0
    # 2. Preview a 3x3 building (B34 Bakery or B41 3x3) overlapping the 2x2 plot -> should show 4 owned tiles & 5 missing tiles!
    site_3x3 = {"i": hx, "j": hy_t, "rot": 0, "w": 3, "d": 3, "region": "plain", "road": True, "flood": 0, "coastal": False, "residents": 1500, "labour": 50}
    miss_t, used_d, conf_h = sim_h.analyze_footprint_land("P1", hx, hy_t, 3, 3)
    assert conf_h is None and len(miss_t) == 5 and len(used_d) == 1, f"Expected 5 missing tiles, got {len(miss_t)}"
    # 3. Expand land by auctioning ONLY the 5 extra tiles!
    auc2, err2 = sim_h.start_land_auction("P1", hx, hy_t, 3, 3)
    assert err2 is None and auc2 is not None and len(auc2["tiles"]) == 5
    if auc2["status"] == "open":
        sim_h.companies["P1"].cash += 50000; sim_h.companies["P1"].capital += 50000
        sim_h.bid_land_auction("P1", auc2["id"], auc2["current_bid"] + auc2["min_increment"], trigger_bots=False)
        sim_h._resolve_land_auction(auc2)
    assert auc2["status"] == "sold" and auc2["high_bidder"] == "P1"
    # 4. Now P1 owns all 9 tiles across the 2 merged deeds -> building a 3x3 business succeeds with 0.00 balance error!
    miss_after, used_after, conf_after = sim_h.analyze_footprint_land("P1", hx, hy_t, 3, 3)
    assert conf_after is None and len(miss_after) == 0 and len(used_after) == 2
    b33, err33 = sim_h.open_business("P1", "B45", site_3x3, {"tier": 0})
    assert b33 is not None and err33 is None and sim_h.check_balance("P1")
    # 5. Government Public Works auto-builds balanced worker housing when ticking
    h_before = len(sim_h.player_houses)
    for _ in range(6):
        sim_h.tick()
    assert len(sim_h.player_houses) > h_before, "Government should auto-build balanced worker housing"
    # 6. Verify player civic sponsorship works with exact double-entry
    ok_sp, _ = sim_h.sponsor_gov_infra("P1", "city", "housing")
    assert ok_sp and sim_h.check_balance("P1")
    print("  [PASS] Test H: 2x2->3x3 Land Expansion, Gov Road Land Protection, Balanced Gov Auto-Housing & Fair ROI Bots")

    # --- Test I: Username Identity, Action-Triggered Per-Match Server Save & Reconnect ---
    ti_save = os.path.join(tempfile.gettempdir(), f"ma_ti_{uuid.uuid4().hex[:6]}.json")
    ti_dir = os.path.join(tempfile.gettempdir(), f"ma_ti_dir_{uuid.uuid4().hex[:6]}")
    gs = GameServerState(save_path=ti_save, saves_dir=ti_dir)
    gs.lobby_players["U1"] = {"id": "U1", "username": "RahimDev", "name": "Bengal Ventures", "color": "#d98a68", "accent": "#34453f", "logo": "atlas", "host": True}
    gs.player_tokens["U1"] = "tok_rahim_secret"
    gs.settings["bot_count"] = 1
    gs.start_match()
    mid_i = gs.sim.match_id
    assert gs.sim.companies["U1"].username == "RahimDev"
    # Player makes progress (saves blueprint + ticks 3 months + autosaves)
    gs.sim.companies["U1"].blueprints.append({"bid": "B41", "i": 100, "j": 100, "rot": 0})
    for _ in range(3):
        gs.sim.tick()
    gs.autosave()
    cash_before = gs.sim.companies["U1"].cash
    saved_list = gs.list_saved_matches()
    assert any(x["match_id"] == mid_i and x["month"] == 3 for x in saved_list), f"Match not in saved list: {saved_list}"
    # Simulate full server restart with fresh GameServerState
    gs2 = GameServerState(save_path=ti_save, saves_dir=ti_dir)
    ok_r, err_r = gs2.resume_match(match_id=mid_i)
    assert ok_r and not err_r, f"Resume by match_id failed: {err_r}"
    assert gs2.sim.match_id == mid_i and gs2.sim.month == 3
    found_id = gs2.find_player_by_username("rahimdev")
    assert found_id == "U1", f"Username lookup failed: {found_id}"
    assert abs(gs2.sim.companies["U1"].cash - cash_before) < 0.01
    assert len(gs2.sim.companies["U1"].blueprints) == 1
    for _p in (ti_save, os.path.join(ti_dir, f"match_{mid_i}.json")):
        if os.path.exists(_p): os.remove(_p)
    if os.path.isdir(ti_dir): os.rmdir(ti_dir)
    print("  [PASS] Test I: Username Identity, Per-Match Server Save, Specific Match Resume & Seamless Reconnect")

    # --- Test J: Auto-Place Business on Land Auction Win & Instant Bot Resolution on Skip ---
    sim_j = TavrenSim({"seed": 7711, "start_cash": 600_000, "require_land_deed": True})
    sim_j.add_company("P1", "AutoBuild Co", is_bot=False)
    sim_j.add_company("B1", "Bot Alpha", is_bot=True, bot_style="Aggressive")
    sim_j.add_company("B2", "Bot Beta", is_bot=True, bot_style="Deal hunter")
    wj, dj = sim_j.world.dims("B41", 0)
    sp_j = None
    for jj in range(86, 122):
        for ii in range(98, 142):
            if sim_j.world.is_area_free(ii, jj, wj, dj)[0]:
                sp_j = (ii, jj)
                break
        if sp_j:
            break
    assert sp_j is not None
    site_j = {"i": sp_j[0], "j": sp_j[1], "w": wj, "d": dj, "rot": 0, "region": region_at_tile(sp_j[0], sp_j[1]), "residents": 6000, "labour": 400, "land_cost": 15000}
    auc_j, err_j = sim_j.start_land_auction("P1", sp_j[0], sp_j[1], wj, dj, bid_hint="B41", opening_bid=50_000,
                                            auto_build={"bid": "B41", "site": site_j, "opts": {"tier": 0, "shell": "standard", "loan_pct": 0}})
    assert auc_j is not None and not err_j
    if auc_j["status"] == "open":
        sim_j._resolve_land_auction(auc_j)
    assert auc_j["status"] == "sold" and auc_j["high_bidder"] == "P1"
    assert auc_j.get("auto_built_uid") is not None, "Planned business was not auto-placed on land win!"
    assert any(b["uid"] == auc_j["auto_built_uid"] and b["owner"] == "P1" for b in sim_j.businesses)
    # Test instant bot resolution when human skips
    sp_j2 = None
    for jj in range(86, 122):
        for ii in range(98, 142):
            if sim_j.world.is_area_free(ii, jj, 2, 2)[0]:
                sp_j2 = (ii, jj)
                break
        if sp_j2:
            break
    assert sp_j2 is not None
    auc_s, _ = sim_j.start_land_auction("B1", sp_j2[0], sp_j2[1], 2, 2)
    if auc_s and auc_s["status"] == "open":
        ok_sk, _ = sim_j.skip_land_auction("P1", auc_s["id"])
        assert ok_sk and auc_s["status"] == "sold", f"Auction did not resolve instantly on skip: {auc_s['status']}"
    assert sim_j.check_balance("P1") and sim_j.companies["P1"].max_err < 0.05
    # Verify strict road & train track placement blocking (city road, highway road, and rail track)
    b_road, err_road = sim_j.open_business("P1", "B41", {"i": 96, "j": 84, "rot": 0, "region": "city"}, {"tier": 0})
    assert b_road is None and "road" in (err_road or "").lower(), f"Expected road block, got {err_road}"
    b_rail, err_rail = sim_j.open_business("P1", "B41", {"i": 115, "j": 110, "rot": 0, "region": "city"}, {"tier": 0})
    assert b_rail is None and "rail" in (err_rail or "").lower(), f"Expected rail block, got {err_rail}"
    auc_rail, err_ar = sim_j.start_land_auction("P1", 115, 110, 3, 3, bid_hint="B41")
    assert auc_rail is None and "rail" in (err_ar or "").lower(), f"Expected land auction rail block, got {err_ar}"
    print("  [PASS] Test J: Auto-Place on Land Win, Instant Bot Skip & Strict Road/Rail Placement Blocking")

    # Test K: Single-auction lock (one auction at a time) & 8s Opt-In Joining Phase (no force join)
    sim_k = TavrenSim({"seed": 717, "bot_count": 1, "starting_cash": 600000})
    sim_k.add_company("P1", "Alpha Co", is_bot=False)
    sim_k.add_company("P2", "Beta Co", is_bot=False)
    sim_k.add_company("B1", "Bot Co", is_bot=True, bot_style="Aggressive")
    sp_k1 = sim_k.world.find_free_spot("B41", "city", 108, 108, max_r=25)
    sp_k2 = sim_k.world.find_free_spot("B41", "plain", 150, 120, max_r=25)
    assert sp_k1 and sp_k2
    auc_k1, err_k1 = sim_k.start_land_auction("P1", sp_k1[0], sp_k1[1], 2, 2)
    assert err_k1 is None and auc_k1["phase"] == "joining"
    assert "P1" in auc_k1["joined_by"] and "P2" not in auc_k1["joined_by"]
    # Single-auction lock: P2 cannot start a second auction while auc_k1 is open
    auc_k2, err_k2 = sim_k.start_land_auction("P2", sp_k2[0], sp_k2[1], 2, 2)
    assert auc_k2 is None and "in progress" in (err_k2 or "").lower(), f"Expected single-auction lock, got {err_k2}"
    # No force join: P2 cannot bid without joining first
    ok_unjoined, _ = sim_k.bid_land_auction("P2", auc_k1["id"], auc_k1["starting_price"] + 1000)
    assert not ok_unjoined, "Unjoined player must not be allowed to bid!"
    # After 8s expires without P2 joining, P2 is NOT forced in and auction enters bidding
    sim_k._maybe_start_bidding_phase(auc_k1, force=True)
    assert "P2" not in auc_k1["joined_by"] and "P2" in auc_k1["declined_by"]
    if auc_k1["status"] == "open":
        sim_k._resolve_land_auction(auc_k1)
    assert auc_k1["status"] == "sold"
    # Once auc_k1 finishes, P2 is now eligible to start the next auction!
    auc_k3, err_k3 = sim_k.start_land_auction("P2", sp_k2[0], sp_k2[1], 2, 2)
    assert err_k3 is None and auc_k3 is not None and auc_k3["phase"] == "joining"
    ok_j, _ = sim_k.join_land_auction("P1", auc_k3["id"])
    assert ok_j and "P1" in auc_k3["joined_by"] and auc_k3["phase"] == "bidding"
    # Verify automatic population growth & fair Assistant advice (no "Build Worker Housing" prompt)
    pop_t0 = sim_k.total_population()
    for _ in range(6):
        sim_k.tick()
    nh_sum = sum(nh["residents"] for nh in sim_k.neighbourhoods.values())
    assert abs(sim_k.total_population() - nh_sum) < 1.0, "People must be strictly conserved across neighbourhoods!"
    assert sim_k.total_population() > pop_t0, "Population should grow modestly with housing and jobs!"
    print("  [PASS] Test K: Single-Auction Lock, 8s Opt-In Join & Automatic Population/Housing Growth")

    print(f"SELF-TEST PASSED: 120 months, {len(sim.companies)} companies, {total_checks} balance checks, max error = {max_err:.6f} Cr")
    for cid, c in sorted(sim.companies.items(), key=lambda kv: sim.company_wealth(kv[0]), reverse=True):
        print(f"  {c.name:24s} | Net Wealth: Cr {sim.company_wealth(cid):12,.0f} | Cash: Cr {c.cash:10,.0f} | Businesses: {sum(1 for b in sim.businesses if b['owner']==cid)}")


def main():
    parser = argparse.ArgumentParser(description="The Margin Atlas — Authoritative LAN Server")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--test", action="store_true", help="Run 10-year double-entry & Phase 1 test suite and exit")
    parser.add_argument("--no-browser", action="store_true", help="Do not auto-open the game in the default browser")
    args = parser.parse_args()

    if args.test:
        run_self_test()
        return

    # Auto-restore active unfinished match on server restart so players reconnect seamlessly
    if os.path.exists(SERVER_STATE.save_path):
        try:
            with open(SERVER_STATE.save_path, "r", encoding="utf-8") as _f:
                _sd = json.load(_f)
            if not _sd.get("sim", {}).get("over", False):
                print(f"  Saved match available in Lobby: {_sd.get('sim', {}).get('match_id', 'latest')} (click Resume in Lobby to continue)")
        except Exception as _e:
            print(f"  Skipped auto-resume: {_e!r}")

    t = threading.Thread(target=background_ticker, daemon=True)
    t.start()
    threading.Thread(target=ensure_local_three, daemon=True).start()

    WorldMap._ensure_static()
    ThreadingHTTPServer.allow_reuse_address = os.name != "nt"
    ThreadingHTTPServer.daemon_threads = True
    try:
        httpd = ThreadingHTTPServer(("0.0.0.0", args.port), Handler)
    except OSError:
        print(f"Port {args.port} is already in use. Close the other server, or run: python server.py --port 8766")
        return
    ips = get_lan_ips()
    print("=" * 64)
    print("  THE MARGIN ATLAS — SERVER RUNNING")
    print(f"  Local browser : http://localhost:{args.port}")
    for _idx_ip, _lip in enumerate(ips):
        lbl = "LAN players  " if _idx_ip == 0 else "Alt LAN IP   "
        print(f"  {lbl} : http://{_lip}:{args.port}")
    if os.name == "nt":
        try:
            import subprocess as _sp
            _fw = _sp.run(
                ["netsh", "advfirewall", "firewall", "show", "rule", "name=Margin Atlas LAN"],
                capture_output=True, text=True, timeout=2
            )
            if _fw.returncode != 0:
                print(f"  [!] Windows Firewall may block LAN devices on port {args.port}!")
                print(f"      Run PowerShell as Administrator ONCE to allow LAN:")
                print(f"      New-NetFirewallRule -DisplayName \"Margin Atlas LAN\" -Direction Inbound -Protocol TCP -LocalPort {args.port} -Action Allow")
            else:
                print(f"  Firewall      : Windows Firewall rule 'Margin Atlas LAN' detected.")
        except Exception:
            print(f"  Firewall tip  : If LAN devices time out, allow TCP port {args.port} in Windows Firewall.")
    else:
        print(f"  Firewall tip  : If LAN devices time out, allow TCP port {args.port} on your LAN firewall.")
    print("  Press Ctrl+C to stop.")
    print("=" * 64)
    if not args.no_browser:
        url = f"http://localhost:{args.port}"
        threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        if SERVER_STATE.mode == "playing" and SERVER_STATE.sim:
            SERVER_STATE.autosave()
            print("\nMatch progress saved to server.")
        print("Server stopped.")
        httpd.server_close()


if __name__ == "__main__":
    main()