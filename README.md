# THE MARGIN ATLAS

**A living-economy business strategy simulation for solo play and local-network multiplayer.**

The Margin Atlas is a browser-based economic strategy game. Players build and operate companies in a shared fictional world, compete for customers and workers, develop supply chains, buy and sell land, manage finance, and respond to a changing economy. Its focus is on running a business inside a connected simulation—not on combat or unrestricted city building.

The project is designed to run from two application files:

- `server.py` — Python game server and authoritative simulation.
- `index.html` — browser interface and 3D world.

---

## Contents

- [Game at a glance](#game-at-a-glance)
- [What the game is about](#what-the-game-is-about)
- [Main features](#main-features)
- [How a match works](#how-a-match-works)
- [Running the game](#running-the-game)
- [Local-network multiplayer](#local-network-multiplayer)
- [Saving and resuming](#saving-and-resuming)
- [Technical overview](#technical-overview)
- [Current limitations and verification notes](#current-limitations-and-verification-notes)

## Game at a glance

| Item | Current implementation |
|---|---|
| Title | The Margin Atlas |
| Genre | Business, finance and economic strategy simulation |
| Modes | Solo and LAN multiplayer |
| World | A shared stylized 3D map covering the Republic of Tavren and the Federation of Solis |
| Regions | 12 named regional divisions |
| Business catalogue | 100 business types across 10 economic sectors |
| Simulation pace | Monthly economic simulation; 30 seconds per month by default |
| Default match length | 10 in-game years |
| AI competitors | Configurable from 0 to 6; 3 by default |
| Starting company cash | Cr 300,000 by default; configurable in the lobby |
| Runtime | Python 3 server plus a modern WebGL-capable browser |
| Python packages | No third-party Python packages required |

## What the game is about

You begin with a company and a limited amount of capital. You choose what kind of business to establish, find an appropriate site, secure the land, and decide how to run the operation. A farm, mine, factory, shop, logistics company, utility provider, or financial business each has different location, staffing, input, equipment, and market requirements.

A business does not automatically become profitable just because it is expensive to build. The simulation estimates customer demand from factors such as regional population, household income, sector spending, location, season, price, product quality, reputation, access, marketing, and competition. Its actual output is separately limited by staff, equipment, automation, available inputs, building condition, and disruptions. This separation is a central design feature: a company can have unused production capacity because demand is weak, or strong demand that it cannot fulfil because its workforce or supply chain is insufficient.

As the match progresses, the world changes. Population and employment evolve, companies compete for customers and workers, seasonal patterns influence demand, and events can disrupt roads, production, labour, energy, or deliveries. Players who manage cash, debt, operations, and long-term investment well can expand their companies and finish with a higher net wealth than their competitors.

## Main features

### 1. A shared 3D economic world

The game map represents 12 regions across two fictional countries:

**Republic of Tavren**
- Morrow Coast
- Ashbarrow Range
- Lethen Plain
- Daven Reach
- Serev Tablelands
- Orrelwood
- Nacre Coast
- Vey Isles

**Federation of Solis**
- Solis Bay
- Caldera Highlands
- Verda Terraces
- Aurelia Reefs

The world includes varied terrain, elevations, water, rivers, coastlines, forests, roads and rail connections. Businesses are represented by 3D structures in the browser. The map is useful for evaluating location, access, nearby population, transport and the physical relationships between businesses.

### 2. 100 business types in 10 sectors

The catalogue contains 100 businesses, grouped into these sectors:

1. Farming and fishing
2. Mining
3. Construction
4. Factories and manufacturing
5. Shops and retail
6. Food and tourism
7. Transport
8. Utilities
9. Health and media
10. Technology and finance

Examples range from farms, fisheries, mines and timber operations to factories, retailers, transport services, utilities, health businesses and financial services. Each catalogue entry has its own business data, including cost, workforce, footprint, site requirements, resource needs, products and strategic choices.

### 3. Site selection, land and construction

- Inspect potential sites and compare regional suitability.
- Preview a business before committing to construction.
- Choose from Small, Medium and Large site tiers.
- Consider road access, local residents, available labour, terrain and transport connections.
- Clear obstacles and prepare or grade land where required.
- Place blueprint plans before committing to a build.
- Probe routes to inspect distance and freight implications.
- Acquire land through the land-auction system; the server's normal match configuration requires a land deed.
- Sell, lease, trade or mortgage eligible land through the available land systems.

### 4. Business operations and management

After opening a business, players manage the factors that determine whether it performs well:

- Selling price and product quality.
- Product packaging, including basic, premium, reusable and lower-impact options where available.
- Staffing, wages, bonuses, benefits and employee morale.
- Equipment and automation levels.
- Inventory, input availability and production capacity.
- Building condition, maintenance, repairs and safety investment.
- Managers and their operational, commercial and people-related skills.
- Marketing campaigns and customer awareness.
- Insurance and exposure to operating risks.

The business interface separates information into areas such as Overview, Money, Operations, Market, People, Growth, Risk, Actions and **Why?**. The Why view is especially useful: it gives plain-language reasons behind an estimate, including demand, competition, staffing and capacity bottlenecks.

### 5. A connected market and competition

Businesses compete for a shared regional market rather than receiving sales simply because they exist. Customer attraction is influenced by price, quality, appeal, access, reputation and marketing. The model also accounts for background independent sellers and competing businesses.

A match can include up to six AI-controlled competitor companies, in addition to human participants. The available bot count, starting capital, difficulty and event frequency can be adjusted in the lobby.

### 6. Supply chains, inventory and trade

Many businesses depend on inputs supplied by other businesses. Players can connect compatible suppliers and buyers through supply links, manage the resulting input flow, and reduce reliance on buying everything from the wider market. Supply relationships can be affected by available stock, capacity, freight, road conditions and events.

The wider simulation also includes B2B contracts and trade routes between the two countries. Freight and access matter: a theoretically good supplier may be less useful when transport is slow, expensive or disrupted.

### 7. Population, housing, labour and local development

The population system tracks residents in named neighbourhoods within the regions. Population changes through natural growth and migration, with housing capacity and local conditions influencing where people can live. Businesses draw workers from local labour pools, so hiring decisions made by competing firms can affect the labour available to others.

Household income mix and spending budgets influence demand. Wages, unemployment, workforce availability, morale and employer reputation affect operating costs and the ability to recruit and retain staff.

Public infrastructure is largely handled by the simulated government. Roads, bridges, housing, water and power facilities, clinics, transit, vocational education and civic green spaces can become available as the world develops. Companies can sponsor or co-fund selected public projects.

### 8. Finance and company performance

The company systems include:

- Cash, capital, retained earnings, net wealth and debt.
- Double-entry bookkeeping and balance checks.
- Profit-and-loss statements and balance-sheet information.
- Monthly financial history and cash-flow information.
- Cash forecasts and an obligations calendar.
- Credit scores, credit lines, business loans and land mortgages.
- Loan repayments and bond holdings.
- IPO/listing and company share-issuance tools.
- Business and land sale processes.

The game uses **net wealth** as the match result measure. Growing revenue alone is not enough if debt, operating losses or poor investments leave the company with weak overall value.

### 9. Auctions, deals and research

The market interface includes land auctions and other auction formats, business sale auctions, company-to-company deal proposals and responses, and land transactions. Market research tools provide regional demand and competitor information. Auctions and some live transactions can temporarily pause the shared simulation clock while participants make their decisions.

### 10. Government, policy and optional shadow-economy systems

The simulation includes public finances, taxes, policy rates, government projects, political parties, elections, policy and law changes, education funding and civic investment. These systems can influence the environment in which companies operate.

There is also an optional higher-risk shadow-economy layer. Its systems include black-market activity, laundering channels, mafia-related deals, police attention and legal responses. These are simulation mechanics with financial and legal risks, not a required path for playing the game.

### 11. Dynamic world events and risk management

Events can change operating conditions rather than serving only as visual announcements. The event catalogue includes floods, droughts, coastal storms, fires, disease outbreaks, labour strikes, cyber attacks, consumer trends, new technology, mineral discoveries, transport links and elections or policy changes.

Depending on the event and location, effects can include road closures, lower output, absenteeism, delivery delays, increased freight or input costs, and changing demand. Insurance options include property, crop and livestock, cargo, business interruption, liability and cyber cover.

### 12. Advisors and diagnostics

The interface includes company assistants and site diagnostics. These tools help identify weak performance, operational bottlenecks, staffing issues, supply problems and other areas that may need attention. They are in-game assistance systems; they should not be confused with an external conversational AI service.

## How a match works

1. **Create or join a company.** Choose a player identity and company presentation in the lobby.
2. **Review the map and economy.** Compare regions, demand, wages, population, land conditions and transport access.
3. **Secure a site.** Plan the footprint, inspect the preview and acquire the required land rights.
4. **Build and open a business.** Choose its tier and available setup options, then allow construction and opening to complete through the simulation.
5. **Run the operation.** Set prices, hire staff, manage stock, improve equipment, maintain the site and market the business.
6. **Connect the company.** Link suppliers, negotiate contracts, research markets and acquire additional sites where appropriate.
7. **Manage risk and finance.** Maintain liquidity, service debt, insure suitable assets and respond to economic and physical events.
8. **Expand and compete.** Build a portfolio, improve company performance and compete with other firms.
9. **Finish the match.** The winner is determined by the highest net wealth at the end of the selected match period.

The default setup is a 10-year match with one simulated month advancing every 30 seconds. Lobby settings expose other match lengths and month durations.

## Running the game

### Requirements

- Python 3.
- A modern browser with WebGL support.
- A local network connection for LAN multiplayer.
- Internet access on the first run unless a compatible `three.module.js` file is already present beside the server. The server attempts to download and cache Three.js locally; the browser also has a CDN-based module import path. Once the module has been cached, the server can serve it to connected LAN devices.

The Python server uses only the Python standard library. You do **not** need to install packages with `pip`.

### 1. Put the two files together

Place `server.py` and `index.html` in the same folder. These are the expected filenames:

```text
The-Margin-Atlas/
├── server.py
└── index.html
```


### 2. Start the server

Open a terminal or Command Prompt in that folder and run:

```bash
python server.py
```

On systems where the Python 3 command is `python3`, use:

```bash
python3 server.py
```

The default port is `8765`. The server prints a local address and the detected LAN address or addresses. It also attempts to open the local game in your default browser.

### 3. Open the game

On the host computer, open:

```text
http://localhost:8765
```

If the browser does not open automatically, enter the address yourself. The lobby displays the LAN URL that other devices on the same network can use.

### Useful server options

Run on a different port:

```bash
python server.py --port 8766
```

Start without automatically opening a browser:

```bash
python server.py --no-browser
```

Run the built-in verification suite:

```bash
python server.py --test
```

The test status and a current issue with the supplied test suite are explained in [Current limitations and verification notes](#current-limitations-and-verification-notes).

## Local-network multiplayer

1. Start `server.py` on the computer hosting the match.
2. Make sure every participant's device is connected to the same trusted Wi-Fi network or LAN.
3. The host shares the LAN address printed by the server or shown in the lobby.
4. Other players open that address in a browser and join the lobby.
5. The host configures the match and starts it.

The Python process on the host is the shared game server. It must remain running while the match is in progress. If another device cannot connect, check the host computer's firewall and allow inbound TCP traffic on the selected port (8765 by default).

This project is intended for a trusted local network. The server listens on all network interfaces so LAN devices can connect; do not expose the game port directly to the public internet without adding appropriate network security.

## Saving and resuming

The server writes persistent match data beside `server.py`:

- `margin_atlas_autosave.json` — the current autosave.
- `margin_atlas_saves/` — the save directory.

The server autosaves game progress and can offer an unfinished match for resumption from the lobby after a restart. Keep these files if you want to preserve the relevant saved progress. Back them up before replacing or editing them.

## Technical overview

### Server

- Python 3 standard library.
- `ThreadingHTTPServer` for the local HTTP service.
- Server-owned simulation state and game actions exposed through HTTP API routes.
- Shared monthly simulation clock.
- Local save and resume support.
- Server-side validation of player actions and financial balance checks.

### Browser client

- A single HTML application containing the interface, game logic and 3D scene setup.
- Three.js 0.160.0 for the 3D world.
- `WebGLRenderer` for browser rendering. This build uses WebGL; it is not a WebGPU renderer.
- The Python server attempts to cache `three.module.js` locally for the host and LAN clients.

### Generated and downloaded files

On first startup, the server may create or download `three.module.js` beside the application files. The autosave JSON and save directory are also generated during play. These are runtime files and should not be mistaken for additional source files needed to edit the game.

## Current limitations and verification notes

This documentation describes the uploaded code as it currently exists. A few details are important when evaluating the build:

- **Cross-company share trading is disabled in the server logic.** The `trade_shares` backend action always returns a disabled response. The code still contains IPO/listing, share-issuance and related UI elements, and some state/interface flags are inconsistent with the backend. Do not treat buying or selling another company's shares as a working feature in this build.
- **The built-in self-test is not currently fully green.** Running `python server.py --test` reaches Test F and stops on an assertion that expects `water_tower` and `apt_block` infrastructure to remain locked at the start. The current simulation initializes all 12 regions, whose combined starting population already exceeds the population unlock thresholds used by those infrastructure items. This appears to be an outdated test expectation relative to the current starting world. Tests printed as passing before that assertion have passed; later tests are not reached by that run.
- **First-run 3D library availability:** the Python server tries to download Three.js 0.160.0 and cache it locally. A fresh setup therefore needs internet access for this download or for the browser's CDN module import. Do not describe a fresh, uncached installation as completely offline.
- **No public matchmaking service is included.** Multiplayer is hosted by one player's computer and is intended for devices on the same local network.

These notes are not a claim that every other feature is bug-free. They identify the specific limitations verified during review of the supplied server and browser files.

---

## Project files

| File | Purpose |
|---|---|
| `server.py` | Local server, simulation engine, game rules, validation and persistence |
| `index.html` | Browser interface, 3D world and player controls |
| `three.module.js` | Downloaded/cached Three.js module (generated at runtime when possible) |
| `margin_atlas_autosave.json` | Current autosaved match (generated during use) |
| `margin_atlas_saves/` | Saved match directory (generated during use) |
