# Multiclass for IngeTrazo

**Many classifications for one IngeTrazo object** — with a live Browser, filterable List exports, embedded Markdown notes, and saved Visualization compositions by hybrid behaviors featuring independent per-Matching section cuts and custom cut-fill colors.

<img width="1344" height="756" alt="mult" src="https://github.com/user-attachments/assets/779b7942-2353-4a6a-96c8-f911fe15dd40" />


The IngeTrazo Browser tracks physical structure and layers keep native visibility. **Multiclass** adds a third, document-scoped reading on top of both: every **group**, **component instance**, **loose solid**, and **loose face** can belong to multiple classification systems at once, without duplicating geometry or layers.

> **Compatibility:** Tested with **IngeTrazo 0.6.6** using the public Python plugin API (`ExtensionApp`, `SnapshotImport`, `scene.plugin_data`).

---

## Features at a Glance

The panel organizes every workflow into five tabs:

| Tab | Purpose |
| --- | --- |
| **Multiclass** | Create/rename/delete classification systems & values, assign to selection, run Python formulas, extract viewport measurements, and manage **Matchings**. |
| **Browser** | Inspect assignments and matched rules per object (focused on viewport selection or the entire model) and select objects back in the viewport. |
| **List** | View, reorder, and edit inline values across saved **Lists of Matchings** (all listed Matchings are permanently active), pick export columns, and copy/sync to **CSV** or **Markdown**. |
| **Markdown** | Split live editor and rich HTML preview stored inside the `.igz` file, with `.md` import/export and linked auto-updating tables. |
| **Visualization** | Save named visual compositions over Matchings with independent **Behaviour**, **Section** (`Follow cut`, `Ignore cut`, `Box: <name>`, `Plane: <name>`), and **Cut fill** (`#RRGGBB`) cap colors. |

---

## Key Capabilities

### 1. Multi-System Classification & Formulas
- **Per-object keys:** Groups and components are keyed by `uid` (per instance when exposed); loose solids and loose faces are keyed by a deterministic geometric signature of their vertices.
- **Zero presets:** Attribute fields start blank — create any taxonomy you need.
- **Python calculation:** Tick **Python calculation** (or start any value with `=`) to store and evaluate formulas per object, such as `=3 + 7`, `=area * 2`, `=round(volume, 2)`, or `=value('Floor')`. Available variables include `name`, `kind`, `layer`, `visible`, `faces`, `edges`, `area`, `volume`, `line_length`, `center`, `x`, `y`, `z`, `dx`, `dy`, `dz`, and `systems`. No imports are allowed.
- **Measurement extraction:** Extract `Line / set of lines`, `Area / set`, or `Volume / set` directly from the current viewport selection.

### 2. Matchings & Scopes
- Gather multiple `System = Value` rules or `System = *` (any value) rules into named **Matchings**.
- `All` acts as the built-in default scope (kept out of clutter in the visible selectors).
- **Show**, **Hide**, **Select**, or **Apply style / composition** to everything framed by the active Matching.

### 3. Browser & Streamlined List
- **Browser:** Hierarchical tree showing each object's assignments, formula evaluations (`formula -> result`), and matched rules.
- **List:**
  - Named **Saved lists of Matchings** filter the table and exports — every Matching added to a list is fixed as active (**no On/Off toggle column**).
  - Supports **Flat**, **Grouped**, **Matching columns only**, and **Match badge / status** views.
  - Double-click any system column header to rename it; edit object names or values directly in the table.
  - Toggle column chips above the table to insert or update linked blocks inside the **Markdown** tab.

### 4. Embedded Markdown Notes
- Choose **Split**, **Editor**, or **Preview** view.
- Supports headings, lists, task checklists, tables, blockquotes, code blocks, links, and images rendered natively inside Qt.
- Auto-saves directly into the active `.igz` file alongside classifications.
- Syncs linked list blocks (`<!-- multiclass:list:start -->` / `<!-- multiclass:selected:start -->`) whenever the model changes.

### 5. Visualization Compositions & Independent Section Cuts
Save named visual compositions where every **Matching** row controls three properties independently (every row is permanently active — **no Use checkbox column**):

- **Behaviour:** Normal, Wire, Highlight, Ghost / X-Ray, Colorize, and Hidden, each with behavior per Matching in hierarchy combinations on the same hybrid visualization, allowing great presentation flexibility."
- **Section:** Dynamically populated from the active document:
  - `Follow cut` — follows the active native *Section Box* or *Section Plane* (default).
  - `Ignore cut` — stays completely uncut and visible.
  - `Box: <name>` — slices using that specific *Section Box*.
  - `Plane: <name>` — slices using that specific *Section Plane*.
- **Cut fill:** Per-Matching color swatch (`#RRGGBB`, default `#404047`) via `QColorDialog` applied directly to the closing cap face of the cut section, independent of IngeTrazo's native fill color.

**How non-destructive section isolation works:**
- When every row is set to `Follow cut`, IngeTrazo's native *Section Box* / *Section Plane* stays active untouched.
- When any row uses `Ignore cut`, `Box: <name>`, or `Plane: <name>`, the plugin records the active native cut in `baseline_section` (refreshing live `lo`/`hi` and `origin`/`normal` from the scene), temporarily turns off the global native cut, hides original crossing objects intact, and generates **linked temporary proxy groups** (`__mc_section_proxy__:...`) clipped in world space (honoring `group.xform`) via Sutherland-Hodgman against the selected planes, complete with closing **cap faces** colored by **Cut fill** (omitted in `Wire` mode).
- Temporary proxies are automatically excluded from **Multiclass**, **Browser**, **List**, **Markdown**, and **CSV** exports.
- Clicking **Restore original** deletes all temporary proxies, restores every original object's visibility, color, and opacity, and reactivates the original native *Section Box* / *Section Plane*.
- If a *Section Box* or *Section Plane* is deleted from the scene, refreshing the Visualization tab removes it from the dropdown and reverts that row cleanly to `Follow cut`.

---

## Known Limitations (IngeTrazo 0.6.6)
- **Cut line weight (`CUT_PEN_MM`):** IngeTrazo draws thick cut outlines inside its native OpenGL shader only when the global cut is active. Temporary proxies support independent **Cut fill** colors per Matching, while native thick cut pen widths are not exposed per mesh edge in the public plugin API.
- **Overlap precedence:** When an object belongs to multiple Matchings in a composition, the selected row wins; otherwise the upper row wins.

---

## Installation
1. Copy the single file `multiclass.py` into your IngeTrazo plugins folder:
   - **Windows:** `%APPDATA%\ingetrazo\plugins\`
   - **Linux:** `~/.local/share/ingetrazo/plugins/` (or `$XDG_DATA_HOME/ingetrazo/plugins/`)
   *(Or open it via **Extensions ▸ Open plugins folder** inside IngeTrazo.)*
2. Restart IngeTrazo.
3. Open the panel via **Extensions ▸ Multiclass...**

---

## Data Storage & Undo
All plugin data stays strictly inside the active `.igz` file and never leaks across documents:
- `scene.plugin_data["multiclass"]` — systems, values, assignments, loose object metadata, Matchings, saved Lists, styles, and Markdown notes.
- `scene.plugin_data["visualization"]` — saved compositions, baseline object states, active section baseline, and temporary proxy IDs.

Changes execute through IngeTrazo's native `SnapshotImport` history, supporting **Ctrl+Z** undo.

---

## License

This program is free software: you can redistribute it and/or modify it under the terms of the GNU General Public License as published by the Free Software Foundation, either version 3 of the License, or (at your option) any later version.

SPDX-License-Identifier: `GPL-3.0-or-later`
