"""Multiclass -- many classifications for one IngeTrazo object.

The browser keeps the physical structure and layers keep native
visibility. This plugin adds a third reading on top of both: every
group, component instance, loose solid and loose face can belong to
several classification systems at once, all of them created by you,
without duplicating a group or a layer. The attribute fields start
blank: no system or value is preset.

Group and component assignments are keyed by uid (per instance when
the host exposes one); loose solids and faces are keyed by a
geometric signature of their vertex coordinates. All are stored in
this file only,
in scene.plugin_data["multiclass"], so they save and reopen
with the document and never leak into another file. The panel follows
the active document.

From the panel you can edit systems and their values, assign a value
to the selected groups, components, loose solids or loose faces,
clear it, show, hide or isolate what carries a value (isolate hides
the other objects' faces and edges, so no wireframe is left), and
select it. Several System/Value multiclasses or System-only rules
(matching any value assigned to that System) can be gathered into the
active scope of multiclass. The Matching is the renamable title
commanding the active scope: "All" is the default Matching;
choosing another Matching title changes the scope field to that
Matching's sets, and editing the title renames the Matching. When a
Matching has no multiclass markings, the list below will not show
items/markings outside it.

Tick Python calculation to make the Value field a formula,
or simply type an expression starting with "=" (for example =3 + 7,
=area * 2 or =round(volume, 2)): Assign creates the typed system if
it does not exist yet, stores the formula on each selected object,
evaluates it per object and reports the result in the status.
You can also choose a viewport measurement extraction mode
(Line / set of lines, Area / set, Volume / set).

The Visualization tab saves named visual compositions over these
Matchings: each Matching in a composition gets its own behaviour
(Normal, Wire, Highlight, Ghost / X-Ray, Colorize or Hidden); objects
framed by no Matching in the composition keep their recorded original
appearance; when several Matchings frame the same object the selected
table row wins, otherwise the upper row wins. Before the first apply the tab records the original visibility,
face colour and opacity of every object; every composition starts from
that baseline and Restore original brings the model back to the recorded
appearance.
Compositions are stored in scene.plugin_data["visualization"], beside
the classifications in scene.plugin_data["multiclass"], so they save
and reopen with the document.

Install this single Python file in one IngeTrazo plugins folder,
restart IngeTrazo and choose Extensions > Multiclass...
The panel offers the Multiclass, Browser, List, Markdown and
Visualization tabs.

Copyright (C) 2026 Arthur and contributors.

This program is free software: you can redistribute it and/or modify
it under the terms of the GNU General Public License as published by
the Free Software Foundation, either version 3 of the License, or (at
your option) any later version.

This program is distributed in the hope that it will be useful, but
WITHOUT ANY WARRANTY; without even the implied warranty of
MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the GNU
General Public License for more details.

You should have received a copy of the GNU General Public License
along with this program. If not, see <https://www.gnu.org/licenses/>.

SPDX-License-Identifier: GPL-3.0-or-later
"""

from __future__ import annotations

import ast
import csv
import hashlib
import html
import io
import math
import re

PLUGIN_NAME = "Multiclass"
PLUGIN_ID = "multiclass"

FORMATS = ("Markdown", "CSV")
DEFAULT_MATCHING_NAME = "All"
MATCHING_MODES = ("Any set (OR)", "All sets (AND)")
DEFAULT_MATCHING_MODE = MATCHING_MODES[0]
SET_MODE_OR = "Any multiclass (OR)"
SET_MODES = (SET_MODE_OR,)
DEFAULT_SET_MODE = SET_MODE_OR
ANY_VALUE = "*"

VIEWPORT_STYLES = ("Isolate", "Colorize", "Ghost / X-Ray", "Highlight")
LIST_STYLES = ("Flat", "Grouped", "Matching columns only", "Match badge / status")
HEADER_STYLES = ("Compact", "Detailed")

DEFAULT_VIEWPORT_STYLE = VIEWPORT_STYLES[0]
DEFAULT_LIST_STYLE = LIST_STYLES[0]
DEFAULT_HEADER_STYLE = HEADER_STYLES[1]

MEASURE_MODES = (
    "None",
    "Line / set of lines",
    "Area / set",
    "Volume / set",
)

# Visualization tab: saved compositions over the Matchings.
VIS_DATA_ID = "visualization"
VISUAL_STYLES = (
    "Normal",
    "Wire",
    "Highlight",
    "Ghost / X-Ray",
    "Colorize",
    "Hidden",
)
DEFAULT_VISUAL_STYLE = "Normal"
SECTION_MODES = ("Follow cut", "Ignore cut")
DEFAULT_SECTION_MODE = SECTION_MODES[0]
VIS_PROXY_PREFIX = "__mc_section_proxy__:"
DEFAULT_CUT_FILL_HEX = "#404047"
VIS_HIGHLIGHT_COLOR = (255, 184, 26)


def _vis_normalize_hex_color(value):
    text = _text(value)
    if re.match(r"^#[0-9a-fA-F]{6}$", text):
        return text.upper()
    return DEFAULT_CUT_FILL_HEX


def _vis_hex_to_rgb_float(hex_color):
    hx = _vis_normalize_hex_color(hex_color).lstrip("#")
    return (
        round(int(hx[0:2], 16) / 255.0, 4),
        round(int(hx[2:4], 16) / 255.0, 4),
        round(int(hx[4:6], 16) / 255.0, 4),
    )
VIS_GHOST_OPACITY = 0.2

LEGACY_MARKDOWN_SAMPLE_SHA256 = (
    "84d6c8ccea33236cfe0fc221a1da2df06d99bbbf0dfb06072af76f35619fcb87")

_PALETTE_COLORS = (
    (220, 95, 95),
    (75, 145, 225),
    (80, 175, 110),
    (230, 165, 65),
    (155, 105, 210),
    (70, 180, 185),
    (215, 110, 165),
    (140, 165, 75),
)

def composition_key(names=None):
    clean = []
    for n in (names or ()):
        t = _text(n)
        if t and t not in clean:
            clean.append(t)
    return " || ".join(sorted(clean)) if clean else DEFAULT_MATCHING_NAME


def _raw_composition_styles(data):
    raw = data.get("composition_matching_styles")
    if isinstance(raw, dict):
        return raw
    data["composition_matching_styles"] = {}
    return data["composition_matching_styles"]


def get_composition_matching_style(data, matching_name, comp_names=None):
    mname = _normalize_matching_name(matching_name)
    if comp_names is None:
        comp_names = [m["name"] for m in composition_matching_items(data)]
    ckey = composition_key(comp_names)
    by_comp = _raw_composition_styles(data)
    comp_map = by_comp.get(ckey)
    if isinstance(comp_map, dict) and _text(comp_map.get(mname)) in VIEWPORT_STYLES:
        return _text(comp_map[mname])
    legacy = (data.get("matching_styles") or {}).get(mname)
    if _text(legacy) in VIEWPORT_STYLES:
        return _text(legacy)
    return _text(data.get("viewport_style")) or DEFAULT_VIEWPORT_STYLE


def set_composition_matching_style(data, matching_name, style, comp_names=None):
    mname = _normalize_matching_name(matching_name)
    st = _text(style)
    if not mname or st not in VIEWPORT_STYLES:
        return False
    if comp_names is None:
        comp_names = [m["name"] for m in composition_matching_items(data)]
    ckey = composition_key(comp_names)
    by_comp = _raw_composition_styles(data)
    comp_map = by_comp.setdefault(ckey, {})
    comp_map[mname] = st
    data.setdefault("matching_styles", {})[mname] = st
    return True


# ---------------------------------------------------------------------------
# Data: systems, values and assignments, stored per file.
# ---------------------------------------------------------------------------

def _text(value):
    if value is None:
        return ""
    return str(value).strip()


def _normalize_matching_name(name):
    cleaned = _text(name)
    if cleaned in ("Matching All", "Arrange All", "Mult 1"):
        return DEFAULT_MATCHING_NAME
    return cleaned


def _multiclass_items(*raw_lists):
    """Clean System/Value multiclasses (including System-only with value='*')."""
    items = []
    for raw_list in raw_lists:
        if not isinstance(raw_list, (list, tuple)):
            continue
        for entry in raw_list:
            if isinstance(entry, dict):
                system = _text(entry.get("system"))
                value = _text(entry.get("value"))
            elif isinstance(entry, (list, tuple)) and len(entry) >= 2:
                system = _text(entry[0])
                value = _text(entry[1])
            else:
                continue
            item = {"system": system, "value": value}
            if system and value and item not in items:
                items.append(item)
    return items


def _ensure_default_matching(matchings):
    """Guarantee 'All' exists in matchings."""
    if not any(item.get("name") == DEFAULT_MATCHING_NAME for item in matchings):
        matchings.insert(0, {
            "name": DEFAULT_MATCHING_NAME,
            "mode": DEFAULT_MATCHING_MODE,
            "sets": [],
        })
    return matchings


def clean_data(raw):
    """Normalise stored data; 'All' is created by default."""
    systems = {}
    assignments = {}
    loose_items = {}
    active_multiclasses = []
    matchings = []
    active_matching = DEFAULT_MATCHING_NAME
    markdown = None
    viewport_style = DEFAULT_VIEWPORT_STYLE
    list_style = DEFAULT_LIST_STYLE
    header_style = DEFAULT_HEADER_STYLE
    composition_matchings = []
    matching_styles = {}
    lists = []
    active_list = ""

    if isinstance(raw, dict):
        raw_systems = raw.get("systems")
        if isinstance(raw_systems, dict):
            for name, values in raw_systems.items():
                name = _text(name)
                if not name:
                    continue
                clean_values = []
                if isinstance(values, (list, tuple)):
                    for value in values:
                        value = _text(value)
                        if value and value not in clean_values:
                            clean_values.append(value)
                systems[name] = clean_values
        raw_assignments = raw.get("assignments")
        if isinstance(raw_assignments, dict):
            for uid, entry in raw_assignments.items():
                uid = _text(uid)
                if not uid or not isinstance(entry, dict):
                    continue
                clean_entry = {}
                for system, value in entry.items():
                    system = _text(system)
                    value = _text(value)
                    if system and value:
                        clean_entry[system] = value
                        values = systems.setdefault(system, [])
                        if not is_formula(value) \
                                and value not in values:
                            values.append(value)
                if clean_entry:
                    assignments[uid] = clean_entry
        active_multiclasses = _multiclass_items(
            raw.get("active_multiclasses"),
            raw.get("active_pairs"))
        raw_matchings = []
        for key in ("matchings", "arranges", "super_multiclass"):
            if isinstance(raw.get(key), (list, tuple)):
                raw_matchings.extend(raw[key])
        for raw_matching in raw_matchings:
            if not isinstance(raw_matching, dict):
                continue
            matching_name = _normalize_matching_name(raw_matching.get("name"))
            if not matching_name or any(
                    item["name"] == matching_name
                    for item in matchings):
                continue
            matching_mode = _text(raw_matching.get("mode"))
            if matching_mode not in MATCHING_MODES:
                matching_mode = DEFAULT_MATCHING_MODE
            sets = []
            raw_sets = raw_matching.get("sets")
            if isinstance(raw_sets, (list, tuple)):
                for raw_set in raw_sets:
                    if not isinstance(raw_set, dict):
                        continue
                    set_name = _text(raw_set.get("name"))
                    if not set_name or any(
                            item["name"] == set_name
                            for item in sets):
                        continue
                    # Rules inside every Matching set always combine
                    # with OR; older saved AND data is migrated here.
                    set_mode = SET_MODE_OR
                    multiclasses = _multiclass_items(
                        raw_set.get("multiclasses"),
                        raw_set.get("pairs"))
                    if multiclasses:
                        sets.append({"name": set_name,
                                     "mode": set_mode,
                                     "multiclasses": multiclasses})
            matchings.append(
                {"name": matching_name, "mode": matching_mode,
                 "sets": sets})
        _ensure_default_matching(matchings)
        candidate_active = _normalize_matching_name(
            raw.get("active_matching")
            or raw.get("active_arrange")
            or raw.get("active_super")
        )
        if candidate_active and any(
                item["name"] == candidate_active
                for item in matchings):
            active_matching = candidate_active
        else:
            active_matching = DEFAULT_MATCHING_NAME
        if isinstance(raw.get("markdown"), str):
            markdown = raw["markdown"]
        raw_loose = raw.get("loose_items")
        if isinstance(raw_loose, dict):
            for key, meta in raw_loose.items():
                key = _text(key)
                if key and isinstance(meta, dict):
                    loose_items[key] = {
                        "kind": _text(meta.get("kind")) or "Loose face",
                        "name": _text(meta.get("name")) or key,
                        "faces": meta.get("faces") or 1,
                    }
        vp_style = _text(raw.get("viewport_style"))
        if vp_style in VIEWPORT_STYLES:
            viewport_style = vp_style
        ls_style = _text(raw.get("list_style"))
        if ls_style in LIST_STYLES:
            list_style = ls_style
        hd_style = _text(raw.get("header_style"))
        if hd_style in HEADER_STYLES:
            header_style = hd_style
        valid_names = {m["name"] for m in matchings}
        raw_comp = raw.get("composition_matchings")
        if isinstance(raw_comp, (list, tuple)):
            for entry in raw_comp:
                name = _normalize_matching_name(entry)
                if name in valid_names and name not in composition_matchings:
                    composition_matchings.append(name)
        raw_mstyles = raw.get("matching_styles")
        if isinstance(raw_mstyles, dict):
            for mname, st in raw_mstyles.items():
                mname = _normalize_matching_name(mname)
                if mname in valid_names and _text(st) in VIEWPORT_STYLES:
                    matching_styles[mname] = _text(st)
        known_list_names = set()
        for raw_list in _as_list(raw.get("lists")):
            item = clean_list_definition(raw_list, valid_names)
            if item is not None and item["name"] not in known_list_names:
                known_list_names.add(item["name"])
                lists.append(item)
        active_list_name = _text(raw.get("active_list"))
        if active_list_name in known_list_names:
            active_list = active_list_name
    else:
        _ensure_default_matching(matchings)

    if not composition_matchings:
        composition_matchings = [active_matching]

    return {"systems": systems, "assignments": assignments,
            "loose_items": loose_items,
            "active_multiclasses": active_multiclasses,
            "matchings": matchings,
            "active_matching": active_matching,
            "markdown": markdown,
            "viewport_style": viewport_style,
            "list_style": list_style,
            "header_style": header_style,
            "composition_matchings": composition_matchings,
            "matching_styles": matching_styles,
            "lists": lists,
            "active_list": active_list,
            "composition_matching_styles": (
                raw.get("composition_matching_styles")
                if isinstance(raw, dict) and isinstance(raw.get("composition_matching_styles"), dict)
                else {}
            )}


def load_data(scene):
    raw = None
    legacy_markdown = None
    plugin_data = getattr(scene, "plugin_data", None)
    if isinstance(plugin_data, dict):
        raw = plugin_data.get(PLUGIN_ID)
        if not isinstance(raw, dict):
            former = plugin_data.get("multiple_belongings")
            if isinstance(former, dict):
                raw = former
        legacy = plugin_data.get("markdown_preview")
        if isinstance(legacy, dict) and \
                isinstance(legacy.get("text"), str):
            legacy_markdown = legacy["text"]
        elif isinstance(legacy, str):
            legacy_markdown = legacy
    data = clean_data(raw)
    if data["markdown"] is None and legacy_markdown is not None:
        data["markdown"] = legacy_markdown
    if data["markdown"] is not None and hashlib.sha256(
            data["markdown"].encode("utf-8")).hexdigest() == \
            LEGACY_MARKDOWN_SAMPLE_SHA256:
        data["markdown"] = ""
    return data


def store_data(scene, data):
    plugin_data = getattr(scene, "plugin_data", None)
    if not isinstance(plugin_data, dict):
        try:
            scene.plugin_data = {}
            plugin_data = scene.plugin_data
        except Exception:
            return False
    plugin_data[PLUGIN_ID] = clean_data(data)
    return True


# ---------------------------------------------------------------------------
# Visualization data: saved compositions stored beside the classifications.
# ---------------------------------------------------------------------------

def clean_visual_composition(raw):
    """Normalize one saved composition: named Matching/behaviour rows."""
    if not isinstance(raw, dict):
        return None
    name = _text(raw.get("name"))
    if not name:
        return None
    layers = []
    seen = set()
    for entry in _as_list(raw.get("layers")):
        if not isinstance(entry, dict):
            continue
        matching = _text(entry.get("matching"))
        style = _text(entry.get("style"))
        section = _text(entry.get("section"))
        cut_fill = _vis_normalize_hex_color(entry.get("cut_fill"))
        if not matching or matching in seen:
            continue
        if style not in VISUAL_STYLES:
            style = DEFAULT_VISUAL_STYLE
        if not section:
            section = DEFAULT_SECTION_MODE
        seen.add(matching)
        layers.append({"matching": matching, "style": style,
                       "section": section, "cut_fill": cut_fill})
    return {"name": name, "layers": layers}


def clean_visual_data(raw):
    compositions = []
    active = ""
    baseline = {}
    baseline_section = {}
    proxy_uids = []
    if isinstance(raw, dict):
        seen = set()
        for entry in _as_list(raw.get("compositions")):
            comp = clean_visual_composition(entry)
            if comp is not None and comp["name"] not in seen:
                seen.add(comp["name"])
                compositions.append(comp)
        active = _text(raw.get("active"))
        if active not in seen:
            active = ""
        if isinstance(raw.get("baseline"), dict):
            baseline = raw["baseline"]
        if isinstance(raw.get("baseline_section"), dict):
            baseline_section = dict(raw["baseline_section"])
        for puid in _as_list(raw.get("proxy_uids")):
            t = _text(puid)
            if t and t not in proxy_uids:
                proxy_uids.append(t)
    return {"compositions": compositions, "active": active,
            "baseline": baseline,
            "baseline_section": baseline_section,
            "proxy_uids": proxy_uids}


def load_visual_data(scene):
    plugin_data = getattr(scene, "plugin_data", None)
    raw = plugin_data.get(VIS_DATA_ID) \
        if isinstance(plugin_data, dict) else None
    return clean_visual_data(raw)


def store_visual_data(scene, data):
    plugin_data = getattr(scene, "plugin_data", None)
    if not isinstance(plugin_data, dict):
        try:
            scene.plugin_data = {}
            plugin_data = scene.plugin_data
        except Exception:
            return False
    plugin_data[VIS_DATA_ID] = clean_visual_data(data)
    return True


def find_visual_composition(data, name):
    name = _text(name)
    for comp in data.get("compositions", []):
        if comp["name"] == name:
            return comp
    return None


def save_visual_composition(data, comp):
    comp = clean_visual_composition(comp)
    if comp is None:
        return None
    existing = find_visual_composition(data, comp["name"])
    if existing is None:
        data.setdefault("compositions", []).append(comp)
    else:
        existing.clear()
        existing.update(comp)
    return comp


def delete_visual_composition(data, name):
    name = _text(name)
    before = len(data.get("compositions", []))
    data["compositions"] = [
        comp for comp in data.get("compositions", [])
        if comp["name"] != name]
    if data.get("active") == name:
        data["active"] = ""
    return before - len(data["compositions"])


def assign_value(data, uids, system, value):
    """Assign value (empty clears) in system to every uid."""
    system = _text(system)
    value = _text(value)
    if not system:
        return 0
    values = data["systems"].setdefault(system, [])
    if value and not is_formula(value) and value not in values:
        values.append(value)
    changed = 0
    for uid in uids:
        uid = _text(uid)
        if not uid:
            continue
        entry = data["assignments"].setdefault(uid, {})
        if value:
            if entry.get(system) != value:
                entry[system] = value
                changed += 1
        elif system in entry:
            del entry[system]
            changed += 1
        if not entry:
            data["assignments"].pop(uid, None)
    return changed


def matching_uids(data, system, value):
    system = _text(system)
    value = _text(value)
    return [uid for uid, entry in data["assignments"].items()
            if entry.get(system) == value]


def multiclass_label(multiclass):
    if multiclass["value"] == ANY_VALUE:
        return "System: %s (any value)" % multiclass["system"]
    return "Multiclass: System: %s - Value: %s" % (
        multiclass["system"], multiclass["value"])


def scope_label(multiclasses):
    parts = []
    for mc in multiclasses:
        if mc["value"] == ANY_VALUE:
            parts.append("%s = *" % mc["system"])
        else:
            parts.append("%s = %s" % (mc["system"], mc["value"]))
    return " OR ".join(parts)


def add_active_multiclass(data, system, value):
    system = _text(system)
    value = _text(value)
    if not system or not value:
        return False
    multiclasses = data.setdefault("active_multiclasses", [])
    item = {"system": system, "value": value}
    if item in multiclasses:
        return False
    multiclasses.append(item)
    return True


def remove_active_multiclasses(data, multiclasses):
    wanted = [(_text(multiclass.get("system")), _text(multiclass.get("value")))
              for multiclass in multiclasses]
    before = len(data.get("active_multiclasses", []))
    data["active_multiclasses"] = [
        multiclass for multiclass in data.get("active_multiclasses", [])
        if (multiclass["system"], multiclass["value"]) not in wanted]
    return before - len(data["active_multiclasses"])


def find_matching(data, name):
    name = _text(name)
    for item in data.get("matchings", []):
        if item["name"] == name:
            return item
    return None


def governing_matching(data):
    """The Matching named by the active_matching title, defaulting
    to 'All'."""
    name = _text(data.get("active_matching", ""))
    if name:
        found = find_matching(data, name)
        if found is not None:
            return found
    return find_matching(data, DEFAULT_MATCHING_NAME)


def active_matching(data):
    """The governing Matching when it has at least one set."""
    item = governing_matching(data)
    if item is not None and item.get("sets"):
        return item
    return None


def matching_has_multiclasses(item):
    """True if the Matching contains at least one multiclass/system entry."""
    if not item:
        return False
    return any(entry.get("multiclasses")
               for entry in item.get("sets", []))


def matching_systems(item):
    """Systems referenced by the given Matching item."""
    if not item:
        return []
    found = []
    for entry in item.get("sets", []):
        for mc in entry.get("multiclasses", []):
            sys_name = mc.get("system", "")
            if sys_name and sys_name not in found:
                found.append(sys_name)
    return found


def composition_matching_items(data):
    """Ordered list of Matching dicts active in the composition."""
    names = data.get("composition_matchings") or []
    items = []
    for name in names:
        found = find_matching(data, name)
        if found is not None and found not in items:
            items.append(found)
    if not items:
        gov = governing_matching(data)
        if gov is not None:
            items.append(gov)
    return items


# Saved lists: named on/off sets of Matchings filtering the List tab.
def clean_list_definition(raw, valid_names=None):
    """Normalize one saved list: name + on/off Matching entries."""
    if not isinstance(raw, dict):
        return None
    name = _text(raw.get("name"))
    if not name:
        return None
    entries = []
    seen = set()
    for entry in _as_list(raw.get("entries")):
        if not isinstance(entry, dict):
            continue
        matching = _text(entry.get("matching"))
        if not matching or matching in seen:
            continue
        if valid_names is not None and matching not in valid_names:
            continue
        seen.add(matching)
        entries.append({"matching": matching,
                         "enabled": True})
    return {"name": name, "entries": entries}


def find_list_definition(data, name):
    name = _text(name)
    for item in data.get("lists", []):
        if item["name"] == name:
            return item
    return None


def save_list_definition(data, item):
    item = clean_list_definition(item)
    if item is None:
        return None
    existing = find_list_definition(data, item["name"])
    if existing is None:
        data.setdefault("lists", []).append(item)
    else:
        existing["entries"] = item["entries"]
    return item


def delete_list_definition(data, name):
    name = _text(name)
    before = len(data.get("lists", []))
    data["lists"] = [item for item in data.get("lists", [])
                     if item["name"] != name]
    if data.get("active_list") == name:
        data["active_list"] = ""
    return before - len(data["lists"])


def active_list_definition(data):
    return find_list_definition(data, data.get("active_list"))


def section_matching_items(data):
    """Matching sections shown in the List table and exports.

    Falls back to the base composition; when a saved list is active,
    its enabled Matchings drive the order, including Matchings that are
    not yet part of the base composition.
    """
    items = composition_matching_items(data)
    lst = active_list_definition(data)
    if lst is None:
        return items
    enabled = [entry["matching"]
               for entry in lst.get("entries", [])]
    result = []
    seen = set()
    for name in enabled:
        item = find_matching(data, name)
        if item is not None and item["name"] not in seen:
            result.append(item)
            seen.add(item["name"])
    for item in items:
        if item["name"] in enabled and item["name"] not in seen:
            result.append(item)
            seen.add(item["name"])
    return result


def add_matching(data, name, mode=DEFAULT_MATCHING_MODE):
    name = _text(name)
    if not name or find_matching(data, name) is not None:
        return False
    if mode not in MATCHING_MODES:
        mode = DEFAULT_MATCHING_MODE
    data.setdefault("matchings", []).append(
        {"name": name, "mode": mode, "sets": []})
    return True


def remove_matching(data, name):
    name = _text(name)
    before = len(data.get("matchings", []))
    data["matchings"] = [
        item for item in data.get("matchings", [])
        if item["name"] != name]
    _ensure_default_matching(data["matchings"])
    if data.get("active_matching") == name:
        data["active_matching"] = DEFAULT_MATCHING_NAME
    comp = data.get("composition_matchings", [])
    if name in comp:
        comp.remove(name)
    if not comp:
        data["composition_matchings"] = [data["active_matching"]]
    data.get("matching_styles", {}).pop(name, None)
    return before - len(data["matchings"])


def rename_matching(data, old, new):
    old = _text(old)
    new = _text(new)
    item = find_matching(data, old)
    if item is None or not new or old == new:
        return False
    if find_matching(data, new) is not None:
        return False
    item["name"] = new
    if data.get("active_matching") == old:
        data["active_matching"] = new
    comp = data.get("composition_matchings", [])
    data["composition_matchings"] = [
        new if n == old else n for n in comp]
    styles = data.get("matching_styles", {})
    if old in styles:
        styles[new] = styles.pop(old)
    return True


def current_matching_header(data):
    """One line (Compact or Detailed) naming the Matching(s) in force."""
    header_style = data.get("header_style", DEFAULT_HEADER_STYLE)
    comp_items = composition_matching_items(data)
    if len(comp_items) > 1:
        names = ", ".join(m["name"] for m in comp_items)
        if header_style == "Compact":
            return "Composition (%d): %s" % (len(comp_items), names)
        details = []
        for m in comp_items:
            sets = m.get("sets", [])
            count = sum(len(s.get("multiclasses", [])) for s in sets)
            details.append("%s (%d set(s), %d rule(s))"
                           % (m["name"], len(sets), count))
        return "Composition (%d): %s" % (len(comp_items), " | ".join(details))

    item = comp_items[0] if comp_items else governing_matching(data)
    if item is not None:
        sets = item.get("sets", [])
        count = sum(len(entry.get("multiclasses", []))
                    for entry in sets)
        if header_style == "Compact":
            return "Matching: %s (%d rule(s))" % (item["name"], count)
        mode = item.get("mode")
        if mode not in MATCHING_MODES:
            mode = DEFAULT_MATCHING_MODE
        rules = "; ".join(set_label(e) for e in sets)
        if rules:
            return ("Matching in force: %s (%s, %d set(s), %d rule(s)) — %s"
                    % (item["name"], mode, len(sets), count, rules))
        return ("Matching in force: %s (%s, %d set(s), %d rule(s))"
                % (item["name"], mode, len(sets), count))
    return "Matching in force: %s" % DEFAULT_MATCHING_NAME


def scope_title(data):
    """The scope field title, naming the Matching in force."""
    return ("Active scope of multiclass - %s "
            "(Show/Hide/Isolate/Select use it)"
            % current_matching_header(data))


def matching_scope_items(item):
    """[(set name, multiclass)] shown in the scope field."""
    items = []
    if item:
        for entry in item.get("sets", []):
            for multiclass in entry.get("multiclasses", []):
                items.append((entry["name"], dict(multiclass)))
    return items


def add_multiclass_to_matching(data, matching_name, system, value):
    item = find_matching(data, matching_name)
    system = _text(system)
    value = _text(value)
    if item is None or not system or not value:
        return False
    multiclass = {"system": system, "value": value}
    for entry in item.get("sets", []):
        if multiclass in entry.get("multiclasses", []):
            return False
    for entry in item.get("sets", []):
        if entry["name"] == system:
            entry["mode"] = SET_MODE_OR
            entry["multiclasses"].append(multiclass)
            return True
    item.setdefault("sets", []).append(
        {"name": system, "mode": SET_MODE_OR,
         "multiclasses": [multiclass]})
    return True


def remove_multiclasses_from_matching(data, matching_name, multiclasses):
    item = find_matching(data, matching_name)
    if item is None:
        return 0
    wanted = {(_text(m.get("system")), _text(m.get("value")))
              for m in multiclasses}
    removed = 0
    kept = []
    for entry in item.get("sets", []):
        before = len(entry.get("multiclasses", []))
        entry["multiclasses"] = [
            m for m in entry.get("multiclasses", [])
            if (m["system"], m["value"]) not in wanted]
        removed += before - len(entry["multiclasses"])
        if entry["multiclasses"]:
            kept.append(entry)
    item["sets"] = kept
    return removed


def clear_matching_sets(data, matching_name):
    item = find_matching(data, matching_name)
    if item is None:
        return 0
    count = len(matching_scope_items(item))
    item["sets"] = []
    return count


def clear_matching_systems(data, matching_name):
    """Remove only System-only rules (value == ANY_VALUE) from the Matching."""
    item = find_matching(data, matching_name)
    if item is None:
        return 0
    removed = 0
    kept = []
    for entry in item.get("sets", []):
        before = len(entry.get("multiclasses", []))
        entry["multiclasses"] = [
            m for m in entry.get("multiclasses", [])
            if m.get("value") != ANY_VALUE]
        removed += before - len(entry["multiclasses"])
        if entry["multiclasses"]:
            kept.append(entry)
    item["sets"] = kept
    return removed


def set_label(entry):
    return "%s: %s" % (
        entry["name"],
        scope_label(entry.get("multiclasses", [])))


def matching_label(item):
    return "%s (%s): %s" % (
        item["name"], item.get("mode", DEFAULT_MATCHING_MODE),
        "; ".join(set_label(entry)
                  for entry in item.get("sets", [])))


def _multiclass_matches(entry_assignments, multiclass):
    system = multiclass["system"]
    value = multiclass["value"]
    if value == ANY_VALUE:
        return bool(entry_assignments.get(system, ""))
    return entry_assignments.get(system, "") == value


def set_matches(entry_assignments, entry):
    checks = [_multiclass_matches(entry_assignments, multiclass)
              for multiclass in entry.get("multiclasses", [])]
    if not checks:
        return False
    return any(checks)


def matching_matches(entry_assignments, item):
    """Framed by the Matching: any set (OR, default) or
    every set (AND)."""
    checks = [set_matches(entry_assignments, entry)
              for entry in item.get("sets", [])]
    if not checks:
        return False
    if item.get("mode") == MATCHING_MODES[1]:
        return all(checks)
    return any(checks)


def _prune_matching_multiclasses(data, drop):
    for item in data.get("matchings", []):
        kept_sets = []
        for entry in item.get("sets", []):
            entry["multiclasses"] = [
                multiclass for multiclass in
                entry.get("multiclasses", [])
                if not drop(multiclass)]
            if entry["multiclasses"]:
                kept_sets.append(entry)
        item["sets"] = kept_sets


def rename_system(data, old, new):
    old = _text(old)
    new = _text(new)
    if not old or not new or old == new or old not in data["systems"]:
        return False
    if new in data["systems"]:
        return False
    data["systems"] = {(new if name == old else name): values
                       for name, values in data["systems"].items()}
    for entry in data["assignments"].values():
        if old in entry:
            entry[new] = entry.pop(old)
    for multiclass in data.get("active_multiclasses", []):
        if multiclass["system"] == old:
            multiclass["system"] = new
    for item in data.get("matchings", []):
        for entry in item.get("sets", []):
            for multiclass in entry.get("multiclasses", []):
                if multiclass["system"] == old:
                    multiclass["system"] = new
    return True


def delete_system(data, system):
    system = _text(system)
    if system not in data["systems"]:
        return False
    del data["systems"][system]
    data["active_multiclasses"] = [
        multiclass for multiclass in data.get("active_multiclasses", [])
        if multiclass["system"] != system]
    _prune_matching_multiclasses(data, lambda multiclass:
                                   multiclass["system"] == system)
    for uid in list(data["assignments"]):
        entry = data["assignments"][uid]
        entry.pop(system, None)
        if not entry:
            del data["assignments"][uid]
    return True


def delete_value(data, system, value):
    system = _text(system)
    value = _text(value)
    values = data["systems"].get(system)
    if not values or value not in values:
        return 0
    values.remove(value)
    data["active_multiclasses"] = [
        multiclass for multiclass in data.get("active_multiclasses", [])
        if not (multiclass["system"] == system
                and multiclass["value"] == value)]
    _prune_matching_multiclasses(data, lambda multiclass:
                                   multiclass["system"] == system
                                   and multiclass["value"] == value)
    cleared = assign_value(data, matching_uids(data, system, value),
                           system, "")
    return cleared


def rename_loose_object(data, key, kind, name, faces=1):
    key = _text(key)
    name = _text(name)
    if not key.startswith(("loose-solid:", "loose-face:")):
        return None
    items = data.setdefault("loose_items", {})
    if not name:
        items.pop(key, None)
        return ""
    items[key] = {
        "kind": _text(kind) or "Loose face",
        "name": name,
        "faces": faces or 1,
    }
    return name


def rename_group_object(group, name):
    name = _text(name)
    if group is None or not name:
        return False
    for attr in ("name", "title"):
        try:
            setattr(group, attr, name)
        except Exception:
            continue
        if _text(_attr(group, attr)) == name:
            return True
    setter = getattr(group, "set_name", None) or getattr(
        group, "rename", None)
    if callable(setter):
        try:
            setter(name)
        except Exception:
            return False
        return group_name(group) == name
    return False


# ---------------------------------------------------------------------------
# Python calculation: a Value starting with "=" is a formula.
# ---------------------------------------------------------------------------

def is_formula(value):
    return _text(value).startswith("=")


_MATH_NAMES = (
    "sqrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2",
    "sinh", "cosh", "tanh", "log", "log10", "log2", "exp",
    "floor", "ceil", "fabs", "hypot", "degrees", "radians",
    "gcd", "factorial",
)

_FORMULA_FUNCTIONS = {
    name: getattr(math, name) for name in _MATH_NAMES
    if hasattr(math, name)
}
_FORMULA_FUNCTIONS.update({
    "abs": abs, "min": min, "max": max, "round": round,
    "int": int, "float": float, "str": str, "len": len,
    "upper": lambda s: str(s).upper(),
    "lower": lambda s: str(s).lower(),
})

_FORMULA_NODES = (
    ast.Expression, ast.Module, ast.Assign, ast.Expr, ast.Store,
    ast.BinOp, ast.UnaryOp, ast.BoolOp, ast.Compare,
    ast.IfExp, ast.Call, ast.Name, ast.Load, ast.Constant,
    ast.Subscript, ast.Tuple, ast.List,
    ast.Add, ast.Sub, ast.Mult, ast.Div, ast.FloorDiv, ast.Mod,
    ast.Pow, ast.USub, ast.UAdd, ast.Not, ast.And, ast.Or,
    ast.Eq, ast.NotEq, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
    ast.In, ast.NotIn,
)


def _check_formula(tree, names):
    if isinstance(tree, ast.Module):
        for statement in tree.body[:-1]:
            if not isinstance(statement, ast.Assign) or \
                    len(statement.targets) != 1 or not isinstance(
                        statement.targets[0], ast.Name):
                raise ValueError(
                    "only name = expression assignments may precede "
                    "the final expression")
            target = statement.targets[0].id
            if target in names:
                raise ValueError(
                    "%r is already defined and cannot be assigned"
                    % target)
            names = names | {target}
        if not tree.body or not isinstance(tree.body[-1], ast.Expr):
            raise ValueError(
                "a formula must end with an expression")
    for node in ast.walk(tree):
        if not isinstance(node, _FORMULA_NODES):
            raise ValueError(
                "%s is not allowed in a formula"
                % type(node).__name__)
        if isinstance(node, ast.Name) and node.id not in names:
            raise ValueError("unknown name %r" % node.id)
        if isinstance(node, ast.Call) and not (
                isinstance(node.func, ast.Name)
                and node.func.id in set(_FORMULA_FUNCTIONS) | {"value"}):
            raise ValueError(
                "only %s may be called"
                % ", ".join(sorted(_FORMULA_FUNCTIONS) + ["value"]))


def format_result(result):
    if isinstance(result, bool):
        return "true" if result else "false"
    if isinstance(result, float):
        if result == int(result) and abs(result) < 1e15:
            return str(int(result))
        return repr(round(result, 10))
    return str(result)


def evaluate_formula(formula, variables):
    expression = _text(formula)[1:].strip()
    if not expression:
        raise ValueError("empty formula")
    namespace = dict(_FORMULA_FUNCTIONS)
    namespace.update({"pi": math.pi, "e": math.e, "tau": math.tau})
    namespace.update(variables)
    try:
        if ";" in expression:
            tree = ast.parse(expression, mode="exec")
            _check_formula(tree, set(namespace))
            body = tree.body
            if len(body) > 1:
                assignments = ast.Module(body=body[:-1],
                                         type_ignores=[])
                ast.fix_missing_locations(assignments)
                exec(compile(assignments,
                             "<multiclass formula>", "exec"),
                     {"__builtins__": {}}, namespace)
            final = ast.Expression(body[-1].value)
            ast.fix_missing_locations(final)
            result = eval(compile(final, "<multiclass formula>",
                                  "eval"),
                          {"__builtins__": {}}, namespace)
        else:
            tree = ast.parse(expression, mode="eval")
            _check_formula(tree, set(namespace))
            result = eval(compile(tree, "<multiclass formula>",
                                  "eval"),
                          {"__builtins__": {}}, namespace)
    except ValueError:
        raise
    except SyntaxError as error:
        raise ValueError("syntax error: %s" % error.msg)
    except Exception as error:
        raise ValueError("%s: %s" % (type(error).__name__, error))
    return format_result(result)


# ---------------------------------------------------------------------------
# Groups, selection and visibility, read defensively from the host.
# ---------------------------------------------------------------------------

def _resolved(value):
    if callable(value):
        try:
            return value()
        except Exception:
            return None
    return value


def _attr(obj, *names):
    for name in names:
        try:
            value = getattr(obj, name, None)
        except Exception:
            value = None
        value = _resolved(value)
        if value is not None:
            return value
    return None


def _as_list(value):
    value = _resolved(value)
    if value is None:
        return []
    if isinstance(value, dict):
        return list(value.values())
    try:
        return list(value)
    except Exception:
        return []


def group_uid(group):
    uid = _attr(group, "uid", "guid", "id")
    if uid is not None and _text(uid):
        return _text(uid)
    name = _text(_attr(group, "name", "title")) or "group"
    return "name:" + name


def group_name(group):
    return _text(_attr(group, "name", "title")) or "(unnamed group)"


def all_groups(scene):
    found = []
    seen = set()

    def visit(group):
        if group is None or id(group) in seen:
            return
        seen.add(id(group))
        found.append(group)
        for child in _as_list(_attr(group, "children", "groups")):
            visit(child)

    for group in _as_list(_attr(scene, "groups")):
        visit(group)
    return found


def is_group(item):
    if item is None:
        return False
    if _attr(item, "uid") is not None:
        return True
    return (_attr(item, "mesh") is not None
            or _attr(item, "children") is not None) \
        and _attr(item, "loop") is None


def group_visible(group):
    hidden = _attr(group, "hidden")
    if isinstance(hidden, bool):
        return not hidden
    visible = _attr(group, "visible")
    if isinstance(visible, bool):
        return visible
    return True


def set_group_visible(group, visible):
    done = False
    try:
        group.hidden = not visible
        done = True
    except Exception:
        pass
    try:
        group.visible = bool(visible)
        done = True
    except Exception:
        pass
    return done


def group_layer(group):
    layer = _attr(group, "layer", "layer_name")
    if layer is None:
        return ""
    name = _attr(layer, "name", "title")
    return _text(name) if name else _text(layer)


# ---------------------------------------------------------------------------
# Components and loose geometry: solids and faces without a group.
# ---------------------------------------------------------------------------

def _point(vertex):
    pos = _attr(vertex, "position", "pos", "point")
    if pos is None:
        pos = vertex
    coords = []
    for name in ("x", "y", "z"):
        value = _attr(pos, name)
        if value is None:
            try:
                value = pos["xyz".index(name)]
            except Exception:
                value = 0.0
        coords.append(round(float(value), 6))
    return tuple(coords)


def face_points(face):
    loop = _attr(face, "loop", "vertices", "points")
    points = []
    for item in _as_list(loop):
        vertex = _attr(item, "vertex", "start", "point")
        points.append(_point(vertex if vertex is not None else item))
    return points


def _signature(parts):
    text = ";".join(",".join("%.6f" % c for c in part)
                    for part in parts)
    return hashlib.sha256(text.encode("ascii")).hexdigest()[:16]


def face_key(face):
    return "loose-face:" + _signature(sorted(face_points(face)))


def loose_mesh(scene):
    return _attr(scene, "loose_mesh")


def loose_faces(scene):
    return _as_list(_attr(loose_mesh(scene), "faces"))


def loose_solids(scene):
    faces = loose_faces(scene)
    by_point = {}
    for index, face in enumerate(faces):
        for point in set(face_points(face)):
            by_point.setdefault(point, []).append(index)
    seen = set()
    solids = []
    for start in range(len(faces)):
        if start in seen:
            continue
        stack = [start]
        component = []
        while stack:
            index = stack.pop()
            if index in seen:
                continue
            seen.add(index)
            component.append(index)
            for point in set(face_points(faces[index])):
                stack.extend(by_point.get(point, []))
        edge_count = {}
        volume = 0.0
        for index in component:
            points = face_points(faces[index])
            for a, b in zip(points, points[1:] + points[:1]):
                edge = tuple(sorted((a, b)))
                edge_count[edge] = edge_count.get(edge, 0) + 1
            for i in range(1, len(points) - 1):
                a, b, c = points[0], points[i], points[i + 1]
                volume += (a[0] * (b[1] * c[2] - b[2] * c[1])
                           - a[1] * (b[0] * c[2] - b[2] * c[0])
                           + a[2] * (b[0] * c[1] - b[1] * c[0])) / 6.0
        if component and all(n == 2 for n in edge_count.values()) \
                and abs(volume) > 1e-9:
            solid_faces = [faces[i] for i in component]
            parts = sorted(tuple(sorted(face_points(f)))
                           for f in solid_faces)
            flat = [point for part in parts for point in part]
            solids.append({
                "key": "loose-solid:" + _signature(flat),
                "kind": "Loose solid",
                "faces": solid_faces,
                "volume": abs(volume),
            })
    return solids


def is_component(group):
    for name in ("component", "component_definition", "definition",
                 "instance_of", "is_component", "is_instance"):
        value = _attr(group, name)
        if value:
            return True
    kind = _text(_attr(group, "kind", "type", "entity_type")).lower()
    return "component" in kind or "instance" in kind


def group_key(scene, group):
    uid = group_uid(group)
    same = [g for g in all_groups(scene) if group_uid(g) == uid]
    if len(same) <= 1:
        return uid
    mesh = _attr(group, "mesh")
    points = [point for face in _as_list(_attr(mesh, "faces"))
              for point in face_points(face)]
    if not points:
        return uid + "@" + group_name(group)
    centre = tuple(round(sum(p[i] for p in points) / len(points), 4)
                   for i in range(3))
    return "%s@%.4f,%.4f,%.4f" % ((uid,) + centre)


def face_visible(face):
    hidden = _attr(face, "hidden")
    if isinstance(hidden, bool):
        return not hidden
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict):
        if isinstance(attrs.get("hidden"), bool):
            return not attrs["hidden"]
        if isinstance(attrs.get("visible"), bool):
            return attrs["visible"]
    visible = _attr(face, "visible")
    if isinstance(visible, bool):
        return visible
    return True


def set_face_visible(face, visible):
    done = False
    for attr, value in (("hidden", not visible),
                        ("visible", bool(visible))):
        try:
            setattr(face, attr, value)
            done = True
        except Exception:
            pass
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict):
        attrs["hidden"] = not visible
        done = True
    return done


def set_face_opacity(face, opacity):
    for attr in ("opacity", "alpha"):
        try:
            setattr(face, attr, float(opacity))
        except Exception:
            pass
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict):
        attrs["opacity"] = float(opacity)


def set_face_color(face, rgb):
    if rgb is None:
        return
    try:
        face.color = rgb
    except Exception:
        pass
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict):
        attrs["color"] = rgb


def edge_visible(edge):
    hidden = _attr(edge, "hidden")
    if isinstance(hidden, bool):
        return not hidden
    attrs = getattr(edge, "attrs", None)
    if isinstance(attrs, dict):
        if isinstance(attrs.get("hidden"), bool):
            return not attrs["hidden"]
        if isinstance(attrs.get("visible"), bool):
            return attrs["visible"]
    visible = _attr(edge, "visible")
    if isinstance(visible, bool):
        return visible
    return True


def set_edge_visible(edge, visible):
    done = False
    for attr, value in (("hidden", not visible),
                        ("visible", bool(visible))):
        try:
            setattr(edge, attr, value)
            done = True
        except Exception:
            pass
    attrs = getattr(edge, "attrs", None)
    if isinstance(attrs, dict):
        attrs["hidden"] = not visible
        done = True
    return done


def edge_points(edge):
    points = []
    for name in ("v0", "v1", "start", "end", "a", "b", "vertices", "points"):
        value = _attr(edge, name)
        items = _as_list(value) if name in ("vertices", "points") \
            else ([value] if value is not None else [])
        for item in items:
            vertex = _attr(item, "vertex", "start", "point")
            pt = _point(vertex if vertex is not None else item)
            if pt not in points:
                points.append(pt)
    return points


def edge_length(edge):
    pts = edge_points(edge)
    if len(pts) >= 2:
        total = 0.0
        for i in range(len(pts) - 1):
            a, b = pts[i], pts[i + 1]
            total += math.sqrt(sum((b[j] - a[j]) ** 2 for j in range(3)))
        return total
    return 0.0


def loose_edges_for_faces(scene, faces):
    face_point_sets = [set(face_points(face)) for face in faces]
    edges = []
    for edge in _as_list(_attr(loose_mesh(scene), "edges")):
        points = set(edge_points(edge))
        if points and any(points.issubset(point_set)
                          for point_set in face_point_sets):
            edges.append(edge)
    return edges


def face_layer(face):
    layer = _attr(face, "layer", "layer_name")
    if layer is None:
        attrs = getattr(face, "attrs", None)
        if isinstance(attrs, dict):
            layer = attrs.get("layer")
    if layer is None:
        return ""
    name = _attr(layer, "name", "title")
    return _text(name) if name else _text(layer)


def _is_vis_proxy_group(group, proxy_uids=None):
    if group is None:
        return False
    uid = _text(_attr(group, "uid", "guid", "id"))
    name = _text(_attr(group, "name", "title"))
    if uid.startswith(VIS_PROXY_PREFIX) or name.startswith(VIS_PROXY_PREFIX):
        return True
    if proxy_uids and uid and uid in proxy_uids:
        return True
    return False


def all_entities(scene, data=None):
    entities = []
    for group in all_groups(scene):
        if _is_vis_proxy_group(group):
            continue
        entities.append({
            "key": group_key(scene, group),
            "kind": "Component" if is_component(group) else "Group",
            "name": group_name(group),
            "layer": group_layer(group),
            "visible": group_visible(group),
            "group": group,
            "faces": _as_list(_attr(_attr(group, "mesh"), "faces")),
            "edges": _as_list(_attr(_attr(group, "mesh"), "edges")),
        })
    solids = loose_solids(scene)
    in_solid = {id(face) for solid in solids for face in solid["faces"]}
    stored = (data or {}).get("loose_items", {})
    for index, solid in enumerate(solids, 1):
        meta = stored.get(solid["key"], {})
        entities.append({
            "key": solid["key"],
            "kind": "Loose solid",
            "name": meta.get("name") or "Loose solid %d" % index,
            "layer": face_layer(solid["faces"][0])
            if solid["faces"] else "",
            "visible": all(face_visible(f) for f in solid["faces"]),
            "group": None,
            "faces": solid["faces"],
            "edges": loose_edges_for_faces(scene, solid["faces"]),
        })
    loose_index = 0
    for face in loose_faces(scene):
        if id(face) in in_solid:
            continue
        loose_index += 1
        key = face_key(face)
        meta = stored.get(key, {})
        entities.append({
            "key": key,
            "kind": "Loose face",
            "name": meta.get("name") or "Loose face %d" % loose_index,
            "layer": face_layer(face),
            "visible": face_visible(face),
            "group": None,
            "faces": [face],
            "edges": loose_edges_for_faces(scene, [face]),
        })
    return entities


def selected_entities(scene, selection, data=None):
    entities = all_entities(scene, data)
    by_group = {id(e["group"]): e for e in entities if e["group"]}
    by_face = {}
    for entity in entities:
        for face in entity["faces"]:
            by_face[id(face)] = entity
    group_face_owner = {}
    for group in all_groups(scene):
        mesh = _attr(group, "mesh")
        for face in _as_list(_attr(mesh, "faces")):
            group_face_owner[id(face)] = group
        for edge in _as_list(_attr(mesh, "edges")):
            group_face_owner[id(edge)] = group
    loose_edge_faces = {}
    mesh = loose_mesh(scene)
    for edge in _as_list(_attr(mesh, "edges")):
        points = set(edge_points(edge))
        for face in loose_faces(scene):
            if points and points.issubset(set(face_points(face))):
                loose_edge_faces.setdefault(id(edge), []).append(face)
    found = []
    seen = set()

    def add(entity):
        if entity is not None and entity["key"] not in seen:
            seen.add(entity["key"])
            found.append(entity)

    for item in selection or ():
        if id(item) in by_group:
            add(by_group[id(item)])
        elif id(item) in by_face:
            add(by_face[id(item)])
        elif id(item) in group_face_owner:
            add(by_group.get(id(group_face_owner[id(item)])))
        elif id(item) in loose_edge_faces:
            for face in loose_edge_faces[id(item)]:
                add(by_face.get(id(face)))
        elif is_group(item):
            add({"key": group_key(scene, item),
                 "kind": "Component" if is_component(item) else "Group",
                 "name": group_name(item), "layer": group_layer(item),
                 "visible": group_visible(item), "group": item,
                 "faces": _as_list(_attr(_attr(item, "mesh"),
                                         "faces")),
                 "edges": _as_list(_attr(_attr(item, "mesh"),
                                         "edges"))})
    return found


def entity_metrics(entity):
    points = []
    area = 0.0
    volume = 0.0
    perimeter = 0.0
    for face in entity.get("faces", []):
        polygon = face_points(face)
        points.extend(polygon)
        for a, b in zip(polygon, polygon[1:] + polygon[:1]):
            perimeter += math.sqrt(
                sum((b[i] - a[i]) ** 2 for i in range(3)))
        for i in range(1, len(polygon) - 1):
            a, b, c = polygon[0], polygon[i], polygon[i + 1]
            ux, uy, uz = (b[0] - a[0], b[1] - a[1], b[2] - a[2])
            vx, vy, vz = (c[0] - a[0], c[1] - a[1], c[2] - a[2])
            cx = uy * vz - uz * vy
            cy = uz * vx - ux * vz
            cz = ux * vy - uy * vx
            area += 0.5 * math.sqrt(cx * cx + cy * cy + cz * cz)
            volume += (a[0] * (b[1] * c[2] - b[2] * c[1])
                       - a[1] * (b[0] * c[2] - b[2] * c[0])
                       + a[2] * (b[0] * c[1] - b[1] * c[0])) / 6.0
    edge_total = sum(edge_length(e) for e in entity.get("edges", []))
    line_length = edge_total if edge_total > 0 else perimeter
    if points:
        lows = [min(p[i] for p in points) for i in range(3)]
        highs = [max(p[i] for p in points) for i in range(3)]
        center = tuple((lows[i] + highs[i]) / 2.0 for i in range(3))
        size = tuple(highs[i] - lows[i] for i in range(3))
    else:
        lows = [0.0, 0.0, 0.0]
        highs = [0.0, 0.0, 0.0]
        center = (0.0, 0.0, 0.0)
        size = (0.0, 0.0, 0.0)
    return {
        "faces": len(entity.get("faces", [])),
        "edges": len(entity.get("edges", [])),
        "area": area,
        "volume": abs(volume),
        "line_length": line_length,
        "center": center,
        "x": center[0], "y": center[1], "z": center[2],
        "dx": size[0], "dy": size[1], "dz": size[2],
        "width": size[0], "depth": size[1], "height": size[2],
        "perimeter": perimeter,
        "diagonal": math.sqrt(sum(v * v for v in size)),
        "min_x": lows[0], "min_y": lows[1], "min_z": lows[2],
        "max_x": highs[0], "max_y": highs[1], "max_z": highs[2],
    }


def extract_viewport_measurement(mode, entities, selection=()):
    if mode == "Line / set of lines":
        selected_edge_len = 0.0
        seen_edge_ids = set()
        for item in selection or ():
            pts = edge_points(item)
            if len(pts) >= 2 and id(item) not in seen_edge_ids:
                seen_edge_ids.add(id(item))
                selected_edge_len += edge_length(item)
        if selected_edge_len > 0:
            return format_result(selected_edge_len)
        total = 0.0
        for entity in entities:
            m = entity_metrics(entity)
            total += m["line_length"]
        return format_result(total)

    if mode == "Area / set":
        total = 0.0
        for entity in entities:
            m = entity_metrics(entity)
            total += m["area"]
        return format_result(total)

    if mode == "Volume / set":
        total = 0.0
        for entity in entities:
            m = entity_metrics(entity)
            total += m["volume"]
        return format_result(total)

    return ""


def formula_variables(scene, data, entity, depth=0):
    entry = dict(data["assignments"].get(entity["key"], {}))

    def value(system):
        raw = entry.get(_text(system), "")
        if is_formula(raw) and depth < 4:
            raw = evaluate_formula(
                raw, formula_variables(scene, data, entity,
                                       depth + 1))
        try:
            number = float(raw)
        except (TypeError, ValueError):
            return raw
        return int(number) if number == int(number) else number

    variables = {
        "name": entity["name"],
        "kind": entity["kind"],
        "layer": entity["layer"],
        "visible": bool(entity["visible"]),
        "systems": entry,
        "value": value,
    }
    variables.update(entity_metrics(entity))
    return variables


def resolved_value(scene, data, entity, system):
    raw = data["assignments"].get(entity["key"], {}).get(system, "")
    if not is_formula(raw):
        return raw
    try:
        return evaluate_formula(
            raw, formula_variables(scene, data, entity))
    except ValueError:
        return raw


def apply_visibility(entities, desired):
    visible_face_ids = set()
    visible_edge_ids = set()
    for entity in entities:
        want = desired.get(entity["key"])
        for face in entity.get("faces", []):
            if want is True or (want is None and face_visible(face)):
                visible_face_ids.add(id(face))
        for edge in entity.get("edges", []):
            if want is True or (want is None and edge_visible(edge)):
                visible_edge_ids.add(id(edge))
    for entity in entities:
        if entity["key"] not in desired:
            continue
        want = bool(desired[entity["key"]])
        if entity.get("group") is not None:
            set_group_visible(entity["group"], want)
        for face in entity.get("faces", []):
            set_face_visible(face, want or id(face) in visible_face_ids)
        for edge in entity.get("edges", []):
            set_edge_visible(edge, want or id(edge) in visible_edge_ids)


# ---------------------------------------------------------------------------
# Visualization engine: baseline appearance and visual behaviours.
# ---------------------------------------------------------------------------

def _vis_json_safe(value):
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    if isinstance(value, (list, tuple)):
        return [_vis_json_safe(item) for item in value]
    channels = []
    for name in ("r", "g", "b", "a"):
        channel = _attr(value, name)
        if channel is None:
            break
        channels.append(_vis_json_safe(channel))
    if len(channels) >= 3:
        return channels
    return None


def _vis_face_color(face):
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict) and "color" in attrs:
        return _vis_json_safe(attrs.get("color"))
    return _vis_json_safe(_attr(face, "color"))


def _vis_set_face_color(face, color):
    attrs = getattr(face, "attrs", None)
    if color is None:
        if isinstance(attrs, dict):
            attrs.pop("color", None)
        try:
            face.color = None
        except Exception:
            pass
        return
    value = tuple(color) if isinstance(color, (list, tuple)) else color
    try:
        face.color = value
    except Exception:
        pass
    if isinstance(attrs, dict):
        attrs["color"] = value


def _vis_face_opacity(face):
    attrs = getattr(face, "attrs", None)
    if isinstance(attrs, dict) and "opacity" in attrs:
        return _vis_json_safe(attrs.get("opacity"))
    return _vis_json_safe(_attr(face, "opacity", "alpha"))


def _vis_face_baseline_key(index, face):
    return "%d:%s" % (index, _signature(sorted(face_points(face))))


def _vis_edge_baseline_key(index, edge):
    return "%d:%s" % (index, _signature(sorted(edge_points(edge))))


def _vis_capture_entity_baseline(entity):
    return {
        "group_visible": group_visible(entity["group"])
                         if entity.get("group") is not None else None,
        "faces": {
            _vis_face_baseline_key(index, face): {
                "visible": face_visible(face),
                "color": _vis_face_color(face),
                "opacity": _vis_face_opacity(face),
            }
            for index, face in enumerate(entity.get("faces", []))
        },
        "edges": {
            _vis_edge_baseline_key(index, edge): {
                "visible": edge_visible(edge),
            }
            for index, edge in enumerate(entity.get("edges", []))
        },
    }


def _vis_ensure_baseline(vis_data, entities):
    baseline = vis_data.setdefault("baseline", {})
    added = 0
    for entity in entities:
        if entity["key"] not in baseline:
            baseline[entity["key"]] = _vis_capture_entity_baseline(entity)
            added += 1
    return added


def _vis_restore_baseline(vis_data, entities):
    baseline = vis_data.get("baseline", {})
    restored = 0
    for entity in entities:
        saved = baseline.get(entity["key"]) \
            if isinstance(baseline, dict) else None
        if not isinstance(saved, dict):
            continue
        restored += 1
        if entity.get("group") is not None \
                and isinstance(saved.get("group_visible"), bool):
            set_group_visible(entity["group"], saved["group_visible"])
        saved_faces = saved.get("faces", {})
        for index, face in enumerate(entity.get("faces", [])):
            state = saved_faces.get(_vis_face_baseline_key(index, face))
            if not isinstance(state, dict):
                continue
            set_face_visible(face, bool(state.get("visible")))
            _vis_set_face_color(face, state.get("color"))
            opacity = state.get("opacity")
            set_face_opacity(
                face,
                opacity if isinstance(opacity, (int, float)) else 1.0)
        saved_edges = saved.get("edges", {})
        for index, edge in enumerate(entity.get("edges", [])):
            state = saved_edges.get(_vis_edge_baseline_key(index, edge))
            if isinstance(state, dict):
                set_edge_visible(edge, bool(state.get("visible")))
    return restored


def _vis_set_selection(viewport, scene, app, items):
    for owner in (viewport, scene, app):
        if owner is None:
            continue
        selection = getattr(owner, "selection", None)
        try:
            if isinstance(selection, set):
                selection.clear()
                selection.update(items)
                return True
            if isinstance(selection, list):
                selection[:] = list(items)
                return True
        except Exception:
            continue
    return False


def _vis_descendant_group_ids(group):
    found = set()
    stack = _as_list(_attr(group, "children", "groups"))
    while stack:
        child = stack.pop()
        if child is None or id(child) in found:
            continue
        found.add(id(child))
        stack.extend(_as_list(_attr(child, "children", "groups")))
    return found


def vis_matching_matches(scene, data, entity, item):
    """True when the entity is framed by the Matching.

    A Matching without rules frames every object only when it is the
    default 'All' Matching, mirroring the Multiclass scope semantics.
    """
    if item is None:
        return False
    if not matching_has_multiclasses(item):
        return item.get("name") == DEFAULT_MATCHING_NAME
    return matching_matches_entity(scene, data, entity, item)


def _vis_vec3(value):
    if value is None:
        return None
    coords = []
    for name in ("x", "y", "z"):
        val = _attr(value, name)
        if val is None:
            try:
                val = value["xyz".index(name)]
            except Exception:
                return None
        coords.append(float(val))
    return tuple(coords)


def _vis_active_section_box(scene):
    method = getattr(scene, "active_section_box", None)
    if callable(method):
        try:
            return method()
        except Exception:
            return None
    return None


def _vis_active_section_plane(scene):
    method = getattr(scene, "active_section", None)
    if callable(method):
        try:
            return method()
        except Exception:
            return None
    return None


def _vis_find_section_item(scene, attr_name, saved):
    if not isinstance(saved, dict):
        return None
    uid = saved.get("uid")
    name = saved.get("name")
    for item in _as_list(getattr(scene, attr_name, None)):
        if uid is not None and _attr(item, "uid") == uid:
            return item
        if name and _text(_attr(item, "name")) == _text(name):
            return item
    return None


def _vis_section_box_record(box):
    lo = _vis_vec3(_attr(box, "lo"))
    hi = _vis_vec3(_attr(box, "hi"))
    return {
        "uid": _attr(box, "uid"),
        "name": _text(_attr(box, "name")) or ("Section box %s" % _attr(box, "uid")),
        "lo": list(lo) if lo is not None else None,
        "hi": list(hi) if hi is not None else None,
    }


def _vis_section_plane_record(plane):
    origin = _vis_vec3(_attr(plane, "origin", "point", "pos"))
    normal = _vis_vec3(_attr(plane, "normal"))
    return {
        "uid": _attr(plane, "uid"),
        "name": _text(_attr(plane, "name")) or ("Section plane %s" % _attr(plane, "uid")),
        "origin": list(origin) if origin is not None else None,
        "normal": list(normal) if normal is not None else None,
    }


def vis_available_section_modes(scene):
    """Return Section choices: Follow cut, Ignore cut, plus each Box/Plane in scene."""
    modes = list(SECTION_MODES)
    if scene is None:
        return modes
    for idx, box in enumerate(_as_list(getattr(scene, "section_boxes", None)), 1):
        bname = _text(_attr(box, "name")) or ("Section box %d" % idx)
        label = "Box: " + bname
        if label not in modes:
            modes.append(label)
    for idx, plane in enumerate(_as_list(getattr(scene, "section_planes", None)), 1):
        pname = _text(_attr(plane, "name")) or ("Section plane %d" % idx)
        label = "Plane: " + pname
        if label not in modes:
            modes.append(label)
    return modes


def _vis_resolve_section_record(scene, mode, active_record):
    """Resolve a Matching's section mode string into a section_record dict or None."""
    mode = _text(mode) or DEFAULT_SECTION_MODE
    if mode == "Ignore cut":
        return None
    if mode == "Follow cut":
        if isinstance(active_record, dict) and (
                active_record.get("box") or active_record.get("plane")):
            return active_record
        return None
    if mode.startswith("Box:"):
        target_name = _text(mode[4:])
        for idx, box in enumerate(_as_list(getattr(scene, "section_boxes", None)), 1):
            bname = _text(_attr(box, "name")) or ("Section box %d" % idx)
            if bname == target_name:
                return {"box": _vis_section_box_record(box), "plane": None}
        return None
    if mode.startswith("Plane:"):
        target_name = _text(mode[6:])
        for idx, plane in enumerate(_as_list(getattr(scene, "section_planes", None)), 1):
            pname = _text(_attr(plane, "name")) or ("Section plane %d" % idx)
            if pname == target_name:
                return {"box": None, "plane": _vis_section_plane_record(plane)}
        return None
    return None


def _vis_capture_section_baseline(scene, vis_data):
    """Record the active IngeTrazo SectionBox / SectionPlane and refresh its live bounds."""
    saved = vis_data.get("baseline_section")
    if not isinstance(saved, dict):
        saved = {"box": None, "plane": None}
    record = {"box": saved.get("box"), "plane": saved.get("plane")}

    live_box = _vis_active_section_box(scene)
    if live_box is None and isinstance(record.get("box"), dict):
        live_box = _vis_find_section_item(scene, "section_boxes", record["box"])
    if live_box is not None:
        record["box"] = _vis_section_box_record(live_box)

    live_plane = _vis_active_section_plane(scene)
    if live_plane is None and isinstance(record.get("plane"), dict):
        live_plane = _vis_find_section_item(scene, "section_planes", record["plane"])
    if live_plane is not None:
        record["plane"] = _vis_section_plane_record(live_plane)

    vis_data["baseline_section"] = record
    return record


def _vis_bump_sections(scene):
    bump = getattr(scene, "bump_sections", None)
    if callable(bump):
        try:
            bump()
        except Exception:
            pass


def _vis_set_native_sections(scene, box=None, plane=None):
    changed = False
    setter_box = getattr(scene, "set_active_section_box", None)
    if callable(setter_box):
        try:
            setter_box(box)
            changed = True
        except Exception:
            pass
    setter_plane = getattr(scene, "set_active_section", None)
    if callable(setter_plane):
        try:
            setter_plane(plane)
            changed = True
        except Exception:
            pass
    if changed:
        _vis_bump_sections(scene)
    return changed


def _vis_restore_section_baseline(scene, vis_data):
    saved = vis_data.get("baseline_section")
    if not isinstance(saved, dict):
        return False
    box_info = saved.get("box")
    plane_info = saved.get("plane")
    if not box_info and not plane_info:
        return False
    box = _vis_find_section_item(scene, "section_boxes", box_info)
    plane = _vis_find_section_item(scene, "section_planes", plane_info)
    return _vis_set_native_sections(scene, box=box, plane=plane)


def _vis_transform_point(pt, xform):
    if xform is None:
        return pt
    map_fn = getattr(xform, "map", None)
    if callable(map_fn):
        try:
            from PySide6.QtGui import QVector3D
            mapped = map_fn(QVector3D(pt[0], pt[1], pt[2]))
            return (float(mapped.x()), float(mapped.y()), float(mapped.z()))
        except Exception:
            pass
    try:
        if len(xform) == 4 and len(xform[0]) == 4:
            x, y, z = pt
            return (
                float(xform[0][0] * x + xform[0][1] * y + xform[0][2] * z + xform[0][3]),
                float(xform[1][0] * x + xform[1][1] * y + xform[1][2] * z + xform[1][3]),
                float(xform[2][0] * x + xform[2][1] * y + xform[2][2] * z + xform[2][3]),
            )
    except Exception:
        pass
    return pt


def _vis_world_points(pts, group):
    if group is None or not pts:
        return pts
    xform = _attr(group, "xform")
    if xform is None:
        return pts
    return [_vis_transform_point(p, xform) for p in pts]


def _vis_entity_points(entity):
    group = entity.get("group")
    pts = []
    for face in entity.get("faces", []):
        pts.extend(_vis_world_points(face_points(face), group))
    if not pts:
        for edge in entity.get("edges", []):
            pts.extend(_vis_world_points(edge_points(edge), group))
    return pts


def _vis_points_pass_section(pts, section_record, eps=1e-6):
    """True when all vertices lie inside the saved SectionBox / kept side of SectionPlane."""
    if not isinstance(section_record, dict) or not pts:
        return True
    box_info = section_record.get("box")
    if isinstance(box_info, dict):
        lo = box_info.get("lo")
        hi = box_info.get("hi")
        if lo and hi and len(lo) == 3 and len(hi) == 3:
            if not all(
                lo[0] - eps <= p[0] <= hi[0] + eps
                and lo[1] - eps <= p[1] <= hi[1] + eps
                and lo[2] - eps <= p[2] <= hi[2] + eps
                for p in pts
            ):
                return False
    plane_info = section_record.get("plane")
    if isinstance(plane_info, dict):
        origin = plane_info.get("origin")
        normal = plane_info.get("normal")
        if origin and normal and len(origin) == 3 and len(normal) == 3:
            ox, oy, oz = origin
            nx, ny, nz = normal
            if not all((p[0] - ox) * nx + (p[1] - oy) * ny
                       + (p[2] - oz) * nz >= -eps for p in pts):
                return False
    return True


def _vis_entity_passes_section(entity, section_record):
    """Non-destructive whole-object check: True only if the entire object is inside."""
    if not isinstance(section_record, dict):
        return True
    pts = _vis_entity_points(entity)
    if not pts:
        return True
    return _vis_points_pass_section(pts, section_record)


def _vis_section_planes_list(section_record):
    """Return [(origin, normal), ...] for active SectionBox (6 planes) and SectionPlane (1 plane)."""
    planes = []
    if not isinstance(section_record, dict):
        return planes
    box_info = section_record.get("box")
    if isinstance(box_info, dict):
        lo = box_info.get("lo")
        hi = box_info.get("hi")
        if lo and hi and len(lo) == 3 and len(hi) == 3:
            planes.extend([
                ((float(lo[0]), 0.0, 0.0), (1.0, 0.0, 0.0)),
                ((float(hi[0]), 0.0, 0.0), (-1.0, 0.0, 0.0)),
                ((0.0, float(lo[1]), 0.0), (0.0, 1.0, 0.0)),
                ((0.0, float(hi[1]), 0.0), (0.0, -1.0, 0.0)),
                ((0.0, 0.0, float(lo[2])), (0.0, 0.0, 1.0)),
                ((0.0, 0.0, float(hi[2])), (0.0, 0.0, -1.0)),
            ])
    plane_info = section_record.get("plane")
    if isinstance(plane_info, dict):
        origin = plane_info.get("origin")
        normal = plane_info.get("normal")
        if origin and normal and len(origin) == 3 and len(normal) == 3:
            # IngeTrazo 0.6.6 SectionPlane normal points toward the discarded side.
            planes.append((
                (float(origin[0]), float(origin[1]), float(origin[2])),
                (-float(normal[0]), -float(normal[1]), -float(normal[2])),
            ))
    return planes


def _vis_dedupe_poly(pts, eps=1e-6):
    out = []
    for p in pts:
        if not out or sum((p[i] - out[-1][i]) ** 2 for i in range(3)) > eps * eps:
            out.append(p)
    if len(out) >= 2 and sum((out[0][i] - out[-1][i]) ** 2 for i in range(3)) <= eps * eps:
        out.pop()
    return out


def _clip_polygon_halfspace(pts, origin, normal, eps=1e-6):
    """Sutherland-Hodgman clip of a 3D polygon against dot(p - origin, normal) >= 0."""
    if len(pts) < 3:
        return []
    ox, oy, oz = origin
    nx, ny, nz = normal

    def dist(p):
        return (p[0] - ox) * nx + (p[1] - oy) * ny + (p[2] - oz) * nz

    out = []
    prev = pts[-1]
    prev_d = dist(prev)
    for curr in pts:
        curr_d = dist(curr)
        prev_in = prev_d >= -eps
        curr_in = curr_d >= -eps
        if curr_in != prev_in:
            denom = prev_d - curr_d
            if abs(denom) > 1e-12:
                t = prev_d / denom
                t = 0.0 if t < 0.0 else (1.0 if t > 1.0 else t)
                inter = (
                    prev[0] + t * (curr[0] - prev[0]),
                    prev[1] + t * (curr[1] - prev[1]),
                    prev[2] + t * (curr[2] - prev[2]),
                )
                out.append(inter)
        if curr_in:
            out.append(curr)
        prev = curr
        prev_d = curr_d
    out = _vis_dedupe_poly(out, eps=eps)
    return out if len(out) >= 3 else []


def _clip_polygon_section(pts, section_record):
    planes = _vis_section_planes_list(section_record)
    if not planes:
        return list(pts)
    poly = list(pts)
    for origin, normal in planes:
        poly = _clip_polygon_halfspace(poly, origin, normal)
        if not poly:
            return []
    return poly


def _vis_remove_proxies(scene, vis_data):
    """Remove all temporary linked section proxy groups from scene.groups."""
    proxy_uids = set(_as_list(vis_data.get("proxy_uids"))) if isinstance(vis_data, dict) else set()
    groups = getattr(scene, "groups", None)
    removed = 0
    if isinstance(groups, list):
        kept = [g for g in groups if not _is_vis_proxy_group(g, proxy_uids)]
        removed = len(groups) - len(kept)
        if removed:
            groups[:] = kept
    if isinstance(vis_data, dict):
        vis_data["proxy_uids"] = []
    return removed


def _vis_make_proxy_point(p):
    try:
        from PySide6.QtGui import QVector3D
        return QVector3D(float(p[0]), float(p[1]), float(p[2]))
    except Exception:
        return (float(p[0]), float(p[1]), float(p[2]))


def _vis_stitch_cap_loops(segments, tol=1e-4):
    """Stitch unordered 3D segments on a cut plane into closed polygon loops."""
    if not segments:
        return []
    nodes = []

    def node_id(pt):
        for idx, existing in enumerate(nodes):
            if (pt[0] - existing[0]) ** 2 + (pt[1] - existing[1]) ** 2 + (pt[2] - existing[2]) ** 2 <= tol * tol:
                return idx
        nodes.append(pt)
        return len(nodes) - 1

    edges = []
    seen_edges = set()
    adj = {}
    for a, b in segments:
        ia = node_id(a)
        ib = node_id(b)
        if ia == ib:
            continue
        ek = (ia, ib) if ia < ib else (ib, ia)
        if ek in seen_edges:
            continue
        seen_edges.add(ek)
        eid = len(edges)
        edges.append((ia, ib))
        adj.setdefault(ia, []).append((ib, eid))
        adj.setdefault(ib, []).append((ia, eid))

    used = set()
    loops = []
    for eid_start, (start_a, start_b) in enumerate(edges):
        if eid_start in used:
            continue
        used.add(eid_start)
        loop = [start_a, start_b]
        curr = start_b
        while curr != start_a:
            nxt = None
            nxt_eid = None
            for nb, eid in adj.get(curr, ()):
                if eid not in used:
                    nxt = nb
                    nxt_eid = eid
                    break
            if nxt is None:
                break
            used.add(nxt_eid)
            if nxt == start_a:
                break
            loop.append(nxt)
            curr = nxt
        if curr == start_a and len(loop) >= 3:
            loops.append([nodes[i] for i in loop])
        else:
            # Verify final edge closes the loop
            closing = any(nb == start_a for nb, _e in adj.get(curr, ()))
            if closing and len(loop) >= 3:
                loops.append([nodes[i] for i in loop])
    return loops


def _vis_plane_cap_polygons(orig_world_polys, clipped_polys, origin, normal, eps=1e-4):
    """Build closing cap polygons for a clipping plane that actually sliced the object."""
    ox, oy, oz = origin
    nx, ny, nz = normal
    nlen = math.sqrt(nx * nx + ny * ny + nz * nz)
    if nlen < 1e-12:
        return []
    nx, ny, nz = nx / nlen, ny / nlen, nz / nlen

    def dist(p):
        return (p[0] - ox) * nx + (p[1] - oy) * ny + (p[2] - oz) * nz

    # Only cap planes that truly sliced at least one original face.
    actually_sliced = any(
        any(dist(p) < -eps for p in poly)
        and any(dist(p) > eps for p in poly)
        for poly in orig_world_polys
    )
    if not actually_sliced:
        return []

    segments = []
    for poly in clipped_polys:
        n = len(poly)
        if n < 3:
            continue
        for i in range(n):
            a = poly[i]
            b = poly[(i + 1) % n]
            if abs(dist(a)) <= eps and abs(dist(b)) <= eps:
                if (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2 > 1e-10:
                    segments.append((a, b))

    loops = _vis_stitch_cap_loops(segments, tol=eps)
    if loops:
        return loops

    # Fallback: 2D convex hull of on-plane cut points.
    pts = []
    for a, b in segments:
        pts.append(a)
        pts.append(b)
    if len(pts) < 3:
        return []
    ref = (0.0, 0.0, 1.0) if abs(nz) < 0.9 else (1.0, 0.0, 0.0)
    ux = ref[1] * nz - ref[2] * ny
    uy = ref[2] * nx - ref[0] * nz
    uz = ref[0] * ny - ref[1] * nx
    ulen = math.sqrt(ux * ux + uy * uy + uz * uz)
    if ulen < 1e-12:
        return []
    ux, uy, uz = ux / ulen, uy / ulen, uz / ulen
    vx = ny * uz - nz * uy
    vy = nz * ux - nx * uz
    vz = nx * uy - ny * ux

    proj = []
    seen_2d = set()
    for p in pts:
        dx, dy, dz = p[0] - ox, p[1] - oy, p[2] - oz
        u = dx * ux + dy * uy + dz * uz
        v = dx * vx + dy * vy + dz * vz
        key = (round(u, 4), round(v, 4))
        if key not in seen_2d:
            seen_2d.add(key)
            proj.append((u, v, p))
    if len(proj) < 3:
        return []
    proj.sort(key=lambda item: (item[0], item[1]))

    def cross(o, a, b):
        return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])

    lower = []
    for item in proj:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], item) <= 0:
            lower.pop()
        lower.append(item)
    upper = []
    for item in reversed(proj):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], item) <= 0:
            upper.pop()
        upper.append(item)
    hull = lower[:-1] + upper[:-1]
    return [[item[2] for item in hull]] if len(hull) >= 3 else []


def _vis_create_cut_proxy(scene, entity, section_record, style, color,
                          cut_fill=DEFAULT_CUT_FILL_HEX):
    """Create a temporary linked proxy Group containing only clipped polygons of `entity`."""
    group_obj = entity.get("group")
    orig_world_polys = []
    clipped_items = []
    for face in entity.get("faces", []):
        world_poly = _vis_world_points(face_points(face), group_obj)
        if len(world_poly) < 3:
            continue
        orig_world_polys.append(world_poly)
        clipped = _clip_polygon_section(world_poly, section_record)
        if len(clipped) >= 3:
            clipped_items.append((face, clipped))
    if not clipped_items:
        return None

    try:
        from core.mesh import Mesh as HostMesh
    except Exception:
        HostMesh = type(loose_mesh(scene)) if loose_mesh(scene) is not None else None
    if HostMesh is None:
        return None
    try:
        proxy_mesh = HostMesh()
    except Exception:
        return None

    add_face = getattr(proxy_mesh, "add_face", None)
    if not callable(add_face):
        return None

    added_faces = 0
    for orig_face, poly in clipped_items:
        pts_arg = [_vis_make_proxy_point(p) for p in poly]
        try:
            new_face = add_face(pts_arg)
        except Exception:
            try:
                new_face = add_face(poly)
            except Exception:
                continue
        if new_face is None:
            continue
        added_faces += 1
        orig_attrs = getattr(orig_face, "attrs", None)
        new_attrs = getattr(new_face, "attrs", None)
        if isinstance(orig_attrs, dict) and isinstance(new_attrs, dict):
            for k in ("color", "opacity", "texture", "mat"):
                if k in orig_attrs:
                    new_attrs[k] = orig_attrs[k]
        if style == "Wire":
            set_face_visible(new_face, False)
        elif style == "Ghost / X-Ray":
            set_face_opacity(new_face, VIS_GHOST_OPACITY)
        elif style == "Highlight":
            _vis_set_face_color(new_face, VIS_HIGHLIGHT_COLOR)
        elif style == "Colorize" and color is not None:
            _vis_set_face_color(new_face, color)

    if style != "Wire":
        clipped_polys_only = [poly for _f, poly in clipped_items]
        for plane_origin, plane_normal in _vis_section_planes_list(section_record):
            cap_loops = _vis_plane_cap_polygons(
                orig_world_polys, clipped_polys_only, plane_origin, plane_normal)
            for cap_poly in cap_loops:
                cap_args = [_vis_make_proxy_point(p) for p in cap_poly]
                try:
                    cap_face = add_face(cap_args)
                except Exception:
                    try:
                        cap_face = add_face(cap_poly)
                    except Exception:
                        continue
                if cap_face is None:
                    continue
                added_faces += 1
                cap_rgb = _vis_hex_to_rgb_float(cut_fill)
                if style == "Ghost / X-Ray":
                    _vis_set_face_color(cap_face, cap_rgb)
                    set_face_opacity(cap_face, VIS_GHOST_OPACITY)
                elif style == "Highlight":
                    _vis_set_face_color(cap_face, VIS_HIGHLIGHT_COLOR)
                else:
                    _vis_set_face_color(cap_face, cap_rgb)

    if added_faces == 0:
        return None

    HostGroup = None
    try:
        from core.group import Group as HostGroup
    except Exception:
        if scene.groups:
            HostGroup = type(scene.groups[0])
    if HostGroup is None:
        return None

    proxy_uid = VIS_PROXY_PREFIX + _text(entity.get("key"))
    proxy_name = VIS_PROXY_PREFIX + _text(entity.get("name"))
    proxy_group = None
    for factory in (
        lambda: HostGroup(name=proxy_name, mesh=proxy_mesh),
        lambda: HostGroup(proxy_name, proxy_mesh),
        lambda: HostGroup(mesh=proxy_mesh),
        lambda: HostGroup(),
    ):
        try:
            proxy_group = factory()
            break
        except Exception:
            continue
    if proxy_group is None:
        return None
    for attr, val in (("name", proxy_name), ("uid", proxy_uid), ("mesh", proxy_mesh), ("hidden", False)):
        try:
            setattr(proxy_group, attr, val)
        except Exception:
            pass
    groups = getattr(scene, "groups", None)
    if isinstance(groups, list):
        groups.append(proxy_group)
        return proxy_uid
    return None


def apply_visual_composition(scene, vis_data, data, comp,
                             viewport=None, app=None, save=False,
                             selected_matching=None):
    """Apply one saved visual composition; returns (counts, missing).

    Precedence on overlap: the row highlighted in the Visualization table
    wins; otherwise the upper row wins. When any Matching uses
    'Ignore cut', the active IngeTrazo SectionBox/SectionPlane is saved
    in baseline_section, turned off globally, and applied
    non-destructively as visibility filtering only to 'Follow cut' rows.
    """
    comp = clean_visual_composition(comp)
    if scene is None or comp is None:
        return {}, []
    _vis_remove_proxies(scene, vis_data)
    entities = all_entities(scene, data)

    _vis_ensure_baseline(vis_data, entities)
    _vis_restore_baseline(vis_data, entities)

    needs_custom_sections = any(
        layer.get("section", DEFAULT_SECTION_MODE) != DEFAULT_SECTION_MODE
        for layer in comp["layers"])
    section_record = None
    if needs_custom_sections:
        section_record = _vis_capture_section_baseline(scene, vis_data)
        if section_record.get("box") or section_record.get("plane"):
            _vis_set_native_sections(scene, box=None, plane=None)
    elif vis_data.get("baseline_section"):
        _vis_restore_section_baseline(scene, vis_data)

    style_by_key = {}
    section_by_key = {}
    cut_fill_by_key = {}
    priority_by_key = {}
    color_by_key = {}
    resolved = set()
    for entity in entities:
        # Objects framed by no Matching keep the recorded baseline
        # appearance (Normal); no global outside override is applied.
        style_by_key[entity["key"]] = DEFAULT_VISUAL_STYLE
        section_by_key[entity["key"]] = DEFAULT_SECTION_MODE
        cut_fill_by_key[entity["key"]] = DEFAULT_CUT_FILL_HEX
        priority_by_key[entity["key"]] = -1
        color_by_key[entity["key"]] = None

    missing = []
    layer_by_name = {}
    for layer_index, layer in enumerate(comp["layers"]):
        layer_by_name[layer["matching"]] = layer_index
        matching = find_matching(data, layer["matching"])
        if matching is None:
            missing.append(layer["matching"])
            continue
        color = _PALETTE_COLORS[layer_index % len(_PALETTE_COLORS)]
        for entity in entities:
            if vis_matching_matches(scene, data, entity, matching):
                # Upper row wins: keep the first Matching that frames
                # the object and do not let a lower row overwrite it.
                if entity["key"] not in resolved:
                    resolved.add(entity["key"])
                    style_by_key[entity["key"]] = layer["style"]
                    section_by_key[entity["key"]] = layer.get(
                        "section", DEFAULT_SECTION_MODE)
                    cut_fill_by_key[entity["key"]] = _vis_normalize_hex_color(
                        layer.get("cut_fill"))
                    priority_by_key[entity["key"]] = layer_index
                    color_by_key[entity["key"]] = color

    if selected_matching:
        layer_index = layer_by_name.get(selected_matching)
        matching = find_matching(data, selected_matching)
        if layer_index is not None and matching is not None:
            color = _PALETTE_COLORS[layer_index % len(_PALETTE_COLORS)]
            for entity in entities:
                if vis_matching_matches(scene, data, entity, matching):
                    # Explicitly selected row overrides the row order.
                    style_by_key[entity["key"]] = comp["layers"][
                        layer_index]["style"]
                    section_by_key[entity["key"]] = comp["layers"][
                        layer_index].get("section", DEFAULT_SECTION_MODE)
                    cut_fill_by_key[entity["key"]] = _vis_normalize_hex_color(
                        comp["layers"][layer_index].get("cut_fill"))
                    priority_by_key[entity["key"]] = layer_index
                    color_by_key[entity["key"]] = color

    created_proxies = []
    if needs_custom_sections:
        for entity in entities:
            ekey = entity["key"]
            if style_by_key[ekey] == "Hidden":
                continue
            target_record = _vis_resolve_section_record(
                scene, section_by_key[ekey], section_record)
            if not target_record:
                continue
            if _vis_entity_passes_section(entity, target_record):
                continue
            puid = _vis_create_cut_proxy(
                scene, entity, target_record,
                style_by_key[ekey], color_by_key[ekey],
                cut_fill=cut_fill_by_key[ekey])
            if puid:
                created_proxies.append(puid)
            # Hide the original intact object; only the clipped proxy (if any) is shown.
            style_by_key[ekey] = "Hidden"
    vis_data["proxy_uids"] = created_proxies

    face_candidates = {}
    edge_visible = {}
    face_owner_key = {}
    entity_has_edges = {}
    highlight_items = []
    counts = {}
    for entity in entities:
        style = style_by_key[entity["key"]]
        counts[style] = counts.get(style, 0) + 1
        entity_has_edges[entity["key"]] = bool(entity.get("edges"))
        if style == "Highlight":
            if entity.get("group") is not None:
                highlight_items.append(entity["group"])
            else:
                highlight_items.extend(entity.get("faces", []))
        for face in entity.get("faces", []):
            face_owner_key[id(face)] = entity["key"]
            face_candidates.setdefault(id(face), []).append((
                priority_by_key[entity["key"]], style,
                color_by_key[entity["key"]], face))
        for edge in entity.get("edges", []):
            show_edge = style != "Hidden"
            edge_visible[id(edge)] = (
                edge_visible.get(id(edge), False) or show_edge)

    for candidates in face_candidates.values():
        face = candidates[0][3]
        shown = [candidate for candidate in candidates
                 if candidate[1] not in ("Wire", "Hidden")]
        owner = face_owner_key.get(id(face), "")
        wire_fallback = [candidate for candidate in candidates
                         if candidate[1] == "Wire"
                         and not entity_has_edges.get(owner, False)]
        if not shown and not wire_fallback:
            set_face_visible(face, False)
            continue
        if not shown and wire_fallback:
            # Edge-less Wire: keep a translucent contour instead of
            # hiding the loose geometry completely.
            set_face_visible(face, True)
            set_face_opacity(face, VIS_GHOST_OPACITY)
            continue
        set_face_visible(face, True)
        opaque = [candidate for candidate in shown
                  if candidate[1] != "Ghost / X-Ray"]
        if opaque:
            baseline_opacity = _vis_face_opacity(face)
            set_face_opacity(
                face,
                baseline_opacity
                if isinstance(baseline_opacity, (int, float)) else 1.0)
        else:
            set_face_opacity(face, VIS_GHOST_OPACITY)
        colored = [candidate for candidate in shown
                   if candidate[1] in ("Highlight", "Colorize")]
        if colored:
            winner = min(colored, key=lambda candidate: candidate[0])
            _vis_set_face_color(
                face,
                VIS_HIGHLIGHT_COLOR
                if winner[1] == "Highlight" else winner[2])

    seen_edges = set()
    for entity in entities:
        for edge in entity.get("edges", []):
            if id(edge) in seen_edges:
                continue
            seen_edges.add(id(edge))
            set_edge_visible(edge, edge_visible.get(id(edge), True))

    entity_by_group = {id(entity["group"]): entity
                       for entity in entities
                       if entity.get("group") is not None}
    for entity in entities:
        group = entity.get("group")
        if group is None:
            continue
        show_group = style_by_key[entity["key"]] != "Hidden"
        if not show_group:
            for child_id in _vis_descendant_group_ids(group):
                child = entity_by_group.get(child_id)
                if child is not None and \
                        style_by_key[child["key"]] != "Hidden":
                    show_group = True
                    break
        set_group_visible(group, show_group)

    _vis_set_selection(viewport, scene, app, highlight_items)
    if save:
        save_visual_composition(vis_data, comp)
    vis_data["active"] = comp["name"] \
        if find_visual_composition(vis_data, comp["name"]) is not None else ""
    store_visual_data(scene, vis_data)
    return counts, missing


def restore_visual_original(scene, vis_data, data,
                            viewport=None, app=None):
    """Restore the recorded baseline appearance and clear the baseline."""
    if scene is None:
        return 0
    _vis_remove_proxies(scene, vis_data)
    entities = all_entities(scene, data)
    restored = _vis_restore_baseline(vis_data, entities)
    _vis_restore_section_baseline(scene, vis_data)
    _vis_set_selection(viewport, scene, app, [])
    vis_data["active"] = ""
    vis_data["baseline"] = {}
    vis_data["baseline_section"] = {}
    vis_data["proxy_uids"] = []
    store_visual_data(scene, vis_data)
    return restored


# ---------------------------------------------------------------------------
# Markdown -> HTML for Qt rich text, rendered inside this panel.
# ---------------------------------------------------------------------------

_CODE_SPAN = re.compile(r"`([^`]+)`")
_IMAGE = re.compile(r"!\[([^\]]*)\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
_LINK = re.compile(r"\[([^\]]+)\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
_AUTOLINK = re.compile(r"<(https?://[^>\s]+)>")
_BOLD = re.compile(r"\*\*([^*]+)\*\*|__([^_]+)__")
_ITALIC = re.compile(r"(?<!\*)\*([^*\n]+)\*(?!\*)|(?<!_)_([^_\n]+)_(?!_)")
_STRIKE = re.compile(r"~~([^~]+)~~")
_HEADING = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
_HR = re.compile(r"^\s*([-*_])(\s*\1){2,}\s*$")
_UL = re.compile(r"^(\s*)[-*+]\s+(.*)$")
_OL = re.compile(r"^(\s*)\d+[.)]\s+(.*)$")
_TASK = re.compile(r"^\[( |x|X)\]\s+(.*)$")
_TABLE_SEP = re.compile(r"^\s*\|?[\s:|-]+\|?\s*$")
_FENCE = re.compile(r"^\s*```")


def _md_inline(text):
    spans = []

    def keep(match):
        spans.append("<code>%s</code>" % match.group(1))
        return "\x00%d\x00" % (len(spans) - 1)

    text = _CODE_SPAN.sub(keep, text)
    text = _IMAGE.sub(
        lambda m: '<img src="%s" alt="%s">' % (m.group(2), m.group(1)),
        text)
    text = _LINK.sub(
        lambda m: '<a href="%s">%s</a>' % (m.group(2), m.group(1)),
        text)
    text = _AUTOLINK.sub(r'<a href="\1">\1</a>', text)
    text = _BOLD.sub(
        lambda m: "<b>%s</b>" % (m.group(1) or m.group(2)), text)
    text = _ITALIC.sub(
        lambda m: "<i>%s</i>" % (m.group(1) or m.group(2)), text)
    text = _STRIKE.sub(r"<s>\1</s>", text)
    for index, span in enumerate(spans):
        text = text.replace("\x00%d\x00" % index, span)
    return text


def _md_cells(line):
    line = line.strip()
    if line.startswith("|"):
        line = line[1:]
    if line.endswith("|"):
        line = line[:-1]
    return [cell.strip() for cell in line.split("|")]


def _md_alignments(separator):
    result = []
    for cell in _md_cells(separator):
        if cell.startswith(":") and cell.endswith(":"):
            result.append("center")
        elif cell.endswith(":"):
            result.append("right")
        else:
            result.append("left")
    return result


def markdown_to_html(markdown):
    lines = str(markdown or "").replace("\r\n", "\n").split("\n")
    out = []
    index = 0
    total = len(lines)

    def esc(text):
        return html.escape(text, quote=False)

    while index < total:
        line = lines[index]
        stripped = line.strip()

        if not stripped:
            index += 1
            continue

        if _FENCE.match(line):
            index += 1
            code = []
            while index < total and not _FENCE.match(lines[index]):
                code.append(lines[index])
                index += 1
            index += 1
            out.append("<pre>%s</pre>" % esc("\n".join(code)))
            continue

        heading = _HEADING.match(line)
        if heading:
            level = len(heading.group(1))
            out.append("<h%d>%s</h%d>"
                       % (level, _md_inline(esc(heading.group(2))),
                          level))
            index += 1
            continue

        if _HR.match(line):
            out.append("<hr>")
            index += 1
            continue

        if stripped.startswith(">"):
            quote = []
            while index < total and \
                    lines[index].strip().startswith(">"):
                quote.append(re.sub(r"^\s*>\s?", "", lines[index]))
                index += 1
            inner = markdown_to_html("\n".join(quote))
            out.append("<blockquote>%s</blockquote>" % inner)
            continue

        if "|" in line and index + 1 < total and \
                _TABLE_SEP.match(lines[index + 1]) and \
                "-" in lines[index + 1]:
            header = _md_cells(line)
            aligns = _md_alignments(lines[index + 1])
            index += 2
            rows = []
            while index < total and "|" in lines[index] and \
                    lines[index].strip():
                rows.append(_md_cells(lines[index]))
                index += 1
            parts = ['<table border="1" cellspacing="0" '
                     'cellpadding="4">']
            parts.append("<tr>%s</tr>" % "".join(
                '<th align="%s">%s</th>'
                % (aligns[i] if i < len(aligns) else "left",
                   _md_inline(esc(cell)))
                for i, cell in enumerate(header)))
            for row in rows:
                parts.append("<tr>%s</tr>" % "".join(
                    '<td align="%s">%s</td>'
                    % (aligns[i] if i < len(aligns) else "left",
                       _md_inline(esc(cell)))
                    for i, cell in enumerate(row)))
            parts.append("</table>")
            out.append("".join(parts))
            continue

        if _UL.match(line) or _OL.match(line):
            ordered = bool(_OL.match(line))
            items = []
            while index < total:
                match = (_OL if ordered else _UL).match(lines[index])
                if not match:
                    break
                items.append(match.group(2))
                index += 1
            tag = "ol" if ordered else "ul"
            rendered = []
            for item in items:
                task = _TASK.match(item)
                if task and not ordered:
                    mark = "&#9745;" if task.group(1).lower() == "x" \
                        else "&#9744;"
                    rendered.append(
                        '<li style="list-style-type:none">%s %s</li>'
                        % (mark, _md_inline(esc(task.group(2)))))
                else:
                    rendered.append("<li>%s</li>"
                                    % _md_inline(esc(item)))
            out.append("<%s>%s</%s>" % (tag, "".join(rendered), tag))
            continue

        paragraph = [stripped]
        index += 1
        while index < total and lines[index].strip() and \
                not _HEADING.match(lines[index]) and \
                not _FENCE.match(lines[index]) and \
                not _UL.match(lines[index]) and \
                not _OL.match(lines[index]) and \
                not lines[index].strip().startswith(">"):
            paragraph.append(lines[index].strip())
            index += 1
        out.append("<p>%s</p>"
                   % _md_inline(esc(" ".join(paragraph))))

    body = "\n".join(out)
    return ("<html><head><style>"
            "body{font-family:sans-serif;font-size:11pt;}"
            "code{font-family:monospace;background:#eeeeee;}"
            "pre{font-family:monospace;background:#f4f4f4;"
            "padding:6px;}"
            "blockquote{color:#555555;border-left:3px solid #cccccc;"
            "margin-left:8px;padding-left:8px;}"
            "table{border-collapse:collapse;}"
            "th{background:#eeeeee;}"
            "</style></head><body>%s</body></html>" % body)


# ---------------------------------------------------------------------------
# Export & list filtering by Matching and Composition.
# ---------------------------------------------------------------------------

def _entity_matches_multiclass(scene, data, entity, multiclass):
    system = multiclass.get("system", "")
    value = multiclass.get("value", "")
    if not system or not value:
        return False
    raw = data["assignments"].get(entity["key"], {}).get(system, "")
    if not raw:
        return False
    if value == ANY_VALUE:
        return True
    if is_formula(value):
        return raw == value
    return resolved_value(scene, data, entity, system) == value


def _entity_allowed_by_matching(scene, data, entity, matching_item):
    if matching_item is None:
        return bool(data.get("assignments", {}).get(entity["key"]))

    has_mc = matching_has_multiclasses(matching_item)
    if not has_mc:
        return matching_item.get("name") == DEFAULT_MATCHING_NAME

    return matching_matches_entity(scene, data, entity, matching_item)


def matching_hit_sets(scene, data, entity, item):
    """Return list of set names inside `item` matched by `entity`."""
    entry_assignments = data.get("assignments", {}).get(entity["key"], {})
    matched_sets = []
    for entry in item.get("sets", []):
        mc_list = entry.get("multiclasses", [])
        if not mc_list:
            continue
        mc_checks = []
        for mc in mc_list:
            sys_name = mc.get("system", "")
            val = mc.get("value", "")
            if val == ANY_VALUE:
                mc_checks.append(bool(entry_assignments.get(sys_name, "")))
            elif is_formula(val):
                mc_checks.append(
                    _entity_matches_multiclass(scene, data, entity, mc))
            else:
                mc_checks.append(
                    bool(entry_assignments.get(sys_name))
                    and resolved_value(scene, data, entity, sys_name) == val)
        hit = any(mc_checks)
        if hit:
            matched_sets.append(entry["name"])
    return matched_sets


def matching_matches_entity(scene, data, entity, item):
    entry_assignments = data.get("assignments", {}).get(entity["key"], {})
    checks = []
    for entry in item.get("sets", []):
        mc_list = entry.get("multiclasses", [])
        if not mc_list:
            continue
        mc_checks = []
        for mc in mc_list:
            sys_name = mc.get("system", "")
            val = mc.get("value", "")
            if val == ANY_VALUE:
                mc_checks.append(bool(entry_assignments.get(sys_name, "")))
            elif is_formula(val):
                mc_checks.append(
                    _entity_matches_multiclass(scene, data, entity, mc))
            else:
                mc_checks.append(
                    bool(entry_assignments.get(sys_name))
                    and resolved_value(scene, data, entity, sys_name) == val)
        checks.append(any(mc_checks))
    if not checks:
        return False
    if item.get("mode") == MATCHING_MODES[1]:
        return all(checks)
    return any(checks)


def export_rows_for_matching(scene, data, matching_item, resolve=True):
    systems = list(data["systems"].keys())
    rows = []
    entities = all_entities(scene, data)
    present = set()
    has_mc = matching_has_multiclasses(matching_item)
    is_default_all = (
        matching_item is not None
        and matching_item.get("name") == DEFAULT_MATCHING_NAME
    )

    for entity in entities:
        present.add(entity["key"])
        if not _entity_allowed_by_matching(scene, data, entity,
                                           matching_item):
            continue
        entry = data["assignments"].get(entity["key"], {})
        hits = matching_hit_sets(scene, data, entity, matching_item) \
            if matching_item else []
        match_badge = (
            "%s [%s]" % (matching_item["name"], ", ".join(hits))
            if hits else (matching_item["name"] if matching_item else "")
        )
        row = {
            "key": entity["key"],
            "matching": matching_item["name"] if matching_item else "",
            "match": match_badge,
            "object": entity["name"],
            "kind": entity["kind"],
            "layer": entity["layer"],
            "visible": "yes" if entity["visible"] else "no",
        }
        for system in systems:
            row[system] = resolved_value(scene, data, entity, system) \
                if resolve else entry.get(system, "")
        rows.append(row)

    if is_default_all or has_mc:
        missing_keys = list(data["assignments"].keys()) + [
            key for key in data.get("loose_items", {})
            if key not in data["assignments"]]
        for key in missing_keys:
            entry = data["assignments"].get(key, {})
            if key in present or not (
                    key.startswith("loose-solid:")
                    or key.startswith("loose-face:")):
                continue
            if has_mc and matching_item is not None:
                matched = False
                for s_entry in matching_item.get("sets", []):
                    for mc in s_entry.get("multiclasses", []):
                        if _multiclass_matches(entry, mc):
                            matched = True
                            break
                if not matched:
                    continue
            meta = data.get("loose_items", {}).get(key, {})
            row = {
                "key": key,
                "matching": matching_item["name"] if matching_item else "",
                "match": matching_item["name"] if matching_item else "",
                "object": (meta.get("name") or key) + " (missing)",
                "kind": meta.get("kind") or "Loose face",
                "layer": "",
                "visible": "no",
            }
            for system in systems:
                row[system] = entry.get(system, "")
            rows.append(row)

    return systems, rows


def export_composition_sections(scene, data, resolve=True):
    """Return [(matching_item, rows)] keeping each matching strictly separate."""
    comp_items = section_matching_items(data)
    sections = []
    systems = list(data["systems"].keys())
    for item in comp_items:
        _sys, rows = export_rows_for_matching(scene, data, item, resolve=resolve)
        sections.append((item, rows))
    return systems, sections


def export_rows(scene, data, resolve=True):
    systems, sections = export_composition_sections(scene, data, resolve=resolve)
    rows = []
    for _item, section_rows in sections:
        rows.extend(section_rows)
    return systems, rows


def _visible_systems_for_style(systems, data, sections):
    if data.get("list_style") == "Matching columns only":
        used = []
        for item, _rows in sections:
            for s in matching_systems(item):
                if s in systems and s not in used:
                    used.append(s)
        return used
    return systems


def render_markdown(scene, data, selected_fields=None, selected_keys=None):
    systems, sections = export_composition_sections(scene, data)
    list_style = data.get("list_style", DEFAULT_LIST_STYLE)
    shown_systems = _visible_systems_for_style(systems, data, sections)
    base_fields = ["object", "kind", "layer", "visible"]
    if list_style == "Match badge / status":
        base_fields = ["match"] + base_fields
    all_fields = base_fields + shown_systems
    if selected_fields is not None:
        fields = [f for f in all_fields if f in selected_fields]
    else:
        fields = all_fields

    lines = ["**%s**" % current_matching_header(data), ""]
    if not fields:
        lines.append("(no columns selected for Markdown)")
        return "\n".join(lines) + "\n"

    total_rows = 0
    for item, rows in sections:
        if selected_keys is not None:
            rows = [r for r in rows if r.get("key") in selected_keys]
        total_rows += len(rows)
        lines.append("### Matching: %s (%d)" % (item["name"], len(rows)))
        lines.append("")
        if not rows:
            lines.append("(no objects in this matching)")
            lines.append("")
            continue
        lines.append("| " + " | ".join(fields) + " |")
        lines.append("| " + " | ".join("---" for _ in fields) + " |")
        for row in rows:
            cells = [str(row.get(field, "")).replace("|", "\\|")
                     for field in fields]
            lines.append("| " + " | ".join(cells) + " |")
        lines.append("")
        for system in shown_systems:
            if system not in fields:
                continue
            counts = {}
            for row in rows:
                value = row.get(system, "")
                if value:
                    counts[value] = counts.get(value, 0) + 1
            summary = ", ".join("%s %d" % (value, counts[value])
                                for value in sorted(counts))
            lines.append("- %s: %s" % (system, summary or "(none)"))
        lines.append("")
    lines.insert(0, "")
    lines.insert(0, "## Multiclass (%d)" % total_rows)
    return "\n".join(lines).rstrip("\n") + "\n"


def render_csv(scene, data):
    systems, sections = export_composition_sections(scene, data)
    fields = ["matching", "object", "kind", "layer", "visible"] + systems
    buffer = io.StringIO()
    writer = csv.DictWriter(buffer, fieldnames=fields,
                            lineterminator="\n")
    writer.writeheader()
    for _item, rows in sections:
        for row in rows:
            writer.writerow({field: row.get(field, "")
                             for field in fields})
    return buffer.getvalue()


LIST_START = "<!-- multiclass:list:start -->"
LIST_END = "<!-- multiclass:list:end -->"
_LIST_BLOCK = re.compile(
    re.escape(LIST_START) + r".*?" + re.escape(LIST_END), re.S)

SELECTED_START = "<!-- multiclass:selected:start -->"
SELECTED_END = "<!-- multiclass:selected:end -->"
_SELECTED_BLOCK = re.compile(
    re.escape(SELECTED_START) + r".*?" + re.escape(SELECTED_END), re.S)


def linked_list_block(scene, data):
    return (LIST_START + "\n"
            + render_markdown(scene, data).rstrip("\n")
            + "\n" + LIST_END)


def linked_selected_block(scene, data, selected_fields, selected_keys=None):
    return (SELECTED_START + "\n"
            + render_markdown(scene, data,
                              selected_fields=selected_fields,
                              selected_keys=selected_keys).rstrip("\n")
            + "\n" + SELECTED_END)


def upsert_linked_list(text, block, pattern=_LIST_BLOCK):
    text = str(text or "")
    if pattern.search(text):
        return pattern.sub(lambda _m: block, text, count=1), True
    if text.strip():
        return text.rstrip("\n") + "\n\n" + block + "\n", False
    return block + "\n", False


def render_list(scene, data, format_name):
    if format_name == "CSV":
        return render_csv(scene, data)
    return render_markdown(scene, data)


# ---------------------------------------------------------------------------
# Native history: one transactional step, mutate accepts the host arg.
# ---------------------------------------------------------------------------

def _history_command():
    try:
        import core.history as history_module
        return getattr(history_module, "SnapshotImport", None)
    except Exception:
        return None


def _refresh(viewport, scene):
    for target, name in ((scene, "bump_geometry_version"),
                         (scene, "bump_content_version"),
                         (viewport, "notify_scene_changed"),
                         (viewport, "update"),
                         (viewport, "repaint")):
        method = getattr(target, name, None) if target else None
        if callable(method):
            try:
                method()
            except Exception:
                pass


def run_in_history(viewport, scene, apply_change):
    history = getattr(viewport, "history", None) if viewport else None
    command_class = _history_command()
    if history is None or command_class is None:
        return False, ("native history unavailable "
                       "(history=%s, SnapshotImport=%s)"
                       % (history, command_class))
    applied = {"done": False, "error": None}

    def mutate(*_host_args, **_host_kwargs):
        if applied["done"]:
            return
        applied["done"] = True
        try:
            apply_change()
        except Exception as error:
            applied["error"] = "%s: %s" % (type(error).__name__, error)

    def stack_len(name):
        try:
            return len(getattr(history, name))
        except Exception:
            return None

    before_undo = stack_len("undo_stack")
    command = None
    returned = None
    execute_error = None
    try:
        command = command_class(mutate, history=history)
        returned = history.execute(command)
    except Exception as error:
        execute_error = "%s: %s" % (type(error).__name__, error)
    after_undo = stack_len("undo_stack")
    changed = getattr(command, "changed", None) \
        if command is not None else None
    recorded = (before_undo is not None and after_undo is not None
                and after_undo > before_undo)
    _refresh(viewport, scene)
    if returned and applied["done"] and not applied["error"]:
        detail = ("execute returned %r, changed=%r, undo stack %s->%s"
                  % (returned, changed, before_undo, after_undo))
        if not recorded:
            detail += " (stack did not grow; undo may not include it)"
        return True, detail
    detail = ("execute returned %r, changed=%r, undo stack %s->%s, "
              "mutation ran=%s"
              % (returned, changed, before_undo, after_undo,
                 applied["done"]))
    if execute_error:
        detail += "; execute raised " + execute_error
    if applied["error"]:
        detail += "; mutation error " + applied["error"]
    for attr in ("last_error", "last_rejected"):
        value = getattr(history, attr, None)
        if value:
            detail += "; %s=%s" % (attr, value)
    return False, detail


def scene_signature(scene, selection=()):
    if scene is None:
        return None
    parts = []
    for name in ("geometry_version", "content_version"):
        value = _attr(scene, name)
        if value is not None:
            parts.append((name, _text(value)))
    for group in all_groups(scene):
        mesh = _attr(group, "mesh")
        faces = _as_list(_attr(mesh, "faces"))
        edges = _as_list(_attr(mesh, "edges"))
        parts.append((
            "group", group_uid(group), group_name(group),
            group_layer(group), group_visible(group),
            len(faces), len(edges),
            tuple(_signature(sorted(face_points(face)))
                  for face in faces),
        ))
    for face in loose_faces(scene):
        parts.append(("loose-face", face_key(face),
                      face_visible(face), face_layer(face)))
    mesh = loose_mesh(scene)
    for edge in _as_list(_attr(mesh, "edges")):
        parts.append(("loose-edge",
                      tuple(sorted(edge_points(edge))),
                      edge_visible(edge)))
    plugin_data = getattr(scene, "plugin_data", None)
    stored = plugin_data.get(PLUGIN_ID) \
        if isinstance(plugin_data, dict) else None
    parts.append(("plugin_data", repr(stored)))
    parts.append(("selection", tuple(
        (type(item).__name__, id(item),
         _text(_attr(item, "name", "title")))
        for item in selection or ())))
    return hashlib.sha256(repr(parts).encode("utf-8")).hexdigest()


# ---------------------------------------------------------------------------
# Panel and tool registration.
# ---------------------------------------------------------------------------

try:
    from tools.base import Tool
except Exception:
    Tool = object

_APP = None
_PANEL = None


class MulticlassTool(Tool):
    name = PLUGIN_NAME
    description = ("Classify groups, components and loose geometry "
                   "in several systems at once, with a Browser view, "
                   "Markdown editor/preview and a Visualization tab "
                   "for saved visual compositions in the same panel.")
    uses_snap = False

    def __init__(self):
        pass

    def on_activate(self, viewport):
        if _APP is not None and _PANEL is not None:
            try:
                _APP.show_panel(_PANEL)
            except Exception:
                pass


def _build_panel(app):
    from PySide6.QtCore import Qt, QTimer
    from PySide6.QtGui import QBrush, QColor, QFont
    from PySide6.QtWidgets import (
        QApplication, QCheckBox, QColorDialog, QComboBox, QFileDialog,
        QFormLayout,
        QHBoxLayout, QInputDialog, QLabel, QListWidget,
        QListWidgetItem, QPlainTextEdit,
        QPushButton, QSplitter, QTabWidget, QTableWidget,
        QTableWidgetItem, QTextBrowser, QTreeWidget,
        QTreeWidgetItem, QVBoxLayout, QWidget,
    )

    panel = QWidget()
    panel.setWindowTitle(PLUGIN_NAME)
    root = QVBoxLayout(panel)
    root.setContentsMargins(8, 8, 8, 8)
    root.setSpacing(6)

    status = QLabel("Create a system and a value, select groups, "
                    "components or loose geometry, then Assign.")
    status.setWordWrap(True)
    status.setStyleSheet("font-weight: bold;")
    root.addWidget(status)

    tabs = QTabWidget()
    root.addWidget(tabs, 1)

    # Tab 1: Multiclass
    multiclass_page = QWidget()
    class_root = QVBoxLayout(multiclass_page)
    class_root.setContentsMargins(0, 0, 0, 0)
    class_root.setSpacing(6)
    tabs.addTab(multiclass_page, "Multiclass")

    form = QFormLayout()
    system_combo = QComboBox()
    system_combo.setEditable(True)
    if system_combo.lineEdit() is not None:
        system_combo.lineEdit().setPlaceholderText(
            "Type a system name")
    form.addRow("System", system_combo)
    value_combo = QComboBox()
    value_combo.setEditable(True)
    if value_combo.lineEdit() is not None:
        value_combo.lineEdit().setPlaceholderText(
            "Type a value")
    form.addRow("Value", value_combo)

    calc_extract_row = QHBoxLayout()
    python_check = QCheckBox("Python calculation")
    python_check.setToolTip(
        "The Value field is a Python formula evaluated per "
        "object: =area * 2, =round(volume, 2), "
        "=value('Floor') ... Variables: name, kind, layer, "
        "visible, faces, edges, area, volume, line_length, center, "
        "x, y, z, dx, dy, dz, systems. No imports.")
    calc_extract_row.addWidget(python_check)

    measure_combo = QComboBox()
    measure_combo.addItems(list(MEASURE_MODES))
    measure_combo.setToolTip(
        "Extract measurement from selected viewport objects/lines: "
        "Line / set of lines, Area / set, or Volume / set.")
    calc_extract_row.addWidget(QLabel("Extract"))
    calc_extract_row.addWidget(measure_combo, 1)
    form.addRow("", calc_extract_row)
    class_root.addLayout(form)

    system_row = QHBoxLayout()
    add_system_button = QPushButton("Add system")
    rename_system_button = QPushButton("Rename system")
    delete_system_button = QPushButton("Delete system")
    for button in (add_system_button, rename_system_button,
                   delete_system_button):
        system_row.addWidget(button)
    class_root.addLayout(system_row)

    value_row = QHBoxLayout()
    add_value_button = QPushButton("Add value")
    delete_value_button = QPushButton("Delete value")
    value_row.addWidget(add_value_button)
    value_row.addWidget(delete_value_button)
    class_root.addLayout(value_row)

    assign_row = QHBoxLayout()
    assign_button = QPushButton("Assign to selected")
    clear_button = QPushButton("Clear selected")
    assign_row.addWidget(assign_button)
    assign_row.addWidget(clear_button)
    class_root.addLayout(assign_row)

    # Matching selector ("All" is default)
    matching_title_row = QHBoxLayout()
    matching_title_row.addWidget(QLabel("Matching"))
    matching_title_combo = QComboBox()
    matching_title_combo.setEditable(True)
    try:
        matching_title_combo.setFont(QFont("", 11, QFont.Bold))
    except Exception:
        pass
    if matching_title_combo.lineEdit() is not None:
        matching_title_combo.lineEdit().setPlaceholderText(
            "Matching title (default: All)")
    matching_title_combo.setToolTip(
        "The governing Matching title. 'All' is the default; "
        "choose another Matching to change the scope to its sets; "
        "edit and press Enter to rename.")
    matching_title_row.addWidget(matching_title_combo, 1)
    add_matching_button = QPushButton("Add matching")
    remove_matching_button = QPushButton("Remove matching")
    matching_title_row.addWidget(add_matching_button)
    matching_title_row.addWidget(remove_matching_button)
    class_root.addLayout(matching_title_row)

    scope_title_label = QLabel(
        "Active scope of multiclass - Matching in force: %s"
        % DEFAULT_MATCHING_NAME)
    try:
        scope_title_label.setWordWrap(True)
    except Exception:
        pass
    class_root.addWidget(scope_title_label)
    active_multiclasses_list = QListWidget()
    active_multiclasses_list.setMaximumHeight(82)
    try:
        active_multiclasses_list.setSelectionMode(
            active_multiclasses_list.ExtendedSelection)
    except Exception:
        pass
    class_root.addWidget(active_multiclasses_list)

    # Row 1: Multiclass (System + Value) scope buttons
    multiclass_row = QHBoxLayout()
    add_multiclass_button = QPushButton("Add multiclass")
    remove_multiclass_button = QPushButton("Remove multiclass")
    clear_multiclasses_button = QPushButton("Clear all multiclasses")
    for button in (add_multiclass_button, remove_multiclass_button,
                   clear_multiclasses_button):
        multiclass_row.addWidget(button)
    class_root.addLayout(multiclass_row)

    # Row 2 (below multiclasses): System-only scope buttons
    scope_system_row = QHBoxLayout()
    add_scope_system_button = QPushButton("Add system")
    remove_scope_system_button = QPushButton("Remove system")
    clear_scope_systems_button = QPushButton("Clear all systems")
    for button in (add_scope_system_button, remove_scope_system_button,
                   clear_scope_systems_button):
        scope_system_row.addWidget(button)
    class_root.addLayout(scope_system_row)

    filter_row = QHBoxLayout()
    show_button = QPushButton("Show matching")
    hide_button = QPushButton("Hide matching")
    isolate_button = QPushButton("Apply style / composition")
    for button in (show_button, hide_button, isolate_button):
        filter_row.addWidget(button)
    class_root.addLayout(filter_row)

    select_row = QHBoxLayout()
    select_button = QPushButton("Select matching")
    show_all_button = QPushButton("Show all")
    for button in (select_button, show_all_button):
        select_row.addWidget(button)
    class_root.addLayout(select_row)

    # Tab 2: Browser (shows assignments per object, focused on selection)
    browser_page = QWidget()
    browser_root = QVBoxLayout(browser_page)
    browser_root.setContentsMargins(0, 0, 0, 0)
    browser_root.setSpacing(6)
    tabs.addTab(browser_page, "Browser")

    browser_top = QHBoxLayout()
    browser_selected_only = QCheckBox("Show selected only")
    browser_selected_only.setChecked(True)
    browser_summary = QLabel("0 object(s) shown")
    browser_summary.setStyleSheet("font-weight: bold;")
    browser_top.addWidget(browser_selected_only)
    browser_top.addStretch(1)
    browser_top.addWidget(browser_summary)
    browser_root.addLayout(browser_top)

    browser_tree = QTreeWidget()
    browser_tree.setHeaderLabels(["Object / System", "Type / Value", "Layer / Status"])
    browser_tree.setAlternatingRowColors(True)
    try:
        browser_tree.setSelectionMode(browser_tree.ExtendedSelection)
    except Exception:
        pass
    browser_root.addWidget(browser_tree, 1)

    browser_actions = QHBoxLayout()
    browser_select_btn = QPushButton("Select in viewport")
    browser_expand_btn = QPushButton("Expand all")
    browser_collapse_btn = QPushButton("Collapse all")
    browser_actions.addWidget(browser_select_btn)
    browser_actions.addWidget(browser_expand_btn)
    browser_actions.addWidget(browser_collapse_btn)
    browser_root.addLayout(browser_actions)

    # Tab 3: List (full space for the table; Copy format & Markdown actions below list)
    list_page = QWidget()
    list_root = QVBoxLayout(list_page)
    list_root.setContentsMargins(0, 0, 0, 0)
    list_root.setSpacing(6)
    tabs.addTab(list_page, "List")

    list_header_row = QHBoxLayout()
    list_header_label = QLabel(
        "Matching in force: %s" % DEFAULT_MATCHING_NAME)
    try:
        list_header_label.setFont(QFont("", 10, QFont.Bold))
        list_header_label.setWordWrap(True)
    except Exception:
        pass
    list_header_row.addWidget(list_header_label, 1)
    list_header_row.addWidget(QLabel("List style"))
    list_style_combo = QComboBox()
    list_style_combo.addItems(list(LIST_STYLES))
    list_header_row.addWidget(list_style_combo)
    list_root.addLayout(list_header_row)

    # Saved lists: named sets of active Matchings; the active list
    # filters the object table and the Markdown/CSV export.
    list_sets_label = QLabel(
        "Saved lists of Matchings (the active list filters the table):")
    try:
        list_sets_label.setFont(QFont("", 9, QFont.Bold))
    except Exception:
        pass
    list_root.addWidget(list_sets_label)

    list_sets_row = QHBoxLayout()
    list_sets_row.addWidget(QLabel("List"))
    list_combo = QComboBox()
    list_combo.setEditable(True)
    list_combo.setToolTip(
        "Saved list shown one at a time. Type a new name and Save "
        "list to store the active Matching set; choosing a saved list "
        "filters the table and exports to its Matchings.")
    list_sets_row.addWidget(list_combo, 1)
    list_save_button = QPushButton("Save list")
    list_delete_button = QPushButton("Delete list")
    list_sets_row.addWidget(list_save_button)
    list_sets_row.addWidget(list_delete_button)
    list_root.addLayout(list_sets_row)

    list_add_row = QHBoxLayout()
    list_add_combo = QComboBox()
    list_add_combo.setToolTip("Matching not yet included in the list.")
    list_add_button = QPushButton("Add Matching to list")
    list_add_row.addWidget(list_add_combo, 1)
    list_add_row.addWidget(list_add_button)
    list_root.addLayout(list_add_row)

    list_sets_table = QTableWidget(0, 2)
    list_sets_table.setHorizontalHeaderLabels(
        ["Matching", "Remove"])
    try:
        list_sets_table.horizontalHeader().setStretchLastSection(False)
        list_sets_table.verticalHeader().setVisible(False)
        list_sets_table.setSelectionBehavior(list_sets_table.SelectRows)
    except Exception:
        pass
    list_root.addWidget(list_sets_table)

    md_columns_label = QLabel("Columns for Markdown:")
    list_root.addWidget(md_columns_label)
    md_columns_row = QHBoxLayout()
    md_columns_row.setSpacing(4)
    list_root.addLayout(md_columns_row)

    list_table = QTableWidget()
    try:
        list_table.horizontalHeader().setStretchLastSection(True)
    except Exception:
        pass
    list_root.addWidget(list_table, 1)

    list_move_row = QHBoxLayout()
    list_up_button = QPushButton("Move up")
    list_down_button = QPushButton("Move down")
    list_refresh_button = QPushButton("Refresh")
    list_move_row.addWidget(list_up_button)
    list_move_row.addWidget(list_down_button)
    list_move_row.addWidget(list_refresh_button)
    list_move_row.addStretch(1)
    list_root.addLayout(list_move_row)

    export_form = QFormLayout()
    format_combo = QComboBox()
    format_combo.addItems(list(FORMATS))
    export_form.addRow("Copy format", format_combo)
    list_root.addLayout(export_form)

    copy_row = QHBoxLayout()
    copy_button = QPushButton("Copy list")
    insert_list_button = QPushButton(
        "Insert/update list in Markdown")
    insert_selected_button = QPushButton(
        "Insert/update selected cells in Markdown")
    copy_row.addWidget(copy_button)
    copy_row.addWidget(insert_list_button)
    copy_row.addWidget(insert_selected_button)
    list_root.addLayout(copy_row)

    # Tab 4: Markdown
    markdown_page = QWidget()
    markdown_root = QVBoxLayout(markdown_page)
    markdown_root.setContentsMargins(0, 0, 0, 0)
    markdown_root.setSpacing(6)
    tabs.addTab(markdown_page, "Markdown")

    markdown_toolbar = QHBoxLayout()
    markdown_view_combo = QComboBox()
    markdown_view_combo.addItems(["Split", "Editor", "Preview"])
    markdown_toolbar.addWidget(QLabel("View"))
    markdown_toolbar.addWidget(markdown_view_combo)
    import_md_button = QPushButton("Import .md...")
    export_md_button = QPushButton("Export .md...")
    save_md_button = QPushButton("Save in file")
    markdown_toolbar.addWidget(import_md_button)
    markdown_toolbar.addWidget(export_md_button)
    markdown_toolbar.addWidget(save_md_button)
    markdown_toolbar.addStretch(1)
    markdown_root.addLayout(markdown_toolbar)

    markdown_editor = QPlainTextEdit()
    markdown_editor.setPlaceholderText("")
    try:
        markdown_editor.setFont(QFont("Consolas", 10))
    except Exception:
        pass
    try:
        markdown_editor.setTabStopDistance(28)
    except Exception:
        pass

    markdown_render = QTextBrowser()
    markdown_render.setOpenExternalLinks(True)
    markdown_render.setReadOnly(True)

    markdown_splitter = QSplitter(Qt.Vertical)
    markdown_splitter.addWidget(markdown_editor)
    markdown_splitter.addWidget(markdown_render)
    markdown_splitter.setSizes([400, 400])
    markdown_root.addWidget(markdown_splitter, 1)

    # Tab 5: Visualization (saved visual compositions over Matchings)
    visual_page = QWidget()
    vis_root = QVBoxLayout(visual_page)
    vis_root.setContentsMargins(0, 0, 0, 0)
    vis_root.setSpacing(6)
    tabs.addTab(visual_page, "Visualization")

    vis_status = QLabel(
        "Choose a saved composition to apply it, or give each "
        "Matching a visual behaviour and Section rule (Follow cut / "
        "Ignore cut), then Save and refresh composition.")
    vis_status.setWordWrap(True)
    vis_status.setStyleSheet("font-weight: bold;")
    vis_root.addWidget(vis_status)

    vis_comp_row = QHBoxLayout()
    vis_comp_row.addWidget(QLabel("Composition"))
    vis_combo = QComboBox()
    vis_combo.setEditable(True)
    try:
        vis_combo.setFont(QFont("", 11, QFont.Bold))
    except Exception:
        pass
    if vis_combo.lineEdit() is not None:
        vis_combo.lineEdit().setPlaceholderText("Composition name")
    vis_combo.setToolTip(
        "Saved composition governing the visualization. Choosing one "
        "loads its Matching behaviours and applies it; type a new name "
        "and Save and refresh composition to store the rows below "
        "under that name.")
    vis_comp_row.addWidget(vis_combo, 1)
    vis_root.addLayout(vis_comp_row)

    vis_save_row = QHBoxLayout()
    vis_save_button = QPushButton("Save and refresh composition")
    vis_delete_button = QPushButton("Delete composition")
    vis_save_row.addWidget(vis_save_button)
    vis_save_row.addWidget(vis_delete_button)
    vis_root.addLayout(vis_save_row)

    vis_root.addWidget(QLabel(
        "Matching behaviours (selected row wins; "
        "otherwise upper row wins on overlap)"))
    vis_table = QTableWidget(0, 4)
    vis_table.setHorizontalHeaderLabels(
        ["Matching", "Behaviour", "Section", "Cut fill"])
    try:
        vis_table.horizontalHeader().setStretchLastSection(True)
        vis_table.verticalHeader().setVisible(False)
        vis_table.setSelectionBehavior(vis_table.SelectRows)
    except Exception:
        pass
    vis_root.addWidget(vis_table, 1)

    vis_move_row = QHBoxLayout()
    vis_up_button = QPushButton("Move up")
    vis_down_button = QPushButton("Move down")
    vis_refresh_button = QPushButton("Refresh")
    vis_move_row.addWidget(vis_up_button)
    vis_move_row.addWidget(vis_down_button)
    vis_move_row.addWidget(vis_refresh_button)
    vis_root.addLayout(vis_move_row)

    vis_apply_row = QHBoxLayout()
    vis_apply_button = QPushButton("Apply composition")
    vis_restore_button = QPushButton("Restore original")
    vis_apply_row.addWidget(vis_apply_button)
    vis_apply_row.addWidget(vis_restore_button)
    vis_root.addLayout(vis_apply_row)

    state = {"scene_id": None, "data": clean_data(None),
             "markdown_scene": None, "markdown_scene_id": None,
             "markdown_loading": False, "markdown_dirty": False,
             "table_loading": False, "table_systems": [],
             "table_fields": [], "scene_signature": None,
             "auto_refreshing": False, "scope_loading": False,
             "style_loading": False,
             "matching_title_dirty": False,
             "md_column_buttons": {},
             "md_column_states": {}}

    def say(text):
        status.setText(text)
        for widget in (status, panel):
            try:
                widget.repaint()
            except Exception:
                pass
        try:
            QApplication.processEvents()
        except Exception:
            pass

    def rebuild_md_column_buttons(fields):
        existing = list(state["md_column_buttons"].keys())
        if existing == fields:
            return
        for name, btn in state["md_column_buttons"].items():
            try:
                state["md_column_states"][name] = btn.isChecked()
            except Exception:
                pass
        while md_columns_row.count():
            item = md_columns_row.takeAt(0)
            widget = item.widget()
            if widget is not None:
                widget.deleteLater()
        state["md_column_buttons"] = {}
        for field in fields:
            btn = QPushButton(field)
            btn.setCheckable(True)
            checked = state["md_column_states"].get(field, True)
            btn.setChecked(checked)
            btn.setToolTip(
                "Toggle to include/exclude column '%s' when inserting "
                "selected cells in Markdown." % field)

            def _on_toggle(val, f=field):
                state["md_column_states"][f] = val

            btn.toggled.connect(_on_toggle)
            md_columns_row.addWidget(btn)
            state["md_column_buttons"][field] = btn
        md_columns_row.addStretch(1)

    def selected_md_fields():
        return [name for name, btn in state["md_column_buttons"].items()
                if btn.isChecked()]

    def active_viewport():
        sources = [app, _resolved(getattr(app, "window", None))]
        for source in sources:
            if source is None:
                continue
            document = _resolved(getattr(source, "active_document",
                                         None))
            viewport = _resolved(getattr(document, "viewport", None))
            if viewport is not None and _resolved(
                    getattr(viewport, "scene", None)) is not None:
                return viewport
        return _resolved(getattr(app, "viewport", None))

    def current_scene():
        viewport = active_viewport()
        scene = _resolved(getattr(viewport, "scene", None)) \
            if viewport else None
        if scene is None:
            scene = _resolved(getattr(app, "scene", None))
        return viewport, scene

    def current_selection(viewport, scene):
        document = _resolved(getattr(app, "active_document", None))
        for owner in (viewport, scene, document, app):
            if owner is None:
                continue
            for name in ("selection", "selected", "selected_entities",
                         "selected_items"):
                value = _resolved(getattr(owner, name, None))
                if value is None:
                    continue
                try:
                    items = list(value)
                except Exception:
                    continue
                if items:
                    return items
        return []

    def current_system():
        return _text(system_combo.currentText())

    def current_value():
        return _text(value_combo.currentText())

    def _combo_cursor(combo):
        try:
            edit = combo.lineEdit()
            return edit.cursorPosition() if edit is not None else None
        except Exception:
            return None

    def _restore_combo_cursor(combo, position):
        if position is None:
            return
        try:
            edit = combo.lineEdit()
            if edit is not None:
                edit.setCursorPosition(
                    min(position, len(combo.currentText())))
        except Exception:
            pass

    def sync_style_combos():
        data = state["data"]
        state["style_loading"] = True
        try:
            list_style_combo.setCurrentText(
                data.get("list_style", DEFAULT_LIST_STYLE))
        finally:
            state["style_loading"] = False

    def on_style_changed(_text=None):
        if state["style_loading"]:
            return
        ls = list_style_combo.currentText()

        def mutator(data):
            data["list_style"] = ls
            return True

        commit(mutator, "List style updated: %s." % ls)

    def refresh_browser():
        viewport, scene = current_scene()
        browser_tree.clear()
        if scene is None:
            browser_summary.setText("No active scene")
            return
        data = state["data"]
        every = all_entities(scene, data)
        sel_entities = selected_entities(
            scene, current_selection(viewport, scene), data)
        sel_keys = {e["key"] for e in sel_entities}
        shown = [e for e in every if e["key"] in sel_keys] \
            if browser_selected_only.isChecked() else every

        assigned_count = 0
        matched_count = 0
        for entity in shown:
            entry = data["assignments"].get(entity["key"], {})
            assigned_count += len(entry)
            matched = [
                m_item["name"]
                for m_item in data.get("matchings", [])
                if vis_matching_matches(scene, data, entity, m_item)
            ]
            matched_count += len(matched)
            obj_item = QTreeWidgetItem([
                entity["name"],
                entity["kind"],
                entity["layer"] or "(no layer)",
            ])
            obj_item.setData(0, Qt.UserRole, entity["key"])
            if entity["key"] in sel_keys:
                bg = QBrush(QColor(255, 243, 205))
                for col in range(3):
                    obj_item.setBackground(col, bg)
            if not entry and not matched:
                empty_child = QTreeWidgetItem(
                    ["(no assignments or Matching)", "", ""])
                empty_child.setFlags(Qt.ItemIsEnabled)
                obj_item.addChild(empty_child)
            else:
                for sys_name, raw_val in sorted(entry.items()):
                    resolved = resolved_value(scene, data, entity, sys_name)
                    status_text = (
                        "formula -> %s" % resolved
                        if is_formula(raw_val) else "assigned"
                    )
                    child = QTreeWidgetItem([
                        sys_name,
                        str(raw_val),
                        status_text,
                    ])
                    child.setFlags(Qt.ItemIsEnabled)
                    obj_item.addChild(child)
                for m_name in matched:
                    match_child = QTreeWidgetItem([
                        "Matching: %s" % m_name,
                        "satisfied",
                        "rule match",
                    ])
                    match_child.setFlags(Qt.ItemIsEnabled)
                    obj_item.addChild(match_child)
            browser_tree.addTopLevelItem(obj_item)
            obj_item.setExpanded(True)

        browser_summary.setText(
            "%d object(s) shown, %d assignment(s), %d Matching(s) "
            "(%d selected)"
            % (len(shown), assigned_count, matched_count,
               len(sel_keys)))
        for col in range(3):
            try:
                browser_tree.resizeColumnToContents(col)
            except Exception:
                pass

    def select_from_browser():
        viewport, scene = current_scene()
        if scene is None:
            return
        keys = set()
        for item in browser_tree.selectedItems():
            target = item if item.parent() is None else item.parent()
            k = target.data(0, Qt.UserRole)
            if k:
                keys.add(k)
        if not keys:
            say("Select at least one object in the Browser tab first.")
            return
        every = all_entities(scene, state["data"])
        items = []
        for e in every:
            if e["key"] in keys:
                items.extend([e["group"]] if e["group"] is not None else e["faces"])
        for owner in (viewport, scene, app):
            if owner is None:
                continue
            sel = getattr(owner, "selection", None)
            try:
                if isinstance(sel, set):
                    sel.clear()
                    sel.update(items)
                    break
                if isinstance(sel, list):
                    sel[:] = list(items)
                    break
            except Exception:
                continue
        _refresh(viewport, scene)
        refresh_browser()
        say("Selected %d object(s) from Browser." % len(keys))

    def reload_data(keep_system=None, keep_value=None):
        viewport, scene = current_scene()
        data = load_data(scene) if scene is not None \
            else clean_data(None)
        state["data"] = data
        state["scene_id"] = id(scene) if scene is not None else None
        systems = list(data["systems"].keys())
        system_cursor = _combo_cursor(system_combo)
        system_combo.blockSignals(True)
        system_combo.clear()
        system_combo.addItems(systems)
        system = keep_system if keep_system else \
            (systems[0] if systems else "")
        system_combo.setCurrentText(system)
        system_combo.blockSignals(False)
        _restore_combo_cursor(system_combo, system_cursor)
        sync_style_combos()
        reload_values(keep_value)
        refresh_scope_controls()
        refresh_browser()
        refresh_preview()
        vis_sync_after_reload()
        list_sync_after_reload()
        state["scene_signature"] = scene_signature(
            scene, current_selection(viewport, scene))

    def reload_values(keep_value=None):
        data = state["data"]
        values = data["systems"].get(current_system(), [])
        value_cursor = _combo_cursor(value_combo)
        value_combo.blockSignals(True)
        value_combo.clear()
        value_combo.addItems(values)
        value = keep_value if keep_value else \
            (values[0] if values else "")
        value_combo.setCurrentText(value)
        value_combo.blockSignals(False)
        _restore_combo_cursor(value_combo, value_cursor)

    def current_multiclass():
        system = current_system()
        value = current_value()
        if python_check.isChecked() and value \
                and not is_formula(value):
            value = "=" + value
        return {"system": system, "value": value}

    def scope_items(data):
        item = governing_matching(data)
        if item is not None:
            return matching_scope_items(item)
        return []

    def scope_item_label(set_name, multiclass):
        label = multiclass_label(multiclass)
        return "%s: %s" % (set_name, label) if set_name else label

    def refresh_scope_controls():
        data = state["data"]
        scope_title_label.setText(scope_title(data))
        list_header_label.setText(current_matching_header(data))
        selected = {entry.text() for entry in
                    active_multiclasses_list.selectedItems()}
        items = scope_items(data)
        state["scope_items"] = items
        state["scope_loading"] = True
        try:
            active_multiclasses_list.clear()
            for set_name, multiclass in items:
                label = scope_item_label(set_name, multiclass)
                active_multiclasses_list.addItem(label)
                if label in selected:
                    row_item = active_multiclasses_list.item(
                        active_multiclasses_list.count() - 1)
                    if row_item is not None:
                        row_item.setSelected(True)
            refresh_matching_title()
        finally:
            state["scope_loading"] = False

    def refresh_matching_title():
        data = state["data"]
        # The built-in 'All' Matching exists for the engine but is kept
        # out of the visible selector.
        names = [item["name"] for item in data.get("matchings", [])
                 if item["name"] != DEFAULT_MATCHING_NAME]
        typed = matching_title_combo.currentText()
        governing = governing_matching(data)
        active_name = governing["name"] if governing else DEFAULT_MATCHING_NAME
        display_name = "" if active_name == DEFAULT_MATCHING_NAME \
            else active_name
        matching_title_combo.blockSignals(True)
        matching_title_combo.clear()
        matching_title_combo.addItems(names)
        matching_title_combo.setCurrentText(
            typed if state.get("matching_title_dirty") else display_name)
        matching_title_combo.blockSignals(False)

    def activate_matching_title(name):
        name = _text(name)
        state["matching_title_dirty"] = False
        if not name:
            name = DEFAULT_MATCHING_NAME
        if name == state["data"].get("active_matching", DEFAULT_MATCHING_NAME):
            refresh_scope_controls()
            refresh_preview()
            return
        if find_matching(state["data"], name) is None:
            say("Matching %s does not exist yet; Add matching "
                "creates it from the title." % name)
            refresh_scope_controls()
            return

        def mutator(data):
            data["active_matching"] = name
            if name not in data.get("composition_matchings", []):
                data["composition_matchings"] = [name]
            return True

        item = find_matching(state["data"], name)
        count = len(matching_scope_items(item))
        commit(mutator,
               "Matching %s governs (%d rule(s) in %d set(s))."
               % (name, count, len(item.get("sets", []))))

    def rename_matching_title():
        name = _text(matching_title_combo.currentText())
        state["matching_title_dirty"] = False
        governing = governing_matching(state["data"])
        if not name:
            activate_matching_title(DEFAULT_MATCHING_NAME)
            return
        if governing is not None and governing["name"] == name:
            refresh_scope_controls()
            return
        if find_matching(state["data"], name) is not None:
            activate_matching_title(name)
            return
        if governing is None:
            add_matching_action()
            return
        old = governing["name"]
        commit(lambda data: rename_matching(data, old, name),
               "Renamed Matching %s to %s." % (old, name))

    def add_matching_action():
        name = _text(matching_title_combo.currentText())
        state["matching_title_dirty"] = False
        if not name:
            say("Type a Matching title first, then Add matching.")
            return
        if find_matching(state["data"], name) is not None:
            activate_matching_title(name)
            return

        def mutator(data):
            if not add_matching(data, name):
                return False
            data["active_matching"] = name
            comp = data.setdefault("composition_matchings", [])
            if name not in comp:
                comp.append(name)
            return True

        commit(mutator,
               "Added Matching %s and set it as active." % name)

    def remove_matching_action():
        governing = governing_matching(state["data"])
        typed = _text(matching_title_combo.currentText())
        name = governing["name"] if governing else typed
        state["matching_title_dirty"] = False
        if not name or find_matching(state["data"], name) is None:
            say("Choose a Matching title first, then Remove matching.")
            return
        if name == DEFAULT_MATCHING_NAME:
            say("%s is the default matching and cannot be removed."
                % DEFAULT_MATCHING_NAME)
            return
        commit(lambda data: remove_matching(data, name),
               "Removed Matching %s; %s governs again."
               % (name, DEFAULT_MATCHING_NAME))

    # --- Scope System-only actions (value == ANY_VALUE) ---
    def add_scope_system():
        system = current_system()
        if not system:
            say("Nothing added: type a System name first, then Add system.")
            return
        governing = governing_matching(state["data"])
        if governing is None:
            return
        rule = {"system": system, "value": ANY_VALUE}
        items = scope_items(state["data"])
        existing = [entry for _set_name, entry in items]
        if rule in existing:
            say("System %s (any value) is already in Matching %s."
                % (system, governing["name"]))
            return
        name = governing["name"]
        commit(lambda data: add_multiclass_to_matching(
            data, name, system, ANY_VALUE),
            "Added System %s (any value) to Matching %s."
            % (system, name))

    def remove_scope_system():
        data = state["data"]
        governing = governing_matching(data)
        items = scope_items(data)
        if governing is None or not items:
            say("No System rule in current Matching to remove.")
            return
        rows = sorted({index.row() for index in
                       active_multiclasses_list.selectedIndexes()})
        chosen = [items[row][1] for row in rows
                  if 0 <= row < len(items)
                  and items[row][1].get("value") == ANY_VALUE]
        if not chosen:
            sys_name = current_system()
            candidate = {"system": sys_name, "value": ANY_VALUE}
            if sys_name and candidate in [entry for _s, entry in items]:
                chosen = [candidate]
        if not chosen:
            say("Highlight a System (any value) rule in the list, or put its "
                "System in the field, then Remove system.")
            return
        removed = ", ".join(m["system"] for m in chosen)
        name = governing["name"]
        commit(lambda data: remove_multiclasses_from_matching(
            data, name, chosen),
            "Removed System rule(s) %s from Matching %s."
            % (removed, name))

    def clear_scope_systems():
        governing = governing_matching(state["data"])
        if governing is None:
            return
        items = scope_items(state["data"])
        if not any(m.get("value") == ANY_VALUE for _s, m in items):
            say("Current Matching has no System-only rules to clear.")
            return
        name = governing["name"]
        commit(lambda data: clear_matching_systems(data, name),
               "Cleared all System-only rules of Matching %s." % name)

    # --- Scope Multiclass (System + Value) actions ---
    def add_multiclass():
        multiclass = current_multiclass()
        if not multiclass["system"] or not multiclass["value"]:
            say("Nothing added: type a System and a Value first, "
                "then Add multiclass.")
            return
        governing = governing_matching(state["data"])
        if governing is None:
            return
        items = scope_items(state["data"])
        existing = [entry for _set_name, entry in items]
        if multiclass in existing:
            say("Multiclass already in Matching %s: %s."
                % (governing["name"], multiclass_label(multiclass)))
            return
        name = governing["name"]
        commit(lambda data: add_multiclass_to_matching(
            data, name, multiclass["system"], multiclass["value"]),
            "Added multiclass %s to Matching %s (set %s, OR)."
            % (multiclass_label(multiclass), name,
               multiclass["system"]))

    def remove_multiclass():
        data = state["data"]
        governing = governing_matching(data)
        items = scope_items(data)
        if governing is None or not items:
            say("No multiclass in current Matching to remove.")
            return
        rows = sorted({index.row() for index in
                       active_multiclasses_list.selectedIndexes()})
        chosen = [items[row][1] for row in rows
                  if 0 <= row < len(items)]
        if not chosen:
            current = current_multiclass()
            if current in [entry for _s, entry in items]:
                chosen = [current]
        if not chosen:
            say("Highlight a multiclass in the list, or put its "
                "System and Value in the fields, then Remove multiclass.")
            return
        removed = "; ".join(multiclass_label(multiclass)
                            for multiclass in chosen)
        name = governing["name"]
        commit(lambda data: remove_multiclasses_from_matching(
            data, name, chosen),
            "Removed multiclass(es) %s from Matching %s."
            % (removed, name))

    def clear_multiclasses():
        governing = governing_matching(state["data"])
        if governing is None or not scope_items(state["data"]):
            say("Current Matching has no multiclasses to clear.")
            return
        name = governing["name"]
        commit(lambda data: clear_matching_sets(data, name),
               "Cleared all multiclasses of Matching %s." % name)

    def refresh_preview():
        data = state["data"]
        list_header_label.setText(current_matching_header(data))
        _viewport, scene = current_scene()
        if scene is None:
            rebuild_md_column_buttons(["object", "kind", "layer", "visible"])
            state["table_loading"] = True
            try:
                list_table.setRowCount(0)
                list_table.setColumnCount(0)
            finally:
                state["table_loading"] = False
            refresh_browser()
            return

        systems, sections = export_composition_sections(scene, data,
                                                        resolve=False)
        shown_systems = _visible_systems_for_style(systems, data, sections)
        list_style = data.get("list_style", DEFAULT_LIST_STYLE)
        base_fields = ["object", "kind", "layer", "visible"]
        if list_style == "Match badge / status":
            base_fields = ["match"] + base_fields
        fields = base_fields + shown_systems
        obj_col = fields.index("object")
        first_sys_col = len(base_fields)

        viewport = _viewport
        selected_keys = {
            entity["key"] for entity in selected_entities(
                scene, current_selection(viewport, scene), data)}

        rebuild_md_column_buttons(fields)
        state["table_systems"] = shown_systems
        state["table_fields"] = fields
        state["table_loading"] = True
        try:
            list_table.setColumnCount(len(fields))
            list_table.setHorizontalHeaderLabels(fields)
            display_rows = []
            show_section_headers = (
                len(sections) > 1 or list_style == "Grouped"
            )
            for idx, (m_item, s_rows) in enumerate(sections):
                rgb = _PALETTE_COLORS[idx % len(_PALETTE_COLORS)]
                if show_section_headers:
                    display_rows.append(("header", m_item, len(s_rows), rgb))
                for r in s_rows:
                    display_rows.append(("row", r, m_item["name"], rgb))

            list_table.setRowCount(len(display_rows))
            for row_index, entry in enumerate(display_rows):
                kind_tag = entry[0]
                if kind_tag == "header":
                    _t, m_item, count, rgb = entry
                    header_text = "=== Matching: %s (%d object(s)) ===" % (
                        m_item["name"], count)
                    for col in range(len(fields)):
                        item = QTableWidgetItem(
                            header_text if col == 0 else "")
                        item.setFlags(Qt.ItemIsEnabled)
                        item.setFont(QFont("", 9, QFont.Bold))
                        item.setBackground(
                            QBrush(QColor(rgb[0], rgb[1], rgb[2], 55)))
                        if col == 0:
                            item.setData(Qt.UserRole, "__header__")
                        list_table.setItem(row_index, col, item)
                else:
                    _t, row, _mname, rgb = entry
                    for column, field in enumerate(fields):
                        item = QTableWidgetItem(str(row.get(field, "")))
                        if column == obj_col:
                            try:
                                item.setData(Qt.UserRole, row["key"])
                            except Exception:
                                pass
                            try:
                                item.setToolTip(
                                    "Rename this object. A loose "
                                    "solid/face name is stored in "
                                    "this file; clear it to restore "
                                    "the automatic name.")
                            except Exception:
                                pass
                        elif column < first_sys_col:
                            try:
                                item.setFlags(
                                    item.flags() & ~Qt.ItemIsEditable)
                            except Exception:
                                pass
                        if row.get("key") in selected_keys:
                            item.setBackground(
                                QBrush(QColor(255, 243, 205)))
                        elif field == "match":
                            item.setBackground(
                                QBrush(QColor(rgb[0], rgb[1], rgb[2], 45)))
                        list_table.setItem(row_index, column, item)
            try:
                list_table.resizeColumnsToContents()
            except Exception:
                pass
        finally:
            state["table_loading"] = False
        refresh_browser()
        sync_linked_markdown(scene)

    def sync_linked_markdown(scene):
        if state["markdown_scene"] is not scene:
            return
        text = markdown_editor.toPlainText()
        if LIST_START not in text or LIST_END not in text:
            return
        new_text, _was = upsert_linked_list(
            text, linked_list_block(scene, state["data"]), _LIST_BLOCK)
        if new_text == text:
            return
        state["markdown_loading"] = True
        try:
            markdown_editor.setPlainText(new_text)
        finally:
            state["markdown_loading"] = False
        render_markdown_preview()
        state["markdown_dirty"] = True
        markdown_save_timer.start()

    def render_markdown_preview():
        markdown_render.setHtml(
            markdown_to_html(markdown_editor.toPlainText()))

    def flush_markdown():
        scene = state["markdown_scene"]
        if scene is None or not state["markdown_dirty"]:
            return False
        data = load_data(scene)
        data["markdown"] = markdown_editor.toPlainText()
        if store_data(scene, data):
            state["markdown_dirty"] = False
            return True
        return False

    def save_markdown_now(announce=False):
        _viewport, scene = current_scene()
        if scene is None:
            if announce:
                say("No scene available; Markdown not saved.")
            return False
        if state["markdown_scene"] is not None and \
                scene is not state["markdown_scene"]:
            flush_markdown()
            reload_markdown()
        data = load_data(scene)
        data["markdown"] = markdown_editor.toPlainText()
        if store_data(scene, data):
            state["markdown_scene"] = scene
            state["markdown_scene_id"] = id(scene)
            state["markdown_dirty"] = False
            state["data"] = data
            if announce:
                say("Markdown saved in this file, with the "
                    "classifications. It reopens with the document.")
            return True
        if announce:
            say("Could not save Markdown: this file exposes "
                "no plugin_data.")
        return False

    markdown_save_timer = QTimer(panel)
    markdown_save_timer.setSingleShot(True)
    markdown_save_timer.setInterval(800)
    markdown_save_timer.timeout.connect(
        lambda: save_markdown_now(False))

    def on_markdown_changed():
        if state["markdown_loading"]:
            return
        render_markdown_preview()
        state["markdown_dirty"] = True
        markdown_save_timer.start()

    def reload_markdown():
        _viewport, scene = current_scene()
        scene_id = id(scene) if scene is not None else None
        if scene_id == state["markdown_scene_id"] and \
                state["markdown_scene"] is scene:
            return
        flush_markdown()
        markdown_save_timer.stop()
        state["markdown_scene"] = scene
        state["markdown_scene_id"] = scene_id
        text = load_data(scene)["markdown"] \
            if scene is not None else None
        state["markdown_loading"] = True
        try:
            markdown_editor.setPlainText(
                "" if text is None else text)
        finally:
            state["markdown_loading"] = False
        state["markdown_dirty"] = False
        render_markdown_preview()

    def apply_markdown_view():
        view = markdown_view_combo.currentText()
        markdown_editor.setVisible(view in ("Split", "Editor"))
        markdown_render.setVisible(view in ("Split", "Preview"))

    def import_markdown():
        path, _filter = QFileDialog.getOpenFileName(
            panel, "Import Markdown", "",
            "Markdown (*.md *.markdown *.txt);;All files (*)")
        if not path:
            return
        reload_markdown()
        try:
            with open(path, "r", encoding="utf-8",
                      errors="replace") as handle:
                text = handle.read()
        except Exception as error:
            say("Markdown import failed: %s" % error)
            return
        state["markdown_loading"] = True
        try:
            markdown_editor.setPlainText(text)
        finally:
            state["markdown_loading"] = False
        render_markdown_preview()
        state["markdown_dirty"] = True
        save_markdown_now(False)
        say("Imported %s and saved it in this file." % path)

    def export_markdown():
        path, _filter = QFileDialog.getSaveFileName(
            panel, "Export Markdown", "notes.md",
            "Markdown (*.md);;All files (*)")
        if not path:
            return
        if "." not in path.rsplit("/", 1)[-1].rsplit("\\", 1)[-1]:
            path += ".md"
        try:
            with open(path, "w", encoding="utf-8",
                      newline="\n") as handle:
                handle.write(markdown_editor.toPlainText())
        except Exception as error:
            say("Markdown export failed: %s" % error)
            return
        say("Exported Markdown to %s." % path)

    # --- Visualization tab: saved compositions over the Matchings ---
    vis_state = {"loading": False, "name_dirty": False,
                 "scene_id": None, "matchings_repr": None}

    def vis_say(text):
        vis_status.setText(text)
        for widget in (vis_status, panel):
            try:
                widget.repaint()
            except Exception:
                pass
        try:
            QApplication.processEvents()
        except Exception:
            pass

    def vis_current_rows():
        rows = []
        for row in range(vis_table.rowCount()):
            name_item = vis_table.item(row, 0)
            combo = vis_table.cellWidget(row, 1)
            section_combo = vis_table.cellWidget(row, 2)
            fill_btn = vis_table.cellWidget(row, 3)
            if name_item is None:
                continue
            matching = _text(name_item.data(Qt.UserRole)) \
                or _text(name_item.text())
            cut_fill = _vis_normalize_hex_color(
                fill_btn.property("cut_fill") if fill_btn is not None
                else DEFAULT_CUT_FILL_HEX)
            rows.append({
                "matching": matching,
                "use": True,
                "style": combo.currentText()
                         if combo is not None else DEFAULT_VISUAL_STYLE,
                "section": section_combo.currentText()
                           if section_combo is not None
                           else DEFAULT_SECTION_MODE,
                "cut_fill": cut_fill,
            })
        return rows

    def vis_set_rows(rows):
        vis_state["loading"] = True
        try:
            vis_table.setRowCount(0)
            for entry in rows:
                row = vis_table.rowCount()
                vis_table.insertRow(row)
                label = entry["matching"]
                if entry.get("missing"):
                    label += " (missing)"
                name_item = QTableWidgetItem(label)
                name_item.setData(Qt.UserRole, entry["matching"])
                name_item.setFlags(Qt.ItemIsEnabled
                                   | Qt.ItemIsSelectable)
                vis_table.setItem(row, 0, name_item)
                combo = QComboBox()
                combo.addItems(list(VISUAL_STYLES))
                style = entry.get("style")
                combo.setCurrentText(
                    style if style in VISUAL_STYLES
                    else DEFAULT_VISUAL_STYLE)
                vis_table.setCellWidget(row, 1, combo)
                section_combo = QComboBox()
                _sc_now = current_scene()[1]
                sec_modes = vis_available_section_modes(_sc_now)
                sec_mode = _text(entry.get("section")) or DEFAULT_SECTION_MODE
                if sec_mode not in sec_modes:
                    sec_mode = DEFAULT_SECTION_MODE
                section_combo.addItems(sec_modes)
                section_combo.setCurrentText(sec_mode)
                vis_table.setCellWidget(row, 2, section_combo)
                fill_hex = _vis_normalize_hex_color(entry.get("cut_fill"))
                fill_btn = QPushButton(fill_hex)
                fill_btn.setProperty("cut_fill", fill_hex)

                def _style_fill_btn(btn, hx):
                    qc = QColor(hx)
                    lum = 0.299 * qc.red() + 0.587 * qc.green() + 0.114 * qc.blue()
                    fg = "#000000" if lum > 140 else "#FFFFFF"
                    btn.setText(hx)
                    btn.setProperty("cut_fill", hx)
                    btn.setStyleSheet(
                        "background-color: %s; color: %s; font-weight: bold;" % (hx, fg))

                def _pick_fill_color(_checked=False, btn=fill_btn):
                    current_hx = _vis_normalize_hex_color(btn.property("cut_fill"))
                    chosen = QColorDialog.getColor(QColor(current_hx), panel, "Cut fill color")
                    if chosen.isValid():
                        _style_fill_btn(btn, chosen.name().upper())

                _style_fill_btn(fill_btn, fill_hex)
                fill_btn.setToolTip("Choose the cap face fill color for this Matching's section cut.")
                fill_btn.clicked.connect(_pick_fill_color)
                vis_table.setCellWidget(row, 3, fill_btn)
            try:
                vis_table.resizeColumnToContents(0)
                vis_table.resizeColumnToContents(1)
                vis_table.resizeColumnToContents(2)
            except Exception:
                pass
        finally:
            vis_state["loading"] = False

    def vis_rows_for_composition(scene, data, comp):
        known = [item["name"] for item in data.get("matchings", [])
                 if item["name"] != DEFAULT_MATCHING_NAME]
        rows = []
        used = set()
        if comp is not None:
            for layer in comp["layers"]:
                if layer["matching"] == DEFAULT_MATCHING_NAME:
                    # Built-in default kept internally, not in the rows.
                    continue
                rows.append({
                    "matching": layer["matching"],
                    "use": True,
                    "style": layer["style"],
                    "section": layer.get("section",
                                         DEFAULT_SECTION_MODE),
                    "cut_fill": _vis_normalize_hex_color(
                        layer.get("cut_fill")),
                    "missing": layer["matching"] not in known,
                })
                used.add(layer["matching"])
        for name in known:
            if name not in used:
                rows.append({"matching": name, "use": True,
                             "style": DEFAULT_VISUAL_STYLE,
                             "section": DEFAULT_SECTION_MODE,
                             "cut_fill": DEFAULT_CUT_FILL_HEX,
                             "missing": False})
        return rows

    def vis_refresh_combo(scene, keep_name=None):
        vis_data_obj = load_visual_data(scene) if scene is not None \
            else clean_visual_data(None)
        names = [comp["name"]
                 for comp in vis_data_obj["compositions"]]
        chosen = keep_name
        if chosen is None:
            chosen = vis_combo.currentText() \
                if vis_state["name_dirty"] else (
                    vis_data_obj["active"]
                    or (names[0] if names else ""))
        vis_combo.blockSignals(True)
        vis_combo.clear()
        vis_combo.addItems(names)
        vis_combo.setCurrentText(chosen or "")
        vis_combo.blockSignals(False)
        return vis_data_obj

    def vis_load_panel(scene, data=None, comp=None, keep_name=None):
        vis_data_obj = load_visual_data(scene) if scene is not None \
            else clean_visual_data(None)
        if data is None:
            data = load_data(scene) if scene is not None \
                else clean_data(None)
        vis_refresh_combo(scene, keep_name)
        if comp is None:
            comp = find_visual_composition(
                vis_data_obj, _text(vis_combo.currentText()))
        vis_set_rows(vis_rows_for_composition(scene, data, comp)
                     if scene is not None else [])
        vis_state["scene_id"] = id(scene) if scene is not None else None
        vis_state["matchings_repr"] = repr(data.get("matchings"))
        return vis_data_obj, comp

    def vis_composition_from_panel():
        name = _text(vis_combo.currentText()) or "Composition"
        layers = [
            {"matching": row["matching"], "style": row["style"],
             "section": row.get("section", DEFAULT_SECTION_MODE),
             "cut_fill": _vis_normalize_hex_color(row.get("cut_fill"))}
            for row in vis_current_rows() if row["use"]
        ]
        return {"name": name, "layers": layers}

    def vis_describe(comp, counts, missing):
        parts = [
            "%s: %s (%s)" % (layer["matching"], layer["style"],
                             layer["section"])
            if layer.get("section", DEFAULT_SECTION_MODE) != DEFAULT_SECTION_MODE
            else "%s: %s" % (layer["matching"], layer["style"])
            for layer in comp["layers"]
        ]
        text = "Composition %s applied" % comp["name"]
        if parts:
            text += " (%s)" % ", ".join(parts)
        if counts:
            text += "; objects: " + ", ".join(
                "%s %d" % (style, counts[style])
                for style in VISUAL_STYLES if counts.get(style))
        if missing:
            text += "; missing Matching(s): " + ", ".join(missing)
        return text + "."

    def vis_run_apply(comp, save=False):
        viewport, scene = current_scene()
        if scene is None:
            vis_say("No scene available; nothing changed.")
            return False
        data = load_data(scene)
        vis_data_obj = load_visual_data(scene)
        result = {}

        selected_matching = None
        current_row = vis_table.currentRow()
        panel_rows = vis_current_rows()
        if 0 <= current_row < len(panel_rows) \
                and panel_rows[current_row]["use"]:
            selected_matching = panel_rows[current_row]["matching"]

        def apply_change():
            result["counts"], result["missing"] = apply_visual_composition(
                scene, vis_data_obj, data, comp,
                viewport=viewport, app=app, save=save,
                selected_matching=selected_matching)

        ok, detail = run_in_history(viewport, scene, apply_change)
        if ok:
            vis_state["name_dirty"] = False
            vis_load_panel(scene, data=data, comp=comp,
                           keep_name=comp["name"])
            vis_say("%s (%s). Ctrl+Z undoes it."
                    % (vis_describe(comp, result.get("counts", {}),
                                    result.get("missing", [])), detail))
        else:
            vis_say("Failed; visualization unchanged (%s)." % detail)
        return ok

    def vis_on_composition_chosen(_index=None):
        if vis_state["loading"]:
            return
        _viewport, scene = current_scene()
        if scene is None:
            return
        data = load_data(scene)
        comp = find_visual_composition(
            load_visual_data(scene),
            _text(vis_combo.currentText()))
        if comp is None:
            return
        vis_state["name_dirty"] = False
        vis_set_rows(vis_rows_for_composition(scene, data, comp))
        vis_run_apply(comp)

    def vis_on_save():
        comp = vis_composition_from_panel()
        if not comp["layers"]:
            vis_say("Add at least one Matching before saving "
                    "the composition.")
            return
        vis_run_apply(comp, save=True)

    def vis_on_delete():
        viewport, scene = current_scene()
        if scene is None:
            vis_say("No scene available; nothing changed.")
            return
        name = _text(vis_combo.currentText())
        vis_data_obj = load_visual_data(scene)
        if find_visual_composition(vis_data_obj, name) is None:
            vis_say("Choose a saved composition first, then "
                    "Delete composition.")
            return
        result = {}

        def apply_change():
            result["deleted"] = delete_visual_composition(
                vis_data_obj, name)
            store_visual_data(scene, vis_data_obj)

        ok, detail = run_in_history(viewport, scene, apply_change)
        if ok and result.get("deleted"):
            vis_state["name_dirty"] = False
            vis_load_panel(scene, data=load_data(scene))
            vis_say("Deleted composition %s (%s). The current "
                    "view was left as it is; Restore original returns "
                    "the recorded appearance. Ctrl+Z undoes it."
                    % (name, detail))
        else:
            vis_say("Failed; composition not deleted (%s)." % detail)

    def vis_on_apply():
        comp = vis_composition_from_panel()
        if not comp["layers"]:
            vis_say("Add at least one Matching before applying "
                    "the composition.")
            return
        vis_run_apply(comp)

    def vis_on_restore():
        viewport, scene = current_scene()
        if scene is None:
            vis_say("No scene available; nothing changed.")
            return
        data = load_data(scene)
        vis_data_obj = load_visual_data(scene)
        result = {}

        def apply_change():
            result["restored"] = restore_visual_original(
                scene, vis_data_obj, data,
                viewport=viewport, app=app)

        ok, detail = run_in_history(viewport, scene, apply_change)
        if ok:
            vis_load_panel(scene, data=data)
            vis_say("Restored the recorded original appearance of "
                    "%d object(s) (%s). Ctrl+Z undoes it."
                    % (result.get("restored", 0), detail))
        else:
            vis_say("Failed; visualization unchanged (%s)." % detail)

    def vis_move_row(step):
        row = vis_table.currentRow()
        target = row + step
        rows = vis_current_rows()
        if row < 0 or target < 0 or target >= len(rows):
            return
        rows[row], rows[target] = rows[target], rows[row]
        vis_set_rows(rows)
        vis_table.setCurrentCell(target, 0)

    def vis_on_refresh():
        _viewport, scene = current_scene()
        if scene is None:
            vis_say("No scene available.")
            return
        data = load_data(scene)
        previous = {row["matching"]: row
                    for row in vis_current_rows()}
        comp = find_visual_composition(
            load_visual_data(scene),
            _text(vis_combo.currentText()))
        rows = vis_rows_for_composition(scene, data, comp)
        for row in rows:
            old = previous.get(row["matching"])
            if old is not None and comp is None:
                row["use"] = True
                row["style"] = old["style"]
                row["section"] = old.get("section", DEFAULT_SECTION_MODE)
                row["cut_fill"] = _vis_normalize_hex_color(old.get("cut_fill"))
        vis_refresh_combo(scene)
        vis_set_rows(rows)
        vis_state["scene_id"] = id(scene)
        vis_state["matchings_repr"] = repr(data.get("matchings"))
        vis_say("Matchings refreshed from Multiclass (%d row(s))."
                % len(rows))

    def vis_sync_after_reload():
        _viewport, scene = current_scene()
        if scene is None:
            return
        data = state["data"]
        previous = {row["matching"]: row
                    for row in vis_current_rows()}
        comp = find_visual_composition(
            load_visual_data(scene),
            _text(vis_combo.currentText()))
        rows = vis_rows_for_composition(scene, data, comp)
        for row in rows:
            old = previous.get(row["matching"])
            if old is not None and comp is None:
                row["use"] = True
                row["style"] = old["style"]
                row["section"] = old.get("section", DEFAULT_SECTION_MODE)
                row["cut_fill"] = _vis_normalize_hex_color(old.get("cut_fill"))
        vis_refresh_combo(scene)
        vis_set_rows(rows)
        vis_state["scene_id"] = id(scene)
        vis_state["matchings_repr"] = repr(data.get("matchings"))

    def commit(mutator, success_text):
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing changed.")
            return False
        if state["markdown_scene"] is scene:
            flush_markdown()
        data = load_data(scene)
        result = {}

        def apply_change():
            result["value"] = mutator(data)
            store_data(scene, data)

        ok, detail = run_in_history(viewport, scene, apply_change)
        stored = load_data(scene)
        if stored != clean_data(data):
            if store_data(scene, data):
                detail += ("; stored directly in plugin_data "
                           "because the history did not record it, "
                           "so Ctrl+Z may not include this step")
                ok = True
            else:
                ok = False
                detail += "; plugin_data could not be written"
        if ok:
            state["data"] = data
            if "stored directly" in detail:
                say("%s (%s)." % (success_text, detail))
            else:
                say("%s (%s). Ctrl+Z undoes it."
                    % (success_text, detail))
        else:
            say("Failed; nothing was assigned or stored (%s)."
                % detail)
        reload_data(current_system(), current_value())
        return ok

    def on_measure_mode_changed(mode):
        if mode == "None":
            return
        viewport, scene = current_scene()
        if scene is None:
            return
        sel = current_selection(viewport, scene)
        entities = selected_entities(scene, sel, load_data(scene))
        extracted = extract_viewport_measurement(mode, entities, sel)
        if extracted:
            value_combo.setCurrentText(extracted)
            say("Extracted %s from viewport selection: %s"
                % (mode, extracted))

    def assign_selected(clear=False):
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing assigned.")
            return
        system = current_system()
        sel = current_selection(viewport, scene)
        entities = selected_entities(scene, sel, load_data(scene))
        measure_mode = measure_combo.currentText()
        value = "" if clear else current_value()
        if not clear and measure_mode != "None":
            extracted = extract_viewport_measurement(
                measure_mode, entities, sel)
            if extracted:
                value = extracted
                value_combo.setCurrentText(value)
        formula = ""
        if not clear and value and \
                (python_check.isChecked() or is_formula(value)):
            formula = value if is_formula(value) else "=" + value
            value = formula
            if not python_check.isChecked():
                python_check.setChecked(True)
        missing = []
        if not system:
            missing.append("the System field is blank")
        if not clear and not value:
            missing.append("the Value field is blank")
        if not entities:
            missing.append("nothing is selected")
        if missing:
            say("Nothing assigned: %s." % "; ".join(missing))
            return
        system_existed = system in load_data(scene)["systems"]
        results = {}
        if formula:
            data = load_data(scene)
            for entity in entities:
                try:
                    results[entity["key"]] = evaluate_formula(
                        formula,
                        formula_variables(scene, data, entity))
                except ValueError as error:
                    say("Formula error on %s (%s): %s."
                        % (entity["name"], entity["kind"], error))
                    return
        keys = [entity["key"] for entity in entities]
        names = ", ".join("%s (%s)" % (entity["name"], entity["kind"])
                          for entity in entities[:4])
        if len(entities) > 4:
            names += ", ..."
        if clear:
            text = "Cleared %s on %d object(s): %s" % (
                system, len(entities), names)
        elif formula:
            shown = ", ".join("%s -> %s" % (e["name"], results[e["key"]])
                              for e in entities[:4])
            text = "Assigned %s %s to %d object(s): %s" % (
                system, formula, len(entities), shown)
        else:
            text = "Assigned %s = %s to %d object(s): %s" % (
                system, value, len(entities), names)
        if not system_existed:
            text = "Created system %s. %s" % (system, text)

        def mutator(data):
            for entity in entities:
                if entity["kind"].startswith("Loose"):
                    data.setdefault("loose_items", {})[
                        entity["key"]] = {
                            "kind": entity["kind"],
                            "name": entity["name"],
                            "faces": len(entity["faces"]),
                        }
            return assign_value(data, keys, system, value)

        commit(mutator, text)

    def composition_matching_entities(scene, data):
        every = all_entities(scene, data)
        comp_items = composition_matching_items(data)
        matched = {}
        for idx, item in enumerate(comp_items):
            rgb = _PALETTE_COLORS[idx % len(_PALETTE_COLORS)]
            has_mc = matching_has_multiclasses(item)
            if not has_mc:
                if item.get("name") == DEFAULT_MATCHING_NAME:
                    for e in every:
                        matched.setdefault(e["key"], (e, rgb))
                continue
            for e in every:
                if matching_matches_entity(scene, data, e, item):
                    matched.setdefault(e["key"], (e, rgb))
        return matched

    def apply_object_visualization_styles(scene, data, every, comp_items):
        """Apply each matching's object visualization style within the active composition.

        Different matchings in the same composition can have distinct object states
        (e.g., Pisos -> Ghost / X-Ray, Alvenaria -> Highlight), and another composition
        can invert or vary those object states independently.
        """
        comp_names = [m["name"] for m in comp_items]
        matching_sets = []
        matched_any_keys = set()
        for idx, m_item in enumerate(comp_items):
            rgb = _PALETTE_COLORS[idx % len(_PALETTE_COLORS)]
            style = get_composition_matching_style(data, m_item["name"], comp_names)
            has_mc = matching_has_multiclasses(m_item)
            m_entities = []
            if not has_mc:
                if m_item.get("name") == DEFAULT_MATCHING_NAME:
                    m_entities = list(every)
            else:
                m_entities = [
                    e for e in every
                    if matching_matches_entity(scene, data, e, m_item)
                ]
            m_keys = {e["key"] for e in m_entities}
            matched_any_keys.update(m_keys)
            matching_sets.append((m_item, style, rgb, m_entities, m_keys))

        # Determine visibility per object across composition rules
        has_isolate_or_highlight = any(
            st in ("Isolate", "Highlight") for _m, st, _rgb, _ents, _ks in matching_sets
        )
        desired = {}
        for entity in every:
            ekey = entity["key"]
            if ekey in matched_any_keys:
                desired[ekey] = True
            elif has_isolate_or_highlight:
                # Objects outside matching rules are hidden when Isolate or Highlight is active
                desired[ekey] = False
            else:
                desired[ekey] = True
        apply_visibility(every, desired)

        # Apply object-level appearance states (opacity, color, highlight selection)
        highlight_items = []
        for entity in every:
            ekey = entity["key"]
            # Default reset when not Ghost / X-Ray
            active_styles = [
                st for _m, st, _rgb, _ents, ks in matching_sets if ekey in ks
            ]
            if "Ghost / X-Ray" in active_styles:
                for face in entity.get("faces", []):
                    set_face_opacity(face, 1.0)
            elif any(st == "Ghost / X-Ray" for _m, st, _rgb, _ents, _ks in matching_sets):
                for face in entity.get("faces", []):
                    set_face_opacity(face, 0.2)
            else:
                for face in entity.get("faces", []):
                    set_face_opacity(face, 1.0)

        for _m_item, style, rgb, m_entities, _m_keys in matching_sets:
            if style == "Colorize":
                for entity in m_entities:
                    for face in entity.get("faces", []):
                        set_face_color(face, rgb)
            elif style == "Highlight":
                for entity in m_entities:
                    if entity["group"] is not None:
                        highlight_items.append(entity["group"])
                    else:
                        highlight_items.extend(entity["faces"])

        if highlight_items:
            viewport_local, _sc = current_scene()
            for owner in (viewport_local, scene, app):
                if owner is None:
                    continue
                sel = getattr(owner, "selection", None)
                try:
                    if isinstance(sel, set):
                        sel.clear()
                        sel.update(highlight_items)
                        break
                    if isinstance(sel, list):
                        sel[:] = list(highlight_items)
                        break
                except Exception:
                    continue

        return matching_sets, matched_any_keys

    def filter_visibility(mode):
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing changed.")
            return
        data = load_data(scene)
        vp_style = data.get("viewport_style", DEFAULT_VIEWPORT_STYLE)
        every = all_entities(scene, data)
        matched_map = composition_matching_entities(scene, data)
        matching_keys = set(matched_map.keys())
        matching = [pair[0] for pair in matched_map.values()]

        if mode != "show_all" and not matching:
            say("No object is framed by the active Matching/composition.")
            return

        if mode == "apply_style" and vp_style == "Highlight":
            select_matching()
            return

        def apply_change():
            if mode == "show":
                desired = {entity["key"]: True for entity in matching}
                apply_visibility(every, desired)
            elif mode == "hide":
                desired = {entity["key"]: False for entity in matching}
                apply_visibility(every, desired)
            elif mode == "show_all":
                desired = {entity["key"]: True for entity in every}
                apply_visibility(every, desired)
                for entity in every:
                    for face in entity.get("faces", []):
                        set_face_opacity(face, 1.0)
            else:
                comp_items = composition_matching_items(data)
                apply_object_visualization_styles(scene, data, every, comp_items)

        ok, detail = run_in_history(viewport, scene, apply_change)
        if ok:
            if mode == "show_all":
                say("Shown all %d object(s) (%s)." % (len(every), detail))
            elif mode == "apply_style":
                say("Applied %s style to %d object(s) (%s)."
                    % (vp_style, len(matching), detail))
            else:
                say("Updated %d object(s) (%s)." % (len(matching), detail))
        else:
            say("Failed; visibility unchanged (%s)." % detail)
        refresh_preview()

    def select_matching():
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing selected.")
            return
        data = load_data(scene)
        matched_map = composition_matching_entities(scene, data)
        matching = [pair[0] for pair in matched_map.values()]
        if not matching:
            say("No object is framed by the active Matching/composition.")
            return
        items = []
        for entity in matching:
            if entity["group"] is not None:
                items.append(entity["group"])
            else:
                items.extend(entity["faces"])
        done = False
        for owner in (viewport, scene, app):
            if owner is None:
                continue
            selection = getattr(owner, "selection", None)
            try:
                if isinstance(selection, set):
                    selection.clear()
                    selection.update(items)
                    done = True
                    break
                if isinstance(selection, list):
                    selection[:] = list(items)
                    done = True
                    break
            except Exception:
                continue
        if not done:
            for owner in (viewport, scene, app):
                setter = getattr(owner, "set_selection", None) \
                    if owner else None
                if callable(setter):
                    try:
                        setter(list(items))
                        done = True
                        break
                    except Exception:
                        continue
        _refresh(viewport, scene)
        refresh_browser()
        if done:
            say("Selected %d object(s)." % len(matching))
        else:
            say("Found %d object(s), but host selection could not be written."
                % len(matching))

    def add_system():
        name = current_system()
        if not name:
            say("Type the new system name in the System field first.")
            return
        if name in state["data"]["systems"]:
            say("System %s already exists." % name)
            return
        commit(lambda data: data["systems"].setdefault(name, []),
               "Added system %s" % name)

    def rename_current_system():
        old = current_system()
        if old not in state["data"]["systems"]:
            say("Choose an existing system to rename.")
            return
        new, accepted = QInputDialog.getText(
            panel, PLUGIN_NAME, "New name for system %s:" % old,
            text=old)
        new = _text(new)
        if not accepted or not new or new == old:
            return
        if new in state["data"]["systems"]:
            say("System %s already exists." % new)
            return
        if commit(lambda data: rename_system(data, old, new),
                  "Renamed system %s to %s" % (old, new)):
            reload_data(new, current_value())

    def delete_current_system():
        system = current_system()
        if system not in state["data"]["systems"]:
            say("Choose an existing system to delete.")
            return
        commit(lambda data: delete_system(data, system),
               "Deleted system %s and its assignments" % system)

    def add_value():
        system = current_system()
        value = current_value()
        measure_mode = measure_combo.currentText()
        if not value and measure_mode != "None":
            viewport, scene = current_scene()
            if scene is not None:
                sel = current_selection(viewport, scene)
                entities = selected_entities(scene, sel, load_data(scene))
                value = extract_viewport_measurement(
                    measure_mode, entities, sel)
                if value:
                    value_combo.setCurrentText(value)
        if not system or not value:
            say("Type the system and the new value first.")
            return
        if python_check.isChecked() or is_formula(value):
            assign_selected(False)
            return
        if value in state["data"]["systems"].get(system, []):
            say("Value %s already exists in %s." % (value, system))
            return

        def mutator(data):
            data["systems"].setdefault(system, []).append(value)

        commit(mutator, "Added value %s to %s" % (value, system))

    def delete_current_value():
        system = current_system()
        value = current_value()
        if is_formula(value):
            say("Clear the formula on the objects themselves.")
            return
        if value not in state["data"]["systems"].get(system, []):
            say("Choose an existing value to delete.")
            return
        commit(lambda data: delete_value(data, system, value),
               "Deleted value %s from %s and cleared it"
               % (value, system))

    def _list_is_header(row):
        item = list_table.item(row, 0)
        return item is not None and item.data(Qt.UserRole) == "__header__"

    def _list_selected_data_rows():
        rows = sorted({idx.row() for idx in list_table.selectedIndexes()})
        return [row for row in rows if not _list_is_header(row)]

    def _list_swap_rows(r1, r2, select_row):
        columns = list_table.columnCount()
        for col in range(columns):
            first = list_table.takeItem(r1, col)
            second = list_table.takeItem(r2, col)
            if second is not None:
                list_table.setItem(r1, col, second)
            if first is not None:
                list_table.setItem(r2, col, first)
        list_table.clearSelection()
        if select_row >= 0:
            for col in range(columns):
                item = list_table.item(select_row, col)
                if item is not None:
                    item.setSelected(True)

    def list_move_rows(step):
        rows = _list_selected_data_rows()
        if not rows:
            say("Select an object row in the List table first.")
            return
        ordered = sorted(rows, reverse=(step > 0))
        selected = set(rows)
        moved = 0
        for row in ordered:
            target = row + step
            if target < 0 or target >= list_table.rowCount():
                continue
            if _list_is_header(target) or target in selected:
                continue
            _list_swap_rows(row, target, target)
            selected.discard(row)
            selected.add(target)
            moved += 1
        if moved:
            say("Moved %d row(s) %s in the list."
                % (moved, "down" if step > 0 else "up"))
        else:
            say("Selected row(s) cannot move further %s."
                % ("down" if step > 0 else "up"))

    def list_refresh():
        reload_data(current_system(), current_value())
        reload_markdown()
        render_markdown_preview()
        say("Refreshed the List from the active file.")

    # --- Saved lists: on/off Matching sets filtering the List ---
    list_state = {"loading": False, "name_dirty": False}

    def list_current_definition():
        return find_list_definition(
            state["data"], _text(list_combo.currentText()))

    def list_rebuild_table(lst, data):
        list_state["loading"] = True
        try:
            list_sets_table.setRowCount(0)
            known = {m["name"] for m in data.get("matchings", [])}
            entries = [entry for entry in lst.get("entries", [])
                       if entry.get("matching") != DEFAULT_MATCHING_NAME] \
                if lst is not None else []
            for entry in entries:
                row = list_sets_table.rowCount()
                list_sets_table.insertRow(row)
                label = entry["matching"]
                if entry["matching"] not in known:
                    label += " (missing)"
                name_item = QTableWidgetItem(label)
                name_item.setData(Qt.UserRole, entry["matching"])
                name_item.setFlags(Qt.ItemIsEnabled
                                   | Qt.ItemIsSelectable)
                list_sets_table.setItem(row, 0, name_item)
                remove_button = QPushButton("Remove")
                remove_button.clicked.connect(
                    lambda _c=False, r=row: list_on_remove(r))
                list_sets_table.setCellWidget(row, 1, remove_button)
            try:
                list_sets_table.resizeColumnsToContents()
            except Exception:
                pass
        finally:
            list_state["loading"] = False

    def list_rebuild_add_combo(lst, data):
        present = {entry["matching"]
                   for entry in lst.get("entries", [])} \
            if lst is not None else set()
        available = [m["name"] for m in data.get("matchings", [])
                     if m["name"] != DEFAULT_MATCHING_NAME
                     and m["name"] not in present]
        list_add_combo.blockSignals(True)
        list_add_combo.clear()
        list_add_combo.addItems(available)
        list_add_combo.blockSignals(False)

    def list_load_panel(keep_name=None):
        data = state["data"]
        names = [item["name"] for item in data.get("lists", [])]
        chosen = keep_name
        if chosen is None:
            chosen = list_combo.currentText() \
                if list_state["name_dirty"] else (
                    data.get("active_list")
                    or (names[0] if names else ""))
        list_combo.blockSignals(True)
        list_combo.clear()
        list_combo.addItems(names)
        list_combo.setCurrentText(chosen or "")
        list_combo.blockSignals(False)
        lst = find_list_definition(
            data, _text(list_combo.currentText()))
        list_rebuild_table(lst, data)
        list_rebuild_add_combo(lst, data)

    def list_entries_from_table():
        entries = []
        for row in range(list_sets_table.rowCount()):
            name_item = list_sets_table.item(row, 0)
            if name_item is None:
                continue
            matching = _text(name_item.data(Qt.UserRole)) \
                or _text(name_item.text())
            entries.append({
                "matching": matching,
                "enabled": True,
            })
        return entries

    def list_on_save():
        entries = list_entries_from_table()
        if not entries:
            say("Add at least one Matching to the list before saving.")
            return
        name = _text(list_combo.currentText()) or "List"

        def mutator(data):
            save_list_definition(
                data, {"name": name, "entries": entries})
            data["active_list"] = name
            return True

        commit(mutator, "Saved list '%s' (%d Matching(s))."
               % (name, len(entries)))
        list_state["name_dirty"] = False
        list_load_panel(keep_name=name)
        refresh_preview()
        list_sync_md_columns(
            find_list_definition(state["data"], name))

    def list_on_add():
        matching = _text(list_add_combo.currentText())
        if not matching:
            say("Choose a Matching to add first.")
            return
        lst = list_current_definition()
        list_name = lst["name"] if lst is not None else \
            (_text(list_combo.currentText()) or matching)

        def mutator(data):
            item = save_list_definition(
                data, {"name": list_name,
                       "entries": (lst or {}).get("entries", [])})
            entries = item.setdefault("entries", [])
            if not any(entry["matching"] == matching
                       for entry in entries):
                entries.append({"matching": matching,
                                "enabled": True})
            data["active_list"] = list_name
            return True

        commit(mutator, "Added Matching '%s' to list '%s'."
               % (matching, list_name))
        list_load_panel(keep_name=list_name)
        refresh_preview()

    def list_on_remove(row):
        name_item = list_sets_table.item(row, 0)
        if name_item is None:
            return
        matching = _text(name_item.data(Qt.UserRole))
        lst_name = _text(list_combo.currentText())

        def mutator(data):
            lst = find_list_definition(data, lst_name)
            if lst is None:
                return False
            lst["entries"] = [entry for entry in lst["entries"]
                              if entry["matching"] != matching]
            return True

        commit(mutator, "Removed Matching '%s' from list '%s'."
               % (matching, lst_name))
        list_load_panel(keep_name=lst_name)
        refresh_preview()

    def list_on_delete():
        name = _text(list_combo.currentText())
        if find_list_definition(state["data"], name) is None:
            say("Choose a saved list first, then Delete list.")
            return

        def mutator(data):
            delete_list_definition(data, name)
            if data.get("active_list") == name:
                data["active_list"] = ""
            return True

        commit(mutator, "Deleted list '%s'." % name)
        list_state["name_dirty"] = False
        list_load_panel()
        refresh_preview()

    def list_on_activated(_index=None):
        if list_state["loading"]:
            return
        name = _text(list_combo.currentText())
        lst = find_list_definition(state["data"], name)
        if lst is None:
            list_state["name_dirty"] = True
            list_load_panel(keep_name=name)
            return

        def mutator(data):
            data["active_list"] = name
            return True

        commit(mutator, "Active list: %s." % name)
        list_load_panel(keep_name=name)
        refresh_preview()
        list_sync_md_columns(
            find_list_definition(state["data"], name))

    def list_sync_after_reload():
        list_load_panel()

    def list_enabled_systems(lst):
        data = state["data"]
        enabled_names = {entry["matching"]
                         for entry in lst.get("entries", [])} \
            if lst is not None else set()
        systems = []
        for item in data.get("matchings", []):
            if item["name"] not in enabled_names:
                continue
            for sys_name in matching_systems(item):
                if sys_name and sys_name not in systems:
                    systems.append(sys_name)
        return systems

    def list_sync_md_columns(lst):
        systems = list_enabled_systems(lst)
        if not systems:
            return
        missing = [name for name in systems
                   if name not in state["md_column_buttons"]]
        if missing:
            rebuild_md_column_buttons(
                list(state["md_column_buttons"].keys()) + missing)
        for name in systems:
            btn = state["md_column_buttons"].get(name)
            if btn is not None:
                state["md_column_states"][name] = True
                btn.setChecked(True)

    def copy_list():
        _viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing copied.")
            return
        data = load_data(scene)
        state["data"] = data
        text = render_list(scene, data, format_combo.currentText())
        clipboard = QApplication.clipboard()
        if clipboard is None:
            say("Clipboard unavailable.")
            return
        clipboard.setText(text)
        refresh_preview()
        _systems, rows = export_rows(scene, data)
        say("Copied %s list with %d row(s) to the clipboard."
            % (format_combo.currentText(), len(rows)))

    def rename_table_object(row, obj_col):
        first = list_table.item(row, obj_col)
        if first is None:
            return
        try:
            key = first.data(Qt.UserRole)
        except Exception:
            key = None
        if not key:
            return
        name = _text(first.text())
        if name.endswith(" (missing)"):
            name = _text(name[:-len(" (missing)")])
        scene = current_scene()[1]
        data = load_data(scene) if scene is not None \
            else clean_data(None)
        entity = next(
            (e for e in all_entities(scene, data)
             if e["key"] == key), None) if scene is not None else None
        if key.startswith(("loose-solid:", "loose-face:")):
            kind = entity["kind"] if entity else data.get(
                "loose_items", {}).get(key, {}).get(
                    "kind", "Loose face")
            faces = len(entity["faces"]) if entity else data.get(
                "loose_items", {}).get(key, {}).get("faces", 1)
            current = data.get("loose_items", {}).get(
                key, {}).get("name", "")
            if name == current:
                return
            text = ("Renamed %s to %s in this file" % (kind, name)
                    if name else
                    "Cleared the stored name of the %s" % kind.lower())
            commit(lambda data: rename_loose_object(
                data, key, kind, name, faces), text)
            return
        if entity is None or entity.get("group") is None:
            say("Rename failed: object no longer in the file.")
            refresh_preview()
            return
        if not name or name == entity["name"]:
            refresh_preview()
            return
        group = entity["group"]
        old_name = entity["name"]
        commit(lambda _data: rename_group_object(group, name),
               "Renamed %s %s to %s"
               % (entity["kind"].lower(), old_name, name))

    def on_table_cell_changed(row, column):
        if state["table_loading"]:
            return
        fields = state.get("table_fields", [])
        if column >= len(fields):
            return
        obj_col = fields.index("object") if "object" in fields else 0
        if column == obj_col:
            rename_table_object(row, obj_col)
            return
        field = fields[column]
        if field not in state["table_systems"]:
            return
        first = list_table.item(row, obj_col)
        item = list_table.item(row, column)
        if first is None or item is None:
            return
        key = first.data(Qt.UserRole)
        if not key:
            return
        value = _text(item.text())
        scene = current_scene()[1]
        data = load_data(scene) if scene is not None \
            else clean_data(None)
        current = data["assignments"].get(key, {}).get(field, "")
        if value == current:
            return
        if is_formula(value):
            entity = next(
                (e for e in all_entities(scene, data)
                 if e["key"] == key), None)
            if entity is None:
                refresh_preview()
                return
            try:
                result = evaluate_formula(
                    value, formula_variables(scene, data, entity))
            except ValueError as error:
                say("Formula error on %s: %s." % (entity["name"], error))
                refresh_preview()
                return
            commit(lambda data: assign_value(data, [key], field, value),
                   "Assigned %s %s -> %s in the list" % (field, value, result))
            return
        text = ("Assigned %s = %s in the list" % (field, value)
                if value else "Cleared %s in the list" % field)
        commit(lambda data: assign_value(data, [key], field, value), text)

    def on_table_header_double_clicked(column):
        fields = state.get("table_fields", [])
        if column >= len(fields):
            return
        old = fields[column]
        if old not in state["table_systems"]:
            return
        new, accepted = QInputDialog.getText(
            panel, PLUGIN_NAME, "New name for system %s:" % old,
            text=old)
        new = _text(new)
        if not accepted or not new or new == old:
            return
        if new in state["data"]["systems"]:
            say("System %s already exists." % new)
            return
        if commit(lambda data: rename_system(data, old, new),
                  "Renamed system %s to %s" % (old, new)):
            reload_data(new, current_value())

    def insert_update_list_in_markdown():
        _viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing inserted.")
            return
        reload_markdown()
        data = load_data(scene)
        state["data"] = data
        text = markdown_editor.toPlainText()
        new_text, was_update = upsert_linked_list(
            text, linked_list_block(scene, data), _LIST_BLOCK)
        state["markdown_loading"] = True
        try:
            markdown_editor.setPlainText(new_text)
        finally:
            state["markdown_loading"] = False
        render_markdown_preview()
        state["markdown_dirty"] = True
        save_markdown_now(False)
        try:
            tabs.setCurrentWidget(markdown_page)
        except Exception:
            pass
        say("Updated the linked list in Markdown." if was_update
            else "Inserted the list in Markdown as a linked block.")

    def insert_update_selected_cells_in_markdown():
        _viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing inserted.")
            return
        fields = selected_md_fields()
        if not fields:
            say("Select at least one column button above the table "
                "before inserting into Markdown.")
            return
        table_fields = state.get("table_fields", [])
        obj_col = table_fields.index("object") if "object" in table_fields else 0
        selected_rows = sorted({idx.row() for idx in
                                list_table.selectedIndexes()})
        selected_keys = None
        if selected_rows:
            selected_keys = set()
            for r in selected_rows:
                first = list_table.item(r, obj_col)
                if first is not None:
                    key = first.data(Qt.UserRole)
                    if key:
                        selected_keys.add(key)
        reload_markdown()
        data = load_data(scene)
        state["data"] = data
        block = linked_selected_block(
            scene, data, selected_fields=fields,
            selected_keys=selected_keys)
        text = markdown_editor.toPlainText()
        new_text, was_update = upsert_linked_list(
            text, block, _SELECTED_BLOCK)
        state["markdown_loading"] = True
        try:
            markdown_editor.setPlainText(new_text)
        finally:
            state["markdown_loading"] = False
        render_markdown_preview()
        state["markdown_dirty"] = True
        save_markdown_now(False)
        try:
            tabs.setCurrentWidget(markdown_page)
        except Exception:
            pass
        scope_msg = ("%d selected row(s)" % len(selected_keys)
                     if selected_keys is not None else "all matching rows")
        action = "Updated" if was_update else "Inserted"
        say("%s selected cells in Markdown (%s; columns: %s)."
            % (action, scope_msg, ", ".join(fields)))

    def on_python_toggled(_checked=False):
        if value_combo.lineEdit() is not None:
            value_combo.lineEdit().setPlaceholderText(
                "=area * 2" if python_check.isChecked()
                else "Type a value")

    python_check.toggled.connect(on_python_toggled)
    measure_combo.currentTextChanged.connect(
        lambda mode: on_measure_mode_changed(mode))
    system_combo.currentTextChanged.connect(
        lambda _text="": (reload_values(), refresh_preview()))
    format_combo.currentTextChanged.connect(
        lambda _text="": refresh_preview())
    list_style_combo.currentTextChanged.connect(on_style_changed)

    browser_selected_only.toggled.connect(lambda _v=False: refresh_browser())
    browser_select_btn.clicked.connect(lambda _c=False: select_from_browser())
    browser_expand_btn.clicked.connect(lambda _c=False: browser_tree.expandAll())
    browser_collapse_btn.clicked.connect(lambda _c=False: browser_tree.collapseAll())

    add_system_button.clicked.connect(lambda _c=False: add_system())
    rename_system_button.clicked.connect(lambda _c=False: rename_current_system())
    delete_system_button.clicked.connect(lambda _c=False: delete_current_system())
    add_value_button.clicked.connect(lambda _c=False: add_value())
    delete_value_button.clicked.connect(lambda _c=False: delete_current_value())
    add_multiclass_button.clicked.connect(lambda _c=False: add_multiclass())
    remove_multiclass_button.clicked.connect(lambda _c=False: remove_multiclass())
    clear_multiclasses_button.clicked.connect(lambda _c=False: clear_multiclasses())
    add_scope_system_button.clicked.connect(lambda _c=False: add_scope_system())
    remove_scope_system_button.clicked.connect(lambda _c=False: remove_scope_system())
    clear_scope_systems_button.clicked.connect(lambda _c=False: clear_scope_systems())
    add_matching_button.clicked.connect(lambda _c=False: add_matching_action())
    remove_matching_button.clicked.connect(lambda _c=False: remove_matching_action())
    try:
        matching_title_combo.activated.connect(
            lambda _index=0: activate_matching_title(
                matching_title_combo.currentText()))
    except Exception:
        pass
    try:
        matching_title_combo.lineEdit().returnPressed.connect(
            lambda: rename_matching_title())
        matching_title_combo.lineEdit().textEdited.connect(
            lambda _text="": state.__setitem__("matching_title_dirty", True))
    except Exception:
        pass
    assign_button.clicked.connect(lambda _c=False: assign_selected(False))
    clear_button.clicked.connect(lambda _c=False: assign_selected(True))
    show_button.clicked.connect(lambda _c=False: filter_visibility("show"))
    hide_button.clicked.connect(lambda _c=False: filter_visibility("hide"))
    isolate_button.clicked.connect(lambda _c=False: filter_visibility("apply_style"))
    show_all_button.clicked.connect(lambda _c=False: filter_visibility("show_all"))
    select_button.clicked.connect(lambda _c=False: select_matching())
    copy_button.clicked.connect(lambda _c=False: copy_list())
    list_up_button.clicked.connect(lambda _c=False: list_move_rows(-1))
    list_down_button.clicked.connect(lambda _c=False: list_move_rows(1))
    list_refresh_button.clicked.connect(lambda _c=False: list_refresh())
    list_combo.activated.connect(list_on_activated)
    if list_combo.lineEdit() is not None:
        list_combo.lineEdit().textEdited.connect(
            lambda _text_value: list_state.__setitem__("name_dirty", True))
    list_save_button.clicked.connect(lambda _c=False: list_on_save())
    list_delete_button.clicked.connect(lambda _c=False: list_on_delete())
    list_add_button.clicked.connect(lambda _c=False: list_on_add())
    insert_list_button.clicked.connect(
        lambda _c=False: insert_update_list_in_markdown())
    insert_selected_button.clicked.connect(
        lambda _c=False: insert_update_selected_cells_in_markdown())
    list_table.cellChanged.connect(on_table_cell_changed)
    try:
        list_table.horizontalHeader().sectionDoubleClicked.connect(
            on_table_header_double_clicked)
    except Exception:
        pass
    markdown_editor.textChanged.connect(on_markdown_changed)
    markdown_view_combo.currentTextChanged.connect(
        lambda _text=None: apply_markdown_view())
    import_md_button.clicked.connect(lambda _c=False: import_markdown())
    export_md_button.clicked.connect(lambda _c=False: export_markdown())
    save_md_button.clicked.connect(lambda _c=False: save_markdown_now(True))

    vis_combo.activated.connect(vis_on_composition_chosen)
    if vis_combo.lineEdit() is not None:
        vis_combo.lineEdit().textEdited.connect(
            lambda _text_value: vis_state.__setitem__("name_dirty", True))
    vis_save_button.clicked.connect(lambda _c=False: vis_on_save())
    vis_delete_button.clicked.connect(lambda _c=False: vis_on_delete())
    vis_apply_button.clicked.connect(lambda _c=False: vis_on_apply())
    vis_restore_button.clicked.connect(lambda _c=False: vis_on_restore())
    vis_up_button.clicked.connect(lambda _c=False: vis_move_row(-1))
    vis_down_button.clicked.connect(lambda _c=False: vis_move_row(1))
    vis_refresh_button.clicked.connect(lambda _c=False: vis_on_refresh())

    def follow_active_document():
        if state["auto_refreshing"] or state["table_loading"]:
            return
        viewport, scene = current_scene()
        scene_id = id(scene) if scene is not None else None
        if scene_id != state["scene_id"]:
            reload_data()
            reload_markdown()
            return
        try:
            if int(list_table.state()) == 2:
                return
        except Exception:
            pass
        signature = scene_signature(
            scene, current_selection(viewport, scene))
        if signature == state["scene_signature"]:
            return
        state["auto_refreshing"] = True
        try:
            reload_data(current_system(), current_value())
        finally:
            state["auto_refreshing"] = False

    timer = QTimer(panel)
    timer.setInterval(400)
    timer.timeout.connect(follow_active_document)
    timer.start()
    panel.follow_active_document = follow_active_document
    panel.scene_signature = lambda: state["scene_signature"]

    panel.action_buttons = {
        "add_system": add_system_button,
        "rename_system": rename_system_button,
        "delete_system": delete_system_button,
        "add_value": add_value_button,
        "delete_value": delete_value_button,
        "assign": assign_button,
        "add_multiclass": add_multiclass_button,
        "remove_multiclass": remove_multiclass_button,
        "clear_all_multiclasses": clear_multiclasses_button,
        "add_scope_system": add_scope_system_button,
        "remove_scope_system": remove_scope_system_button,
        "clear_scope_systems": clear_scope_systems_button,
        "add_matching": add_matching_button,
        "remove_matching": remove_matching_button,
        "clear": clear_button,
        "show": show_button,
        "hide": hide_button,
        "isolate": isolate_button,
        "show_all": show_all_button,
        "select": select_button,
        "copy": copy_button,
        "insert_list": insert_list_button,
        "insert_selected": insert_selected_button,
        "import_md": import_md_button,
        "export_md": export_md_button,
        "save_md": save_md_button,
        "browser_select": browser_select_btn,
        "browser_expand": browser_expand_btn,
        "browser_collapse": browser_collapse_btn,
    }
    panel.system_combo = system_combo
    panel.active_multiclasses_list = active_multiclasses_list
    panel.matching_title_combo = matching_title_combo
    panel.list_style_combo = list_style_combo
    panel.python_check = python_check
    panel.measure_combo = measure_combo
    panel.value_combo = value_combo
    panel.format_combo = format_combo
    panel.status_label = status
    panel.browser_page = browser_page
    panel.browser_tree = browser_tree
    panel.browser_selected_only = browser_selected_only
    panel.preview = list_table
    panel.list_table = list_table
    panel.tabs = tabs
    panel.multiclass_page = multiclass_page
    panel.list_page = list_page
    panel.markdown_page = markdown_page
    panel.markdown_splitter = markdown_splitter
    panel.markdown_editor = markdown_editor
    panel.markdown_render = markdown_render
    panel.markdown_view_combo = markdown_view_combo
    panel.visual_page = visual_page
    panel.vis_table = vis_table
    panel.vis_combo = vis_combo
    panel.vis_status_label = vis_status
    panel.vis_refresh = vis_on_refresh
    panel.render_markdown = render_markdown_preview
    panel.save_markdown = save_markdown_now
    panel.refresh = lambda *_args: (
        reload_data(current_system(), current_value()),
        reload_markdown())
    reload_data()
    reload_markdown()
    apply_markdown_view()
    return panel


def setup(app):
    global _APP, _PANEL
    _APP = app
    panel = _build_panel(app)
    _PANEL = panel
    dock = None
    for attempt in (
        lambda: app.add_panel(PLUGIN_NAME, panel),
        lambda: app.add_panel(PLUGIN_NAME, panel, name=PLUGIN_ID),
    ):
        try:
            dock = attempt()
            break
        except Exception:
            continue
    if dock is None:
        raise RuntimeError(
            "Could not create the Multiclass panel.")
    _PANEL = dock
    try:
        app.add_menu_action(
            PLUGIN_NAME + "...",
            lambda _checked=False, d=dock: app.show_panel(d),
            tip="Classify objects in several systems at once, "
            "with Browser, Markdown notes and saved visual "
            "compositions in the panel.",
        )
    except Exception:
        pass
    return dock
