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

Install this single Python file in one IngeTrazo plugins folder,
restart IngeTrazo and choose Extensions > Multiclass...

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
SET_MODES = ("All multiclasses (AND)", "Any multiclass (OR)")
DEFAULT_SET_MODE = SET_MODES[0]
ANY_VALUE = "*"

MEASURE_MODES = (
    "None",
    "Line / set of lines",
    "Area / set",
    "Volume / set",
)

LEGACY_MARKDOWN_SAMPLE_SHA256 = (
    "84d6c8ccea33236cfe0fc221a1da2df06d99bbbf0dfb06072af76f35619fcb87")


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
                    set_mode = _text(raw_set.get("mode"))
                    if set_mode not in SET_MODES:
                        set_mode = DEFAULT_SET_MODE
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
    else:
        _ensure_default_matching(matchings)

    return {"systems": systems, "assignments": assignments,
            "loose_items": loose_items,
            "active_multiclasses": active_multiclasses,
            "matchings": matchings,
            "active_matching": active_matching,
            "markdown": markdown}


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


def scope_label(multiclasses, mode=DEFAULT_SET_MODE):
    joiner = " OR " if mode == SET_MODES[1] else " AND "
    parts = []
    for mc in multiclasses:
        if mc["value"] == ANY_VALUE:
            parts.append("%s = *" % mc["system"])
        else:
            parts.append("%s = %s" % (mc["system"], mc["value"]))
    return joiner.join(parts)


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
    return before - len(data["matchings"])


def add_matching_set(data, matching_name, set_name, multiclasses,
                     mode=DEFAULT_SET_MODE):
    item = find_matching(data, matching_name)
    set_name = _text(set_name)
    clean_multiclasses = []
    for multiclass in multiclasses or []:
        entry = {"system": _text(multiclass.get("system")),
                 "value": _text(multiclass.get("value"))}
        if entry["system"] and entry["value"] \
                and entry not in clean_multiclasses:
            clean_multiclasses.append(entry)
    if item is None or not set_name or not clean_multiclasses:
        return False
    if mode not in SET_MODES:
        mode = DEFAULT_SET_MODE
    for existing in item["sets"]:
        if existing["name"] == set_name:
            existing["mode"] = mode
            existing["multiclasses"] = clean_multiclasses
            return True
    item["sets"].append({"name": set_name, "mode": mode,
                         "multiclasses": clean_multiclasses})
    return True


def remove_matching_set(data, matching_name, set_name):
    item = find_matching(data, matching_name)
    if item is None:
        return False
    before = len(item["sets"])
    item["sets"] = [entry for entry in item["sets"]
                    if entry["name"] != _text(set_name)]
    return before - len(item["sets"])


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
    return True


def current_matching_header(data):
    """One line naming the Matching in force."""
    item = governing_matching(data)
    if item is not None:
        mode = item.get("mode")
        if mode not in MATCHING_MODES:
            mode = DEFAULT_MATCHING_MODE
        sets = item.get("sets", [])
        count = sum(len(entry.get("multiclasses", []))
                    for entry in sets)
        return ("Matching in force: %s (%s, %d set(s), "
                "%d rule(s))"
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
            entry["multiclasses"].append(multiclass)
            return True
    item.setdefault("sets", []).append(
        {"name": system, "mode": DEFAULT_SET_MODE,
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
    return "%s [%s]: %s" % (
        entry["name"], entry.get("mode", DEFAULT_SET_MODE),
        scope_label(entry.get("multiclasses", []),
                    entry.get("mode", DEFAULT_SET_MODE)))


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
    if entry.get("mode") == SET_MODES[1]:
        return any(checks)
    return all(checks)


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


def matching_matching_keys(data, item=None):
    if item is None:
        item = active_matching(data)
    if item is None:
        return []
    return [key for key, entry in data["assignments"].items()
            if matching_matches(entry, item)]


def _prune_matching_multiclasses(data, drop):
    """Remove multiclasses from every set; a set left empty leaves
    its Matching."""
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
    """Store (or clear, when name is blank) a loose object's name
    in this file, keyed by its geometric signature."""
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
    """Write a group/component name back to the host when it
    allows it."""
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
# Python calculation: a Value starting with "=" is a formula,
# evaluated per object in a restricted namespace.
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


def selected_groups(scene, selection):
    groups = all_groups(scene)
    by_id = {id(group): group for group in groups}
    face_owner = {}
    for group in groups:
        mesh = _attr(group, "mesh")
        for face in _as_list(_attr(mesh, "faces")):
            face_owner[id(face)] = group
        for edge in _as_list(_attr(mesh, "edges")):
            face_owner[id(edge)] = group
    found = []
    seen = set()
    for item in selection or ():
        group = by_id.get(id(item)) or face_owner.get(id(item))
        if group is None and is_group(item):
            group = item
        if group is not None and id(group) not in seen:
            seen.add(id(group))
            found.append(group)
    return found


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
    for name in ("start", "end", "a", "b", "vertices", "points"):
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


def all_entities(scene, data=None):
    """Unified classifiable objects: groups, component instances,
    loose solids and loose faces not inside a closed solid."""
    entities = []
    for group in all_groups(scene):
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
    """Extract measurement value (line/set of lines, area/set, volume/set)
    from selected entities and/or selected lines/edges."""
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


def set_entity_visible(entity, visible):
    done = False
    if entity.get("group") is not None:
        done = set_group_visible(entity["group"], visible) or done
    for face in entity.get("faces", []):
        done = set_face_visible(face, visible) or done
    for edge in entity.get("edges", []):
        done = set_edge_visible(edge, visible) or done
    return done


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
_TASK = re.compile(r"^\[( \vert{}x\vert{}X)\]\s+(.*)$")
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
# Export & list filtering by Matching: if a Matching has no
# multiclass/system markings, items outside it are not included.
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
    """Determine whether an entity is allowed in the list under
    the governing matching_item."""
    if matching_item is None:
        return bool(data.get("assignments", {}).get(entity["key"]))

    has_mc = matching_has_multiclasses(matching_item)
    if not has_mc:
        return matching_item.get("name") == DEFAULT_MATCHING_NAME

    return matching_matches_entity(scene, data, entity, matching_item)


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
        if entry.get("mode") == SET_MODES[1]:
            checks.append(any(mc_checks))
        else:
            checks.append(all(mc_checks))
    if not checks:
        return False
    if item.get("mode") == MATCHING_MODES[1]:
        return all(checks)
    return any(checks)


def export_rows(scene, data, resolve=True):
    systems = list(data["systems"].keys())
    rows = []
    entities = all_entities(scene, data)
    present = set()
    matching_item = governing_matching(data)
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
        row = {
            "key": entity["key"],
            "object": entity["name"],
            "kind": entity["kind"],
            "layer": entity["layer"],
            "visible": "yes" if entity["visible"] else "no",
        }
        for system in systems:
            row[system] = resolved_value(scene, data, entity, system) \
                if resolve else entry.get(system, "")
        rows.append(row)

    # Missing loose geometry only shown when allowed by the Matching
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
                "object": (meta.get("name") or key) + " (missing)",
                "kind": meta.get("kind") or "Loose face",
                "layer": "",
                "visible": "no",
            }
            for system in systems:
                row[system] = entry.get(system, "")
            rows.append(row)

    return systems, rows


def render_markdown(scene, data, selected_fields=None, selected_keys=None):
    systems, rows = export_rows(scene, data)
    all_fields = ["object", "kind", "layer", "visible"] + systems
    if selected_fields is not None:
        fields = [f for f in all_fields if f in selected_fields]
    else:
        fields = all_fields
    if selected_keys is not None:
        rows = [r for r in rows if r.get("key") in selected_keys]
    lines = ["## Multiclass (%d)" % len(rows), "",
             "**%s**" % current_matching_header(data), ""]
    if not fields:
        lines.append("(no columns selected for Markdown)")
        return "\n".join(lines) + "\n"
    if not rows:
        lines.append("(no objects in current matching)")
        return "\n".join(lines) + "\n"
    lines.append("| " + " | ".join(fields) + " |")
    lines.append("| " + " | ".join("---" for _ in fields) + " |")
    for row in rows:
        cells = [str(row.get(field, "")).replace("|", "\\|")
                 for field in fields]
        lines.append("| " + " | ".join(cells) + " |")
    lines.append("")
    for system in systems:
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
    return "\n".join(lines) + "\n"


def render_csv(scene, data):
    systems, rows = export_rows(scene, data)
    fields = ["object", "kind", "layer", "visible"] + systems
    buffer = io.StringIO()
    writer = csv.DictWriter(buffer, fieldnames=fields,
                            lineterminator="\n")
    writer.writeheader()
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
                   "in several systems at once, with a Markdown "
                   "editor and rendered preview in the same panel.")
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
    from PySide6.QtGui import QFont
    from PySide6.QtWidgets import (
        QApplication, QCheckBox, QComboBox, QFileDialog,
        QFormLayout,
        QHBoxLayout, QInputDialog, QLabel, QListWidget,
        QPlainTextEdit,
        QPushButton, QSplitter, QTabWidget, QTableWidget,
        QTableWidgetItem, QTextBrowser, QVBoxLayout, QWidget,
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
    active_multiclasses_list.setMaximumHeight(92)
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
    add_scope_system_button.setToolTip(
        "Add the current System to the active Matching without binding a Value "
        "(matches any object that has a value assigned in that System).")
    remove_scope_system_button = QPushButton("Remove system")
    remove_scope_system_button.setToolTip(
        "Remove the highlighted System-only rule(s) (or current System) "
        "from the active Matching.")
    clear_scope_systems_button = QPushButton("Clear all systems")
    clear_scope_systems_button.setToolTip(
        "Remove all System-only rules from the active Matching.")
    for button in (add_scope_system_button, remove_scope_system_button,
                   clear_scope_systems_button):
        scope_system_row.addWidget(button)
    class_root.addLayout(scope_system_row)

    filter_row = QHBoxLayout()
    show_button = QPushButton("Show matching")
    hide_button = QPushButton("Hide matching")
    isolate_button = QPushButton("Isolate matching")
    for button in (show_button, hide_button, isolate_button):
        filter_row.addWidget(button)
    class_root.addLayout(filter_row)

    select_row = QHBoxLayout()
    select_button = QPushButton("Select matching")
    show_all_button = QPushButton("Show all")
    refresh_button = QPushButton("Refresh")
    for button in (select_button, show_all_button, refresh_button):
        select_row.addWidget(button)
    class_root.addLayout(select_row)

    # Tab 2: List (full space for the table; Copy format & Markdown actions below list)
    list_page = QWidget()
    list_root = QVBoxLayout(list_page)
    list_root.setContentsMargins(0, 0, 0, 0)
    list_root.setSpacing(6)
    tabs.addTab(list_page, "List")

    list_header_label = QLabel(
        "Matching in force: %s" % DEFAULT_MATCHING_NAME)
    try:
        list_header_label.setFont(QFont("", 10, QFont.Bold))
        list_header_label.setWordWrap(True)
    except Exception:
        pass
    list_root.addWidget(list_header_label)

    # Toggle button per column to choose which fields go to Markdown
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

    # Tab 3: Markdown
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

    state = {"scene_id": None, "data": clean_data(None),
             "markdown_scene": None, "markdown_scene_id": None,
             "markdown_loading": False, "markdown_dirty": False,
             "table_loading": False, "table_systems": [],
             "scene_signature": None, "auto_refreshing": False,
             "scope_loading": False, "matching_loading": False,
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
        """Create a toggle button above the table for each column."""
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
        reload_values(keep_value)
        refresh_scope_controls()
        refresh_preview()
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
        names = [item["name"] for item in data.get("matchings", [])]
        typed = matching_title_combo.currentText()
        governing = governing_matching(data)
        active_name = governing["name"] if governing else DEFAULT_MATCHING_NAME
        matching_title_combo.blockSignals(True)
        matching_title_combo.clear()
        matching_title_combo.addItems(names)
        matching_title_combo.setCurrentText(
            typed if state.get("matching_title_dirty")
            else active_name)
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
            "Added multiclass %s to Matching %s (set %s)."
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
        list_header_label.setText(
            current_matching_header(state["data"]))
        _viewport, scene = current_scene()
        if scene is None:
            rebuild_md_column_buttons(["object", "kind", "layer", "visible"])
            state["table_loading"] = True
            try:
                list_table.setRowCount(0)
                list_table.setColumnCount(0)
            finally:
                state["table_loading"] = False
            return
        systems, rows = export_rows(scene, state["data"],
                                    resolve=False)
        viewport = _viewport
        selected_keys = {
            entity["key"] for entity in selected_entities(
                scene, current_selection(viewport, scene),
                state["data"])}
        fields = ["object", "kind", "layer", "visible"] + systems
        rebuild_md_column_buttons(fields)
        state["table_systems"] = systems
        state["table_loading"] = True
        try:
            list_table.setColumnCount(len(fields))
            list_table.setHorizontalHeaderLabels(fields)
            list_table.setRowCount(len(rows))
            for row_index, row in enumerate(rows):
                for column, field in enumerate(fields):
                    item = QTableWidgetItem(
                        str(row.get(field, "")))
                    if column == 0:
                        try:
                            item.setData(Qt.UserRole, row["key"])
                        except Exception:
                            pass
                    if 0 < column < 4:
                        try:
                            item.setFlags(
                                item.flags() & ~Qt.ItemIsEditable)
                        except Exception:
                            pass
                    if column == 0:
                        try:
                            item.setToolTip(
                                "Rename this object. A loose "
                                "solid/face name is stored in "
                                "this file; clear it to restore "
                                "the automatic name.")
                        except Exception:
                            pass
                    if row.get("key") in selected_keys:
                        try:
                            from PySide6.QtGui import QBrush, QColor
                            item.setBackground(
                                QBrush(QColor(255, 243, 205)))
                        except Exception:
                            pass
                    list_table.setItem(row_index, column, item)
            try:
                list_table.resizeColumnsToContents()
            except Exception:
                pass
        finally:
            state["table_loading"] = False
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

    def _formula_preview(formula):
        if not formula:
            return ""
        dummy = {"key": "", "kind": "", "name": "", "layer": "",
                 "visible": True, "group": None, "faces": [],
                 "edges": []}
        try:
            result = evaluate_formula(
                formula, formula_variables(
                    None, clean_data(None), dummy))
        except Exception:
            return ""
        return " %s calculates %s." % (formula, result)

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
            missing.append(
                "the System field is blank (type a system name, "
                "for example Test; Assign creates it)")
        if not clear and not value:
            missing.append("the Value field is blank")
        if not entities:
            missing.append(
                "nothing is selected (select a group, component "
                "or loose solid/face in the browser or window)")
        if missing:
            say("Nothing assigned: %s.%s"
                % ("; ".join(missing), _formula_preview(formula)))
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
                    say("Formula error on %s (%s): %s. Nothing "
                        "assigned." % (entity["name"],
                                       entity["kind"], error))
                    return
        keys = [entity["key"] for entity in entities]
        names = ", ".join("%s (%s)" % (entity["name"],
                                       entity["kind"])
                          for entity in entities[:4])
        if len(entities) > 4:
            names += ", ..."
        if clear:
            text = "Cleared %s on %d object(s): %s" % (
                system, len(entities), names)
        elif formula:
            shown = ", ".join(
                "%s -> %s" % (entity["name"],
                              results[entity["key"]])
                for entity in entities[:4])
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

    def matching_entities(scene, data):
        item = governing_matching(data)
        every = all_entities(scene, data)
        if item is None:
            return []
        if not matching_has_multiclasses(item):
            if item.get("name") == DEFAULT_MATCHING_NAME:
                return every
            return []
        return [entity for entity in every
                if matching_matches_entity(scene, data, entity, item)]

    def filter_visibility(mode):
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing changed.")
            return
        data = load_data(scene)
        item = governing_matching(data)
        label = matching_label(item) if item else DEFAULT_MATCHING_NAME
        matching = matching_entities(scene, data)
        if mode != "show_all" and not matching:
            say("No object is framed by %s." % label)
            return
        matching_keys = {entity["key"] for entity in matching}
        every = all_entities(scene, data)

        def apply_change():
            if mode == "show":
                desired = {entity["key"]: True
                           for entity in matching}
            elif mode == "hide":
                desired = {entity["key"]: False
                           for entity in matching}
            elif mode == "isolate":
                desired = {entity["key"]:
                           entity["key"] in matching_keys
                           for entity in every}
            else:
                desired = {entity["key"]: True for entity in every}
            apply_visibility(every, desired)

        ok, detail = run_in_history(viewport, scene, apply_change)
        if ok:
            labels = {
                "show": "Shown",
                "hide": "Hidden",
                "isolate": "Isolated",
            }
            if mode == "show_all":
                say("Shown all %d object(s) (%s). Ctrl+Z undoes it."
                    % (len(every), detail))
            else:
                say("%s %d object(s) framed by %s (%s). "
                    "Ctrl+Z undoes it."
                    % (labels[mode], len(matching), label, detail))
        else:
            say("Failed; visibility unchanged outside the history "
                "(%s)." % detail)
        refresh_preview()

    def select_matching():
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing selected.")
            return
        data = load_data(scene)
        item = governing_matching(data)
        label = matching_label(item) if item else DEFAULT_MATCHING_NAME
        matching = matching_entities(scene, data)
        if not matching:
            say("No object is framed by %s." % label)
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
        if done:
            say("Selected %d object(s) framed by %s."
                % (len(matching), label))
        else:
            say("Found %d object(s) framed by %s, but "
                "the host selection could not be written."
                % (len(matching), label))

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
            say("Clear the formula on the objects themselves "
                "(Clear selected, or blank the list cell).")
            return
        if value not in state["data"]["systems"].get(system, []):
            say("Choose an existing value to delete.")
            return
        commit(lambda data: delete_value(data, system, value),
               "Deleted value %s from %s and cleared it"
               % (value, system))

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
        say("Copied %s list with %d object(s) to the clipboard."
            % (format_combo.currentText(), len(rows)))

    def rename_table_object(row):
        first = list_table.item(row, 0)
        if first is None:
            return
        try:
            key = first.data(Qt.UserRole)
        except Exception:
            key = None
        if not key:
            return
        name = _text(first.text())
        missing = name.endswith(" (missing)")
        if missing:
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
            if name:
                text = "Renamed %s to %s in this file" % (kind, name)
            else:
                text = ("Cleared the stored name of the %s; its "
                        "automatic name is back" % kind.lower())
            commit(lambda data: rename_loose_object(
                data, key, kind, name, faces), text)
            return
        if entity is None or entity.get("group") is None:
            say("Rename failed: object no longer in the file.")
            refresh_preview()
            return
        if not name:
            say("A group/component name cannot be blank; "
                "nothing renamed.")
            refresh_preview()
            return
        if name == entity["name"]:
            return
        group = entity["group"]
        old_name = entity["name"]

        def mutator(_data):
            return rename_group_object(group, name)

        if commit(mutator, "Renamed %s %s to %s"
                  % (entity["kind"].lower(), old_name, name)) \
                and group_name(group) == name:
            return
        if rename_group_object(group, name):
            say("Renamed %s %s to %s directly on the host; "
                "Ctrl+Z may not include it."
                % (entity["kind"].lower(), old_name, name))
            reload_data(current_system(), current_value())
        else:
            say("Rename failed: the host did not accept a new "
                "name for %s." % old_name)
            refresh_preview()

    def on_table_cell_changed(row, column):
        if state["table_loading"]:
            return
        if column == 0:
            rename_table_object(row)
            return
        if column < 4:
            return
        systems = state["table_systems"]
        if column - 4 >= len(systems):
            return
        system = systems[column - 4]
        first = list_table.item(row, 0)
        item = list_table.item(row, column)
        if first is None or item is None:
            return
        try:
            key = first.data(Qt.UserRole)
        except Exception:
            key = None
        if not key:
            return
        value = _text(item.text())
        scene = current_scene()[1]
        data = load_data(scene) if scene is not None \
            else clean_data(None)
        current = data["assignments"].get(key, {}).get(system, "")
        if value == current:
            return
        if is_formula(value):
            entity = next(
                (e for e in all_entities(scene, data)
                 if e["key"] == key), None)
            if entity is None:
                say("Formula error: object no longer in the "
                    "file. Nothing assigned.")
                refresh_preview()
                return
            try:
                result = evaluate_formula(
                    value, formula_variables(scene, data, entity))
            except ValueError as error:
                say("Formula error on %s: %s. Nothing assigned."
                    % (entity["name"], error))
                refresh_preview()
                return
            commit(lambda data: assign_value(
                data, [key], system, value),
                "Assigned %s %s -> %s in the list"
                % (system, value, result))
            return
        if value:
            text = "Assigned %s = %s in the list" % (system, value)
        else:
            text = "Cleared %s in the list" % system
        commit(lambda data: assign_value(data, [key], system, value),
               text)

    def on_table_header_double_clicked(column):
        if column < 4:
            return
        systems = state["table_systems"]
        if column - 4 >= len(systems):
            return
        old = systems[column - 4]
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
        viewport, scene = current_scene()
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
        say(("Updated the linked list in Markdown. It now "
             "refreshes itself when classifications or "
             "visibility change; text outside the block is "
             "yours.") if was_update else
            ("Inserted the list in Markdown as a linked block. "
             "It refreshes itself when classifications or "
             "visibility change; text outside the block is "
             "yours."))

    def insert_update_selected_cells_in_markdown():
        viewport, scene = current_scene()
        if scene is None:
            say("No scene available; nothing inserted.")
            return
        fields = selected_md_fields()
        if not fields:
            say("Select at least one column button above the table "
                "before inserting into Markdown.")
            return
        selected_rows = sorted({idx.row() for idx in
                                list_table.selectedIndexes()})
        selected_keys = None
        if selected_rows:
            selected_keys = set()
            for r in selected_rows:
                first = list_table.item(r, 0)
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
    add_system_button.clicked.connect(
        lambda _checked=False: add_system())
    rename_system_button.clicked.connect(
        lambda _checked=False: rename_current_system())
    delete_system_button.clicked.connect(
        lambda _checked=False: delete_current_system())
    add_value_button.clicked.connect(
        lambda _checked=False: add_value())
    delete_value_button.clicked.connect(
        lambda _checked=False: delete_current_value())
    add_multiclass_button.clicked.connect(
        lambda _checked=False: add_multiclass())
    remove_multiclass_button.clicked.connect(
        lambda _checked=False: remove_multiclass())
    clear_multiclasses_button.clicked.connect(
        lambda _checked=False: clear_multiclasses())
    add_scope_system_button.clicked.connect(
        lambda _checked=False: add_scope_system())
    remove_scope_system_button.clicked.connect(
        lambda _checked=False: remove_scope_system())
    clear_scope_systems_button.clicked.connect(
        lambda _checked=False: clear_scope_systems())
    add_matching_button.clicked.connect(
        lambda _checked=False: add_matching_action())
    remove_matching_button.clicked.connect(
        lambda _checked=False: remove_matching_action())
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
            lambda _text="": state.__setitem__(
                "matching_title_dirty", True))
    except Exception:
        pass
    assign_button.clicked.connect(
        lambda _checked=False: assign_selected(False))
    clear_button.clicked.connect(
        lambda _checked=False: assign_selected(True))
    show_button.clicked.connect(
        lambda _checked=False: filter_visibility("show"))
    hide_button.clicked.connect(
        lambda _checked=False: filter_visibility("hide"))
    isolate_button.clicked.connect(
        lambda _checked=False: filter_visibility("isolate"))
    show_all_button.clicked.connect(
        lambda _checked=False: filter_visibility("show_all"))
    select_button.clicked.connect(
        lambda _checked=False: select_matching())
    refresh_button.clicked.connect(
        lambda _checked=False: (
            reload_data(current_system(), current_value()),
            reload_markdown(), render_markdown_preview(),
            say("Refreshed from the active file.")))
    copy_button.clicked.connect(lambda _checked=False: copy_list())
    insert_list_button.clicked.connect(
        lambda _checked=False: insert_update_list_in_markdown())
    insert_selected_button.clicked.connect(
        lambda _checked=False: insert_update_selected_cells_in_markdown())
    list_table.cellChanged.connect(on_table_cell_changed)
    try:
        list_table.horizontalHeader().sectionDoubleClicked.connect(
            on_table_header_double_clicked)
    except Exception:
        pass
    markdown_editor.textChanged.connect(on_markdown_changed)
    markdown_view_combo.currentTextChanged.connect(
        lambda _text=None: apply_markdown_view())
    import_md_button.clicked.connect(
        lambda _checked=False: import_markdown())
    export_md_button.clicked.connect(
        lambda _checked=False: export_markdown())
    save_md_button.clicked.connect(
        lambda _checked=False: save_markdown_now(True))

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
        "refresh": refresh_button,
        "copy": copy_button,
        "insert_list": insert_list_button,
        "insert_selected": insert_selected_button,
        "import_md": import_md_button,
        "export_md": export_md_button,
        "save_md": save_md_button,
    }
    panel.system_combo = system_combo
    panel.active_multiclasses_list = active_multiclasses_list
    panel.matching_title_combo = matching_title_combo
    panel.activate_matching_title = activate_matching_title
    panel.rename_matching_title = rename_matching_title
    panel.python_check = python_check
    panel.measure_combo = measure_combo
    panel.value_combo = value_combo
    panel.format_combo = format_combo
    panel.status_label = status
    panel.preview = list_table
    panel.list_table = list_table
    panel.insert_update_list_in_markdown = \
        insert_update_list_in_markdown
    panel.insert_update_selected_cells_in_markdown = \
        insert_update_selected_cells_in_markdown
    panel.md_column_buttons = lambda: state["md_column_buttons"]
    panel.tabs = tabs
    panel.multiclass_page = multiclass_page
    panel.list_page = list_page
    panel.markdown_page = markdown_page
    panel.markdown_splitter = markdown_splitter
    panel.markdown_editor = markdown_editor
    panel.markdown_render = markdown_render
    panel.markdown_view_combo = markdown_view_combo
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
            "with Markdown notes rendered in the panel.",
        )
    except Exception:
        pass
    return dock