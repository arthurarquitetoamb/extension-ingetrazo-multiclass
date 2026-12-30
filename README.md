# Multiclass

Plugin for **IngeTrazo** that lets you classify groups, component instances, loose solids, and loose faces across multiple systems at once, without duplicating objects or altering layer structure. Data is stored directly inside the document file (`scene.plugin_data["multiclass"]`) and follows the active document.

<img width="2288" height="1088" alt="multiclass" src="https://github.com/user-attachments/assets/86275665-81ec-446f-80ff-b4d2e3d567e7" />

Tested on **IngeTrazo 0.6.6**.

## Features

- **Multiple classifications per object**: assign the same object to multiple **Systems** and **Values** simultaneously without creating or renaming layers.
- **Python calculation and viewport extraction**:
  - Enable **Python calculation** or start **Value** with `=` (for example: `=area * 2`, `=round(volume, 2)`, `=value('Floor')`) to evaluate per-object formulas using geometric and object variables (`name`, `kind`, `layer`, `visible`, `faces`, `edges`, `area`, `volume`, `line_length`, `center`, `x`, `y`, `z`, `dx`, `dy`, `dz`, `systems`, and `value(...)`).
  - Use **Extract** to pull measurements from the viewport selection (`Line / set of lines`, `Area / set`, `Volume / set`).
- **Matchings and active scope**:
  - The default matching is **`All`**. You can create, activate, rename, and remove matchings, and build scope rules by multiclass (`System` + `Value`) or by system only (`*`, any value).
  - Filter and select objects according to the governing matching using **Show matching**, **Hide matching**, **Isolate matching**, **Select matching**, and **Show all** (with native undo history support when available).
- **`List` tab and export**:
  - View and edit the object and system table in full space on the **List** tab, renaming objects or values directly in cells and renaming systems by double-clicking column headers.
  - Toggle which columns go into Markdown using the buttons under **Columns for Markdown:**, choose the format in **Copy format** (`Markdown` or `CSV`), copy to the clipboard (**Copy list**), or insert/update linked blocks in Markdown (**Insert/update list in Markdown** and **Insert/update selected cells in Markdown**).
- **`Markdown` tab**:
  - Edit Markdown notes with **Split**, **Editor**, and **Preview** views, import/export `.md` files, and save the content inside the project file.

## Installation

1. Copy `multiclass.py` into an IngeTrazo plugins folder.
2. Restart IngeTrazo.
3. Open **Extensions > Multiclass...** from the menu to show the panel.

## License

This project is licensed under the **GNU General Public License v3.0 or later** (`GPL-3.0-or-later`). See the license header in `multiclass.py` or visit <https://www.gnu.org/licenses/>.
