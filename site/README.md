# Website

The source of [abdelstark.github.io/bloodline/](https://abdelstark.github.io/bloodline/).

```sh
(cd spec && lake build && lake env lean --run ../site/emit/Emit.lean ../site/emit/out)
mkdir -p site/play/engine/v1
blood build bloodline_wasm --target wasm32-unknown-unknown --emit cdylib -o site/play/engine/v1/bloodline.wasm
node site/build.mjs --serve
```

The first command builds what the front page runs. The second one writes the site to `site-dist`, checks every internal link and serves it on http://localhost:4173. It needs Node.js 22 or later and no packages.

| Path | Content |
|---|---|
| `site.mjs` | The pages, the menu and the warning on every page |
| `pages/` | The landing page |
| `docs/` | Guides. The rest of the documentation comes from `docs/` and the other files that `site.mjs` lists |
| `assets/`, `js/` | Styles and scripts. Colours, fonts and logos come from `branding/` |

`emit/` records runs of the executable Lean model for the front page.

`build.mjs`, `markdown.mjs`, `assets/base.css`, `assets/docs.css` and `js/docs.mjs` are the same in the five projects that the footer lists. Change them in all five.
