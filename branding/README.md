# bloodline branding kit

![One seed. The whole history.](social/card.png)

A deterministic simulation testing engine for distributed protocols, in Blood. This folder holds its visual identity: guidelines (this file), [instructions for coding agents](AGENTS.md), [prompts](PROMPTS.md) and the assets.

## The idea: descent

A bloodline is a family tree, and so is a simulation: every event descends from one seed. The mark borrows the notation of a medical pedigree chart (squares, circles, lines of descent) and reads equally well as a cluster timeline.

## The family

bloodline is one of five sibling projects: sanguine, bloodline, bloodtorch, hemoterm and hematome. The Blood language owns the red drop, so the siblings are the laboratory: each shows something you learn from blood once it has been drawn. They share five rules.

1. **No drops.** No drips, splatter, fangs, hearts, needles or gore either. The drop means the language. It appears only as the official Blood logo, unmodified, in a "written in Blood" credit.
2. **Red is what is live.** One red thing per composition. Never use red for decoration, backgrounds or body text.
3. **Structure wears the tube colour.** Laboratories colour-code tube caps by what is inside. Each project has one, and it colours everything that is neither red nor neutral.
4. **The picture must be true.** Every shape comes from the real mechanism. If a drawing would suit a sibling just as well, reject it.
5. **Say the limits at the same volume.** No "unbreakable", no "provably safe".

## Logo

One red seed at the top. A line descends and splits into three lanes ending in a square, a circle and a square. The middle lane is cut by a crossbar, a crash, then resumes to a hollow circle: a node that restarted without its unsynced state.

| File | Use |
|---|---|
| [mark-dark.svg](logo/mark-dark.svg), [mark-light.svg](logo/mark-light.svg) | The mark on ink and on paper |
| [mark-mono.svg](logo/mark-mono.svg) | One colour, taken from `currentColor` |
| [lockup-dark.svg](logo/lockup-dark.svg), [lockup-light.svg](logo/lockup-light.svg), [lockup-mono.svg](logo/lockup-mono.svg) | Mark and name; the name is stored as paths |

- `dark` files go on dark backgrounds and `light` files on light ones.
- Keep clear space of a quarter of the mark's height on every side.
- Use the full mark from 24 px up. Below that, use the [favicon](icons/favicon.svg): the red seed and three plain lanes.
- Do not recolour, rotate, outline, add effects, or change the number of elements.
- The name is always lowercase, also at the start of a sentence.

## Colour

| Role | On ink | On paper | Contrast on ink / paper |
|---|---|---|---|
| Ground | `#090909` (ink) | `#F3EEE6` (paper) | |
| Text | `#F3EEE6` | `#090909` | 17.2 / 17.2 |
| Structure: citrate blue | `#8EC9E8` | `#1F6E96` | 11.1 / 4.9 |
| Live red | `#EC2239` | `#C20F25` | 4.6 / 5.4 |

The light blue laboratory tube is used for clotting tests, which are timing tests. The default ground is **ink**. Every text pair passes WCAG AA (4.5). Colour is never the only signal: the live element also differs in position, shape or fill.

[tokens.css](tokens.css) and [tokens.json](tokens.json) hold these values.

## Type

- **Archivo** for the name and headlines: weight 700, width 112%, tracking -2%.
- **JetBrains Mono** for labels, captions, code and numbers.

Both are in `fonts/` (Latin subset) under the SIL Open Font License; keep the licence files next to them.

## Art direction

Chart-recorder paper in negative: a fine blue grid, thin pen traces, tick marks, short annotations in the mono font. Wide, horizontal compositions that read from left to right in time.

**Avoid:** vampires, coats of arms, DNA helices, generic node-and-edge network art. Write "ancestry" and "descent", and nothing about purity of blood. Also avoid the red cross, red crescent and red crystal, which are protected emblems, and glossy 3D red cells.

[hero.png](art/hero.png) is the main drawing without text, at 2560 x 1280, with [its SVG source](art/hero.svg). [card.png](social/card.png) is the 1280 x 640 social card.

## Voice

Short declarative sentences. Name the mechanism, then the limit. At most one blood pun per page, never explained.

> One seed. The whole history.

- It failed once. It will fail again, on demand.
- Paste the seed. Get the crash.

**Limit to state:** bloodline is a development and testing tool. Its reference protocols must not run in production or protect real data. Keep that warning wherever the project is promoted.

These lines describe what version 0.1 is meant to do. Before publishing one, check it against the current state of the project.

## Motion and sound

- **Motion:** the seed pulses once. One movement, under 600 ms, only the red element, off under `prefers-reduced-motion`. See [mark-dark.svg](motion/mark-dark.svg) and [mark-light.svg](motion/mark-light.svg).
- **Sound:** a three-voice pattern in which one voice drops out and returns. [cue.wav](sound/cue.wav) is mono, 48 kHz and under a second. Play it only after a click.

## Specimen label

The shared signature for site footers and release images: a thin ruled box in JetBrains Mono, like the label on a tube. Every field is a real value from the build.

```
SPECIMEN   bloodline <version>
DRAWN      <commit>   <date>
TOOLCHAIN  blood <version>
STATUS     <status from the README>
```
