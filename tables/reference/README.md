# Manuscript table fragments

These 12 `.tex` files are the table environments of the version 17 article and of Supplementary Document S1, copied verbatim from their LaTeX sources. They retain the original captions, labels, macros, citations and cross-references. They are source fragments for use in the manuscript context, not standalone documents or independently validated claims. `references.bib` is the bibliography of the article.

| Fragment | Table |
| --- | --- |
| `tab_glance.tex`, `tab_glossary.tex`, `tab_mechanisms.tex`, `tab_novelty.tex` | Article, Tables 1–4 |
| `tab_classes.tex`, `tab_attempts.tex`, `tab_lean.tex` | Article, Tables B.1, D.1 and G.1 |
| `tab_vm.tex`, `tab_S1finite.tex`, `tab_S1small.tex`, `tab_S1sampled.tex`, `tab_S1sim2.tex` | Supplementary Tables S1–S5 |

Numerical data can be regenerated as CSV, Markdown and a standalone TeX/PDF document using `scripts/export_tables.py` or the root reproduction driver. The source-to-data mapping is in `docs/RESULTS_MAP.md`.
