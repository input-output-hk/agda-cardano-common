# Connection-management progress presentation

Update the same Beamer source for each briefing. The build writes the PDF at a
stable path. Keep the briefing date on the title slide.

- [Editable Beamer source](progress.tex)
- [Built PDF](../../output/pdf/connection-management-progress.pdf)
- [Deadlock and livelock workflows](../../review/connection-management-findings-workflows.md#deadlock-and-livelock-in-the-supervised-model)

The 23 November 2026 briefing covers the supervised-model results at
`ea16f57`. It has 43 main slides and six appendix slides, including the
conditional CM coordinator termination theorem, both pre-completion
deadlocks, and the Cold monitor livelock under behavioral hiding.

Build and check from the library root.

```sh
make -C ConnectionManagement/Presentations check
```

The build uses TeX Live with `latexmk`, `pdflatex`, Beamer, Latin Modern, TikZ,
listings and booktabs. The check uses Poppler's `pdfinfo` and reports LaTeX
warnings and box overflows. Auxiliary files go to
`/tmp/cardano-network-csp-presentations/progress/` by default. The `clean`
target removes auxiliaries and preserves the PDF.
