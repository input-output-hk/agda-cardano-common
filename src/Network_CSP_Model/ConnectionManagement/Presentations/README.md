# Connection-management progress presentation

Update the same Beamer source for each briefing. The build writes the PDF at a
stable path. Keep the briefing date on the title slide.

- [Editable Beamer source](progress.tex)
- [Built PDF](../../output/pdf/connection-management-progress.pdf)
- [Numbered proof, finding and progress catalogues](../reviews/README.md)
- [Timeout, deadlock, and livelock findings](../CM_Summary.md#5-timeout-deadlock-and-livelock)

The 27 November 2026 briefing has 46 main slides and six appendix slides.
It covers the numbered findings, the handshake deadline replays and the
patched-main Agda results. It records the handler-exit recovery and inbound
fork-ordering repair in [PR #5481](https://github.com/IntersectMBO/ouroboros-network/pull/5481)
at commit `4d4f32372`.

Build and check from the library root.

```sh
make -C ConnectionManagement/Presentations check
```

The build uses TeX Live with `latexmk`, `pdflatex`, Beamer, Latin Modern, TikZ,
listings and booktabs. The check uses Poppler's `pdfinfo` and reports LaTeX
warnings and box overflows. Auxiliary files go to
`/tmp/cardano-network-csp-presentations/progress/` by default. The `clean`
target removes auxiliaries and preserves the PDF.
