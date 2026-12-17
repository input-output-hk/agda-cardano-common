# Connection management reviews

Start with the [CM summary](../CM_Summary.md) for the source pin, scope and main results.

## Maintained evidence

| Catalogue | Scope |
| --- | --- |
| [CM-P proved properties](connection-management-csp-guarantees.md) | Checked guarantees, witnesses and counterexamples with their premises and Agda evidence. |
| [CM-I findings](connection-management-identified-issues-summary.md) | Source issues, open candidates and model artefacts with their revision and evidence. |
| [CM-TD timeout, deadlock, and livelock](../CM_Summary.md#5-timeout-deadlock-and-livelock) | Progress findings, Haskell replay outcomes, fork fixes and model scope. |
| [Detailed verified properties](connection-management-verified-properties-summary.md) | Theorem names, lifecycle witnesses and validation history keyed to the CM-P catalogue. |
| [Finding and repair workflows](connection-management-findings-workflows.md) | Diagrams and source paths for the reported behaviours. |
| [November architecture review](connection-management-architecture-review-2026-11.md) | Architecture, source mapping, and disparities between the model and implementation. |

IDs remain stable when entries are reordered. Add new IDs at the end of the appropriate series and link to their anchors. A single observation can inform an issue, a progress finding and an Agda result, as shown by the cross-references. Existing theorem names, gate identifiers and identifiers from the independent GovernorWedge study remain available in their evidence.

## Historical reviews and evidence

| Topic | Records |
| --- | --- |
| Initial studies and progress | [Connection manager study](connection-manager-study.md) · [Architecture review](connection-management-architecture-review.md) · [16 October progress review](connection-management-progress-review-2026-10-16.md) · [Progress review](connection-management-progress-review.md) |
| Source and specification review | [27 October review](connection-management-source-spec-review-2026-10-27.md) · [Review summary](connection-management-source-spec-review-summary-2026-10-27.md) · [Correction plan](connection-management-correction-plan-2026-10-27.md) |
| Source audits | [A6](connection-management-a6-source-audit-2026-10-27.md) · [Pool supervision](connection-management-pool-supervision-source-audit-2026-10-27.md) · [SI4](connection-management-si4-source-audit-2026-10-27.md) |
| November coverage and baseline | [Increment 58 coverage](connection-management-increment58-coverage-2026-11-05.md) · [6 November baseline audit](connection-management-source-baseline-audit-2026-11-06.md) · [Baseline data](source-baseline-2026-11-06.json) |

The [architecture diagrams](diagrams/) accompany the architecture review. Dated records use the source revisions and validation scope stated in each report.
