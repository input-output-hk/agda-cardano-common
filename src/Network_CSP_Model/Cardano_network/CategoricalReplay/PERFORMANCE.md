# Synthetic Fetch profiling (2026-11-18)

These measurements use generated normalized sessions, not captured network logs.
No real capture was available at the time of this benchmark. Subsequent real
capture validation is recorded in [PROJECT_STATE.md](PROJECT_STATE.md),
[BATCH_USAGE.md](BATCH_USAGE.md) and [FETCH_EMPTY_REPLY.md](FETCH_EMPTY_REPLY.md).
The figures below remain historical synthetic measurements.

## Workloads and measurement

Each session starts with `role client`, then repeats a valid BlockRequest/Block
exchange 100, 500, or 1000 times. The accepted variant ends with Send Done; the
late-rejection variant ends with Recv Block while the request queue is empty.
Both have 2 * cycles + 1 visible events. Hashes are padded to 64 hex digits.
This does not exercise deep pipelines, large payload summaries, source maps,
normalization cost, or the full variety of production traffic.

The compiled GHC 9.10.3 binaries used `-O -threaded -rtsopts`, client depth 150
and a 1G runtime heap cap. Each workload ran three times before and after the
diagnostic change. Wall time includes process startup, parsing, checking, and
reporting, measured with Python's monotonic clock. Peak RSS is GNU time's
per-process `%M` value in KiB. Times below are medians; RSS is the maximum
observed over the three runs. No other builds/tests ran during these profiles.

Host platform: `Linux-6.18.58.1-microsoft-standard-WSL2-x86_64-with-glibc2.39`.

| Events | Workload | Before seconds | After seconds | Before peak RSS KiB | After peak RSS KiB |
| --- | --- | ---: | ---: | ---: | ---: |
| 201 | accepted | 0.009304 | 0.010286 | 11928 | 11752 |
| 201 | late-rejection | 0.042792 | 0.010096 | 11900 | 11880 |
| 1001 | accepted | 0.036364 | 0.025443 | 13180 | 12936 |
| 1001 | late-rejection | 0.433470 | 0.050842 | 13820 | 13484 |
| 2001 | accepted | 0.070766 | 0.053688 | 14840 | 14796 |
| 2001 | late-rejection | 2.266953 | 0.050415 | 15612 | 14960 |

Every measured invocation returned its expected verdict tag and exit code.
The largest late-rejection case improved from about 2.27 s to 0.050 s in this
sample (about 45x). The acceptance path was not changed; variation in its timings
is not evidence of an acceptance optimization. Startup/scheduling noise matters
especially for short runs. Memory differences are small and should not be
generalized. These are local measurements, not runtime or memory guarantees.

## Diagnostic change

Previously the report tested every prefix until locating the first rejection.
It now uses binary search over visible-prefix lengths, then explicitly checks
that the preceding prefix is accepted and the candidate prefix is rejected.
If boundary validation fails, it falls back to the original sequential scan.

Weak Fetch traces are prefix-closed, so acceptance is monotone in prefix length.
The normal path therefore needs logarithmically many search probes, plus boundary
checks, instead of one check per row. Each probe still checks a whole prefix;
this is not a single incremental pass. Full-log acceptance/rejection continues
to use the same certified categorical checker. Protocol rules, hints, output
observations and raw-line mapping are unchanged.

Agda 2.8.0 accepted the revised `--safe` report and IO entry point. GHC relinking
succeeded. All 13 CLI regression methods passed, including the 20 original-checker
verdict comparisons, new first/middle/late boundary cases, raw coordinates, and
a boundary immediately after an accepted draining prefix.

## Reproduce

From the repository root, with GNU time at `/usr/bin/time`:

```sh
python3 -I -B src/Network_CSP_Model/Cardano_network/CategoricalReplay/tools/benchmark.py \
  --binary /tmp/categorical-replay-build/CategoricalReplay \
  --cycles 100 500 1000 --repeat 3 > /tmp/fetch-profile.json
```

The output records binary/input SHA-256 hashes, per-run wall times, peak RSS,
stdout/stderr, and expected versus inconclusive outcomes. Runtime failures and
timeouts are inconclusive, not protocol rejections. A benchmark timeout kills
the process group it created. The tool generates only synthetic inputs.

This session's before/after reports are at
`/tmp/categorical-fetch-before-profile.json` and
`/tmp/categorical-fetch-after-profile.json`.
The baseline executable is `/tmp/categorical-prefix-before/FetchReplay`;
the updated executable is `/tmp/categorical-replay-build/FetchReplay`.
These temporary artifacts may disappear after cleanup or restart.

Binary SHA-256:

- Before: `b5fd434ae7e7c10f08ddbfa2565f359a50305be8ba7ba5e5a999df35aaea9b4c`
- After: `83ffcce6221ebb31d98d3418e6d2275f40f907bdf30e8184326fcb71e07b688b`

Later ChainSync integration rebuilt FetchReplay after extracting shared file helpers.
The recorded SHA-256 identifies the profiled binary; the current executable at
the same temporary path may differ. Those historical timings were not remeasured.
