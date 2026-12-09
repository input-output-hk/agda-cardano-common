# Network_CSP_Model

CSP models of the Cardano node-to-node networking layer, mechanised in Agda.
Processes are written as process trees (`PTree`) and reasoned about through the
CSP semantic models (traces, failures, failures-divergences, divergence-respecting
weak bisimulation) and LTL, all provided by the
[csp-ptree-agda](https://github.com/input-output-hk/csp-ptree-agda) library.

This folder is its own Agda library, `cardano-network-csp`
(`cardano-network-csp.agda-lib`), separate from the enclosing `cardano-common`
library. It does not depend on `cardano-common`.

Use the [documentation index](docs/index.md) to find authoritative topic pages,
source evidence and open questions across the library.

## Contents

| Folder | What it is |
|---|---|
| [`ConnectionManagement/`](ConnectionManagement/README.md) | Standalone CM/IG/OG/Server model with configured lifecycle witnesses, raw CSP correspondence, initialized validity and shutdown proofs, checked exploration, source replays and a shutdown prototype. [Summary](ConnectionManagement/CM_Summary.md). |
| [`Cardano_network/`](Cardano_network/README.md) | The Ouroboros N2N mini-protocols (KeepAlive, ChainSync, BlockFetch, TxSubmission2, LeiosNotify, LeiosFetch) as client/server peer processes, the network multiplexer and its copy-buffer specification, whole-network systems built from them, and the proofs about them. |
| [`GovernorWedge/`](GovernorWedge/README.md) | A small standalone model of the `ouroboros-network` inbound governor's connection-management path, checking which interleavings wedge the governor and what each proposed fix does. |
| [`HotDemotion/`](HotDemotion/README.md) | A small standalone model of one outbound hot→warm demotion, checking when it ends Warm and when it ends Cold, before and after ouroboros-consensus PR 2344. |

### Inside `Cardano_network/`

| Subfolder | Topic |
|---|---|
| top level | Parameters, data and message types, the shared `Net`/`Net_Api` alphabet, the medium (`Network`, `NetworkLink`, `CopySpec`), and the bundling of peers into nodes. |
| `mini-protocols/` | The six node-to-node mini-protocol peers in `node2node/`, and the planned node-to-client models in `node2client/` ([README](Cardano_network/mini-protocols/README.md)). |
| `FourNode/` | The four-node diamond scenario (A–B, A–C, B–D, C–D), its configurable and breakable-link variants, and the block-liveness proofs (`Liveness/`, with its own [README](Cardano_network/FourNode/Liveness/README.md)). |
| `NetworkVerification/` | Deadlock freedom, divergence freedom and refinement/equivalence of the medium against its specification ([README](Cardano_network/NetworkVerification/README.md)). |
| `BlockFetchRefinement/` | BlockFetch client/server and network refinements against abstract specifications. Written against the earlier per-protocol `Conn` model and not yet ported. |
| `Parametric/` | The topology-generic N-node layer: arbitrary topologies, announcement safety and block provenance, plus the Leios prototype (`Leios/`, with its own [README](Cardano_network/Parametric/Leios/README.md)). |
| `Priority/` | BlockFetch (Praos) prioritised over LeiosFetch (Leios) at each link's send arbiter ([README](Cardano_network/Priority/README.md)). |
| `Terminable/` | Experimental: a medium with graceful shutdown. |
| `LeiosFetchKernel/` | Standalone models of upstream LeiosFetch defects (F1, F2, F3, F5), with issue write-ups and proposed fixes ([README](Cardano_network/LeiosFetchKernel/README.md)). |
| `Replay/` | Executables that check normalized mini-protocol logs against session specifications, in local, interleaved and paired modes ([README](Cardano_network/Replay/README.md)). |

See [`Cardano_network/README.md`](Cardano_network/README.md) for a reading order
and per-module descriptions, and
[`Cardano_network/mini-protocols/node2node/model-notes.md`](Cardano_network/mini-protocols/node2node/model-notes.md) for what
is modelled and proved for each mini-protocol.

## Setup

The models need Agda 2.8.0 and these libraries, at the versions the models were
last checked against:

| Library (`.agda-lib` name) | Repository | Version / commit |
|---|---|---|
| `csp-ptree` | [csp-ptree-agda](https://github.com/input-output-hk/csp-ptree-agda) | `main` at [`97525fb`](https://github.com/input-output-hk/csp-ptree-agda/commit/97525fbf8beb9f784213a84f3373632caf4c75e5) (1 December 2026) |
| `standard-library` | [agda-stdlib](https://github.com/agda/agda-stdlib) | release v2.3 (library name `standard-library-2.3`) |
| `standard-library-classes` | [agda-stdlib-classes](https://github.com/agda/agda-stdlib-classes) | `master` at [`e732956`](https://github.com/agda/agda-stdlib-classes/commit/e732956fb01eb616bb3429f290d9434f4ab59b6a) (v2.3-1, 5 August 2025) |

Clone csp-ptree-agda and register its `.agda-lib` file, together with the two
standard libraries, in your Agda libraries file (`~/.config/agda/libraries`, or
`$AGDA_DIR/libraries`):

```
git clone https://github.com/input-output-hk/csp-ptree-agda
git -C csp-ptree-agda checkout 97525fb
echo "$PWD/csp-ptree-agda/csp-ptree.agda-lib" >> ~/.config/agda/libraries
```

## Typechecking

Run Agda from this directory. Module names are relative to it, for example:

```
cd src/Network_CSP_Model
agda Cardano_network/ChainSync.agda
agda GovernorWedge/Release.agda
```

Imports are checked transitively, and build artefacts go to `_build/` here.
Some of the larger proofs need a lot of memory. The subfolder READMEs give the
exact commands and memory limits for their endpoint modules.
