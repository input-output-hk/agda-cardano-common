# Node-to-client mini-protocols

This directory is reserved for future Agda models of the protocols a local application uses to interact with a Cardano node.

| Protocol | Purpose |
| --- | --- |
| Handshake | Negotiates the node-to-client version and its parameters when the connection opens. |
| ChainSync | Finds a common chain point and streams full blocks, with roll-back updates when the chain changes. |
| LocalTxSubmission | Submits a transaction to the node and receives acceptance or a rejection reason. |
| LocalStateQuery | Acquires a ledger state at a chain point and runs queries against that state. |
| LocalTxMonitor | Acquires a mempool snapshot, enumerates or checks transactions, and queries mempool usage. |

See sections 3.6, 3.7, 3.12–3.14, and 3.17 of the [Ouroboros network specification](https://ouroboros-network.cardano.intersectmbo.org/pdfs/network-spec/network-spec.pdf).
