# Node-to-node mini-protocols

These Agda modules model the two peers of each protocol as process trees. [NetworkPar](../../NetworkPar.agda) composes the peers with the shared network medium.

| Protocol | Purpose | Models |
| --- | --- | --- |
| KeepAlive | Checks that a peer responds by sending a cookie and expecting the same cookie back. | [KeepAlive](KeepAlive.agda) |
| ChainSync | Tracks a peer's chain of block headers by finding a common point and following roll-forward and roll-back updates. | [ChainSync](ChainSync.agda), [pipelined client](ChainSyncPipe.agda), [pipelined-client tests](ChainSyncPipeTests.agda) |
| BlockFetch | Requests a range of blocks and streams them back as a batch. | [BlockFetch](BlockFetch.lagda.md), [pipelined client](BlockFetchPipe.agda), [pipelined-client tests](BlockFetchPipeTests.agda) |
| TxSubmission2 | Lets the receiving peer request transaction IDs and then fetch selected transaction bodies. | [Stock peers](TxSubmission.agda) (admit an empty blocking reply), [non-empty submitter and pipelined requester](TxSubmission2Pipe.agda), [pipeline tests](TxSubmission2PipeTests.agda) |
| LeiosNotify | Exchanges Leios block announcements and offers for blocks, transactions, and votes. | [Draft model](LeiosNotify.agda), [prototype peers](LeiosNotifyP.agda), [bounded pipeline](LeiosNotifyPipe.agda), [lookahead model](LeiosNotifyPipeLookahead/README.md) |
| LeiosFetch | Fetches Leios data offered by a peer. The prototype peers request endorser blocks or selected transactions from a block. | [Draft model](LeiosFetch.agda), [prototype peers](LeiosFetchP.agda), [prototype BlockTxs request/reply checks](LeiosFetchPSanity.agda), [pipelined client](LeiosFetchPipe.agda) |

See the [model notes](model-notes.md) for protocol behavior and proof scope, and the [replay guide](../../Replay/README.md) for trace checkers and bridges.
