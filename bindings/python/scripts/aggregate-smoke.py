"""Prove and decode one aggregate through the installed Python extension."""

import py_lean_pq as lpq

message = bytes([0x42]) * 32
key = lpq.XmssSecretKey.from_seed_pruned(bytes(32), 0, 15)
claim = (key.public_key, message)
aggregate = lpq.aggregate(xmss=[(*claim, key.sign(message, 7))])
received = lpq.Aggregate.from_bytes(aggregate.to_bytes(), [claim])
assert received.xmss_claims == [claim]
