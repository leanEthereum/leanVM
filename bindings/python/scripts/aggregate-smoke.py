"""Prove and decode one aggregate through the installed Python extension."""

import py_lean_pq as lpq

message = bytes([0x42]) * 40
key = lpq.XmssSecretKey.from_seed_pruned(bytes(32), 3)
claim = (key.public_key, message)
aggregate = lpq.aggregate(xmss=[(*claim, key.sign(message, 7))], log_inv_rate=2)
received = lpq.Aggregate.from_bytes(aggregate.to_bytes(), [claim])
assert received.xmss_claims == [claim]
