"""Prove and decode one aggregate through the shared library's C ABI."""

import ctypes as c
import sys


class Buffer(c.Structure):
    _fields_ = [("data", c.c_void_p), ("len", c.c_size_t)]


lib = c.CDLL(sys.argv[1])
lib.lpq_xmss_secret_key_from_seed_pruned.argtypes = [
    c.c_char_p, c.c_size_t, c.c_uint32, c.POINTER(c.c_void_p)
]
lib.lpq_xmss_secret_key_sign.argtypes = [
    c.c_void_p, c.c_char_p, c.c_size_t, c.c_uint32, c.POINTER(Buffer)
]
lib.lpq_aggregate_create.argtypes = [
    c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t,
    c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t, c.POINTER(c.c_void_p),
]
lib.lpq_aggregate_from_bytes.argtypes = [
    c.c_void_p, c.c_size_t, c.c_char_p, c.c_size_t, c.c_char_p, c.c_size_t,
    c.c_char_p, c.c_size_t, c.POINTER(c.c_void_p),
]
lib.lpq_buffer_free.argtypes = [Buffer]
lib.lpq_buffer_free.restype = None

message = bytes([0x42]) * 40
key, aggregate, received = c.c_void_p(), c.c_void_p(), c.c_void_p()
public_key, signature, proof = Buffer(), Buffer(), Buffer()
assert lib.lpq_xmss_secret_key_from_seed_pruned(bytes(32), 32, 3, c.byref(key)) == 0
assert lib.lpq_xmss_secret_key_public_key(key, c.byref(public_key)) == 0
assert lib.lpq_xmss_secret_key_sign(key, message, len(message), 7, c.byref(signature)) == 0
claim = c.string_at(public_key.data, public_key.len) + message
signed = claim + c.string_at(signature.data, signature.len)
assert lib.lpq_aggregate_create(None, 0, signed, 1, None, 0, None, 0, None, 0, None, 0, c.byref(aggregate)) == 0
assert lib.lpq_aggregate_to_bytes(aggregate, c.byref(proof)) == 0
assert lib.lpq_aggregate_from_bytes(proof.data, proof.len, claim, 1, None, 0, None, 0, c.byref(received)) == 0
lib.lpq_aggregate_destroy(received)
lib.lpq_aggregate_destroy(aggregate)
lib.lpq_xmss_secret_key_destroy(key)
for buffer in (public_key, signature, proof):
    lib.lpq_buffer_free(buffer)
