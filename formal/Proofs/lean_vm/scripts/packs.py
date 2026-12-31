"""The pack of a function's generated data, as `LeanVM/Guest/PackHash.lean` computes it: 32-bit
FNV-1a over the stable name's UTF-8 bytes, mod the family's pack count."""
import os
import re


def fnv1a32(s):
    h = 2166136261
    for b in s.encode('utf-8'):
        h = (h ^ b) * 16777619 % 4294967296
    return h


def pack_count():
    """`packCount`, read from `PackHash.lean`."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'LeanVM', 'Guest', 'PackHash.lean')
    return int(re.search(r'^def packCount : Nat := (\d+)$', open(path, encoding='utf-8').read(), re.M).group(1))


def pack_of(key, k=None):
    """The pack of `key` among `k` packs, `packCount` by default."""
    return fnv1a32(key) % (pack_count() if k is None else k)
