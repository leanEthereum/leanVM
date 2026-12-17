"""Placement and specializations for initial queries as small as 2^21."""

from rank import profiles, rank, reserve


def check():
    """Verify the forty witnesses and their disjoint runs of query coefficients."""
    rows, active = profiles(12, early=True)
    assert len(rows) == 34
    sets = [[] for _ in range(40)]
    extras = [[] for _ in range(40)]
    for j in active:
        i = j//16
        if reserve(i):
            assert j & (3 << 8) == 0
            assert all(w[j] == 0 for w in rows)
            extras[4*(i//64) + i%64//4].append(j)
        else:
            sets[(17*i + 41*(i//40))%40].append(j)
    assert len(active) == (4096+160)*8
    for group, extra in enumerate(extras):
        start = 1024*(group//4) + 64*(group%4)
        assert extra == list(range(start, start+64))
        assert start%64 == 0
    ranks = [rank([bytes(w[j] for j in block) for w in rows]) for block in sets]
    print("multiplication rank on each set", ranks)
    assert ranks == [34]*40
    assert 3*34+57 == 159
    assert 40*159*2**16 < 2**30
    assert 10*(53+4+1) < 17*40
    # Even P_0 avoids the five initial cells, and no required special offsets move.
    assert 5+16+8+4+24+8 < 256


def offsets():
    """Check locations after removal of the upper half or three quarters of a lane."""
    m = 2**22
    lane = 4*m
    leaders = (0, 4, 9, 12, 17, 20, 24, 28)
    assert [i for i in leaders if i%4] == [9,17]
    assert (200*m+8*m)//lane == 52
    assert (200*m+16*m)//lane == 54
    reads = 231*m
    assert all((reads+i*m//2)//(2*m) == 117 for i in (7,8,9))
    assert reads+10*m//2 == 59*lane
    arith = reads+15*m//2
    assert arith+6*m//4 == 60*lane
    assert arith+11*m//4 <= 60*lane+2*m
    assert arith+15*m//4 >= 60*lane+2*m
    print("lanes checked", 52, 54, 58, 59, 60)


if __name__ == "__main__":
    offsets()
    check()
