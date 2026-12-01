# Refused (main's #936): `main` has no caller, so `return check(x)` dropped the call and the assertion in it.
def check(v):
    assert v == 1
    return v


def main():
    x = hint_witness("x")
    return check(x)
