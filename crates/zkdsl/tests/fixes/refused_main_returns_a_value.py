# Refused (main's #936): a valued `return` in `main`, whose value would never be computed.
def main():
    x = hint_witness("x")
    return 1 / (x + 2)
