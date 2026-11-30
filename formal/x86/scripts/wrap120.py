#!/usr/bin/env python3
"""Wrap Lean lines over 120 characters: split at the last `, ` inside brackets before column 119 (else the last
space inside brackets), the rest indented two more columns than the line. Usage: wrap120.py FILE..."""
import sys


def split(ln):
    ind = len(ln) - len(ln.lstrip())
    depth, best_c, best_s = 0, -1, -1
    for i, c in enumerate(ln[:119]):
        if c in '([{⟨':
            depth += 1
        elif c in ')]}⟩':
            depth -= 1
        elif depth > 0 and i > ind + 8:
            if c == ',' and ln[i + 1:i + 2] == ' ':
                best_c = i + 1
            elif c == ' ' and ln[i - 1] not in '(,[⟨' and ln[i + 1:i + 2] not in (':', '=', ')'):
                best_s = i
    k = best_c if best_c > 0 else best_s
    if k < 0:
        return [ln]
    return [ln[:k].rstrip(), ' ' * (ind + 2) + ln[k:].lstrip()]


for f in sys.argv[1:]:
    out = []
    for ln in open(f).read().split('\n'):
        todo = [ln]
        while todo:
            x = todo.pop(0)
            if len(x) > 120:
                parts = split(x)
                if len(parts) == 1:
                    out.append(x)
                else:
                    out.append(parts[0])
                    todo.insert(0, parts[1])
            else:
                out.append(x)
    open(f, 'w').write('\n'.join(out))
