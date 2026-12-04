"""Loads what the core route's generators each read of the generated data, so that the ones after find it kept: the core
IR's parse (`coreir.py`'s cache) and the compiled data (`memo.py`). Run while the certificates are computed, it
changes nothing: a generator whose inputs have changed since loads its own.

Usage: python3 -I scripts/core-mode/warm.py"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import coreir  # noqa: E402
import compiled  # noqa: E402

coreir.load()
compiled.code()
compiled.BD.advice()
compiled.BD.bundles()
import align  # noqa: E402
align.functions()
