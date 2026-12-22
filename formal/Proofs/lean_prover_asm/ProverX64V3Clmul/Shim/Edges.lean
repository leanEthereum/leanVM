module

public import ProverX64V3Clmul.Shim.Edges.Head
public import ProverX64V3Clmul.Shim.Edges.Inner
public import ProverX64V3Clmul.Shim.Edges.Cols
public import ProverX64V3Clmul.Shim.Edges.Entry

/-!
# `leanvm_prover_prove`: the drop loops' edges

Each edge of a drop loop, for either loop: from a leaf of the walk from one cut (its state `S`, its
conditions' values, its checks the hypotheses) to the next cut's facts. `Loop1` and `Loop2` apply
them to the walks. One module for each cut the edges leave, to bound each module's memory:

- `Edges.Head`: past the element's name (no block, or its `free`);
- `Edges.Name`: to the first column, or past the columns (none);
- `Edges.Inner`: a column's `free`, to the next column or past them;
- `Edges.Cols`: the columns' buffer's `free`, to the next element or past the elements;
- `Edges.Entry`: the loop's entry.
-/
