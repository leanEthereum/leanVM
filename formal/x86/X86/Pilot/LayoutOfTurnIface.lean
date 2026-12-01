module

public import X86.Pilot.LayoutOfIface

/-!
# `cpu::layout::layout_of`: one table's turn, its steps

The turn (block 5 at table `t` to block 5 at `t + 1`, or block 42) as a chain of cuts, each step a hypothesis to
prove apart (`Parts`), joined by `turnOk_of` with the turn's three loops. The cuts, by the directive they sit at:

- `p55`: back from `Table::padding` (from the head, `s50`);
- `hd i` (94, `.L43`): flush `i`'s head (from `p55`, `s55`: the bases, the flush array, the two empty
  `Vec<Vec<Coord>>`s); `mc i` (101): back from `memcpy` of its 16 `C`s;
- `pl i j` (107, `.L44`): the pull loop's head at entry `j < 2` (from `mc i`, `s101`);
- `r1 i` (141): back from the push side's `from_iter`; `g1 i` (145): back from its `grow_one`;
- `r2 i` (169): back from the pulled side's `from_iter`; `g2 i` (174): back from its `grow_one`;
- `al` (227): back from `__rust_alloc` of the count columns' `Vec<Vec<Coord>>` (after the last flush);
- `cl j` (242, `.L59`): the count columns' head at column `j`; `cm j` (245): back from its `malloc(32)`;
- `b1`, `b2`, `b3` (280, 289, 298): back from the three `table_blocks`; `fr` (302): back from `free` of the padding
  row; then the next head or block 42 (`out`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym

@[expose] public section

section
variable [AllocModel] [XHostV]


end

end

end X86.Pilot.LayoutOf
