module

public import X86.Pilot.NewCall0CCutsR
public import X86.Pilot.NewCall0CLoSt
public import X86.Pilot.TryMapLvDefs

/-!
# `New_call`: a child slot's cuts, `gen_verify`'s

From the heights' free (1869) to the block group order's push (2321), `merkle_hints`' levels (2332 to 2700) and
the drops (the sides' offsets 2714, the layout's blocks 1969 to 2011, the summary 2021, 2028). Written by
`scratchpad/nc0c/gen.py`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `free` (1869). -/
structure X1869 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1869)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  tf : ∃ pt, TF m i d0 pt st

/-- Back from `__rust_alloc` (1897). -/
structure X1897 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1897)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  gs : ∃ pt, GS m i d0 pt st ∧ st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length ∧ 0 < pt.length ∧ FB d0
    st.data.dmem (st.data.regs.get64 .rax) (pt.length * 16) ∧ st.data.regs.get64 .rax ≠ 0 ∧ (capAt st.data.dmem (vA m
    360) ≠ 0 → Apart (st.data.regs.get64 .rax) (pt.length * 16) (ptrAt st.data.dmem (vA m 360)) (capAt st.data.dmem
    (vA m 360) * 16)) ∧ Apart (st.data.regs.get64 .rax) (pt.length * 16) (word st.data.dmem (vA m 344)) 48

/-- An empty point's vector (1901). -/
structure X1901 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1901)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  gs : ∃ pt, GS m i d0 pt st ∧ st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length ∧ pt.length = 0

/-- Back from `reserve` (1911). -/
structure X1911 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1911)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  gs : ∃ pt, GS m i d0 pt st ∧ st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length ∧ NV m d0 pt 0 st.data.dmem ∧ lenAt
    st.data.dmem (vA m 1232) = 0

/-- A loop's head, at `j` (1923). -/
structure X1923 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1923)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  gs : ∃ pt, GS m i d0 pt st ∧ NV m d0 pt j st.data.dmem ∧ j < pt.length ∧ word st.data.dmem (vA m 88) = BitVec.ofNat
    64 0 ∧ word st.data.dmem (vA m 96) = ptrAt st.data.dmem (vA m 1232) ∧ st.data.regs.get64 .rax = ptrAt st.data.dmem
    (vA m 1232) ∧ st.data.regs.get64 .rcx = BitVec.ofNat 64 (8 + 16 * j) ∧ st.data.regs.get64 .rdx = -BitVec.ofNat 64
    j ∧ st.data.regs.get64 .rbp = -BitVec.ofNat 64 pt.length

/-- The fresh vector filled (1932). -/
structure X1932 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1932)
  cb : CB m i d0 st
  r13 : st.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232
  gs : ∃ pt, GS m i d0 pt st ∧ NV m d0 pt pt.length st.data.dmem ∧ word st.data.dmem (vA m 88) = BitVec.ofNat 64
    pt.length ∧ word st.data.dmem (vA m 96) = ptrAt st.data.dmem (vA m 1232)

/-- Back from `layout_of` (1946). -/
structure X1946 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1946)
  cb : CB m i d0 st
  lo : ∃ pt c m1 d1, GS m i d0 pt st ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat 64 c ∧ LoIn
    m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem)

/-- Back from `try_map(layout)` (1957). -/
structure X1957 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1957)
  cb : CB m i d0 st
  lo : ∃ pt c m1 d1 m2, GM m i d0 pt st.data.dmem ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 c ∧ LoIn m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem) ∧ TmIn m d1.dmem m2
    ∧ Kept d0 m2.dmem ∧ st.data.regs.get64 .rbx = PushKit.ptrAt d1.dmem (vA m 1232) ∧ st.data.regs.get64 .r12 = word
    d1.dmem (vA m 1248) ∧ (∀ t < 3, TryMap.LayAt m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
    TryMapLv.LvL m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) ∧ TryMapLv.LAp m2 st.data.dmem (vA m 2256)
    0 ∧ MB m c m2 st.data.dmem

/-- Back from `__rust_alloc` (2044). -/
structure X2044 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2044)
  cb : CB m i d0 st
  lo : ∃ pt c m1 d1 m2, GM m i d0 pt st.data.dmem ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 c ∧ LoIn m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem) ∧ TmIn m d1.dmem m2
    ∧ Kept d0 m2.dmem ∧ st.data.regs.get64 .rbx = PushKit.ptrAt d1.dmem (vA m 1232) ∧ st.data.regs.get64 .r12 = word
    d1.dmem (vA m 1248) ∧ (∀ t < 3, TryMap.LayAt m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
    TryMapLv.LvL m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) ∧ TryMapLv.LAp m2 st.data.dmem (vA m 2256)
    0 ∧ MB m c m2 st.data.dmem ∧ (cIn m i).z.L ≤ 8192 ∧ ∀ t < 3, (Mso.log2Ceil (sideL ((sidesL m.dmem (kbcOf m) (smOf
    m i pt)).getD t [])).tot).toNat ≤ 40
  w160 : word st.data.dmem (vA m 160) = 0
  w168 : word st.data.dmem (vA m 168) = BitVec.ofNat 64 8
  w176 : word st.data.dmem (vA m 176) = 0
  blk : FB d0 st.data.dmem (st.data.regs.get64 .rax) 131072
  nz : st.data.regs.get64 .rax ≠ 0

/-- Back from `reserve` (2052). -/
structure X2052 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2052)
  cb : CB m i d0 st

/-- A loop's head, at `j` (2058). -/
structure X2058 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2058)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `Hints::push` (2086). -/
structure X2086 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2086)
  cb : CB m i d0 st

/-- A loop's head, at `j` (2089). -/
structure X2089 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2089)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `push_count` (2104). -/
structure X2104 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2104)
  cb : CB m i d0 st

/-- Back from `malloc` (2106). -/
structure X2106 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2106)
  cb : CB m i d0 st

/-- Back from `reserve` (2114). -/
structure X2114 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2114)
  cb : CB m i d0 st

/-- A loop's head, at `j` (2122). -/
structure X2122 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2122)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `g_pow`, at `j` (2125). -/
structure X2125 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2125)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `Hints::push` (2138). -/
structure X2138 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2138)
  cb : CB m i d0 st

/-- Back from `col_kappa_sources` (2148). -/
structure X2148 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2148)
  cb : CB m i d0 st

/-- A loop's head, at `j` (2166). -/
structure X2166 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2166)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `grow_one`, at `j` (2192). -/
structure X2192 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2192)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `free` (2218). -/
structure X2218 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2218)
  cb : CB m i d0 st

/-- Back from `group_order` (2224). -/
structure X2224 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2224)
  cb : CB m i d0 st

/-- Back from `free` (2228). -/
structure X2228 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2228)
  cb : CB m i d0 st

/-- Back from `Hints::push` (2234). -/
structure X2234 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2234)
  cb : CB m i d0 st

/-- A loop's head, at `s` (2241). -/
structure X2241 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2241)
  cb : CB m i d0 st
  lt : s < 18446744073709551616

/-- A loop's head, at `s`, `b` (2262). -/
structure X2262 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (b : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2262)
  cb : CB m i d0 st
  lt : s < 18446744073709551616 ∧ b < 18446744073709551616

/-- Back from `grow_one`, at `s`, `b` (2283). -/
structure X2283 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (s : Nat) (b : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2283)
  cb : CB m i d0 st
  lt : s < 18446744073709551616 ∧ b < 18446744073709551616

/-- Back from `group_order` (2311). -/
structure X2311 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2311)
  cb : CB m i d0 st

/-- Back from `free` (2315). -/
structure X2315 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2315)
  cb : CB m i d0 st

/-- Back from `Hints::push` (2321). -/
structure X2321 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2321)
  cb : CB m i d0 st

/-- A loop's head, at `l` (2332). -/
structure X2332 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2332)
  cb : CB m i d0 st
  lt : l < 18446744073709551616

/-- Back from `from_elem` (nodes), at `l` (2373). -/
structure X2373 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2373)
  cb : CB m i d0 st
  lt : l < 18446744073709551616

/-- Back from `from_elem` (active), at `l` (2377). -/
structure X2377 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2377)
  cb : CB m i d0 st
  lt : l < 18446744073709551616

/-- A loop's head, at `l`, `o` (2417). -/
structure X2417 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2417)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `__rust_alloc`, at `l`, `o` (2429). -/
structure X2429 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2429)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `reserve`, at `l`, `o` (2443). -/
structure X2443 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2443)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- A loop's head, at `l`, `o`, `c` (2451). -/
structure X2451 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (c : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2451)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ c < 18446744073709551616

/-- Back from `Hints::push`, at `l`, `o` (2486). -/
structure X2486 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2486)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `__rust_alloc`, at `l`, `o` (2493). -/
structure X2493 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2493)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `__rust_alloc`, at `l`, `o` (2513). -/
structure X2513 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2513)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- A loop's head, at `l`, `o`, `c` (2517). -/
structure X2517 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (c : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2517)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ c < 18446744073709551616

/-- Back from `hash_from_state`, at `l`, `o` (2527). -/
structure X2527 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2527)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `free`, at `l`, `o` (2529). -/
structure X2529 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2529)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `hash_from_state`, at `l`, `o` (2536). -/
structure X2536 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2536)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- A loop's head, at `l`, `o`, `q` (2547). -/
structure X2547 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (q : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2547)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ q < 18446744073709551616

/-- Back from `hash_to_scalars`, at `l`, `o`, `q` (2559). -/
structure X2559 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (q : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2559)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ q < 18446744073709551616

/-- Back from `reserve`, at `l`, `o`, `q` (2562). -/
structure X2562 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (q : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2562)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ q < 18446744073709551616

/-- Back from `hash_from_state`, at `l`, `o`, `q` (2610). -/
structure X2610 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (q : Nat) (st : MachineState)
    : Prop where
  pc : st.pc = Host.addrOf (k + 2610)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616 ∧ q < 18446744073709551616

/-- Back from `Hints::push`, at `l`, `o` (2627). -/
structure X2627 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (o : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2627)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ o < 18446744073709551616

/-- Back from `__rust_alloc`, at `l` (2648). -/
structure X2648 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2648)
  cb : CB m i d0 st
  lt : l < 18446744073709551616

/-- A loop's head, at `l`, `c` (2657). -/
structure X2657 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (c : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2657)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ c < 18446744073709551616

/-- Back from `hash_to_scalars`, at `l`, `c` (2662). -/
structure X2662 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (c : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2662)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ c < 18446744073709551616

/-- Back from `reserve`, at `l`, `c` (2665). -/
structure X2665 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (c : Nat) (st : MachineState) : Prop
    where
  pc : st.pc = Host.addrOf (k + 2665)
  cb : CB m i d0 st
  lt : l < 18446744073709551616 ∧ c < 18446744073709551616

/-- Back from `Hints::push`, at `l` (2691). -/
structure X2691 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2691)
  cb : CB m i d0 st
  lt : l < 18446744073709551616
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 160

/-- Back from `Hints::push`, at `l` (2696). -/
structure X2696 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2696)
  cb : CB m i d0 st
  lt : l < 18446744073709551616
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 160

/-- Back from `free`, at `l` (2700). -/
structure X2700 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (l : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2700)
  cb : CB m i d0 st
  lt : l < 18446744073709551616
  r14 : st.data.regs.get64 .r14 = R m + BitVec.ofNat 64 160

/-- A loop's head, at `j` (2714). -/
structure X2714 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2714)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- Back from `free`, at `j` (2719). -/
structure X2719 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2719)
  cb : CB m i d0 st
  lt : j < 18446744073709551616

/-- A loop's head, at `j` (1969). -/
structure X1969 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1969)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  j3 : j < 3
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 32 * j)
  nr : chRes m i = none
  lo : ∃ pt c m1 d1 m2, GM m i d0 pt st.data.dmem ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 c ∧ LoIn m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem) ∧ TmIn m d1.dmem m2
    ∧ Kept d0 m2.dmem ∧ st.data.regs.get64 .rbx = PushKit.ptrAt d1.dmem (vA m 1232) ∧ st.data.regs.get64 .r12 = word
    d1.dmem (vA m 1248) ∧ (∀ t < 3, j ≤ t → TryMap.LayAt m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
    TryMapLv.LvL m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) ∧ TryMapLv.LAp m2 st.data.dmem (vA m 2256)
    j ∧ MB m c m2 st.data.dmem

/-- Back from `free`, at `j` (1974). -/
structure X1974 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1974)
  cb : CB m i d0 st
  lt : j < 18446744073709551616
  j3 : j < 3
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 32 * j)
  nr : chRes m i = none
  lo : ∃ pt c m1 d1 m2, GM m i d0 pt st.data.dmem ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 c ∧ LoIn m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem) ∧ TmIn m d1.dmem m2
    ∧ Kept d0 m2.dmem ∧ st.data.regs.get64 .rbx = PushKit.ptrAt d1.dmem (vA m 1232) ∧ st.data.regs.get64 .r12 = word
    d1.dmem (vA m 1248) ∧ (∀ t < 3, j < t → TryMap.LayAt m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
    TryMapLv.LvL m2 st.data.dmem (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) ∧ TryMapLv.LAp m2 st.data.dmem (vA m 2256)
    (j + 1) ∧ MB m c m2 st.data.dmem

/-- The layouts freed (1980). -/
structure X1980 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1980)
  cb : CB m i d0 st
  bp : low .W8 (st.data.regs.get64 .rbp) = BitVec.ofNat 8 1
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 2
  nr : chRes m i = none
  lo : ∃ pt c m1 d1 m2, GM m i d0 pt st.data.dmem ∧ CV m d0 pt c st.data.dmem ∧ st.data.regs.get64 .r15 = BitVec.ofNat
    64 c ∧ LoIn m i d0 m1 ∧ LayoutOf.Post m1 d1 ∧ SameOutside d1.dmem st.data.dmem (LoX m d1.dmem) ∧ TmIn m d1.dmem m2
    ∧ Kept d0 m2.dmem ∧ st.data.regs.get64 .rbx = PushKit.ptrAt d1.dmem (vA m 1232) ∧ st.data.regs.get64 .r12 = word
    d1.dmem (vA m 1248) ∧ MB m c m2 st.data.dmem

/-- Back from `Vec<Block>`'s drop (1984). -/
structure X1984 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1984)
  cb : CB m i d0 st

/-- Back from `free` (1988). -/
structure X1988 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1988)
  cb : CB m i d0 st

/-- Back from `Vec<Block>`'s drop (1993). -/
structure X1993 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1993)
  cb : CB m i d0 st

/-- Back from `free` (1997). -/
structure X1997 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1997)
  cb : CB m i d0 st

/-- Back from `Vec<Block>`'s drop (2002). -/
structure X2002 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2002)
  cb : CB m i d0 st

/-- Back from `free` (2006). -/
structure X2006 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2006)
  cb : CB m i d0 st

/-- Back from `free` (2011). -/
structure X2011 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2011)
  cb : CB m i d0 st

/-- Back from `free` (2018). -/
structure X2018 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2018)
  cb : CB m i d0 st

/-- Back from the summary's drop glue (2021). -/
structure X2021 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2021)
  cb : CB m i d0 st

/-- Back from the summary's drop glue (2028). -/
structure X2028 (k : Nat) (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 2028)
  cb : CB m i d0 st

end

end X86.Pilot.NewCall0CCuts
