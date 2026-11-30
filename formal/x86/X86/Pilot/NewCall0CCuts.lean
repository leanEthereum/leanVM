module

public import X86.Pilot.NewCall0CModel
public import X86.Pilot.NewCall0CLoImg

/-!
# `New_call`: a child slot's precondition and what every cut keeps

`PC`: what a child slot needs of the inputs, for every child: `i` below `public_inputs.len()` and `children.len()`
(the bounds checks' `ud2`s), the inputs it reads (`public_inputs[i]`, `children[i]`, the guest, `kbc`, the proof's
stream scalars and Merkle openings: header, paths, leaves, siblings; Keccak-f's tables, the size computation's `fL`,
`swL`, the bus's `pbL`, the tables' widths `twL`, `derive_config`'s `WHIR_QUERIES` table (nonnull) and its query
counts' slices) data memory, not wrapping, apart from the stack window, the registry and the outputs (`RC`), the
stream's scalars and the openings' headers apart from the proof record, the openings' paths and the query counts'
slices apart from the stack and the registry even when empty (`RCS`), an opening's empty paths vector dangling at 8
or at a data byte (a block with capacity); `layout_of`'s read-only objects (`RC`, pairwise apart) and its static
flushes as the image holds them (`LoFl`); the loaded image apart from those; `group_order`'s assertion (each group one
run) at the child's layout. `CB`: what every cut keeps, as `NewCall0XCuts.XB` for a child.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0CModel

@[expose] public section

variable [AllocModel]

/-- A range a child slot reads: data memory, not wrapping, and when nonempty apart from the stack window, the
registry and the outputs. -/
structure RC (m : MachineData) (a : BitVec 64) (n : Nat) : Prop where
  M : Mapped m.dmem a n
  N : NoWrap a n
  K : 0 < n → Apart a n (Z m) (stack + KS + 8)
  G : 0 < n → Apart a n base size
  O : 0 < n → Apart a n (outE m (sOf m)) (48 * (eOf m - sOf m))

/-- `RC` apart from the stack window and the registry even when empty (`replay_whir`'s read-only ranges). -/
structure RCS (m : MachineData) (a : BitVec 64) (n : Nat) : Prop extends RC m a n where
  K0 : Apart a n (Z m) (stack + KS + 8)
  G0 : Apart a n base size

/-- `group_order`'s assertion: as many runs as groups. -/
def GrpOk (ms : List ((BitVec 64 × BitVec 64) × Bool)) : Prop :=
  let gs := (List.range ms.length).map fun j => ((ms.take (j + 1)).filter (·.2)).length - 1
  let el : Nat → GrpOrd.El := fun j =>
    ((ms.getD j ((0, 0), false)).1.1, (ms.getD j ((0, 0), false)).1.2, BitVec.ofNat 64 (gs.getD j 0))
  (GrpOrd.runs (GrpOrd.srt el ms.length) ms.length).length = (ms.filter (·.2)).length

/-- `sizes`' floors (the heights' lower bounds) and the stack's words per row, the tables the replay's size
computation reads. -/
def fL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.127"
def swL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.128"
/-- The bus's push blocks per row, `replay_bus`' row count's table. -/
def pbL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.13"
/-- The tables' widths, the replay's columns per table. -/
def twL : Label := ".Lanon.3825c34f5a8ce124acc549245dc313b3.9"

variable [XHost]

/-- **What a child slot needs of the inputs**, for each child `i`. -/
structure PC (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  imgA : ImgApart [(outE m (sOf m), 48 * (eOf m - sOf m)), (base, size), (Z m, stack + KS + 8)]
  imgS : X86.Code.image.All fun l ds _ => ∀ j < usizes ds,
    ¬InAny [(outE m (sOf m), 48 * (eOf m - sOf m)), (base, size), (Z m, stack + KS + 8)]
      ((Labels.label l).toBitVec + BitVec.ofNat 64 j)
  piH : RC m (cw m 8) 24
  piLt : ∀ i < nC m, i < lenAt m.dmem (cw m 8)
  piE : ∀ i < nC m, RC m (piA m i) 32
  chLt : ∀ i < nC m, i < (cw m 24).toNat
  chE : ∀ i < nC m, RC m (chA m i) 160
  gE : RC m (gA m) 160
  kE : RC m (cw m 40) 8
  sE : ∀ i < nC m, ∀ j < (cIn m i).z.L, RC m (SkipScalars.elemAt (cIn m i).z.b j) 16
  sP : ∀ i < nC m, ∀ j < (cIn m i).z.L, Apart (SkipScalars.elemAt (cIn m i).z.b j) 16 (prA m i) 48
  rc : RC m (KeccakF.tbl KeccakF.rcL) 192
  rcLo : (KeccakF.tbl KeccakF.rcL).toNat < 2 ^ 32
  rho : RC m (KeccakF.tbl KeccakF.rhoL) 100
  pi : RC m (KeccakF.tbl KeccakF.piL) 200
  rhoPi : Apart (KeccakF.tbl KeccakF.rhoL) 100 (KeccakF.tbl KeccakF.piL) 200
  fl : RC m (KeccakF.tbl fL) 48
  sw : RC m (KeccakF.tbl swL) 48
  pb : RC m (KeccakF.tbl pbL) 48
  tw : RC m (KeccakF.tbl twL) 48
  oH : ∀ i < nC m, ∀ l < oc (cIn m i), RC m (ob (cIn m i) + BitVec.ofNat 64 (24 * l)) 24
  oP : ∀ i < nC m, ∀ l < oc (cIn m i), ∀ j < pl (cIn m i) l, RC m (pA (cIn m i) l j) 56 ∧
    RC m (word m.dmem (pA (cIn m i) l j + BitVec.ofNat 64 8))
      (8 * (word m.dmem (pA (cIn m i) l j + BitVec.ofNat 64 16)).toNat) ∧
    RC m (word m.dmem (pA (cIn m i) l j + BitVec.ofNat 64 32)) (32 * nSib (cIn m i) l j)
  oHP : ∀ i < nC m, ∀ l < oc (cIn m i), Apart (ob (cIn m i) + BitVec.ofNat 64 (24 * l)) 24 (prA m i) 48
  oPP : ∀ i < nC m, ∀ l < oc (cIn m i), RCS m (pp (cIn m i) l) (56 * pl (cIn m i) l)
  oPE : ∀ i < nC m, ∀ l < oc (cIn m i), pl (cIn m i) l = 0 →
    pp (cIn m i) l = 8 ∨ Mapped m.dmem (pp (cIn m i) l) 1
  wt : RC m WdcModel.T 960
  wt0 : WdcModel.T ≠ 0
  wq : ∀ t < 60, RCS m (word m.dmem (WdcModel.T + BitVec.ofNat 64 (16 * t)))
    (8 * (word m.dmem (WdcModel.T + BitVec.ofNat 64 (16 * t + 8))).toNat)
  lo : ∀ o, LayoutOf.Ob.ok o → RC m (LayoutOf.oAt o).1 (LayoutOf.oAt o).2
  bin : X86.Code.image.AtBinary
  loF : LoFl
  grp : ∀ i < nC m, ∀ sm, rpl (cIn m i) (s0 m i) = some sm →
    GrpOk (colMs (kbcOf m) (LayoutOf.placements (ksL (kbcOf m) sm))) ∧
      GrpOk (blockMs (sidesL m.dmem (kbcOf m) sm))

/-- RSP in the body. -/
def SP (m : MachineData) : BitVec 64 := R m + BitVec.ofNat 64 16

/-- **What every cut keeps**: the child's index at frame 1176, RSP the frame's base, the caller's frame words, the
frame's constants, and relative to the head's memory `d0` the frame `AtJ` asks for. -/
structure CB (m : MachineData) (i : Nat) (d0 : DataMem) (st : MachineState) : Prop where
  rng : i < nC m
  rsp : rspOf st.data = SP m
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  c1176 : fwd m st.data.dmem 1176 = BitVec.ofNat 64 i
  fr : SameOutside d0 st.data.dmem
    (fun q => InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
  kp : Kept d0 st.data.dmem
  lv : ∀ q, (d0.get? q).isSome → live st.data.dmem q = live d0 q
  k0 : Kept m.dmem d0

end

end X86.Pilot.NewCall0CCuts
