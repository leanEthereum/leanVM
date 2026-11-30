module

public import X86.Pilot.FvPHModel

/-!
# `leanvm_fv_prove`'s guest: the hints' loop's sub-cuts

A turn of the hints' loop (169 to 169 or 512) in steps:

- `HFill` (169 to 178): `Reader::fill` of eleven words to 1920 (`A178`);
- `HDisp` (178): the pc's checks, the dispatch through `.LJTI79_1`, each arm's checks and `Reader::string`, to the
  push (`P213`), the sizes' loop (`L384`) or the error (`E1084`);
- `HSz` (384): a size read (`fill` of a word, `grow_one`, the store), to the next, the push or the error;
- `HPush` (213): the hint pushed to the last group (`grow_one` if full) or a new group (`malloc`, `grow_one`);
- `HErr` (1084): the error's drops, `Error::Guest`.

What the loop's points share is `HL` (the model read to the record, the header, the two vectors) and `HS` (the blocks
the error path frees and the blocks not yet in the vectors (`F`): owned, distinct and apart). `hintOk'` composes the
steps into `GHintOk`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn X86.Pilot.FvPCuts
open X86.Code.F.Leanvm_fv_prove (code)

@[expose] public section

section
variable [AllocModel]

/-- **An owned block**: nonnull, live, data memory, not wrapping, apart from the registry, nonempty, not data
memory at the entry. -/
def OwnF (m : MachineData) (d : DataMem) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live d b.1 = some b.2 ∧ Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧ b.2 ≠ 0 ∧
    ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none

/-- The blocks the error path frees, in its order: the hint groups' (`Drop_4`), the groups' buffer, the
instructions' buffer. -/
def hbl (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  Drop4.blks d (word d (fa m 6392)) (word d (fa m 6400)).toNat ++ bufB d (fa m 6384) ++ bufB d (fa m 480)

/-- **The loop's blocks**: those of `hbl` and `F`, owned, distinct and apart. -/
structure HS (m : MachineData) (d : DataMem) (F : List (BitVec 64 × Nat)) : Prop where
  own : ∀ b ∈ hbl m d ++ F, OwnF m d b
  dist : (hbl m d ++ F).Pairwise FvPPg.DistR

/-- A vector's block by its capacity and pointer, as `Drop_4` frees it. -/
def vb (d : DataMem) (cap ptr : BitVec 64) : List (BitVec 64 × Nat) := if cap = 0 then [] else [(ptr, szOf d ptr)]

/-- **What the loop's points share**, at record `j`: the model read to it (the header `hd`, the instructions `ops`,
the last pc `l`, the groups `hs`, the bytes left `rest`), the header's words, the two vectors. -/
structure HL (m : MachineData) (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat)
    (hs : List (Nat × List HintV)) (rest : List UInt8) (d : DataMem) : Prop where
  run : (hintsPre j).run (guestOf m) = some ((hd, ops, l, hs), rest)
  lt : j < hd.getD 2 0
  hd : HdAt m d hd
  ops : OpsAt d (fa m 480) ops
  hints : HintsAt d (fa m 6384) hs

/-- The record's eleven words. -/
def hW (g : List UInt8) : List Nat := (chunks 4 11 (g.take (4 * 11))).map Nat.ofBytes

/-- A register's low half. -/
def lo32 (x : BitVec 64) : Nat := x.toNat % 2 ^ 32

/-- The `RHint`'s vector, as the push stores it: its capacity and pointer in the registers its tag's offset is
stored from (`Drop4.cls`; none: capacity 0). -/
def VR (d : MachineData) (t : Nat) (cap ptr : BitVec 64) : Prop :=
  match Drop4.cls t with
  | none => cap = 0
  | some 16 => cap.toNat = lo32 (reg d .r9) + 2 ^ 32 * lo32 (reg d .r11) ∧ ptr = reg d .rbx
  | some _ => cap.toNat = lo32 (reg d .r10) + 2 ^ 32 * lo32 (reg d .r13) ∧
      ptr.toNat = lo32 (reg d .r9) + 2 ^ 32 * lo32 (reg d .r11)

/-- **The record the push stores**: its ten `u32`s as the store writes them, the tag `t`, the frame's `u32`s at 64
and 72 in `dm`, the registers of `d`. -/
def rvOf (m : MachineData) (dm : DataMem) (d : MachineData) (t : Nat) : List Nat :=
  [t, (wordN dm (fa m 64) 4).toNat % 2 ^ 32, lo32 (reg d .r10), lo32 (reg d .r13), lo32 (reg d .r9),
    lo32 (reg d .r11), lo32 (reg d .rbx), (reg d .rbx).toNat / 2 ^ 32, lo32 (reg d .r8),
    (wordN dm (fa m 72) 4).toNat % 2 ^ 32]

section
variable [XHost] (k K : Nat) (m : MachineData)

/-- **Back from `Reader::fill` at 178**, at record `j`: AL whether 44 bytes were left, if so the record's bytes at
1920 and the reader past them; RBX the last pc, R12 `j`, R15 the reader. -/
structure A178 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 178)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  hs : HS m st.data.dmem []
  p24 : word st.data.dmem (fa m 24) = word st.data.dmem (fa m 6392)
  rbx : reg st.data .rbx = BitVec.ofNat 64 l
  r12 : reg st.data .r12 = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = fa m 10608
  al : low .W8 (reg st.data .rax) = if 11 ≤ rest.length / 4 then 1 else 0
  out : 44 ≤ rest.length → ∀ i < 11, ∀ t < 4,
    st.data.dmem.get? (fa m 1920 + BitVec.ofNat 64 (4 * i + t)) = some (rest.getD (4 * i + t) 0)
  rd : 44 ≤ rest.length → RdAt m st.data.dmem (rest.drop 44)

/-- **The push** at 213: the record read (`hStep`: the pc `pc`, the hint `h`), the reader past it; EDI the pc; the
record's index at 56 and the tag at 96 (`u32`s); the hint's vector's capacity and pointer (`VR`), its block owned
(`HS` with it pending); the record it stores means `h` (`RecOk`). -/
structure P213 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (st : MachineState) : Prop where
  pc' : st.pc = Host.addrOf (k + 213)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  step : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, pushHint hs pc h), rest2)
  rd : RdAt m st.data.dmem rest2
  p24 : word st.data.dmem (fa m 24) = word st.data.dmem (fa m 6392)
  edi : lo32 (reg st.data .rdi) = pc
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  s96 : wordN st.data.dmem (fa m 96) 4 = BitVec.ofNat 64 (h.w.getD 0 0)
  t16 : h.w.getD 0 0 < 16
  vec : ∃ cap ptr, VR st.data (h.w.getD 0 0) cap ptr ∧ HS m st.data.dmem (vb st.data.dmem cap ptr)
  rcd : RecOk st.data.dmem (rvOf m st.data.dmem st.data (h.w.getD 0 0)) h

/-- A size: one word. -/
def szR : Rd Nat := do return (← wordsR 1).getD 0 0

/-- **The sizes' loop** at 384, `k` sizes `sz` read of the record `w`'s count (word 4), the reader at `rk`: the
sizes' vector at 1920 (`u32`s, the dangling 4 with no buffer), its pointer in R14, R8 the count, RBX `k`; the
record's words 2 and 3 and the pc at 64, 16 and 80, the index and the tag at 56 and 96. -/
structure L384 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (kk : Nat) (sz : List Nat) (rk : List UInt8) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 384)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  len : 44 ≤ rest.length
  chk : ¬((hW rest).getD 0 0 < l ∨ hd.getD 1 0 ≤ (hW rest).getD 0 0)
  tag : (hW rest).getD 1 0 = 4
  ok : hintOk ((hW rest).drop 1) = true
  klt : kk < (hW rest).getD 4 0
  loop : (loopR szR kk []).run (rest.drop 44) = some (sz, rk)
  rd : RdAt m st.data.dmem rk
  r8 : reg st.data .r8 = BitVec.ofNat 64 ((hW rest).getD 4 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 kk
  r14 : reg st.data .r14 = word st.data.dmem (fa m 1928)
  r15 : reg st.data .r15 = fa m 10608
  s16 : wordN st.data.dmem (fa m 16) 4 = BitVec.ofNat 64 ((hW rest).getD 3 0)
  s64 : wordN st.data.dmem (fa m 64) 4 = BitVec.ofNat 64 ((hW rest).getD 2 0)
  s80 : wordN st.data.dmem (fa m 80) 4 = BitVec.ofNat 64 ((hW rest).getD 0 0)
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  s96 : wordN st.data.dmem (fa m 96) 4 = 4#64
  vec : VecAt st.data.dmem (fa m 1920) 4
  vlen : lenAt st.data.dmem (fa m 1920) = kk
  v4 : capAt st.data.dmem (fa m 1920) = 0 → ptrAt st.data.dmem (fa m 1920) = 4#64
  szs : ∀ i < kk, wordN st.data.dmem (ptrAt st.data.dmem (fa m 1920) + BitVec.ofNat 64 (4 * i)) 4 =
    BitVec.ofNat 64 (sz.getD i 0)
  hs : HS m st.data.dmem (bufB st.data.dmem (fa m 1920))

/-- **The error** at 1084: the drops of the hints' vector and the instructions' pending, no program. -/
structure E1084 (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1084)
  bd : Body K m st
  own : Own K m st.data (hintDrops m st.data.dmem)
  none : compiledOf (guestOf m) = none

end

/-! ## The steps -/

section
variable [XHost] (M : Ms) (k K Kn Kc : Nat)

/-- **The record read** (169 to 178). -/
def HFill : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 169 (IHint K m j) st →
  Eventually stepX (fun st' => ∃ hd ops l hs rest, A178 k K m j hd ops l hs rest st') st

/-- **The dispatch** (178): to the push, the sizes' loop or the error. -/
def HDisp : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest st, A178 k K m j hd ops l hs rest st →
  Eventually stepX (fun st' => (∃ pc h rest2, P213 k K m j hd ops l hs rest pc h rest2 st') ∨
    (∃ sz rk, L384 k K m j hd ops l hs rest 0 sz rk st') ∨ E1084 k K m st') st

/-- **A size** (384). -/
def HSz : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest kk sz rk st,
  L384 k K m j hd ops l hs rest kk sz rk st →
  Eventually stepX (fun st' => (∃ sz' rk', L384 k K m j hd ops l hs rest (kk + 1) sz' rk' st') ∨
    (∃ pc h rest2, P213 k K m j hd ops l hs rest pc h rest2 st') ∨ E1084 k K m st') st

/-- **The push** (213). -/
def HPush : Prop := Step M k K Kn Kc fun m => ∀ j hd ops l hs rest pc h rest2 st,
  P213 k K m j hd ops l hs rest pc h rest2 st →
  Eventually stepX (fun st' => At k K m 169 (IHint K m (j + 1)) st' ∨ At k K m 512 (IHd K m) st') st

/-- **The error** (1084). -/
def HErr : Prop := Step M k K Kn Kc fun m => ∀ st, E1084 k K m st → Eventually stepX (Err' M k K m .guest) st

/-- **A hint record's steps.** -/
structure HSteps : Prop where
  fill : HFill M k K Kn Kc
  disp : HDisp M k K Kn Kc
  sz : HSz M k K Kn Kc
  push : HPush M k K Kn Kc
  err : HErr M k K Kn Kc

variable {M k K Kn Kc}

/-- **`GHintOk` from a record's steps.** -/
theorem hintOk' (hs : HSteps M k K Kn Kc) : GHintOk M k K Kn Kc := by
  intro hp hc m hpre j st hA
  refine Eventually.bind (hs.fill hp hc m hpre j st hA) fun st1 ⟨hd, ops, l, hh, rest, h1⟩ => ?_
  have push : ∀ {st'}, (∃ pc h rest2, P213 k K m j hd ops l hh rest pc h rest2 st') →
      Eventually stepX (fun st' => At k K m 169 (IHint K m (j + 1)) st' ∨ At k K m 512 (IHd K m) st' ∨
        Err' M k K m .guest st') st' := fun ⟨pc, h, rest2, hP⟩ =>
    Eventually.mono (hs.push hp hc m hpre j hd ops l hh rest pc h rest2 _ hP) fun _ h' =>
      h'.elim .inl fun h' => .inr (.inl h')
  have err : ∀ {st'}, E1084 k K m st' →
      Eventually stepX (fun st' => At k K m 169 (IHint K m (j + 1)) st' ∨ At k K m 512 (IHd K m) st' ∨
        Err' M k K m .guest st') st' := fun hE =>
    Eventually.mono (hs.err hp hc m hpre _ hE) fun _ h' => .inr (.inr h')
  refine Eventually.bind (hs.disp hp hc m hpre j hd ops l hh rest st1 h1) fun st2 h2 => ?_
  rcases h2 with h2 | ⟨sz, rk, h2⟩ | h2
  · exact push h2
  · refine Eventually.bind (loopTo
      (C := fun kk st => ∃ sz rk, L384 k K m j hd ops l hh rest kk sz rk st)
      (Q := fun st => (∃ pc h rest2, P213 k K m j hd ops l hh rest pc h rest2 st) ∨ E1084 k K m st)
      ((hW rest).getD 4 0) (fun _ _ ⟨_, _, h⟩ => Nat.le_of_lt h.klt)
      (fun kk st ⟨sz, rk, h⟩ => Eventually.mono (hs.sz hp hc m hpre j hd ops l hh rest kk sz rk st h)
        fun _ h' => h'.elim .inl .inr) ⟨sz, rk, h2⟩) fun _ h3 => ?_
    rcases h3 with h3 | h3
    · exact push h3
    · exact err h3
  · exact err h2

end

end

end

end X86.Pilot.FvPH
