module

public import X86.Pilot.DRdTurn2

/-!
# `round`: the interface after the loop (cuts, steps, composition)

After `absorb(g1)` (`A124`, `DRdTurn`) the function runs straight, cut after each call:

- `A129`: `absorb(g_inf)` returned; `A139`: `keccak_f` returned (the sample's permutation);
- `A154`: `messages.reserve(2)` returned, the state sampled (`smp m`); `A167`: `reserve(0)` returned, the messages
  pushed; `A173`: `challenges`' `grow_one` returned (when full); `A191`: `fold(u)` returned, the challenge pushed;
- `A196`: `free(u)` returned; `A209`: `fold(m)` returned, `u`'s new header stored; `A213`: `free(m)` returned.

From `A154` on, the blocks are a layout (`Lay`, `DRdKit`): each vector's current block, then the folded tables' new
blocks, the old ones until freed. `UT R`: the ranges `R` (headers and blocks not yet replaced) as at the entry. Each
step is a `Prop` (`S124` to `S213`); `spec_of_steps` composes them with `toA124` into the contract.
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Code.F.Deferred_round (code)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The state after both observations. -/
def fs2 (m : MachineData) : Fs := obs (obs (fsOf m.dmem (selfOf m)) (msg m).1) (msg m).2

/-- The ranges `R` as at the entry. -/
def UT (m : MachineData) (d : DataMem) (R : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ R, ∀ i < r.2, d.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i)

/-- The message words in R15, RBX, R14, R12. -/
structure MsgR (m d : MachineData) : Prop where
  r15 : reg d .r15 = ADModel.lo (msg m).1
  rbx : reg d .rbx = ADModel.hi (msg m).1
  r14 : reg d .r14 = ADModel.lo (msg m).2
  r12 : reg d .r12 = ADModel.hi (msg m).2

/-- After `absorb(g_inf)`, at 129. -/
structure A129 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 129)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  p1 : P1 K m st.data.dmem
  r13 : reg st.data .r13 = selfOf m
  msgr : MsgR m st.data
  fs : fsOf st.data.dmem (selfOf m) = fs2 m
  g0 : word st.data.dmem (selfOf m) = 0

/-- After `keccak_f`, at 139: the state's lanes permuted, its tag word zero, its count kept. -/
structure A139 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 139)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  p1 : P1 K m st.data.dmem
  rbp : reg st.data .rbp = selfOf m
  msgr : MsgR m st.data
  lanes : ∀ j < 25, word st.data.dmem (selfOf m + BitVec.ofNat 64 (24 + 8 * j)) =
    (X86.Model.Keccak.lane (X86.Model.Keccak.keccakF1600 (fs2 m).state) j).toBitVec
  g0 : word st.data.dmem (selfOf m) = 0

/-- What every cut of the second phase keeps: the frame, the bytes outside `Dty`, the layout `ps`, the sampled state,
the challenge's words (R13 and the frame's 24). -/
structure H2 (K : Nat) (m : MachineData) (ps : List (BitVec 64 × Nat)) (d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  cf : CallFrameOut m (B m) (ws m) (InAny (blks m)) d
  dty : SameOutside m.dmem d.dmem (Dty K m)
  lay : Lay K m d.dmem ps
  fs : fsOf d.dmem (selfOf m) = (smp m).1
  r13 : reg d .r13 = ADModel.lo (smp m).2
  cw : word d.dmem (B m + BitVec.ofNat 64 24) = ADModel.hi (smp m).2
  g0 : word d.dmem (selfOf m) = 0

/-- A vector `v` grown to hold `n` more elements: its old elements, its length. -/
structure Grown (m : MachineData) (d : DataMem) (v : BitVec 64) (n : Nat) : Prop where
  vec : VecAt d v 16
  len : lenAt d v = lenAt m.dmem v
  room : lenAt d v + n ≤ capAt d v
  els : elV d (ptrAt d v) (lenAt d v) = vecV m.dmem v

/-- The messages pushed. -/
def MsDone (m : MachineData) (d : DataMem) : Prop :=
  VecAt d (msOf m) 16 ∧ vecV d (msOf m) = vecV m.dmem (msOf m) ++ [(msg m).1, (msg m).2]

/-- The challenge pushed. -/
def CsDone (m : MachineData) (d : DataMem) : Prop :=
  VecAt d (csOf m) 16 ∧ vecV d (csOf m) = vecV m.dmem (csOf m) ++ [(smp m).2]

/-- `fold(v)`'s result in the frame's 80: `n / 2` elements of capacity `n / 2`, `foldT` of the entry's, the block apart
from the registry. -/
def OutAt (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop :=
  word d (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (lenAt m.dmem v / 2) ∧
    word d (B m + BitVec.ofNat 64 96) = BitVec.ofNat 64 (lenAt m.dmem v / 2) ∧
    word d (B m + BitVec.ofNat 64 88) ≠ 0 ∧
    elV d (word d (B m + BitVec.ofNat 64 88)) (lenAt m.dmem v / 2) = foldT gS (vecV m.dmem v) (smp m).2 ∧
    Apart (word d (B m + BitVec.ofNat 64 88)) (lenAt m.dmem v / 2 * 16) base size

/-- `fold(v)`'s block. -/
def outB (m : MachineData) (d : DataMem) (v : BitVec 64) : BitVec 64 × Nat :=
  (word d (B m + BitVec.ofNat 64 88), lenAt m.dmem v / 2 * 16)

/-- A folded table stored at `v`. -/
def FDone (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop :=
  VecAt d v 16 ∧ vecV d v = foldT gS (vecV m.dmem v) (smp m).2

/-- After `messages.reserve(2)`, at 154. -/
structure A154 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 154)
  h2 : H2 K m [blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
    blkR st.data.dmem (msOf m) 16] st.data
  rbp : reg st.data .rbp = msOf m
  msgr : MsgR m st.data
  ms : Grown m st.data.dmem (msOf m) 2
  ut : UT m st.data.dmem [(csOf m, 24), (uOf m, 24), (mOf m, 24), blkR m.dmem (csOf m) 16,
    blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]

/-- After `reserve(0)`, at 167. -/
structure A167 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 167)
  h2 : H2 K m [blkR m.dmem (csOf m) 16, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
    blkR st.data.dmem (msOf m) 16] st.data
  ms : MsDone m st.data.dmem
  ut : UT m st.data.dmem [(csOf m, 24), (uOf m, 24), (mOf m, 24), blkR m.dmem (csOf m) 16,
    blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]

/-- After `challenges`' `grow_one`, at 173. -/
structure A173 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 173)
  h2 : H2 K m [blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16,
    blkR st.data.dmem (csOf m) 16] st.data
  r14 : reg st.data .r14 = csOf m
  rbx : reg st.data .rbx = word m.dmem (csOf m + BitVec.ofNat 64 16)
  ms : MsDone m st.data.dmem
  cs : Grown m st.data.dmem (csOf m) 1
  ut : UT m st.data.dmem [(uOf m, 24), (mOf m, 24), blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]

/-- After `fold(u)`, at 191. -/
structure A191 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 191)
  h2 : H2 K m [blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16,
    blkR st.data.dmem (csOf m) 16, outB m st.data.dmem (uOf m)] st.data
  r15 : reg st.data .r15 = uOf m
  rbx : reg st.data .rbx = ptrAt m.dmem (uOf m)
  r12 : reg st.data .r12 = ADModel.hi (smp m).2
  ms : MsDone m st.data.dmem
  cs : CsDone m st.data.dmem
  out : OutAt m st.data.dmem (uOf m)
  ut : UT m st.data.dmem [(uOf m, 24), (mOf m, 24), blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16]

/-- After `free(u)`, at 196. -/
structure A196 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 196)
  h2 : H2 K m [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
    outB m st.data.dmem (uOf m)] st.data
  r15 : reg st.data .r15 = uOf m
  r14 : reg st.data .r14 = mOf m
  r12 : reg st.data .r12 = ADModel.hi (smp m).2
  ms : MsDone m st.data.dmem
  cs : CsDone m st.data.dmem
  out : OutAt m st.data.dmem (uOf m)
  ut : UT m st.data.dmem [(uOf m, 24), (mOf m, 24), blkR m.dmem (mOf m) 16]

/-- After `fold(m)`, at 209. -/
structure A209 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 209)
  h2 : H2 K m [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
    blkR st.data.dmem (uOf m) 16, outB m st.data.dmem (mOf m)] st.data
  r14 : reg st.data .r14 = mOf m
  rbx : reg st.data .rbx = ptrAt m.dmem (mOf m)
  ms : MsDone m st.data.dmem
  cs : CsDone m st.data.dmem
  u : FDone m st.data.dmem (uOf m)
  out : OutAt m st.data.dmem (mOf m)
  ut : UT m st.data.dmem [(mOf m, 24), blkR m.dmem (mOf m) 16]

/-- After `free(m)`, at 213. -/
structure A213 (k K : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 213)
  h2 : H2 K m [blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16, blkR st.data.dmem (uOf m) 16,
    outB m st.data.dmem (mOf m)] st.data
  r14 : reg st.data .r14 = mOf m
  ms : MsDone m st.data.dmem
  cs : CsDone m st.data.dmem
  u : FDone m st.data.dmem (uOf m)
  out : OutAt m st.data.dmem (mOf m)
  ut : UT m st.data.dmem [(mOf m, 24)]

/-- The return. -/
def Ret (K : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post K m st.data

/-! ## The steps -/

/-- Each step from a placement at `k`. -/
def S124 (k K : Nat) : Prop := ∀ m st, Pre K m → A124 k K m st → Eventually stepX (A129 k K m) st
def S129 (k K : Nat) : Prop := ∀ m st, Pre K m → A129 k K m st → Eventually stepX (A139 k K m) st
def S139 (k K : Nat) : Prop := ∀ m st, Pre K m → A139 k K m st → Eventually stepX (A154 k K m) st
def S154 (k K : Nat) : Prop := ∀ m st, Pre K m → A154 k K m st → Eventually stepX (A167 k K m) st
def S167 (k K : Nat) : Prop := ∀ m st, Pre K m → A167 k K m st →
  Eventually stepX (fun s => A173 k K m s ∨ A191 k K m s) st
def S173 (k K : Nat) : Prop := ∀ m st, Pre K m → A173 k K m st → Eventually stepX (A191 k K m) st
def S191 (k K : Nat) : Prop := ∀ m st, Pre K m → A191 k K m st → Eventually stepX (A196 k K m) st
def S196 (k K : Nat) : Prop := ∀ m st, Pre K m → A196 k K m st → Eventually stepX (A209 k K m) st
def S209 (k K : Nat) : Prop := ∀ m st, Pre K m → A209 k K m st → Eventually stepX (A213 k K m) st
def S213 (k K : Nat) : Prop := ∀ m st, Pre K m → A213 k K m st → Eventually stepX (Ret K m) st

/-- All the steps after the loop. -/
structure Steps (k K : Nat) : Prop where
  s124 : S124 k K
  s129 : S129 k K
  s139 : S139 k K
  s154 : S154 k K
  s167 : S167 k K
  s173 : S173 k K
  s191 : S191 k K
  s196 : S196 k K
  s209 : S209 k K
  s213 : S213 k K

/-- **The contract from the steps.** -/
theorem spec_of_steps {k K : Nat} (hp : Placed code k) (hcl : Calls) (hs : Steps k K) :
    Spec (Host.addrOf k) (Pre K) (Post K) := by
  intro m hpre
  refine eventually_trans _ _ _ _ (toA124 hp hcl hpre) fun s1 h1 => ?_
  refine eventually_trans _ _ _ _ (hs.s124 m s1 hpre h1) fun s2 h2 => ?_
  refine eventually_trans _ _ _ _ (hs.s129 m s2 hpre h2) fun s3 h3 => ?_
  refine eventually_trans _ _ _ _ (hs.s139 m s3 hpre h3) fun s4 h4 => ?_
  refine eventually_trans _ _ _ _ (hs.s154 m s4 hpre h4) fun s5 h5 => ?_
  refine eventually_trans _ _ _ _ (hs.s167 m s5 hpre h5) fun s6 h6 => ?_
  have h7 : Eventually stepX (A191 k K m) s6 := by
    rcases h6 with h6 | h6
    · exact hs.s173 m s6 hpre h6
    · exact .done _ h6
  refine eventually_trans _ _ _ _ h7 fun s7 h7 => ?_
  refine eventually_trans _ _ _ _ (hs.s191 m s7 hpre h7) fun s8 h8 => ?_
  refine eventually_trans _ _ _ _ (hs.s196 m s8 hpre h8) fun s9 h9 => ?_
  refine eventually_trans _ _ _ _ (hs.s209 m s9 hpre h9) fun s10 h10 => ?_
  exact hs.s213 m s10 hpre h10

end

end

end X86.Pilot.DRd
