module

public import X86.Pilot.SOCModel
public import X86.Cfg.Tac2Kit

/-!
# `stack_open::commit`: the cuts, one step per call, the contract from the steps

The body by its calls: `commit_words` (back at 35, the `ProverData` at frame 96), `hash_to_scalars` (48, the root's
words at frame 64), `add_scalars` (52), `grind(15)` (55), `sample_vec(log_n)` (60, the point at frame 40), `eq_sums`
(70, the sums at frame 64), `add_scalar` (77), the sums' `free` (81), the result written at the return. Frame offsets
are from `B m` (`R 224 m`), 24 below RSP in the body. Every cut keeps `Body`; each records the transcript's run so far
from the entry's prover state `s0 m`.
-/

namespace X86.Pilot.SOCCuts

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.SOCModel X86.Cfg
open X86.Pilot.StackOpenDefs (psOf PsBytes vecE at' PSOk)
open X86.Pilot.LeafBalanceModel (eqSumsV)
open X86.Pilot.StackOpenHead (MkBytes)

@[expose] public section

/-- The frame's base: 24 below the body's RSP. -/
def B (m : MachineData) : BitVec 64 := R 224 m

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(176, reg m .rbx), (184, reg m .r12), (192, reg m .r13), (200, reg m .r14), (208, reg m .r15), (216, reg m .rbp),
    (224, word m.dmem (rspOf m))]

/-- The entry's prover state, the root, the transcript's programs. -/
def s0 (m : MachineData) : PS := psOf m.dmem (psA m)
def rootM (m : MachineData) : Hash := rootOf (argsOf m)
def sendRoot (m : MachineData) : Mv Unit := Mv.sendAll (hashToScalars (rootM m))
def sumOf (m : MachineData) (z : List V) : V := (eqSumsV z [stackOf m]).headD 0

section
variable [XHostV] [AllocModel]

/-- A vector of `16`-byte elements at `v`, its block new since the entry. -/
structure NewV (m : MachineData) (d : DataMem) (v : BitVec 64) : Prop where
  vec : VecAt d v 16
  fresh : FreshO m d (ptrAt d v) (blkAt d v 16)

/-- **What every cut after `commit_words` keeps**: the caller's words and what is still data memory, what is
written, the registry's entries of the entry's data, the image, the registers of the arguments, the stack's pointer at
frame 32, the `ProverData` at frame 96, the prover state's vectors (the stream's block the entry's or fresh, the hints
as at the entry, the stream at most four longer), the stream's block apart from the `ProverData`'s blocks. -/
structure Body (K : Nat) (m : MachineData) (st : MachineState) : Prop where
  cf : CallFrameOut m (B m) (ws m) (PsBlk m) st.data
  fr : SameOutside m.dmem st.data.dmem (Wr K m)
  lv : ∀ q, (m.dmem.get? q).isSome → ¬PsBlk m q → live st.data.dmem q = live m.dmem q
  img : X86.Code.ImageLoaded st.data
  r12 : reg st.data .r12 = psA m
  r14 : reg st.data .r14 = reg m .r8
  r15 : reg st.data .r15 = outP m
  rbx : reg st.data .rbx = reg m .r9
  w32 : word st.data.dmem (at' (B m) 32) = stP m
  pd : PDAt (argsOf m) m.dmem st.data.dmem (at' (B m) 96)
  psOk : PSOk st.data.dmem (psA m)
  sOld : ∀ q, InRange (ptrAt st.data.dmem (strV m)) (blkAt st.data.dmem (strV m) 16) q →
    PsBlk m q ∨ m.dmem.get? q = none
  mkE : ∀ q, MkBytes m.dmem (psA m) q → st.data.dmem.get? q = m.dmem.get? q
  len : lenAt st.data.dmem (strV m) ≤ lenAt m.dmem (strV m) + 4
  sPD : ∀ q, InRange (ptrAt st.data.dmem (strV m)) (blkAt st.data.dmem (strV m) 16) q →
    ¬PDB (argsOf m) st.data.dmem (at' (B m) 96) q

/-- **Cut 35**, back from `commit_words`: the prover state's bytes as at the entry. -/
structure A35 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 35)
  rsp : rspOf st.data = at' (B m) 8
  bd : Body K m st
  r13 : reg st.data .r13 = reg m .rcx
  psE : ∀ q, PsBytes m.dmem (psA m) q → st.data.dmem.get? q = m.dmem.get? q
  rbp : reg st.data .rbp = at' (B m) 96
  rg : RegInv st.data.dmem

/-- **Cut 48**, back from `hash_to_scalars`: the root's words at frame 64. -/
structure A48 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 48)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = reg m .rcx
  psE : ∀ q, PsBytes m.dmem (psA m) q → st.data.dmem.get? q = m.dmem.get? q
  rt : ∀ t < 4, word st.data.dmem (at' (B m) (64 + 8 * t)) = (rootM m).getD t 0
  rg : RegInv st.data.dmem
  rbp : reg st.data .rbp = at' (B m) 64

/-- **Cut 52**, back from `add_scalars`: the root sent. -/
structure A52 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 52)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = reg m .rcx
  g0 : word st.data.dmem (psA m) = 0
  run : Runs (sendRoot m) (s0 m) () (psOf st.data.dmem (psA m))
  rg : RegInv st.data.dmem
  ln : lenAt st.data.dmem (strV m) = lenAt m.dmem (strV m) + 2
  rbp : reg st.data .rbp = at' (B m) 64
  n4 : (psOf st.data.dmem (psA m)).t.n ≤ 4

/-- **Cut 55**, back from `grind(15)`. -/
structure A55 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 55)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = reg m .rcx
  run : ∃ s1, Runs (sendRoot m) (s0 m) () s1 ∧ Runs (Mv.grindE 15) s1 () (psOf st.data.dmem (psA m))
  ln : lenAt st.data.dmem (strV m) = lenAt m.dmem (strV m) + 3
  rbp : reg st.data .rbp = at' (B m) 64

/-- The run to the OOD point `z`, the prover state `σ`. -/
def RunZ (m : MachineData) (z : List V) (σ : PS) : Prop :=
  ∃ s1 s2, Runs (sendRoot m) (s0 m) () s1 ∧ Runs (Mv.grindE 15) s1 () s2 ∧ Runs (Mv.sampleN (lnOf m)) s2 z σ

/-- The stream's block at `d`. -/
def SBlk (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (ptrAt d (strV m)) (blkAt d (strV m) 16) q

/-- The block of a vector whose header is at frame `o`. -/
def VBlk (m : MachineData) (d : DataMem) (o : Nat) (q : BitVec 64) : Prop :=
  InRange (ptrAt d (at' (B m) o)) (blkAt d (at' (B m) o) 16) q

/-- **Cut 60**, back from `sample_vec`: the point at frame 40, nothing held, its block apart from the stream's. -/
structure A60 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 60)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = reg m .rcx
  rbp : reg st.data .rbp = at' (B m) 40
  pt : NewV m st.data.dmem (at' (B m) 40)
  ptN : lenAt st.data.dmem (at' (B m) 40) = lnOf m
  g0 : word st.data.dmem (psA m) = 0
  run : RunZ m (vecE st.data.dmem (at' (B m) 40)) (psOf st.data.dmem (psA m))
  ln : lenAt st.data.dmem (strV m) = lenAt m.dmem (strV m) + 3
  ptS : ∀ q, VBlk m st.data.dmem 40 q → ¬SBlk m st.data.dmem q
  n0 : (psOf st.data.dmem (psA m)).t.n = 0

/-- **Cut 70**, back from `eq_sums`: the sums at frame 64 (R13), their block apart from the stream's, the point's and
the `ProverData`'s. -/
structure A70 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 70)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = at' (B m) 64
  rbp : reg st.data .rbp = at' (B m) 40
  pt : NewV m st.data.dmem (at' (B m) 40)
  ptN : lenAt st.data.dmem (at' (B m) 40) = lnOf m
  g0 : word st.data.dmem (psA m) = 0
  run : RunZ m (vecE st.data.dmem (at' (B m) 40)) (psOf st.data.dmem (psA m))
  ln : lenAt st.data.dmem (strV m) = lenAt m.dmem (strV m) + 3
  ptS : ∀ q, VBlk m st.data.dmem 40 q → ¬SBlk m st.data.dmem q
  n0 : (psOf st.data.dmem (psA m)).t.n = 0
  sm : NewV m st.data.dmem (at' (B m) 64)
  smV : vecE st.data.dmem (at' (B m) 64) = eqSumsV (vecE st.data.dmem (at' (B m) 40)) [stackOf m]
  smS : ∀ q, VBlk m st.data.dmem 64 q → ¬SBlk m st.data.dmem q
  smP : ∀ q, VBlk m st.data.dmem 64 q → ¬VBlk m st.data.dmem 40 q
  smD : ∀ q, VBlk m st.data.dmem 64 q → ¬PDB (argsOf m) st.data.dmem (at' (B m) 96) q

/-- **Cut 77**, back from `add_scalar`: the transcript's whole run; the sums' pointer in R13. -/
structure A77 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 77)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  r13 : reg st.data .r13 = ptrAt st.data.dmem (at' (B m) 64)
  rbp : reg st.data .rbp = at' (B m) 40
  pt : NewV m st.data.dmem (at' (B m) 40)
  ptN : lenAt st.data.dmem (at' (B m) 40) = lnOf m
  sm : NewV m st.data.dmem (at' (B m) 64)
  smN : lenAt st.data.dmem (at' (B m) 64) = 1
  smS : ∀ q, VBlk m st.data.dmem 64 q → ¬SBlk m st.data.dmem q
  smP : ∀ q, VBlk m st.data.dmem 64 q → ¬VBlk m st.data.dmem 40 q
  smD : ∀ q, VBlk m st.data.dmem 64 q → ¬PDB (argsOf m) st.data.dmem (at' (B m) 96) q
  run : Runs (commitM (rootM m) (lnOf m) (stackOf m)) (s0 m) (vecE st.data.dmem (at' (B m) 40))
    (psOf st.data.dmem (psA m))

/-- **Cut 81**, the sums freed (or never allocated). -/
structure A81 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 81)
  rsp : rspOf st.data = at' (B m) 24
  bd : Body K m st
  rbp : reg st.data .rbp = at' (B m) 40
  pt : NewV m st.data.dmem (at' (B m) 40)
  ptN : lenAt st.data.dmem (at' (B m) 40) = lnOf m
  run : Runs (commitM (rootM m) (lnOf m) (stackOf m)) (s0 m) (vecE st.data.dmem (at' (B m) 40))
    (psOf st.data.dmem (psA m))

/-! ## The steps -/

/-- **The entry to `commit_words`' return.** -/
def S0 (K k : Nat) : Prop := ∀ m, Pre K m → Eventually stepX (A35 K k m) ⟨m, Host.addrOf k⟩

/-- **The checks on the levels, `hash_to_scalars`.** -/
def S35 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A35 K k m st → Eventually stepX (A48 K k m) st

/-- **`add_scalars` of the root.** -/
def S48 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A48 K k m st → Eventually stepX (A52 K k m) st

/-- **`grind(15)`.** -/
def S52 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A52 K k m st → Eventually stepX (A55 K k m) st

/-- **`sample_vec(log_n)`.** -/
def S55 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A55 K k m st → Eventually stepX (A60 K k m) st

/-- **`eq_sums(&low_point, &[stack])`.** -/
def S60 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A60 K k m st → Eventually stepX (A70 K k m) st

/-- **The sums' first element sent.** -/
def S70 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A70 K k m st → Eventually stepX (A77 K k m) st

/-- **The sums freed**, then the join; or the return when their capacity is zero. -/
def S77 (K k : Nat) : Prop :=
  ∀ m, Pre K m → ∀ st, A77 K k m st → Eventually stepX (fun st' => A81 K k m st' ∨ Ret K m st') st

/-- **The result written, the return.** -/
def S81 (K k : Nat) : Prop := ∀ m, Pre K m → ∀ st, A81 K k m st → Eventually stepX (Ret K m) st

/-- The steps. -/
structure Steps (K k : Nat) : Prop where
  s0 : S0 K k
  s35 : S35 K k
  s48 : S48 K k
  s52 : S52 K k
  s55 : S55 K k
  s60 : S60 K k
  s70 : S70 K k
  s77 : S77 K k
  s81 : S81 K k

/-- The steps after `hash_to_scalars`' return. -/
structure Rest (K k : Nat) : Prop where
  s48 : S48 K k
  s52 : S52 K k
  s55 : S55 K k
  s60 : S60 K k
  s70 : S70 K k
  s77 : S77 K k
  s81 : S81 K k

theorem Rest.steps {K k : Nat} (h0 : S0 K k) (h35 : S35 K k) (h : Rest K k) : Steps K k :=
  ⟨h0, h35, h.s48, h.s52, h.s55, h.s60, h.s70, h.s77, h.s81⟩

/-- **The contract from the steps.** -/
theorem spec_of {K k : Nat} (h : Steps K k) : Spec (Host.addrOf k) (Pre K) (Post K) := by
  intro m hpre
  have hx : Eventually stepX (Ret K m) ⟨m, Host.addrOf k⟩ := by
    refine Eventually.bind (h.s0 m hpre) fun st1 a1 => ?_
    refine Eventually.bind (h.s35 m hpre st1 a1) fun st2 a2 => ?_
    refine Eventually.bind (h.s48 m hpre st2 a2) fun st3 a3 => ?_
    refine Eventually.bind (h.s52 m hpre st3 a3) fun st4 a4 => ?_
    refine Eventually.bind (h.s55 m hpre st4 a4) fun st5 a5 => ?_
    refine Eventually.bind (h.s60 m hpre st5 a5) fun st6 a6 => ?_
    refine Eventually.bind (h.s70 m hpre st6 a6) fun st7 a7 => ?_
    refine Eventually.bind (h.s77 m hpre st7 a7) fun st8 a8 => ?_
    rcases a8 with a8 | r8
    · exact h.s81 m hpre st8 a8
    · exact .done _ r8
  exact Eventually.mono hx fun st ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩

end

end

end X86.Pilot.SOCCuts
