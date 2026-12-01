module

public import X86.Pilot.StackOpenBasisDefs

/-!
# `stack_open::open`'s basis, directives 281 to 353 (interface)

The asm: `sample` (`movq 104(%rsp), %rdi`, back at 283 with `lambda` in RDX:RAX); `field::powers(out = frame 1128,
lambda, frame 64)` (back at 288); `lambdas.split_at(p)` and the assertions (`len - p` borrows, `n + 1 = len - p`,
`lane_vars > 5`, else the panic at `.LStack_open_open_f2283302_15`), `__rust_alloc(40 (n + 1), 8)` (back at 309, null a panic);
the closure at frame 1264 (`&captures` 39, the claims' `Vec` 296, `n + 1`, `&lane_vars` 624, the block) and
`dispatch(n + 1, ClaimBlocks task)` (back at 331); the `Terms` written at frame 304 to 376, to cut 353.

Cuts `At283 lam`, `At288`, `At309`, `At331`; steps `B281a` (the sample), `B283`, `B288`, `B309`, `B331`; `b281`
composes them into `B281`. `restBasis_eq`: the program from cut 281 is the sample, then WHIR on `initial_basis`'s
parts (`tAt`, `aOf`).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

/-- The program after `lambda`. -/
def afterLam [XHostV] (C : Callees) (m : MachineData) (phi : List V) (lam : V) : Mv Unit :=
  whirOpen C (cfgOf m) (LR.new (stackOf m) (tAt m (clN m + 1) (nPts m)) (aOf m lam phi (clN m + 1) (nPts m)))
    (oracleAt m.dmem (comP m))

theorem claimsOf_len [XHostV] (m : MachineData) : (claimsOf m).length = clN m + 1 := by
  simp [claimsOf]

theorem ringOf_len [XHostV] (m : MachineData) : (ringOf m).points.length = nPts m := by
  simp [ringOf, nPts]

/-- **The program from cut 281**: the sample, then WHIR on `initial_basis`'s parts. -/
theorem restBasis_eq [XHostV] (C : Callees) (m : MachineData) (phi : List V) :
    restBasis C (cfgOf m) (oracleAt m.dmem (comP m)) (logN m) (stackOf m) (claimsOf m) (ringOf m) phi =
      Mv.sampleE.bind (afterLam C m phi) := by
  unfold restBasis afterLam tAt aOf lvOf lamsOf
  simp only [initialBasis_parts, claimsOf_len, ringOf_len]
  rfl

section
variable [XHostV] [AllocModel]

/-- What the cuts before 353 keep: the body, the config, the claims' `Vec`, the vectors apart, the frame's values,
`phi`. -/
structure Fix281 (K : Nat) (m : MachineData) (phi : List V) (st : MachineState) : Prop where
  bd : Body K m st
  cfg : CfgF m st.data.dmem
  clv : ClV m st.data.dmem
  sep : ∃ dg, PsSep K m dg st.data.dmem
  fw : WordsAt st.data.dmem (B m) (frameWs m)
  phiAt : esAt st.data.dmem (at' (B m) 3320) 128 = phi

/-- **Cut 283**, back from `sample`: `lambda` in RDX:RAX, the rest after it. -/
structure At283 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (lam : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 283)
  fx : Fix281 K m phi st
  val : pair (reg st.data .rdx) (reg st.data .rax) = lam
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))

/-- **Cut 288**, back from `powers`: `lambda`'s powers at frame 1128 (owned), RBX frame 1128. -/
structure At288 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (lam : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 288)
  fx : Fix281 K m phi st
  rbx : reg st.data .rbx = at' (B m) 1128
  lams : vecE st.data.dmem (at' (B m) 1128) = lamsOf m lam
  lamO : OwnV m st.data.dmem (at' (B m) 1128) 16
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))

/-- What cuts 309 and 331 keep besides `Fix281`: the powers, `lane_vars` at 624, the powers' pointer at 136, R14 8. -/
structure Lam309 (m : MachineData) (lam : V) (st : MachineState) : Prop where
  lams : vecE st.data.dmem (at' (B m) 1128) = lamsOf m lam
  lamO : OwnV m st.data.dmem (at' (B m) 1128) 16
  w624 : word st.data.dmem (at' (B m) 624) = BitVec.ofNat 64 (lvOf m)
  w136 : word st.data.dmem (at' (B m) 136) = ptrAt st.data.dmem (at' (B m) 1128)
  r14 : reg st.data .r14 = 8

/-- What cut 309 keeps of cut 288's state `s0` (before the allocation): `Fix281` and the powers there; the step's
writes (the stack, the registry, bytes not data memory at `s0`); data memory and the registry at `s0`'s data kept; the
frame's words but 136 and 624, the powers' header and the transcript kept; the block not data memory at `s0`. -/
structure Prev309 (K : Nat) (m : MachineData) (phi : List V) (lam : V) (st s0 : MachineState) : Prop where
  fx : Fix281 K m phi s0
  lams : vecE s0.data.dmem (at' (B m) 1128) = lamsOf m lam
  lamO : OwnV m s0.data.dmem (at' (B m) 1128) 16
  fr : SameOutside s0.data.dmem st.data.dmem
    (fun q => InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨ s0.data.dmem.get? q = none)
  kp : Kept s0.data.dmem st.data.dmem
  lv : ∀ q, (s0.data.dmem.get? q).isSome → live st.data.dmem q = live s0.data.dmem q
  kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 136 ∨ 144 ≤ o) → (o + 8 ≤ 624 ∨ 632 ≤ o) →
    word st.data.dmem (at' (B m) o) = word s0.data.dmem (at' (B m) o)
  h24 : ∀ q, InRange (at' (B m) 1128) 24 q → st.data.dmem.get? q = s0.data.dmem.get? q
  ps : psOf st.data.dmem (psP m) = psOf s0.data.dmem (psP m)
  bn : ∀ q, InRange (reg st.data .rax) (40 * (clN m + 1)) q → s0.data.dmem.get? q = none

/-- **Cut 309**, back from `__rust_alloc(40 (n + 1), 8)`: the block at RAX (owned, live, mapped), R12 `n + 1`. -/
structure At309 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (lam : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 309)
  fx : Fix281 K m phi st
  lm : Lam309 m lam st
  r12 : reg st.data .r12 = BitVec.ofNat 64 (clN m + 1)
  lv : live st.data.dmem (reg st.data .rax) = some (40 * (clN m + 1))
  fr : ∀ q, InRange (reg st.data .rax) (40 * (clN m + 1)) q → (mE m).dmem.get? q = none
  nz : reg st.data .rax ≠ 0
  mp : Mapped st.data.dmem (reg st.data .rax) (40 * (clN m + 1))
  nw : NoWrap (reg st.data .rax) (40 * (clN m + 1))
  ag : Apart (reg st.data .rax) (40 * (clN m + 1)) base size
  prev : ∃ s0, Prev309 K m phi lam st s0
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))

/-- **Cut 331**, back from `dispatch`: the claims' blocks at RBX (`n + 1` of them, `claimBlocks`, each `gamma` owned),
R15 `n + 1`, R12 frame 624, R13 `n`. -/
structure At331 (C : Callees) (K k : Nat) (m : MachineData) (phi : List V) (lam : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 331)
  fx : Fix281 K m phi st
  lm : Lam309 m lam st
  rbx : live st.data.dmem (reg st.data .rbx) = some (40 * (clN m + 1))
  fr : ∀ q, InRange (reg st.data .rbx) (40 * (clN m + 1)) q → (mE m).dmem.get? q = none
  nz : reg st.data .rbx ≠ 0
  mp : Mapped st.data.dmem (reg st.data .rbx) (40 * (clN m + 1))
  nw : NoWrap (reg st.data .rbx) (40 * (clN m + 1))
  ag : Apart (reg st.data .rbx) (40 * (clN m + 1)) base size
  r15 : reg st.data .r15 = BitVec.ofNat 64 (clN m + 1)
  r12 : reg st.data .r12 = at' (B m) 624
  r13 : reg st.data .r13 = BitVec.ofNat 64 (clN m)
  cbs : ∀ c < clN m + 1, let e := at' (reg st.data .rbx) (40 * c)
    let cb := claimBlocks (lvOf m) ((claimsOf m).getD c ⟨0, []⟩)
    vecE st.data.dmem e = cb.gamma ∧ (word st.data.dmem (at' e 24)).toNat = cb.rs ∧
      (word st.data.dmem (at' e 32)).toNat = cb.re ∧ OwnV m st.data.dmem e 16
  cont : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))

/-! ## The steps -/

/-- **`sample`**: `lambda`. -/
def B281a (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi st, At281 C K k m phi st → Eventually stepX (fun st' => ∃ lam, At283 C K k m phi lam st') st

/-- **`powers`.** -/
def B283 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi lam st, At283 C K k m phi lam st → Eventually stepX (At288 C K k m phi lam) st

/-- **The assertions and the claims' blocks' allocation.** -/
def B288 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi lam st, At288 C K k m phi lam st → Eventually stepX (At309 C K k m phi lam) st

/-- **The claims' blocks' pool task.** -/
def B309 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi lam st, At309 C K k m phi lam st → Eventually stepX (At331 C K k m phi lam) st

/-- **The `Terms`**, to the patterns' loop. -/
def B331 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ phi lam st, At331 C K k m phi lam st → Eventually stepX (At353 C K k m lam phi 0) st

/-- **`B281` from its steps.** -/
theorem b281 {C : Callees} {K k : Nat} (ha : B281a C K k) (h283 : B283 C K k) (h288 : B288 C K k)
    (h309 : B309 C K k) (h331 : B331 C K k) : B281 C K k := by
  intro m hpre phi st a
  refine Eventually.bind (ha m hpre phi st a) fun st1 ⟨lam, a1⟩ => ?_
  refine Eventually.bind (h283 m hpre phi lam st1 a1) fun st2 a2 => ?_
  refine Eventually.bind (h288 m hpre phi lam st2 a2) fun st3 a3 => ?_
  refine Eventually.bind (h309 m hpre phi lam st3 a3) fun st4 a4 => ?_
  exact Eventually.mono (h331 m hpre phi lam st4 a4) fun st5 a5 => ⟨lam, a5⟩

end

end

end X86.Pilot.StackOpenBasis
