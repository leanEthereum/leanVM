/-
  Rv64mcFaithful.ProofF.Keccak.LaneWeights.State

  The states of `try_from_fn`'s proof between its parts (its 592-byte frame, `sp = top - 592`).

  **The frame's words** (`slots`): the slot's address at `sp`, the division's constant at `sp + 8`, the slice's
  pointer at `sp + 16`, `beta`'s limbs at `sp + 24`, `sp + 32` and their sum at `sp + 80`, the slice's length at
  `sp + 40`, the thirteen saved registers from `sp + 488` (`top - 104`) up. `SlotsAt M L` says `M` holds each pair
  of `L`; `keep_of_slots` turns it into the form the executor reads loads through, the words from a bound up being
  those of `M` with `L` stored over it. The lane weights are built at `sp + 88` (`top - 504`), sixteen bytes a lane
  (`ArrAt`).

  **The cuts**, each a state of the loop's lane `j`: its head (`Hd`, label 29), past the two shifted lanes' indices
  (`Ix`, label 53), past the first product (`Md`, label 124), and past the last lane (`Ex`, label 191). `Fx` bundles
  the facts every part reads.

  ## Main definitions

  * `slots`, `SlotsAt`, `ArrAt`, `St`, `Hd`, `Ix`, `Md`, `Ex`, `Fx`, `At`, `i4`, `i3`

  ## Main results

  * `keep_of_slots`, `SlotsAt.setMem`
-/

import Rv64mcFaithful.ProofF.Keccak.LaneWeights.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Link.Core
import Rv64mc.TacticH.SymTH
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Keccak.LaneWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field LeanVM.Parameters
open Rv64mc.ProofF.Shared.Contracts (ClmulC ESliceH)
open Rv64mc.ProofF.Shared (MemcpyGH DstOk)
open Rv64mc.Spec.Keccak.LaneWeights (laneWeights)
open Rv64mc.GenF.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl)

/-- The division's constant, `⌈2^64 / 5⌉`. -/
abbrev magic : Word := 0x3333333333333334#64

/-- The lane `along(64 j, 4) / 64`: `j`'s row, its column plus four. -/
def i4 (j : Nat) : Nat := 5 * (j / 5) + (j % 5 + 4) % 5

/-- The lane `along(64 j, 3) / 64`. -/
def i3 (j : Nat) : Nat := 5 * (j / 5) + (j % 5 + 3) % 5

theorem i4_eq (j : Nat) : i4 j = Model.alongRust (64 * j) 4 / 64 := by
  simp only [i4, Model.alongRust]; omega

theorem i3_eq (j : Nat) : i3 j = Model.alongRust (64 * j) 3 / 64 := by
  simp only [i3, Model.alongRust]; omega

/-- The frame's fixed words over the entry's registers. -/
def slots (top ret : Word) (regs : Reg → Word) (n : Nat) (b : Model.Limbs) : List (Word × Word) :=
  [(top + 18446744073709551608#64, ret), (top + 18446744073709551600#64, regs .x8),
    (top + 18446744073709551592#64, regs .x9), (top + 18446744073709551584#64, regs .x18),
    (top + 18446744073709551576#64, regs .x19), (top + 18446744073709551568#64, regs .x20),
    (top + 18446744073709551560#64, regs .x21), (top + 18446744073709551552#64, regs .x22),
    (top + 18446744073709551544#64, regs .x23), (top + 18446744073709551536#64, regs .x24),
    (top + 18446744073709551528#64, regs .x25), (top + 18446744073709551520#64, regs .x26),
    (top + 18446744073709551512#64, regs .x27), (top + 18446744073709551024#64, regs .x10),
    (top + 18446744073709551032#64, magic), (top + 18446744073709551040#64, regs .x11),
    (top + 18446744073709551048#64, b.1), (top + 18446744073709551056#64, b.2),
    (top + 18446744073709551064#64, BitVec.ofNat 64 n), (top + 18446744073709551104#64, b.2 ^^^ b.1)]

/-- `M` holds each word of `L`. -/
def SlotsAt (M : MachineState) (L : List (Word × Word)) : Prop := ∀ q ∈ L, M.getMem q.1 = q.2

/-- **The words `M` holds are those of `M` with `L` stored over it.** -/
theorem keep_of_slots {M : MachineState} {L : List (Word × Word)} (h : SlotsAt M L) (lo : Word) :
    ∀ a, lo ≤ a → M.getMem a = (L.foldl (fun N q => N.setMem q.1 q.2) M).getMem a := by
  intro a _
  suffices ∀ (L' : List (Word × Word)) (N : MachineState), (∀ q ∈ L', M.getMem q.1 = q.2) →
      N.getMem a = M.getMem a → (L'.foldl (fun N q => N.setMem q.1 q.2) N).getMem a = M.getMem a from
    (this L M h rfl).symm
  intro L'
  induction L' with
  | nil => intro N _ hN; exact hN
  | cons q t ih =>
    intro N hq hN
    refine ih _ (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) ?_
    by_cases e : a = q.1
    · subst e; simp only [MachineState.getMem_setMem_eq]; exact (hq q (List.mem_cons_self ..)).symm
    · rw [MachineState.getMem_setMem_ne e]; exact hN

/-- **A store off every slot keeps them.** -/
theorem SlotsAt.setMem {M : MachineState} {L : List (Word × Word)} (h : SlotsAt M L) {x v : Word}
    (hx : ∀ q ∈ L, q.1 ≠ x) : SlotsAt (M.setMem x v) L := fun q hq => by
  rw [MachineState.getMem_setMem_ne (hx q hq)]; exact h q hq

/-- The weights of the lanes below `j`, at `top - 504`, sixteen bytes each. -/
def ArrAt (M : MachineState) (top : Word) (ws : List E) (j : Nat) : Prop :=
  ∀ k < j, ∀ a : Word, a.toNat = top.toNat - 504 + 16 * k →
    M.getMem a = (Model.limbs (ws.getD k 0)).1 ∧ M.getMem (a + 8#64) = (Model.limbs (ws.getD k 0)).2

/-- **What every part reads**: the template, its callees' contracts, the stack, the windows and the arguments. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need needC needM : Nat) (top : Word)
    (m : MachineState) (regs : Reg → Word) (eqLane : List E) (beta : E) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)
  hM : MemcpyGH env p L.memcpy.idx needM
  hn : 592 + needC ≤ need
  hnM : 592 + needM ≤ need
  stk : env.stackLimit.toNat + need ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  sret : (regs .x10).toNat % 8 = 0
  dst : DstOk env top (regs .x10) 400
  slice : ESliceH env top (regs .x11) (regs .x12) eqLane m
  len : 25 ≤ eqLane.length

/-- A run from instruction `pc` of the template. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **Every cut's memory**: the frame's words, the weights of the lanes below `j`, the frame below `top` the only
words written since the entry, the static data, the code. -/
def St (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (eqLane : List E) (beta : E) (j : Nat)
    (M : MachineState) : Prop :=
  SlotsAt M (slots top ret regs eqLane.length (Model.limbs beta)) ∧ ArrAt M top (laneWeights eqLane beta) j ∧
    FrameW (fun a => StackW env top (fun _ => False) a) m M ∧ env.Static M ∧ M.code = m.code

/-- **The loop's head** (label 29) at lane `j < 25`: `x18` and `x16` the lane, `x15` the slice's length, `x17` the
constant, `x19` 8 bytes into the slice's element `j`, `x20` 8 bytes into the weight `j`. -/
def Hd (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (eqLane : List E) (beta : E) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  j < 25 ∧ R .x2 = top + 18446744073709551024#64 ∧ R .x15 = BitVec.ofNat 64 eqLane.length ∧
    R .x16 = BitVec.ofNat 64 j ∧ R .x17 = magic ∧ R .x18 = BitVec.ofNat 64 j ∧
    (R .x19).toNat = (regs .x11).toNat + 8 + 16 * j ∧ (R .x20).toNat = top.toNat - 496 + 16 * j ∧
    St env m top ret regs eqLane beta j M

/-- **Past the shifted lanes' indices** (label 53): `x10` the lane `along(64 j, 4) / 64`, `x11` the lane
`along(64 j, 3) / 64`, the lane `j` spilled at `sp + 72`. -/
def Ix (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (eqLane : List E) (beta : E) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  j < 25 ∧ R .x2 = top + 18446744073709551024#64 ∧ R .x10 = BitVec.ofNat 64 (i4 j) ∧
    R .x11 = BitVec.ofNat 64 (i3 j) ∧ R .x15 = BitVec.ofNat 64 eqLane.length ∧ R .x18 = BitVec.ofNat 64 j ∧
    (R .x19).toNat = (regs .x11).toNat + 8 + 16 * j ∧ (R .x20).toNat = top.toNat - 496 + 16 * j ∧
    M.getMem (top + 18446744073709551096#64) = BitVec.ofNat 64 j ∧ St env m top ret regs eqLane beta j M

/-- The inner sum of lane `j`'s weight: `eq_lane[along(64 j, 4) / 64] + beta * eq_lane[along(64 j, 3) / 64]`. -/
def inner (eqLane : List E) (beta : E) (j : Nat) : E := eqLane.getD (i4 j) 0 + beta * eqLane.getD (i3 j) 0

/-- **Past the first product** (label 124): `beta`'s limbs in `x9`, `x21`, the inner sum's in `x22`, `x23`, the
element `j`'s limbs spilled at `sp + 56`, `sp + 64`, the lane at `sp + 72`. -/
def Md (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (eqLane : List E) (beta : E) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  j < 25 ∧ R .x2 = top + 18446744073709551024#64 ∧ R .x9 = (Model.limbs beta).1 ∧
    R .x21 = (Model.limbs beta).2 ∧ R .x22 = (Model.limbs (inner eqLane beta j)).1 ∧
    R .x23 = (Model.limbs (inner eqLane beta j)).2 ∧ R .x18 = BitVec.ofNat 64 j ∧
    (R .x19).toNat = (regs .x11).toNat + 8 + 16 * j ∧ (R .x20).toNat = top.toNat - 496 + 16 * j ∧
    M.getMem (top + 18446744073709551096#64) = BitVec.ofNat 64 j ∧
    M.getMem (top + 18446744073709551080#64) = (Model.limbs (eqLane.getD j 0)).1 ∧
    M.getMem (top + 18446744073709551088#64) = (Model.limbs (eqLane.getD j 0)).2 ∧
    St env m top ret regs eqLane beta j M

/-- **Past the last lane** (label 191): the 25 weights built. -/
def Ex (env : EnvH) (m : MachineState) (top ret : Word) (regs : Reg → Word) (eqLane : List E) (beta : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551024#64 ∧ St env m top ret regs eqLane beta 25 M

variable {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word} {eqLane : List E} {beta : E}

/-- A frame word `top - k` is not a word at `top - k'` for `k ≠ k'`, both within the frame. -/
theorem ne_frame {c x : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ top.toNat)
    (hx : x.toNat ≠ top.toNat - k) : top + c ≠ x := fun e => hx (by rw [← e, Heap.toNat_neg hc hk])

/-- **No slot is at `x`**, a word of the frame between the low slots and the saved registers off the scratch
words' gaps: `x` at least `top - 544` and below `top - 104`, or `top - 592 + 48` to `top - 592 + 80`. -/
theorem slots_ne {x : Word} {q : Word × Word} (hstk : env.stackLimit.toNat + 592 ≤ top.toNat)
    (hlo : top.toNat - 544 ≤ x.toNat) (hhi : x.toNat < top.toNat - 512 ∨ (top.toNat - 504 ≤ x.toNat ∧
      x.toNat < top.toNat - 104))
    (hq : q = (top + 18446744073709551608#64, ret) ∨ q = (top + 18446744073709551600#64, regs .x8) ∨
      q = (top + 18446744073709551592#64, regs .x9) ∨ q = (top + 18446744073709551584#64, regs .x18) ∨
      q = (top + 18446744073709551576#64, regs .x19) ∨ q = (top + 18446744073709551568#64, regs .x20) ∨
      q = (top + 18446744073709551560#64, regs .x21) ∨ q = (top + 18446744073709551552#64, regs .x22) ∨
      q = (top + 18446744073709551544#64, regs .x23) ∨ q = (top + 18446744073709551536#64, regs .x24) ∨
      q = (top + 18446744073709551528#64, regs .x25) ∨ q = (top + 18446744073709551520#64, regs .x26) ∨
      q = (top + 18446744073709551512#64, regs .x27) ∨ q = (top + 18446744073709551024#64, regs .x10) ∨
      q = (top + 18446744073709551032#64, magic) ∨ q = (top + 18446744073709551040#64, regs .x11) ∨
      q = (top + 18446744073709551048#64, (Model.limbs beta).1) ∨
      q = (top + 18446744073709551056#64, (Model.limbs beta).2) ∨
      q = (top + 18446744073709551064#64, BitVec.ofNat 64 eqLane.length) ∨
      q = (top + 18446744073709551104#64, (Model.limbs beta).2 ^^^ (Model.limbs beta).1)) : q.1 ≠ x := by
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ne_frame (k := 8) rfl (by omega) (by omega)
  · exact ne_frame (k := 16) rfl (by omega) (by omega)
  · exact ne_frame (k := 24) rfl (by omega) (by omega)
  · exact ne_frame (k := 32) rfl (by omega) (by omega)
  · exact ne_frame (k := 40) rfl (by omega) (by omega)
  · exact ne_frame (k := 48) rfl (by omega) (by omega)
  · exact ne_frame (k := 56) rfl (by omega) (by omega)
  · exact ne_frame (k := 64) rfl (by omega) (by omega)
  · exact ne_frame (k := 72) rfl (by omega) (by omega)
  · exact ne_frame (k := 80) rfl (by omega) (by omega)
  · exact ne_frame (k := 88) rfl (by omega) (by omega)
  · exact ne_frame (k := 96) rfl (by omega) (by omega)
  · exact ne_frame (k := 104) rfl (by omega) (by omega)
  · exact ne_frame (k := 592) rfl (by omega) (by omega)
  · exact ne_frame (k := 584) rfl (by omega) (by omega)
  · exact ne_frame (k := 576) rfl (by omega) (by omega)
  · exact ne_frame (k := 568) rfl (by omega) (by omega)
  · exact ne_frame (k := 560) rfl (by omega) (by omega)
  · exact ne_frame (k := 552) rfl (by omega) (by omega)
  · exact ne_frame (k := 512) rfl (by omega) (by omega)

/-- **A store into the frame's scratch words** (`sp + 48` to `sp + 79`) keeps `St`. -/
theorem St.scratch {j : Nat} (hj : j ≤ 25) {M : MachineState} (h : St env m top ret regs eqLane beta j M)
    (hstk : env.stackLimit.toNat + 592 ≤ top.toNat) {x v : Word} (hlo : top.toNat - 544 ≤ x.toNat)
    (hhi : x.toNat + 8 ≤ top.toNat - 512) : St env m top ret regs eqLane beta j (M.setMem x v) := by
  obtain ⟨hS, hA, hF, hst, hc⟩ := h
  have hl := env.stackLimit.isLt
  refine ⟨hS.setMem fun q hq => ?_, fun k hk a ha => ?_, hF.setMem (.inl ⟨by omega, by omega⟩),
    EnvH.static_setMem_stack hst (by omega), by rw [MachineState.code_setMem, hc]⟩
  · simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hq
    exact slots_ne hstk (by omega) (by omega) hq
  · have hne : a ≠ x := fun e => by rw [e] at ha; omega
    have hne8 : a + 8#64 ≠ x := fun e => by
      have : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
      rw [e] at this; omega
    rw [MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_ne hne8]
    exact hA k hk a ha

/-- **Every slot is in the frame**, from `sp = top - 592` up. -/
theorem slots_ge {q : Word × Word} (hstk : env.stackLimit.toNat + 592 ≤ top.toNat)
    (hq : q ∈ slots top ret regs eqLane.length (Model.limbs beta)) : top.toNat - 592 ≤ q.1.toNat := by
  simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hq
  have g : ∀ {c : Word} (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 592 → top.toNat - 592 ≤ (top + c).toNat :=
    fun k hc hk => by rw [Heap.toNat_neg hc (by omega)]; omega
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact g 8 rfl (by omega)
  · exact g 16 rfl (by omega)
  · exact g 24 rfl (by omega)
  · exact g 32 rfl (by omega)
  · exact g 40 rfl (by omega)
  · exact g 48 rfl (by omega)
  · exact g 56 rfl (by omega)
  · exact g 64 rfl (by omega)
  · exact g 72 rfl (by omega)
  · exact g 80 rfl (by omega)
  · exact g 88 rfl (by omega)
  · exact g 96 rfl (by omega)
  · exact g 104 rfl (by omega)
  · exact g 592 rfl (by omega)
  · exact g 584 rfl (by omega)
  · exact g 576 rfl (by omega)
  · exact g 568 rfl (by omega)
  · exact g 560 rfl (by omega)
  · exact g 552 rfl (by omega)
  · exact g 512 rfl (by omega)

/-- **A callee's run keeps `St`**: it writes its stack below `sp` (`top - 592`) and keeps the words from `sp` up. -/
theorem St.call {j : Nat} (hj : j ≤ 25) {N M' : MachineState} (h : St env m top ret regs eqLane beta j N)
    (hstk : env.stackLimit.toNat + 592 ≤ top.toNat)
    (hkp : ∀ a, top + 18446744073709551024#64 ≤ a → M'.getMem a = N.getMem a)
    (hF : ∀ a, ¬ StackW env (top + 18446744073709551024#64) (fun _ => False) a → M'.getMem a = N.getMem a)
    (hst : env.Static M') (hc : M'.code = N.code) : St env m top ret regs eqLane beta j M' := by
  obtain ⟨hS, hA, hFr, -, hc0⟩ := h
  have hsp : (top + 18446744073709551024#64).toNat = top.toNat - 592 := Heap.toNat_neg rfl (by omega)
  have hge : ∀ a : Word, top.toNat - 592 ≤ a.toNat → top + 18446744073709551024#64 ≤ a := fun a ha => by
    rw [BitVec.le_def, hsp]; exact ha
  refine ⟨fun q hq => ?_, fun k hk a ha => ?_, hFr.trans hF fun a ha => ?_, hst, by rw [hc, hc0]⟩
  · rw [hkp _ (hge _ (slots_ge hstk hq))]
    exact hS q hq
  · have h8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
    rw [hkp _ (hge _ (by omega)), hkp _ (hge _ (by rw [h8]; omega))]
    exact hA k hk a ha
  · rcases ha with ⟨h1, h2⟩ | h1
    · exact .inl ⟨h1, by omega⟩
    · exact h1.elim

/-- **Lane `j`'s weight stored**: its two limbs at the array's `x` (`top - 496 + 16 j`) and 8 bytes below keep the
frame's words and extend the weights to `j + 1`. -/
theorem St.push {j : Nat} (hj : j < 25) {N : MachineState} (h : St env m top ret regs eqLane beta j N)
    (hstk : env.stackLimit.toNat + 592 ≤ top.toNat) {x w0 w1 : Word} (hx : x.toNat = top.toNat - 496 + 16 * j)
    (h0 : w0 = (Model.limbs ((laneWeights eqLane beta).getD j 0)).1)
    (h1 : w1 = (Model.limbs ((laneWeights eqLane beta).getD j 0)).2) :
    St env m top ret regs eqLane beta (j + 1) ((N.setMem (x + 18446744073709551608#64) w0).setMem x w1) := by
  obtain ⟨hS, hA, hF, hst, hc⟩ := h
  have hl := env.stackLimit.isLt
  have hx8 : (x + 18446744073709551608#64).toNat = top.toNat - 504 + 16 * j := by
    rw [Heap.toNat_neg (k := 8) rfl (by omega)]; omega
  refine ⟨(hS.setMem fun q hq => slots_ne (ret := ret) (regs := regs) (eqLane := eqLane) (beta := beta) hstk
      (by omega) (.inr ⟨by omega, by omega⟩) ?_).setMem fun q hq => slots_ne (ret := ret) (regs := regs)
      (eqLane := eqLane) (beta := beta) hstk (by omega) (.inr ⟨by omega, by omega⟩) ?_, fun k hk a ha => ?_,
    (hF.setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩),
    EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by omega)) (by omega), by simp [hc]⟩
  · simpa only [slots, List.mem_cons, List.mem_nil_iff, or_false] using hq
  · simpa only [slots, List.mem_cons, List.mem_nil_iff, or_false] using hq
  · have h8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have n1 : a ≠ x := fun e => by rw [e] at ha; omega
      have n2 : a ≠ x + 18446744073709551608#64 := fun e => by rw [e] at ha; omega
      have n3 : a + 8#64 ≠ x := fun e => by rw [← e, h8] at hx; omega
      have n4 : a + 8#64 ≠ x + 18446744073709551608#64 := fun e => by
        have := congrArg BitVec.toNat e; rw [h8, hx8] at this; omega
      rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n3,
        MachineState.getMem_setMem_ne n4]
      exact hA k hk a ha
    · have e0 : a = x + 18446744073709551608#64 := BitVec.eq_of_toNat_eq (by rw [ha, hx8])
      have e1 : a + 8#64 = x := BitVec.eq_of_toNat_eq (by rw [h8, ha, hx]; omega)
      have n1 : a ≠ x := fun e => by rw [e] at ha; omega
      rw [MachineState.getMem_setMem_ne n1, e0, MachineState.getMem_setMem_eq, ← e0, e1,
        MachineState.getMem_setMem_eq]
      exact ⟨h0, h1⟩

/-- **Lane `j`'s weight**: `eq_lane[j] + beta * inner`. -/
theorem lw_eq {j : Nat} (hj : j < 25) :
    (laneWeights eqLane beta).getD j 0 = eqLane.getD j 0 + beta * inner eqLane beta j := by
  simp only [laneWeights, inner, i4_eq, i3_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  rfl

theorem lw_fst {j : Nat} (hj : j < 25) : (Model.limbs ((laneWeights eqLane beta).getD j 0)).1 =
    (Model.limbs (eqLane.getD j 0)).1 ^^^ (Model.eMul (Model.limbs beta) (Model.limbs (inner eqLane beta j))).1 := by
  rw [lw_eq hj, ← Model.eAdd_eq, ← Model.eMul_eq]; rfl

theorem lw_snd {j : Nat} (hj : j < 25) : (Model.limbs ((laneWeights eqLane beta).getD j 0)).2 =
    (Model.limbs (eqLane.getD j 0)).2 ^^^ (Model.eMul (Model.limbs beta) (Model.limbs (inner eqLane beta j))).2 := by
  rw [lw_eq hj, ← Model.eAdd_eq, ← Model.eMul_eq]; rfl

/-- **The slice's element `k` at the entry**: its low limb, at the slice's pointer plus `16 k`. -/
theorem slice_lo {need needC needM : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {M : MachineState}
    (F : Fx env p i L need needC needM top m regs eqLane beta)
    (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M) {k : Nat} (hk : k < eqLane.length) {a : Word}
    (ha : a.toNat = (regs .x11).toNat + 16 * k) : M.getMem a = (Model.limbs (eqLane.getD k 0)).1 := by
  obtain ⟨-, hE, hw⟩ := F.slice
  replace hE : EListAt m (regs .x11) (eqLane.map Model.limbs) := hE
  have hE1 := hE.1
  have he := (hE.2 k (by simpa using hk)).1
  have hlen := F.len
  have hea : a = regs .x11 + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Layouts.E.byteSize, Layouts.E.c0, List.length_map] at hE1 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha]; omega
  rw [hF a ?_, hea, he]
  · simp [List.getD_eq_getElem?_getD, hk]
  · rintro (⟨h1, h2⟩ | h)
    · rcases hw with h0 | ⟨-, -, ho⟩
      · rw [h0] at hk; simp at hk
      · simp only [GenF.Layouts.E.byteSize] at ho; omega
    · exact h

/-- **The slice's element `k` at the entry**: its high limb, at the slice's pointer plus `16 k + 8`. -/
theorem slice_hi {need needC needM : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {M : MachineState}
    (F : Fx env p i L need needC needM top m regs eqLane beta)
    (hF : FrameW (fun a => StackW env top (fun _ => False) a) m M) {k : Nat} (hk : k < eqLane.length) {a : Word}
    (ha : a.toNat = (regs .x11).toNat + 16 * k + 8) : M.getMem a = (Model.limbs (eqLane.getD k 0)).2 := by
  obtain ⟨-, hE, hw⟩ := F.slice
  replace hE : EListAt m (regs .x11) (eqLane.map Model.limbs) := hE
  have hE1 := hE.1
  have he := (hE.2 k (by simpa using hk)).2
  have hlen := F.len
  have hea : a = regs .x11 + BitVec.ofNat 64 (Layouts.E.byteSize * k) + BitVec.ofNat 64 Layouts.E.c1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [Layouts.E.byteSize, Layouts.E.c1, List.length_map] at hE1 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ha]; omega
  rw [hF a ?_, hea, he]
  · simp [List.getD_eq_getElem?_getD, hk]
  · rintro (⟨h1, h2⟩ | h)
    · rcases hw with h0 | ⟨-, -, ho⟩
      · rw [h0] at hk; simp at hk
      · simp only [GenF.Layouts.E.byteSize] at ho; omega
    · exact h

end Rv64mc.ProofF.Keccak.LaneWeights
