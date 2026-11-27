/-
  Rv64mc.Proof.Layout.StateDerivedFootT

  `Flushes::state_derived`'s second contract (`SpecF`): `StateDerivedT.PostT`, and where its result lies. Every word
  of `self`'s footprint (`FlushesMoveT.FFoot`) after the call was in it at entry, was allocated during the call, or
  lies in `npc`'s or `nfp`'s terms' block at entry (`TermBlk`): the first pushed vector holds `npc`'s and `nfp`'s
  headers moved, not cloned. `tables` needs this of every `Flushes` builder called after it allocates its
  `Vec<Table>`'s buffer (`PairFootT.Grows`); at `flushes_jump` both blocks were built after its entry.

  The proof is `StateDerivedT.total`'s, at the same cuts, with `pair`'s second contract (`PairFootT.SpecF`) and the
  pushed vectors' footprints carried: the first (`Foot1`, `push_foot` at instruction 34, kept by the calls up to 53,
  `foot1_keep`) in the first block, `constant`'s fresh terms and `npc`'s and `nfp`'s blocks; the second
  (`pull_foot`) fresh. Only the parts whose continuation changes are restated (`finF`, `midF`, `totalF`).

  ## Main definitions

  * `TermBlk`, `Foot1`, `PostF`, `SpecF`

  ## Main results

  * `foot3`, `push_foot`, `foot1_keep`, `pull_foot`, `fin_postF`, `totalF`
-/

import Rv64mc.Proof.Layout.PairFootT

namespace Rv64mc.Proof.Layout.StateDerivedFootT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (VecFormT)
open Rv64mc.Proof.Layout.ExtendTrustedT (InFoot VecFormT.foot_lt VecFormT.keep')
open Rv64mc.Proof.Layout.PairT (OutT Slots)
open Rv64mc.Proof.Layout.PairFormT (HeldT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.StateDerivedT (PreT Regs From Blk2 chain1 chain1_get chain2 chain2_get top_sub add_add
  fkeep blk1_of blk2_of PPre PPost PreS preS_eq fin_post pair_pre)
open Rv64mc.Gen.Verifier.Layout.Flushes.StateDerived (Link tmpl)

variable {env : Env}

/-- **`x` is in the terms' block of the `Form` at `f`.** -/
def TermBlk (m : MachineState) (f x : Word) : Prop :=
  (vecPtr m f).toNat ≤ x.toNat ∧ x.toNat < (vecPtr m f).toNat + 40 * (vecLen m f).toNat

/-- **The `Vec<Form>` at `s` in `M` holds only memory allocated since the entry `m`**, or `npc`'s (`a1`) and `nfp`'s
    (`a2`) terms' blocks at entry. -/
def Foot1 (env : Env) (m : MachineState) (regs : Reg → Word) (M : MachineState) (s : Word) : Prop :=
  ∀ x, InFoot M s x → (env.next m).toNat ≤ x.toNat ∨ TermBlk m (regs .x11) x ∨ TermBlk m (regs .x12) x

/-- The postcondition: `StateDerivedT.PostT`, and `self` grown only by memory allocated during the call and by
    `npc`'s and `nfp`'s terms' blocks at entry. -/
def PostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧ ∀ x : Word, FFoot m' (regs .x10) x →
    FFoot m (regs .x10) x ∨ (env.next m).toNat ≤ x.toNat ∨ TermBlk m (regs .x11) x ∨ TermBlk m (regs .x12) x

/-- **`Flushes::state_derived`, with where its result lies**, or the guest's abort. -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostF env) OutT AbortStop

/-- **The second contract gives the first.** -/
theorem SpecF.specT {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) :
    StateDerivedT.SpecT env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hfr, hst, hP, _⟩, hc⟩ =>
    ⟨⟨ha, hfr, hst, hP⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **The footprint of a vector of three `Form`s** whose buffer is `B`: the buffer, or a `Form`'s terms' block. -/
theorem foot3 {C : MachineState} {h B x : Word} (h8 : C.getMem (h + 8#64) = B) (h16 : C.getMem (h + 16#64) = 3#64)
    (hx : InFoot C h x) :
    (B.toNat ≤ x.toNat ∧ x.toNat < B.toNat + 72) ∨ ∃ i, i < 3 ∧ TermBlk C (B + BitVec.ofNat 64 (24 * i)) x := by
  have ep : vecPtr C h = B := by rw [vecPtr_eq, h8]
  have el : vecLen C h = 3#64 := by rw [vecLen_eq, h16]
  unfold InFoot at hx
  rw [ep, el] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨i, hi, h1, h2⟩
  · exact .inl ⟨h1, by simpa using h2⟩
  · exact .inr ⟨i, by simpa using hi, h1, h2⟩

/-- `B + 24 i` for `i < 3`. -/
theorem off3 (B : Word) : B + BitVec.ofNat 64 (24 * 0) = B ∧ B + BitVec.ofNat 64 (24 * 1) = B + 24#64 ∧
    B + BitVec.ofNat 64 (24 * 2) = B + 48#64 := by
  refine ⟨?_, rfl, rfl⟩
  simp

/-- **The first vector's footprint at instruction 34**: the first block, `constant`'s fresh terms, and `npc`'s and
    `nfp`'s terms' blocks. -/
theorem push_foot {m m1 m3 : MachineState} {top ret b : Word} {regs R3 : Reg → Word}
    {f3 : LeanVM.Protocol.Verifier.Form}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hS : env.Static m)
    (a1 : env.Frame (top + 18446744073709551504#64) (fun _ => False) (PairT.saved m top ret regs) m1)
    (a2 : (env.next m).toNat ≤ b.toNat) (a4 : b.toNat + (72#64).toNat = (env.next m1).toNat)
    (c1 : env.Frame (top + 18446744073709551504#64) (Term.Out R3 m1) m1 m3)
    (c2 : FormIn (env.next m1) (env.next m3) m3 b f3) (r3 : R3 .x10 = b) :
    Foot1 env m regs (chain1 m3 b top (m3.getMem (regs .x11)) (m3.getMem (regs .x11 + 8#64))
      (m3.getMem (regs .x11 + 16#64)) (m3.getMem (regs .x12)) (m3.getMem (regs .x12 + 8#64))
      (m3.getMem (regs .x12 + 16#64))) (top + 18446744073709551504#64) := by
  generalize hC : chain1 m3 b top (m3.getMem (regs .x11)) (m3.getMem (regs .x11 + 8#64))
    (m3.getMem (regs .x11 + 16#64)) (m3.getMem (regs .x12)) (m3.getMem (regs .x12 + 8#64))
    (m3.getMem (regs .x12 + 16#64)) = C
  obtain ⟨⟨-, -, ⟨ha1, -⟩, -⟩, -, -, ⟨hn1, hn2⟩, ⟨hp1, hp2⟩, -, -, -, -⟩ := hpre
  rw [h2] at ha1 hn1 hp1
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have n1 := a1.1
  have n3 := c1.1
  have x3 := c1.2.1
  simp only [BitVec.toNat_ofNat] at a4
  obtain ⟨S1, -, S3, -⟩ := PairT.saved_ok (top := top) (ret := ret) (regs := regs) (out := Tactic.F) (by omega) hnx hS
  rw [S3] at n1
  obtain ⟨cg, -, c32, c40, -, c56, c64, -, s8, s16⟩ := chain1_get (M := m3) (B := b) (top := top)
    (v0 := m3.getMem (regs .x11)) (v8 := m3.getMem (regs .x11 + 8#64)) (v16 := m3.getMem (regs .x11 + 16#64))
    (w0 := m3.getMem (regs .x12)) (w8 := m3.getMem (regs .x12 + 8#64)) (w16 := m3.getMem (regs .x12 + 16#64))
    (by omega) (by omega)
  rw [hC] at cg c32 c40 c56 c64 s8 s16
  have o3 : ∀ x : Word, Term.Out R3 m1 x → (env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next m1).toNat :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r3] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have F3 : env.Frame top Tactic.F m m3 := (S1.trans a1 (by
    rw [top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)]; omega) fun _ h => h.elim).trans
    c1 (by rw [top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)]; omega)
    fun x hx => .inr (.inl (by have := o3 x hx; rw [S3] at *; omega))
  have k3 : ∀ x : Word, top.toNat ≤ x.toNat → m3.getMem x = m.getMem x := fun x hx => F3.2.2 x fun hw => by
    rcases hw with hw | hw | hw | hw
    · omega
    · have := F3.2.1; omega
    · rw [hw] at hx; omega
    · exact hw
  have en : ∀ x : Word, ∀ k, k ≤ 16 → top.toNat ≤ x.toNat → x.toNat + 24 ≤ 0xc0000000 →
      m3.getMem (x + BitVec.ofNat 64 k) = m.getMem (x + BitVec.ofNat 64 k) := fun x k hk h1 h2 =>
    k3 _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have eb : ∀ k, k ≤ 16 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have p0 : vecPtr C b = vecPtr m3 b := by
    rw [vecPtr_eq, vecPtr_eq]; exact cg _ (by rw [eb 8 (by omega)]; omega) (by rw [eb 8 (by omega)]; omega)
  have l0 : vecLen C b = vecLen m3 b := by
    rw [vecLen_eq, vecLen_eq]; exact cg _ (by rw [eb 16 (by omega)]; omega) (by rw [eb 16 (by omega)]; omega)
  have q1 : vecPtr C (b + 24#64) = vecPtr m (regs .x11) := by
    rw [vecPtr_eq, vecPtr_eq, add_add (d := 32#64) rfl, c32]; exact en _ 8 (by omega) (by omega) (by omega)
  have r1 : vecLen C (b + 24#64) = vecLen m (regs .x11) := by
    rw [vecLen_eq, vecLen_eq, add_add (d := 40#64) rfl, c40]; exact en _ 16 (by omega) (by omega) (by omega)
  have q2 : vecPtr C (b + 48#64) = vecPtr m (regs .x12) := by
    rw [vecPtr_eq, vecPtr_eq, add_add (d := 56#64) rfl, c56]; exact en _ 8 (by omega) (by omega) (by omega)
  have r2 : vecLen C (b + 48#64) = vecLen m (regs .x12) := by
    rw [vecLen_eq, vecLen_eq, add_add (d := 64#64) rfl, c64]; exact en _ 16 (by omega) (by omega) (by omega)
  have fb := StateDerivedT.FormIn.terms c2
  obtain ⟨z0, z1, z2⟩ := off3 b
  intro x hx
  rcases foot3 (B := b) (by rw [add_add rfl]; exact s8) (by rw [add_add rfl]; exact s16) hx with
    ⟨h1, -⟩ | ⟨i, hi, h1, h2⟩
  · exact .inl (by omega)
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [z0, p0, l0] at h1 h2
      exact .inl (by rcases fb with h | h <;> omega)
    · simp only [z1, q1, r1] at h1 h2
      exact .inr (.inl ⟨h1, h2⟩)
    · simp only [z2, q2, r2] at h1 h2
      exact .inr (.inr ⟨h1, h2⟩)

/-- **The first vector's footprint is kept from instruction 34 to 53** (`alloc`, `constant` and the two `col`s): its
    header and its footprint, below `NEXT`, are. -/
theorem foot1_keep {m M m1 m3 m4 m5 : MachineState} {top b : Word} {regs R3 R4 R5 : Reg → Word}
    (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hH : HeldT env M (regs .x10) (top + 18446744073709551504#64))
    (hft : ∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat)
    (a1 : env.Frame (top + 18446744073709551504#64) (fun _ => False) M m1) (a2 : (env.next M).toNat ≤ b.toNat)
    (a4 : b.toNat + (72#64).toNat = (env.next m1).toNat)
    (c1 : env.Frame (top + 18446744073709551504#64) (Term.Out R3 m1) m1 m3)
    (d1 : env.Frame (top + 18446744073709551504#64) (Term.Out R4 m3) m3 m4)
    (e1 : env.Frame (top + 18446744073709551504#64) (Term.Out R5 m4) m4 m5)
    (r3 : R3 .x10 = b) (r4 : R4 .x10 = top + 18446744073709551528#64)
    (r5 : R5 .x10 = top + 18446744073709551552#64) (hf1 : Foot1 env m regs M (top + 18446744073709551504#64)) :
    Foot1 env m regs m5 (top + 18446744073709551504#64) := by
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have hnM := hF.2.1
  have hmM := hF.1
  have n1 := a1.1
  have n3 := c1.1
  have n4 := d1.1
  have n5 := e1.1
  have x5 := e1.2.1
  have hE := hW.heapEnd_le
  simp only [BitVec.toNat_ofNat] at a4
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have o3 : ∀ x : Word, Term.Out R3 m1 x → (env.next M).toNat ≤ x.toNat ∧ x.toNat < (env.next m1).toNat :=
    fun x hx => by unfold Term.Out InRange at hx; rw [r3] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have o4 : ∀ x : Word, Term.Out R4 m3 x → top.toNat - 88 ≤ x.toNat ∧ x.toNat < top.toNat - 64 := fun x hx => by
    have := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
    unfold Term.Out InRange at hx; rw [r4] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have o5 : ∀ x : Word, Term.Out R5 m4 x → top.toNat - 64 ≤ x.toNat ∧ x.toNat < top.toNat - 40 := fun x hx => by
    have := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    unfold Term.Out InRange at hx; rw [r5] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have kAll : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top.toNat - 112 ≤ x.toNat ∧ x.toNat < top.toNat - 88)) →
      m5.getMem x = M.getMem x := fun x hx => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
    rw [fkeep e1 (by omega) (by omega) hna (fun h => by have := o5 x h; omega),
      fkeep d1 (by omega) (by omega) hna (fun h => by have := o4 x h; omega),
      fkeep c1 (by omega) (by omega) hna (fun h => by have := o3 x h; omega),
      fkeep a1 (by omega) (by omega) hna id]
  obtain ⟨-, hsub⟩ := VecFormT.keep' hH.1 (by omega) (fun x l1 l2 => kAll x (.inr ⟨by omega, by omega⟩))
    fun x hx => kAll x (.inl (hft x hx))
  exact fun x hx => hf1 x (hsub x hx)

/-- **The second vector's footprint at `pair`'s call**: the second block and its `Form`s' terms, all allocated since
    the entry. -/
theorem pull_foot {m M : MachineState} {top B : Word} (hstk : 112 ≤ top.toNat)
    (hB' : B.toNat + 72 ≤ top.toNat - 112) (hB : Blk2 env m M B top) :
    ∀ x, InFoot (chain2 M B top) (top + 18446744073709551552#64) x → (env.next m).toNat ≤ x.toNat := by
  obtain ⟨b1, -, b3, -, -, -, bf0, bf1, bf2, -⟩ := hB
  have hlay := env.layout
  have hlt := (env.next M).isLt
  obtain ⟨cg, -, c32, c40, -, c56, c64, -, s8, s16⟩ := chain2_get (M := M) (B := B) (by omega) (by omega)
  have eB : ∀ k, k ≤ 16 → (B + BitVec.ofNat 64 k).toNat = B.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have p0 : vecPtr (chain2 M B top) B = vecPtr M B := by
    rw [vecPtr_eq, vecPtr_eq]
    exact cg _ (.inl (by rw [eB 8 (by omega)]; omega)) (.inl (by rw [eB 8 (by omega)]; omega))
  have l0 : vecLen (chain2 M B top) B = vecLen M B := by
    rw [vecLen_eq, vecLen_eq]
    exact cg _ (.inl (by rw [eB 16 (by omega)]; omega)) (.inl (by rw [eB 16 (by omega)]; omega))
  have q1 : vecPtr (chain2 M B top) (B + 24#64) = vecPtr M (top + 18446744073709551528#64) := by
    rw [vecPtr_eq, vecPtr_eq, add_add (d := 32#64) rfl, c32,
      add_add (d := 18446744073709551536#64) rfl]
  have r1 : vecLen (chain2 M B top) (B + 24#64) = vecLen M (top + 18446744073709551528#64) := by
    rw [vecLen_eq, vecLen_eq, add_add (d := 40#64) rfl, c40,
      add_add (d := 18446744073709551544#64) rfl]
  have q2 : vecPtr (chain2 M B top) (B + 48#64) = vecPtr M (top + 18446744073709551552#64) := by
    rw [vecPtr_eq, vecPtr_eq, add_add (d := 56#64) rfl, c56,
      add_add (d := 18446744073709551560#64) rfl]
  have r2 : vecLen (chain2 M B top) (B + 48#64) = vecLen M (top + 18446744073709551552#64) := by
    rw [vecLen_eq, vecLen_eq, add_add (d := 64#64) rfl, c64,
      add_add (d := 18446744073709551568#64) rfl]
  obtain ⟨z0, z1, z2⟩ := off3 B
  intro x hx
  rcases foot3 (B := B) (by rw [add_add rfl]; exact s8) (by rw [add_add rfl]; exact s16) hx with
    ⟨h1, -⟩ | ⟨i, hi, h1, h2⟩
  · omega
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [z0, p0, l0] at h1 h2; unfold From at bf0; rcases bf0 with h | h <;> omega
    · simp only [z1, q1, r1] at h1 h2; unfold From at bf1; rcases bf1 with h | h <;> omega
    · simp only [z2, q2, r2] at h1 h2; unfold From at bf2; rcases bf2 with h | h <;> omega

/-- `pair`'s second postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PairFootT.PostF env regs m r' m'

/-- **The return, from `pair`'s second postcondition**: `fin_post`'s, and where the result lies. -/
theorem fin_postF {m M m1 : MachineState} {top ret B : Word} {regs R' r1 : Reg → Word}
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hF : env.Frame top Tactic.F m M) (hsl : Slots M top ret regs)
    (hH : HeldT env M (regs .x10) (top + 18446744073709551504#64))
    (hf1 : Foot1 env m regs M (top + 18446744073709551504#64)) (hB : Blk2 env m M B top)
    (hFp : env.Frame (top + 18446744073709551504#64) (PairT.OutT R' (chain2 M B top)) (chain2 M B top) m1)
    (hP : PPostF env R' (chain2 M B top) r1 m1) (r10 : R' .x10 = regs .x10)
    (r11 : R' .x11 = top + 18446744073709551504#64) (r12 : R' .x12 = top + 18446744073709551552#64) :
    Slots m1 top ret regs ∧ env.Frame top (OutT regs m) m m1 ∧ ∀ r', PostF env regs m r' m1 := by
  unfold PPostF PairFootT.PostF at hP
  obtain ⟨hP1, hG⟩ := hP
  obtain ⟨s, F, hpost⟩ := fin_post hpre h2 hW hstk hF hsl hB hFp (by unfold PPost; exact hP1) r10
  refine ⟨s, F, fun r' => ⟨hpost r', ?_⟩⟩
  obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, hFF, -⟩ := hpre
  rw [h2] at ha1
  have b1 := hB.1
  have b3 := hB.2.2.1
  have bft := hB.2.2.2.2.2.2.2.2.2
  have hlay := env.layout
  have hge := hW.next_ge
  have htl := hW.top_le
  have hnM := hF.2.1
  have hmM := hF.1
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  obtain ⟨cg, -⟩ := chain2_get (M := M) (B := B) (top := top) (by omega) (by omega)
  have hnC : env.next (chain2 M B top) = env.next M := cg _ (by omega) (by omega)
  have kM : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) → M.getMem x = m.getMem x :=
    fun x hx => hF.2.2 x fun hw => by
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · rw [hw] at hx; omega
      · exact hw
  have kC : ∀ x : Word, (x.toNat < (env.next m).toNat ∨ top.toNat ≤ x.toNat) →
      (chain2 M B top).getMem x = m.getMem x := fun x hx => by
    rw [cg x (by omega) (by omega), kM x hx]
  obtain ⟨-, hsub⟩ := VecFormT.keep' (M := chain2 M B top) hH.1 (by rw [hnC])
    (fun b l1 l2 => cg b (.inr (by omega)) (.inl (by omega)))
    fun x hx => cg x (.inl (by have := bft x hx; omega)) (.inl (by have := bft x hx; omega))
  rw [r10, r11, r12] at hG
  intro x hx
  rcases hG x hx with h | h | h | h
  · exact .inl (PairFootT.FFoot.keep hFF (by rw [hnC]; omega) (fun b hb => kC b (.inl hb))
      (fun b h1 h2 => kC b (.inr (by omega))) x h)
  · rcases hf1 x (hsub x h) with h' | h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
  · exact .inr (.inl (pull_foot (by omega) (by omega) hB x h))
  · exact .inr (.inl (by rw [hnC] at h; omega))

set_option rv_sym.heap true in
/-- **From instruction 53 to the return**, `StateDerivedT.fin` with `pair`'s second contract. -/
theorem finF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {needP : Nat}
    (hpair : HoldsT env p L.pair.idx needP (PPre env) (PPostF env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) → Blk2 env m M (R .x9) top →
      Foot1 env m regs M (top + 18446744073709551504#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 106, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hB hf1
  have b1 := hB.1
  have b2 := hB.2.1
  have b3 := hB.2.2.1
  have hlay := env.layout
  have hnM := hF.2.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hB : True → Blk2 env m M (R .x9) top := fun _ => hB
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hf1 : True → Foot1 env m regs M (top + 18446744073709551504#64) := fun _ => hf1
  rv_symT hp with [_hL] using [hpair]
  · unfold PPre
    exact pair_pre (hpre trivial) h2 hW h16 (by omega) hF (hH trivial) (hB trivial) rfl rfl rfl rfl
  all_goals
    obtain ⟨⟨s1, s2, s3, s4, s5⟩, F2, hP⟩ :=
      fin_postF (hpre trivial) h2 hW (by omega) hF (hsl trivial) (hH trivial) (hf1 trivial) (hB trivial) hret1_14
        hret1_16 rfl rfl rfl
  · exact s1
  · exact ⟨⟨rfl, s2, s3, s4, s5, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, F2, hret1_15, hP _⟩

set_option rv_sym.heap true in
/-- **From instruction 34 to 53**, `StateDerivedT.mid` carrying the first vector's footprint. -/
theorem midF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC needP : Nat}
    (hal : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop))
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0)
    (hpair : HoldsT env p L.pair.idx needP (PPre env) (PPostF env) PairT.OutT AbortStop)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 + needP ≤ top.toNat) (hstC : env.stackLimit.toNat + 112 + needC ≤ top.toNat)
    (hstK : env.stackLimit.toNat + 112 + Constant.need ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Regs top regs R → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      HeldT env M (regs .x10) (top + 18446744073709551504#64) →
      (∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat) →
      Foot1 env m regs M (top + 18446744073709551504#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 68, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hH hft hf1
  have hlay := env.layout
  have hnM := hF.2.1
  have hmM := hF.1
  have hge := hW.next_ge
  have hE := hW.heapEnd_le
  rv_introT hR
  replace hpre : True → PreT env regs m := fun _ => hpre
  replace hH : True → HeldT env M (regs .x10) (top + 18446744073709551504#64) := fun _ => hH
  replace hsl : True → Slots M top ret regs := fun _ => hsl
  replace hft : True → ∀ x, InFoot M (top + 18446744073709551504#64) x → x.toNat < (env.next M).toNat :=
    fun _ => hft
  replace hf1 : True → Foot1 env m regs M (top + 18446744073709551504#64) := fun _ => hf1
  rv_symT hp stop [106] with [hL] using [hal, hconst 1, hcol, hpanic]
  obtain ⟨s5, F5, hH5, hB5⟩ := blk2_of (hpre trivial) h2 hW h16 (by omega) hF (hsl trivial) (hH trivial) (hft trivial)
    hret1_14 hret1_16 hret1_17 hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret4_14 hret4_16
    ⟨hret4_17, hret4_18⟩ hret5_14 hret5_16 ⟨hret5_17, hret5_18⟩ rfl rfl rfl
  have f5 := foot1_keep hW (by omega) hF (hH trivial) (hft trivial) hret1_14 hret1_16 hret1_18 hret3_14 hret4_14
    hret5_14 rfl rfl rfl (hf1 trivial)
  exact finF hp hL hpair hk hstop hstk hW h16 (hpre trivial) h2 _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ s5 F5 hret5_15
    (by rw [hret5_19, hret4_19, hret3_19, hret1_19, hcd]) hH5 hB5 f5

set_option rv_sym.heap true in
/-- **`Flushes::state_derived` is total, with where its result lies.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needP : Nat} (hnC : 112 + needC ≤ need) (hnK : 112 + Constant.need ≤ need)
    (hnP : 112 + needP ≤ need)
    (halloc : AllocSpecT env p L.alloc.idx 0) (hconst : ConstantAlT.specT env p L.constant.idx)
    (hcol : ColAlT.colSpecT env p L.col.idx needC) (hpair : PairFootT.SpecF env p L.pair.idx needP)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecF env p i need := by
  have hal' : HoldsT env p L.alloc.idx 0 AllocPre (AllocPost env) (Stop := AbortStop) :=
    halloc.mono_stop fun _ _ _ _ _ h => h.1
  have hpair' : HoldsT env p L.pair.idx needP (PPre env) (PPostF env) PairT.OutT AbortStop := by
    unfold PPre PPostF; exact hpair
  suffices h : HoldsT env p i need (PreS env) (PostF env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [68] with [hL, hnC, hnK, hnP] using [hal', hconst 1, hpanic]
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlay := env.layout
    have hA := hpre_8.nextAddr_ge
    have hE := hpre_8.heapEnd_le
    have hw1 : InWin env (regs .x11) 24 := hP.2.2.2.2.2.1.1.1
    have ha1 : (regs .x11).toNat % 8 = 0 := hP.2.2.2.2.2.1.1.2.1.2.1
    have hw2 : InWin env (regs .x12) 24 := hP.2.2.2.2.2.2.1.1.1
    have ha2 : (regs .x12).toNat % 8 = 0 := hP.2.2.2.2.2.2.1.1.2.1.2.1
    unfold InWin at hw1 hw2
    have e : ∀ x : Word, ∀ k, k ≤ 16 → x.toNat + 24 ≤ 0xc0000000 → (x + BitVec.ofNat 64 k).toNat = x.toNat + k :=
      fun x k hk hx => toNat_add_ofNat (by omega)
    have e18 := e (regs .x11) 8 (by omega) (by omega)
    have e116 := e (regs .x11) 16 (by omega) (by omega)
    have e28 := e (regs .x12) 8 (by omega) (by omega)
    have e216 := e (regs .x12) 16 (by omega) (by omega)
  all_goals try (apply inWindow_iff.2; first | (simp only [e18, e116, e28, e216]; omega) | omega)
  all_goals try (first | (simp only [e18, e116, e28, e216]; omega) | omega)
  obtain ⟨s1, F1, S1, H1⟩ := blk1_of hP hpre_2 hpre_8 hpre_7 (by omega) hpre_5 hpre_4 hret1_14 hret1_16 hret1_17
    hret1_18 hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 rfl
  have f1 := push_foot hP hpre_2 hpre_8 (by omega) hpre_5 hpre_4 hret1_14 hret1_16 hret1_18 hret3_14 hret3_16 rfl
  refine midF hp hL hal' (hconst := hconst) hcol hpanic hpair' hk hstop (by omega) (by omega) (by omega) hpre_8
    hpre_7 hP hpre_2 _ _ ?_ s1 F1 S1 ?_ H1 (fun x hx => VecFormT.foot_lt H1.1 hx) f1
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [MachineState.code_setMem, hret3_19, hret1_19]

end Rv64mc.Proof.Layout.StateDerivedFootT

/-- info: 'Rv64mc.Proof.Layout.StateDerivedFootT.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.StateDerivedFootT.totalF
