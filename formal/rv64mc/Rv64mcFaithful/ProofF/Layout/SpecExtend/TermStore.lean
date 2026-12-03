/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.TermStore

  **A cloned term stored** (labels 85 to 89): the term `(monomial, c)` written at `A = q + 40 j` in the clone's terms'
  buffer (the block `qb`, in use, new since the form's start): its monomial's header `(|m|, pm, |m|)` and the
  coefficient's limbs. The memory part only: the clone's array grows by the term, the allocator and the static data
  are kept, and every word changed lies in the form's clone's write set (`Wf top lv`, `qb` outside `lv`).

  ## Main results

  * `term_store`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Keep

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier

/-- **A cloned term stored**: the five stores at `a0 … a4` (`A + 8 i`), inside the block `qb` in use and outside
`lv`, keep the allocator, the static data and the array before `A`, and add the term with its monomial's blocks
`nb`. -/
theorem term_store {env : EnvH} {top : Word} {lv lv'' : List Hole} {Mk Mc : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc Mc g lv'') (hsub : ∀ b ∈ lv, b ∈ lv'') (hfr : FrameW (Wf env top lv) Mk Mc)
    (hS : env.Static Mc) {q : Word} {len j : Nat} {qb : Hole} (hqb : qb ∈ lv'') (hqbn : qb ∉ lv)
    (hqa : qb.addr = q.toNat) (hqs : 40 * len ≤ qb.size) (hj : j < len)
    {ts : List (List Nat × LeanVM.Parameters.E)} {T : List (List Hole)} (hts : ts.length = j)
    (harr : ArrH 40 TermAtH Mc q ts T) (hT : ∀ b ∈ T.flatten, b ∈ lv'' ∧ b ≠ qb)
    {t : List Nat × LeanVM.Parameters.E} {nb : List Hole} {pm : Word} (hnb : BufH pm (8 * t.1.length) nb)
    (hnbl : ∀ b ∈ nb, b ∈ lv'' ∧ b ≠ qb) (hpm : pm.toNat + 8 * t.1.length < 2 ^ 64)
    (hw : ∀ i (h : i < t.1.length), t.1[i] < 2 ^ 64 ∧
      Mc.getMem (pm + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 t.1[i])
    (hl64 : t.1.length < 2 ^ 64) {c0 c1 : Word} (hc : Model.limbs t.2 = (c0, c1))
    {a0 a1 a2 a3 a4 : Word} (h0 : a0.toNat = q.toNat + 40 * j) (h1 : a1.toNat = q.toNat + 40 * j + 8)
    (h2 : a2.toNat = q.toNat + 40 * j + 16) (h3 : a3.toNat = q.toNat + 40 * j + 24)
    (h4 : a4.toNat = q.toNat + 40 * j + 32) :
    FrameW (Wf env top lv) Mk (((((Mc.setMem a0 (BitVec.ofNat 64 t.1.length)).setMem a1 pm).setMem a2
        (BitVec.ofNat 64 t.1.length)).setMem a3 c0).setMem a4 c1) ∧
      env.Static (((((Mc.setMem a0 (BitVec.ofNat 64 t.1.length)).setMem a1 pm).setMem a2
        (BitVec.ofNat 64 t.1.length)).setMem a3 c0).setMem a4 c1) ∧
      AllocAt env.alloc (((((Mc.setMem a0 (BitVec.ofNat 64 t.1.length)).setMem a1 pm).setMem a2
        (BitVec.ofNat 64 t.1.length)).setMem a3 c0).setMem a4 c1) g lv'' ∧
      ArrH 40 TermAtH (((((Mc.setMem a0 (BitVec.ofNat 64 t.1.length)).setMem a1 pm).setMem a2
        (BitVec.ofNat 64 t.1.length)).setMem a3 c0).setMem a4 c1) q (ts ++ [t]) (T ++ [nb]) := by
  set M4 := (((((Mc.setMem a0 (BitVec.ofNat 64 t.1.length)).setMem a1 pm).setMem a2
    (BitVec.ofNat 64 t.1.length)).setMem a3 c0).setMem a4 c1)
  have hcan := hA.1.2.2.1
  have hqk := hcan.block qb hqb
  have e1 := hA.1.1
  have e2 := hA.1.2.1
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  simp only [Hole.stop] at hqk
  have hlenq : 40 * (j + 1) ≤ 40 * len := Nat.mul_le_mul_left 40 hj
  -- every word outside `[A, A + 40)` is kept
  have hst : ∀ y : Word, (y.toNat < q.toNat + 40 * j ∨ q.toNat + 40 * j + 40 ≤ y.toNat) →
      M4.getMem y = Mc.getMem y := fun y hy => by
    simp only [M4]
    rw [getMem_setMem_nat (by omega), getMem_setMem_nat (by omega), getMem_setMem_nat (by omega),
      getMem_setMem_nat (by omega), getMem_setMem_nat (by omega)]
  -- `[A, A + 40)` lies in `qb`
  have hinq : ∀ y : Word, q.toNat + 40 * j ≤ y.toNat → y.toNat < q.toNat + 40 * j + 40 → qb.Mem y.toNat :=
    fun y hy1 hy2 => ⟨by omega, by simp only [Hole.stop]; omega⟩
  -- a word of another block in use is outside `[A, A + 40)`
  have hob : ∀ b ∈ lv'', b ≠ qb → ∀ y : Word, b.Mem y.toNat →
      y.toNat < q.toNat + 40 * j ∨ q.toNat + 40 * j + 40 ≤ y.toNat := by
    intro b hb hne y hy
    by_contra hc'
    exact hne (hcan.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hqb) hy
      (hinq y (by omega) (by omega)))
  have hW : ∀ y : Word, q.toNat + 40 * j ≤ y.toNat → y.toNat < q.toNat + 40 * j + 40 → Wf env top lv y :=
    fun y hy1 hy2 => .inr (.inr (.inr ⟨by omega, by omega, fun b hb hm => by
      have := hob b (hsub b hb) (fun e => hqbn (e ▸ hb)) y hm
      omega⟩))
  have hfr5 : FrameW (fun y : Word => q.toNat + 40 * j ≤ y.toNat ∧ y.toNat < q.toNat + 40 * j + 40) Mc M4 :=
    (((((FrameW.refl _ Mc).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩
  refine ⟨hfr.trans (hfr5.mono fun y hy => hW y hy.1 hy.2) fun _ h => h, ?_, ?_, ?_⟩
  · refine EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem (EnvH.static_setMem
      (EnvH.static_setMem hS ?_) ?_) ?_) ?_) ?_ <;> omega
  · refine allocAt_keep' hA hfr5 fun y hy => ⟨by omega, fun gh hgh hm => ?_⟩
    exact (hcan.hole_live hgh hqb).not_mem hm (hinq y hy.1 hy.2)
  · -- the array before `A`, then the new term
    have harr' : ArrH 40 TermAtH M4 q ts T := by
      refine harr.keepT (by omega) fun y hy => hst y ?_
      rcases hy with hy | ⟨b, hb, hm⟩
      · rw [hts] at hy; omega
      · exact hob b (hT b hb).1 (hT b hb).2 y hm
    refine harr'.snoc ?_
    have eA : ∀ o, o < 40 → (q + BitVec.ofNat 64 (40 * ts.length) + BitVec.ofNat 64 o).toNat =
        q.toNat + 40 * j + o := fun o ho => by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega), hts]
    have wq : ∀ (o : Nat) (a : Word), o < 40 → a.toNat = q.toNat + 40 * j + o →
        q + BitVec.ofNat 64 (40 * ts.length) + BitVec.ofNat 64 o = a := fun o a ho ha =>
      BitVec.eq_of_toNat_eq (by rw [eA o ho, ha])
    have r0 : M4.getMem a0 = BitVec.ofNat 64 t.1.length := by
      simp only [M4]
      rw [getMem_setMem_nat (by omega), getMem_setMem_nat (by omega), getMem_setMem_nat (by omega),
        getMem_setMem_nat (by omega), MachineState.getMem_setMem_eq]
    have r1 : M4.getMem a1 = pm := by
      simp only [M4]
      rw [getMem_setMem_nat (by omega), getMem_setMem_nat (by omega), getMem_setMem_nat (by omega),
        MachineState.getMem_setMem_eq]
    have r2 : M4.getMem a2 = BitVec.ofNat 64 t.1.length := by
      simp only [M4]
      rw [getMem_setMem_nat (by omega), getMem_setMem_nat (by omega), MachineState.getMem_setMem_eq]
    have r3 : M4.getMem a3 = c0 := by
      simp only [M4]
      rw [getMem_setMem_nat (by omega), MachineState.getMem_setMem_eq]
    have r4 : M4.getMem a4 = c1 := by simp only [M4]; rw [MachineState.getMem_setMem_eq]
    refine ⟨?_, ?_⟩
    · -- the monomial
      unfold UsizeVecAtH PVecAtH
      have hpar : ArrH 8 (fun M a n eb => (n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n) ∧ eb = []) M4 pm t.1
          (List.replicate t.1.length []) := by
        refine ⟨by simp, fun i hi hi' => ?_⟩
        obtain ⟨hlt, hwi⟩ := hw i hi
        refine ⟨⟨hlt, ?_⟩, by simp⟩
        have hy : (pm + BitVec.ofNat 64 (8 * i)).toNat = pm.toNat + 8 * i := toNat_add_ofNat (by omega)
        rw [hst _ ?_, hwi]
        rcases hnb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
        · omega
        · have hle := le_alignSize' (8 * t.1.length)
          exact hob b (hnbl b (by simp)).1 (hnbl b (by simp)).2 _
            ⟨by rw [hy]; omega, by simp only [Hole.stop]; rw [hy]; omega⟩
      have := VecAtH.of_arr (a := q + BitVec.ofNat 64 (40 * ts.length) + BitVec.ofNat 64 GenF.Layouts.VecUsizeE.f0)
        (cap := t.1.length) ?_ ?_ ?_ (le_refl _) hl64 hpm hnb hpar
      · simpa using this
      · rw [show GenF.Layouts.VecUsizeE.f0 = 0 from rfl, show GenF.Layouts.Vec.cap = 0 from rfl,
          BitVec.add_zero, BitVec.add_zero, show q + BitVec.ofNat 64 (40 * ts.length) = a0 from
          BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), hts, h0]), r0]
      · rw [show GenF.Layouts.VecUsizeE.f0 = 0 from rfl, show GenF.Layouts.Vec.ptr = 8 from rfl,
          BitVec.add_zero, wq 8 a1 (by omega) h1, r1]
      · rw [show GenF.Layouts.VecUsizeE.f0 = 0 from rfl, show GenF.Layouts.Vec.len = 16 from rfl,
          BitVec.add_zero, wq 16 a2 (by omega) h2, r2]
    · -- the coefficient
      unfold EAtH
      rw [hc, show GenF.Layouts.VecUsizeE.f1 = 24 from rfl, show GenF.Layouts.E.c0 = 0 from rfl,
        show GenF.Layouts.E.c1 = 8 from rfl, BitVec.add_zero, addN]
      have e24 : (q + BitVec.ofNat 64 (40 * ts.length + 24)).toNat = q.toNat + 40 * j + 24 := by
        rw [toNat_add_ofNat (by omega), hts]; omega
      rw [show q + BitVec.ofNat 64 (40 * ts.length + 24) = a3 from BitVec.eq_of_toNat_eq (by rw [e24, h3]),
        show a3 + 8#64 = a4 from BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h3, h4])]
      exact ⟨r3, r4⟩

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.term_store' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.term_store
