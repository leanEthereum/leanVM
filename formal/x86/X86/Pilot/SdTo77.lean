module

public import X86.Pilot.SdCall77
public meta import X86.Code.F.Statement_statement_digest_33f03de4
public meta import X86.Sym

/-!
# `statement_digest`: the head to the copy

`w64` from the head after `p` turns: the header's pair while `p < 8` (R14 neither zero nor the header's end), the
first cell at `p = 8` (R14 the end), the next cell after (R14 zero), R12 short of RBX in both (`to77`). `memSame`:
the loop's facts through a walk that writes nothing.
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4 X86.Pilot.SdWalks
open X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.PushKit

@[expose] public section

/-- An equality test of registers that held. -/
theorem cmpEqT [Labels] {E : Env} {a b : Reg64} (hc : (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval E = true) :
    E.regs a = E.regs b := by
  simp only [SBool.eval, Sym.eval, eqN, decide_eq_true_eq] at hc
  exact BitVec.eq_of_toNat_eq hc

/-- An equality test of registers that failed. -/
theorem cmpEqF [Labels] {E : Env} {a b : Reg64} (hc : (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval E = false) :
    E.regs a ≠ E.regs b := fun h => by
  simp only [SBool.eval, Sym.eval, eqN, decide_eq_false_iff_not] at hc
  exact hc (congrArg BitVec.toNat h)

/-- A zero test (`test r, r`) that failed. -/
theorem andF [Labels] {E : Env} {a : Reg64}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg a) (.reg a)) (.lit 0)).eval E = false) : E.regs a ≠ 0 := fun h => by
  simp only [SBool.eval, Sym.eval, andZ, eqN, decide_eq_false_iff_not] at hc
  exact hc (by rw [h]; rfl)

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- The loop's facts through a change of no byte. -/
theorem memSame {m : MachineData} {dw : Nat → BitVec 64} {d0 : DataMem} {c cw : BitVec 64} {bs : List UInt8}
    {d d' : MachineData} (h : ∀ q, d'.dmem.get? q = d.dmem.get? q) (hdf : d'.df = d.df)
    (mid : Mid Gv (wsL m dw c cw) (mH m d0) bs d) (reg : RegOk m c d.dmem)
    (lc : live d.dmem c = some (cw.toNat * 16)) :
    Mid Gv (wsL m dw c cw) (mH m d0) bs d' ∧ RegOk m c d'.dmem ∧ live d'.dmem c = some (cw.toNat * 16) := by
  have hf : SameOutside d.dmem d'.dmem (fun _ => False) := fun q _ => h q
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := MallocKit.live_eq hf fun _ _ h => h
  have hwd : ∀ a, word d'.dmem a = word d.dmem a := fun a => hf.word fun _ _ h => h
  refine ⟨Mid.walkX mid hf (fun q hq => by rw [h q]; exact hq) hdf (fun _ h => h.elim) (fun _ _ _ _ h => h),
    fun q hq => ?_, by rw [hlv]; exact lc⟩
  have := reg q hq
  simp only [capW, ptrW, hlv, hwd] at this ⊢
  exact this

/-- **The head to the copy.** -/
theorem to77 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {dw : Nat → BitVec 64}
    {d0 : DataMem} {c cw : BitVec 64} {p : Nat} (fx : Fx m dw d0 c cw) (st : MachineState)
    (hH : Hd k m dw d0 c cw p st) (hlt : p < 8 + (nC m + 1)) :
    Eventually stepX (fun st' => T77 k m dw d0 c cw p st' ∧ ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  have g := geo hpre.sp hpre.kNw
  have hZ := g.hZ; have hK := g.hK; have h0 := g.h0; have k0 := g.k0; have e0 := g.e0
  have hal := hpre.al
  obtain ⟨zM, zNw⟩ := kPart g hpre.kMap (fx.k0.trans hH.mid.cf.kept) (b := Z m) (n := 288)
    (by omega_only [hZ, hK, h0]) (by omega_only [hZ, hK, h0, k0])
  let E := Env.ofMachine st.data [(Z m, 288)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨zM, zNw⟩] []
  have hm : Match E S64 st.data := by match_with using [S64] [hH.rsp, hH.rbp] [hZ, hal, h0]
  ok_split w64_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19
  have cN := fx.cN
  have cL := fx.cL
  have c0 : c.toNat ≠ 0 := fun h => fx.c0 (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at cN
  have hbx : (st.data.regs.get64 .rbx).toNat = (c.toNat + 16 * (nC m + 1)) % 2 ^ 64 := by
    rw [hH.rbx, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := 16 * (nC m + 1)) (by show 16 * (nC m + 1) < 2 ^ 64; omega)]
  have h232 : (st.data.regs.get64 .r13).toNat = (Z m).toNat + 232 := by
    rw [hH.r13]; exact zN g (by omega_only [])
  -- the leaves: what each keeps, as for every turn
  have fin : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → writesWithin S [] = true →
      st1.data.regs.get64 .rsp = Z m + BitVec.ofNat 64 16 → st1.data.regs.get64 .rbp = Z m + BitVec.ofNat 64 48 →
      st1.data.regs.get64 .r13 = Z m + BitVec.ofNat 64 232 →
      st1.data.regs.get64 .rbx = c + BitVec.ofNat 64 (16 * (nC m + 1)) → st1.pc = Host.addrOf (k + 77) →
      st1.data.regs.get64 .r14 = srcP m c p →
      st1.data.regs.get64 .r15 = (if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (p + 1)) else 0) →
      st1.data.regs.get64 .r12 = (if p < 8 then c else c + BitVec.ofNat 64 (16 * (p - 8 + 1))) →
      Eventually stepX (fun st' => T77 k m dw d0 c cw p st' ∧
        ∀ q, st'.data.dmem.get? q = st.data.dmem.get? q) st1 := by
    intro S st1 hm1 hww hsp hbp h13 hbx' hpc h14 h15 h12
    have hq : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q =>
      hm1.sameOutside_within hwf hww q fun ⟨_, hp, _⟩ => by simp at hp
    obtain ⟨hM, hR, hL⟩ := memSame hq hm1.df hH.mid hH.reg hH.lc
    exact .done _ ⟨⟨hpc, hsp, hbp, h13, h14, h15, h12, hbx', hM, hR, hL, hlt⟩, hq⟩
  have hww1 : writesWithin w64.S1 [] = true := by simp only [writesWithin, a12, List.all_nil]
  have hww2 : writesWithin w64.S2 [] = true := by simp only [writesWithin, a18, List.all_nil]
  rcases Nat.lt_or_ge p 8 with h8 | h8
  · -- the header's pair
    have h14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 (104 + 16 * p) := by
      rw [hH.r14]; simp only [show p ≤ 8 by omega, ↓reduceIte]
    have h12 : st.data.regs.get64 .r12 = c := by rw [hH.r12]; simp only [show p ≤ 8 by omega, ↓reduceIte]
    have z14 : (st.data.regs.get64 .r14).toNat = (Z m).toNat + (104 + 16 * p) := by
      rw [h14]; exact zN g (by omega)
    walk_open hp w64 hwf hH.pc hm [] []
    · exfalso; leaf_only hc [z14] [hZ, h0, e0]
    · exfalso; leaf_only hc [z14] [hZ, h0, e0]
    · exfalso; leaf_only hc [z14, h232] [hZ, h0, e0, h8]
    · exfalso; leaf_only hc [z14, h232] [hZ, h0, e0, h8]
    · have r14' : st'.data.regs.get64 .r14 = srcP m c p := by
        rw [reg_all hm' a14 (q := .r14) (by simp)]
        show st.data.regs.get64 .r14 = _
        rw [h14]; simp only [srcP, h8, ↓reduceIte]
      have r15' : st'.data.regs.get64 .r15 = if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (p + 1)) else 0 := by
        rw [reg_of hm' a17]
        show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 16) = _
        rw [h14]
        simp only [BinOp.apply, low_W64, ext_W64, h8, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 104 + 16 * p + 16 = 104 + 16 * (p + 1) by omega]
      have r12' : st'.data.regs.get64 .r12 = if p < 8 then c else c + BitVec.ofNat 64 (16 * (p - 8 + 1)) := by
        rw [reg_all hm' a14 (q := .r12) (by simp)]
        show st.data.regs.get64 .r12 = _
        rw [h12]; simp only [h8, ↓reduceIte]
      exact fin _ _ hm' hww2 ((reg_of hm' a16).trans (eval_ptr rfl 16)) ((reg_of hm' a15).trans (eval_ptr rfl 48))
        ((reg_all hm' a14 (q := .r13) (by simp)).trans hH.r13) ((reg_all hm' a14 (q := .rbx) (by simp)).trans hH.rbx)
        hpc' r14' r15' r12'
  · rcases Nat.lt_or_ge 8 p with h9 | h9
    · -- the next cell
      have h14 : st.data.regs.get64 .r14 = 0 := by rw [hH.r14]; simp only [show ¬p ≤ 8 by omega, ↓reduceIte]
      have h12 : st.data.regs.get64 .r12 = c + BitVec.ofNat 64 (16 * (p - 8)) := by
        rw [hH.r12]; simp only [show ¬p ≤ 8 by omega, ↓reduceIte]
      have z14 : (st.data.regs.get64 .r14).toNat = 0 := by rw [h14]; rfl
      have z12 : (st.data.regs.get64 .r12).toNat = c.toNat + 16 * (p - 8) := by
        rw [h12, toNat_add_ofNat _ _ (by omega_only [cN, cL, c0, hlt, h9])]
      have hne : st.data.regs.get64 .r12 ≠ st.data.regs.get64 .rbx := fun h => by
        have := congrArg BitVec.toNat h
        rw [z12, hbx] at this
        omega_only [this, cN, cL, c0, hlt, h9]
      walk_open hp w64 hwf hH.pc hm [] []
      · exact absurd (cmpEqT hc.1) hne
      · have r14' : st'.data.regs.get64 .r14 = srcP m c p := by
          rw [reg_of hm' a10]
          show st.data.regs.get64 .r12 = _
          rw [h12]; simp only [srcP, show ¬p < 8 by omega, ↓reduceIte]
        have r15' : st'.data.regs.get64 .r15 = if p < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (p + 1)) else 0 := by
          rw [reg_of hm' a11]; simp only [show ¬p < 8 by omega, ↓reduceIte]; rfl
        have r12' : st'.data.regs.get64 .r12 = if p < 8 then c else c + BitVec.ofNat 64 (16 * (p - 8 + 1)) := by
          rw [reg_of hm' a9]
          show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r12) = _
          rw [h12]
          simp only [BinOp.apply, low_W64, ext_W64, show ¬p < 8 by omega, ↓reduceIte]
          rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (p - 8) + 16 = 16 * (p - 8 + 1) by omega]
        exact fin _ _ hm' hww1 ((reg_of hm' a8).trans (eval_ptr rfl 16)) ((reg_of hm' a7).trans (eval_ptr rfl 48))
          ((reg_all hm' a6 (q := .r13) (by simp)).trans hH.r13) ((reg_all hm' a6 (q := .rbx) (by simp)).trans hH.rbx)
          hpc' r14' r15' r12'
      · exact absurd h14 (andF hc.2.2.1)
      · exact absurd h14 (andF hc.2.2.1)
      · exact absurd h14 (andF hc.2.1)
    · -- the first cell
      have hp8 : p = 8 := by omega
      subst hp8
      have h14 : st.data.regs.get64 .r14 = Z m + BitVec.ofNat 64 232 := by rw [hH.r14]; rfl
      have h12 : st.data.regs.get64 .r12 = c := by rw [hH.r12]; rfl
      have z14 : (st.data.regs.get64 .r14).toNat = (Z m).toNat + 232 := by rw [h14]; exact zN g (by omega_only [])
      have z12 : (st.data.regs.get64 .r12).toNat = c.toNat := by rw [h12]
      have hne : st.data.regs.get64 .r12 ≠ st.data.regs.get64 .rbx := fun h => by
        have := congrArg BitVec.toNat h
        rw [z12, hbx] at this
        omega_only [this, cN, cL, c0]
      walk_open hp w64 hwf hH.pc hm [] []
      · exfalso; leaf_only hc [z14] [hZ, h0, e0]
      · exfalso; leaf_only hc [z14] [hZ, h0, e0]
      · exact absurd (cmpEqT hc.1) hne
      · have r14' : st'.data.regs.get64 .r14 = srcP m c 8 := by
          rw [reg_of hm' a10]
          show st.data.regs.get64 .r12 = _
          rw [h12]; simp only [srcP, show ¬(8 : Nat) < 8 by omega, ↓reduceIte]; exact (BitVec.add_zero _).symm
        have r15' : st'.data.regs.get64 .r15 = if 8 < 8 then Z m + BitVec.ofNat 64 (104 + 16 * (8 + 1)) else 0 := by
          rw [reg_of hm' a11]; rfl
        have r12' : st'.data.regs.get64 .r12 = if 8 < 8 then c else c + BitVec.ofNat 64 (16 * (8 - 8 + 1)) := by
          rw [reg_of hm' a9]
          show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r12) = _
          rw [h12]
          simp only [BinOp.apply, low_W64, ext_W64, show ¬(8 : Nat) < 8 by omega, ↓reduceIte]
          exact BitVec.add_comm _ _
        exact fin _ _ hm' hww1 ((reg_of hm' a8).trans (eval_ptr rfl 16)) ((reg_of hm' a7).trans (eval_ptr rfl 48))
          ((reg_all hm' a6 (q := .r13) (by simp)).trans hH.r13) ((reg_all hm' a6 (q := .rbx) (by simp)).trans hH.rbx)
          hpc' r14' r15' r12'
      · exact absurd (h14.trans hH.r13.symm) (cmpEqF hc.1)

end

end

end X86.Pilot.Sd
