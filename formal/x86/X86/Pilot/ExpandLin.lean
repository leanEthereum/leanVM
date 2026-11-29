module

public import X86.Pilot.ExpandCase
import all X86.Pilot.ExpandWalks

/-!
# `constraints::expand`'s pool task (`New_call_23`): the `Lin`'s header

From an even column's `Lin` header (`AtJ2`, 49): an empty `Lin` zeroes the accumulators' spill and calls `reduce`
(`AtR`); else the term loop's head with zero accumulators (`TH` at 0) (`jStep`). Also the header's place (`hdr`).
-/

namespace X86.Pilot.ExpandLin

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandGeo X86.Pilot.ExpandHead X86.Pilot.ExpandCase X86.Pilot.ExpandCalls2

@[expose] public section

/-- A word apart from a walk's writes, as intervals. -/
theorem outLim {g x : Nat} {lim : List (Nat × Nat × Nat)} {o : Nat}
    (hl : lim.all (fun q => decide (q.2.2 ≤ o) || decide (o + 8 ≤ q.2.1)) = true)
    (h : ∃ q ∈ lim, g + q.2.1 ≤ x ∧ x < g + q.2.2) : x < g + o ∨ g + o + 8 ≤ x := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

theorem shl3 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem mul8 (b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

section
variable [Host]

/-- An even column's `Lin` header: 24 bytes of `form`'s header or its group, its words the `Lin`'s terms and count. -/
theorem hdr {m : MachineData} (hpre : Pre m) {v : Nat} (hge : sOf m ≤ v) (hlt : v < eOf m) (hev : cOf m v % 2 = 0) :
    Mapped m.dmem (linHdr m (cOf m v)) 24 ∧ NoWrap (linHdr m (cOf m v)) 24 ∧
      Apart (linHdr m (cOf m v)) 24 (T m) 984 ∧
      Apart (linHdr m (cOf m v)) 24 (outV m (sOf m)) (128 * (eOf m - sOf m)) ∧
      word m.dmem (linHdr m (cOf m v) + BitVec.ofNat 64 8) = (linOf m (cOf m v)).1 ∧
      (word m.dmem (linHdr m (cOf m v) + BitVec.ofNat 64 16)).toNat = (linOf m (cOf m v)).2 := by
  have hS := sep hpre
  by_cases h0 : cOf m v = 0
  · have tF := hS.tF
    have oF := hS.oF
    have f0 := hpre.fNw
    have u0 := hpre.oNw
    have hk := hpre.kNw
    unfold Apart at tF oF
    unfold NoWrap at f0 u0 hk
    have hl : linHdr m (cOf m v) = formP m := by unfold linHdr; simp [h0]
    have hL : linOf m (cOf m v) = (fw m 8, (fw m 16).toNat) := by unfold linOf; simp [h0]
    rw [hl, hL]
    refine ⟨mapped_sub hpre.fMap hpre.fNw (Nat.le_refl _) (by omega), by unfold NoWrap; omega,
      by unfold Apart; omega, by unfold Apart; omega, rfl, rfl⟩
  · have hj : cOf m v / 2 - 1 < grN m := ((hpre.items v hge hlt).even hev).1 h0
    have hc2 : 1 ≤ cOf m v / 2 := by omega
    have tG := hS.tG
    have oG := hS.oG
    have g0 := hpre.gNw
    have u0 := hpre.oNw
    have hk := hpre.kNw
    unfold Apart at tG oG
    unfold NoWrap at g0 u0 hk
    have hl : linHdr m (cOf m v) = grP m + BitVec.ofNat 64 (32 * (cOf m v / 2 - 1) + 8) := by
      unfold linHdr; simp [h0]
    have hL : linOf m (cOf m v) = (grW m (cOf m v / 2 - 1) 16, (grW m (cOf m v / 2 - 1) 24).toNat) := by
      unfold linOf; simp [h0]
    have e : (grP m + BitVec.ofNat 64 (32 * (cOf m v / 2 - 1) + 8)).toNat =
        (grP m).toNat + 32 * (cOf m v / 2 - 1) + 8 :=
      toNat_add_ofNat _ _ (by omega)
    rw [hl, hL]
    refine ⟨mapped_sub hpre.gMap hpre.gNw (by omega) (by omega), by unfold NoWrap; omega,
      by unfold Apart; omega, by unfold Apart; omega, ?_, ?_⟩
    · unfold grW
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · unfold grW
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The `Lin`'s header**: empty to `reduce` of zeros, else the term loop's head. -/
theorem jStep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {v : Nat} (st : MachineState) (hA : AtJ2 k m v st) :
    Eventually (step1 Host.exe) (fun st' => TH k m v 0 st' ∨ AtR k m v st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hA.base
  have hk := hB.fix.kept
  have hge := hA.ge
  have hlt := hA.lt
  have hev := hA.even
  obtain ⟨hcl, hbl, hvl⟩ := cb_lt hpre hlt
  have hrows := (hpre.items v hge hlt).rows
  have hrl : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  obtain ⟨hmH, hnH, hTH, hOH, hw8, hw16⟩ := hdr hpre hge hlt hev
  obtain ⟨hmF, hnF⟩ := mapFB hpre hk
  have hTH' := hTH
  have hn' := hnH
  unfold Apart at hTH'
  unfold NoWrap at hn'
  let E := Env.ofMachine st.data [(FB m, 896), (linHdr m (cOf m v), 24)] (fun _ => 0) (Host.addrOf (k + 208)).toBitVec
  have a1 : Apart (FB m) 896 (linHdr m (cOf m v)) 24 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmH.of_kept hk, hnH⟩, trivial⟩ (by simp [E, a1])
  have hm : Match E SJ st.data := by
    have h0 : Match E (init [896, 24] [(.rsp, .ptr 0 96)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 96).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := FB m) (n := 896) rfl]; omega
    · show st.data.regs.get64 .rax = _
      rw [hA.rax, Env.base_eq (b := linHdr m (cOf m v)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
  have hl8 : (Sym.load 1 8 8).eval E = (linOf m (cOf m v)).1 :=
    (loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hmH hnH hTH hOH (by decide)).trans hw8
  have hl16 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 (linOf m (cOf m v)).2 := by
    rw [loadIn hpre (Nat.le_of_lt hlt) hB.frame hk rfl hmH hnH hTH hOH (by decide), ← hw16]
    exact toN _
  have hLl : (linOf m (cOf m v)).2 < 2 ^ 64 := by rw [← hw16]; exact BitVec.isLt _
  ok_split andL wJ_ok with s0si s0di s0sp s0r15 s0kp s0ret s0z s0ww s0rg
  ok_split andR wJ_ok with s1r12 s1r13 s1r15 s1sp s1kp s1w152 s1z s1some s1ww s1rg
  have hr13 : (Sym.reg .r13).eval E = BitVec.ofNat 64 (bOf m v) := hA.r13
  refine walk_then hp wJ hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.mono ?_ fun _ h => .inr h,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- An empty `Lin`: `reduce` of zeros.
    have hL0 : (linOf m (cOf m v)).2 = 0 := of_decide_eq_true (zCond hLl hl16 hc.1).symm
    have hf := frW hm1 hwf s0ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    refine redStep hred hpre hpc1 hge hlt (basec_keep hpre (Nat.le_of_lt hlt) (basec_of hB) hf
      (fun p hp => lwLim (by decide) hp) (keeps_reg hm1 s0kp (by simp)) (keeps_reg hm1 s0kp (by simp)) hm1.df
      (hm1.kept hwf)) hev ?_ ((keeps_reg hm1 s0kp (by simp)).trans hA.r12)
      ((hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 88)) ((hm1.regs .rsi _ s0si).trans (eval_ptr rfl 160))
      ((hm1.regs .rdi _ s0di).trans (eval_ptr rfl 416)) fun j hj => ?_
    · exact (keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96
    · rw [hL0, accW_zero]
      unfold fwd
      rw [hm1.word hwf (r := 0) (sz := 896) (by rw [s0rg]; rfl) rfl (o := 160 + 8 * j) (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp jz0 j (List.mem_range.mpr hj))]
      rfl
  · -- The term loop's head.
    have hLp : (linOf m (cOf m v)).2 ≠ 0 := fun h => by
      have := zCond hLl hl16 hc.1
      simp [h] at this
    have hf := frW hm' hwf s1ww (r := 0) (b := FB m) (sz := 896) rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 896 → word st'.data.dmem (FB m + BitVec.ofNat 64 o) = (loadSym wJ.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 896) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', hge, hlt, ⟨hev, Nat.pos_of_ne_zero hLp,
      (keepF hpre hf (o := 96) (by decide) fun p hp => outLim (by decide) hp).trans hA.w96, ?_, ?_, ?_, ?_⟩,
      fun r hr => ?_, base_keep hpre (Nat.le_of_lt hlt) hB hf (fun p hp => lwLim (by decide) hp)
        ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 96)) (keeps_reg hm' s1kp (by simp))
        (keeps_reg hm' s1kp (by simp)) hm'.df (hm'.kept hwf)⟩
    · unfold fwd
      rw [hw 152 (by decide), s1w152]
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 7) = _
      rw [hr13, mul8]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .r12 _ s1r12]
      show BitVec.ofNat 64 16 + (Sym.load 1 8 8).eval E = _
      rw [hl8, BitVec.add_comm]
    · rw [hm'.regs .r13 _ s1r13]
      show BinOp.apply .shl .W64 ((Sym.reg .r13).eval E) (BitVec.ofNat 64 3) = _
      rw [hr13, shl3, lt64 (n := bOf m v) (by omega)]
    · rw [hm'.regs .r15 _ s1r15, hl16]
      rfl
    · have hv := beq_iff_eq.mp (List.all_eq_true.mp jz r (List.mem_range.mpr hr))
      rw [hm'.vregs _ _ hv]
      rfl

end

end

end X86.Pilot.ExpandLin
