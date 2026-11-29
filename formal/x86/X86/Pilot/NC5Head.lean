module

public import X86.Pilot.NC5Slot

/-!
# `keccak_gkr::open::slices`' pool task: a slot's head

`s37`: the slot's words within the committed words (two traps the precondition excludes), its output's bytes
(`min(1024, len - 1024 j) * 16` rounded down to 1024, so 16384), to fold chunk 0, or with no folds to the latch.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_5 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem Wr_mono {m : MachineData} {j j' : Nat} (h : j ≤ j') {p : BitVec 64} (hp : Wr m j p) : Wr m j' p := by
  unfold Wr InRange at *
  have : 16384 * (j - sOf m) ≤ 16384 * (j' - sOf m) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The output chunk's bytes. -/
theorem obS_eval [Labels] {E : Env} {j : Nat} {L : BitVec 64} (h56 : E.load 0 56 8 = BitVec.ofNat 64 1024)
    (h48 : E.load 0 48 8 = L) (hsi : E.regs .rsi = BitVec.ofNat 64 j) (hL : 1024 * (j + 1) ≤ L.toNat) :
    obS.eval E = BitVec.ofNat 64 16384 := by
  have hsz : szS.eval E = BitVec.ofNat 64 (L.toNat - 1024 * j) := by
    simp only [szS, Sym.eval, BinOp.apply, low_W64, ext_W64, h56, h48, hsi]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    have := L.isLt
    omega
  have hm : (if (BitVec.ofNat 64 1024).ult (BitVec.ofNat 64 (L.toNat - 1024 * j)) then BitVec.ofNat 64 1024
      else BitVec.ofNat 64 (L.toNat - 1024 * j)) = BitVec.ofNat 64 1024 := by
    split
    · rfl
    · rename_i h
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq] at h
      have := L.isLt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
  simp only [obS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h56, hsz, hm]
  rfl

section
variable [Host]

/-- **A slot's head**: fold chunk 0, or with no folds the slot's latch. -/
theorem s37 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} (st : MachineState)
    (hP : H37 k m j st) : Eventually (step1 Host.exe) (fun st' => P83 k m j 0 st' ∨ P30 k m j st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hk := hP.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  have hge := hP.ge
  have hlt := hP.lt
  have h1 := hpre.hNw
  have h2 := hpre.hK
  unfold NoWrap at h1 hnF
  unfold Apart at h2
  have hmH : Mapped st.data.dmem (cw m 24) 24 := hpre.hMap.of_kept hk
  let E := Env.ofMachine st.data [(Fb m, 1256), (cw m 24, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hl : ∀ o v, (o, v) ∈ wsS m j → E.load 0 o 8 = v := fun o v hv => by
    have ho : o + 8 ≤ 1256 := by
      simp only [wsS, wsK, wsX, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
      omega
    rw [load_eq (r := 0) rfl hmF ho]
    exact hP.cf.word_at hv
  have h16 := hl 16 (cw m 24) (by simp [wsS, wsK])
  have h40 := hl 40 (cw m 8) (by simp [wsS, wsK])
  have h48 := hl 48 (cw m 48) (by simp [wsS, wsK])
  have h56 := (hl 56 (cw m 40) (by simp [wsS, wsK])).trans hpre.chunk
  have h32 := hl 32 (cw m 32) (by simp [wsS, wsK])
  have h8 := hl 8 (wP m j) (by simp [wsS])
  have hm : Match E S37 st.data := by
    have h0 : Match E (init [1256, 24] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hP.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (x := .load 0 16 8) (r := 1) (o := 0) (by
      show E.load 0 16 8 = _
      rw [h16, Env.base_eq (b := cw m 24) (n := 24) rfl]
      simp)
  have k1 := hpre.kNw
  have hjn : j * nN m + nN m ≤ eOf m * nN m := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
  have hwl := hpre.wLen
  have hcl := (cw m 8).isLt
  have hh : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (cw m 24 + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hmH ho]
    exact keepRd hpre (j := j) (by omega) hP.frame (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (Apart.part hpre.oH hpre.oNw hpre.hNw (o := o) (m := 8) ho (by
        have : 16384 * 1 ≤ 16384 * (eOf m - sOf m) := Nat.mul_le_mul_left _ (by omega)
        omega) (by omega)).symm
      (Apart.part hpre.hK.symm hpre.kNw hpre.hNw (o := o) (m := 8) ho (by decide) (by omega)).symm
  have heB : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hjn' : j * nN m < 2 ^ 64 := by omega
  have hrsi : E.regs .rsi = BitVec.ofNat 64 j := hP.rsi
  have hrbx : E.regs .rbx = word m.dmem (cw m 16) := hP.rbx
  have hmul : BitVec.ofNat 64 j * word m.dmem (cw m 16) = BitVec.ofNat 64 (j * nN m) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, nN]
    rw [Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]
  have cA : (SBool.cmp .ult .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rsi) (.reg .rbx))).eval E = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hrsi, hrbx, hmul, h40, BitVec.ult,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hjn', decide_eq_false_iff_not]
    omega
  have cB : (SBool.and (.not (.cmp .ult .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
      (.bin .mul .W64 (.reg .rsi) (.reg .rbx))))) (.not (.cmp .eq .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
      (.bin .mul .W64 (.reg .rsi) (.reg .rbx)))))).eval E = false := by
    have e : cw m 8 - BitVec.ofNat 64 (j * nN m) = BitVec.ofNat 64 ((cw m 8).toNat - j * nN m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, hrsi, hrbx, hmul, h40, e]
    simp only [BitVec.ult, BitVec.toNat_ofNat, beq_iff_eq, ← BitVec.toNat_inj, Bool.and_eq_false_iff,
      Bool.not_eq_false', decide_eq_true_eq, Width.bits, Nat.reducePow,
      show (word m.dmem (cw m 16)).toNat = nN m from rfl]
    omega
  have h0b : ∀ x : BitVec 64, (x == BitVec.ofNat 64 0) = decide (x.toNat = 0) := fun x => by
    by_cases h : x.toNat = 0 <;> simp [h, ← BitVec.toNat_inj]
  have cC : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E =
      decide (fN m = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, hh 16 (by decide),
      h0b]
    rfl
  have hL : 1024 * (j + 1) ≤ (cw m 48).toNat := by
    have := hpre.oLen
    have : 1024 * (j + 1) ≤ 1024 * eOf m := Nat.mul_le_mul_left _ hlt
    omega
  have hob := obS_eval h56 h48 hrsi hL
  have cD : (SBool.cmp .eq .W64 obS (.lit 0)).eval E = false := by
    show CmpOp.apply .eq .W64 (obS.eval E) (BitVec.ofNat 64 0) = false
    rw [hob]
    rfl
  have hoS : NC5Walks.oS.eval E = oS m j := by
    simp only [NC5Walks.oS, Sym.eval, BinOp.apply, low_W64, ext_W64, hrsi, h32, h56, oS]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, shiftCount,
      shiftMask, low, BitVec.toNat_setWidth, Width.bits, Nat.reducePow, Nat.shiftLeft_eq, Nat.reduceMod,
      Nat.reduceAnd, show j % 18446744073709551616 = j from Nat.mod_eq_of_lt (by omega)]
    omega
  have hfE : fE.eval E = fEnd m := by
    simp only [fE, Sym.eval, BinOp.apply, low_W64, ext_W64, hh 8 (by decide), hh 16 (by decide), fEnd, fA, fN]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  refine walk_then hp w37 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨_, hcs, _⟩ => ?_, fun st1 ⟨_, hcs, _⟩ => ?_,
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨_, hcs, _⟩ => ?_,
    fun st1 ⟨hm1, hcs, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · have h : (SBool.cmp .ult .W64 (.load 0 40 8) (.bin .mul .W64 (.reg .rsi) (.reg .rbx))).eval E = true := hcs.1
    rw [cA] at h
    cases h
  · have h : (SBool.and (.not (.cmp .ult .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
        (.bin .mul .W64 (.reg .rsi) (.reg .rbx))))) (.not (.cmp .eq .W64 (.reg .rbx) (.bin .sub .W64 (.load 0 40 8)
        (.bin .mul .W64 (.reg .rsi) (.reg .rbx)))))).eval E = true := hcs.1
    rw [cB] at h
    cases h
  · -- No folds: the slot done as it was.
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = true := hcs.1
    rw [cC] at h
    have hz := of_decide_eq_true h
    ok_split w37_2 with hkp hsp h72 hww hrg
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    simp only [List.mem_singleton, exists_eq_left] at hf1
    obtain ⟨hD, hW, -⟩ := stk_after hpre hge hlt hf1 fun p hp => by omega
    have hc0 := cur0 hpre hge hlt (hW j hP.frame)
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp)))).trans hP.rbx, hge, hlt,
      CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl, ?_, fun j' h1 h2 i hi z hz' h hh' => ?_,
      fun p hp' => (hW j hP.frame) p fun hx => hp' (Wr_mono (by omega) hx)⟩
    · rw [hm1.word hwf (r := 0) (o := 72) (sz := 1256) (by rw [hrg]; rfl) rfl (by decide), h72]
      exact hrsi
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2 | rfl
      · exact hD hP.done j' h1 h2 i hi z hz' h hh'
      · rw [hc0 i hi z hz' h hh', hz]
        simp
  · have h : (SBool.cmp .eq .W64 obS (.lit 0)).eval E = true := hcs.1
    rw [cD] at h
    cases h
  · -- Fold chunk 0.
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = false := hcs.2.1
    rw [cC] at h
    have hz := of_decide_eq_false h
    ok_split w37_4 with hkp hsp h13 h14 h15 h88 h80 h72 hww hrg
    have h24 := w37_24
    simp only [beq_iff_eq] at h24
    have hf1 := frN (Match.sameOutside_lim hm1 hwf hww (r := 0) (b := Fb m) (sz := 1256) rfl
      (by unfold NoWrap; omega) rfl) (by omega) (by simp)
    obtain ⟨hD, hW, -⟩ := stk_after hpre hge hlt hf1 fun p ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp only at h1 h2 <;> omega
    have hcfS : CallFrame m (Fb m) (wsS m j) st1.data := CallFrame.walk1 hP.cf hm1 hwf hww (r := 0) rfl rfl rfl
    have hwd : ∀ o, o + 8 ≤ 1256 → word st1.data.dmem (Fb m + BitVec.ofNat 64 o) =
        (loadSym w37.S4.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 1256)
      (by rw [hrg]; rfl) rfl ho
    have hcf : CallFrame m (Fb m) (wsJ m j) st1.data :=
      ⟨wa_cons ((hwd 72 (by decide)).trans (by rw [h72]; exact hrsi))
        (wa_cons ((hwd 80 (by decide)).trans (by rw [h80]; exact hfE))
          (wa_cons ((hwd 88 (by decide)).trans (by rw [h88]; exact hoS))
            (wa_cons ((hwd 24 (by decide)).trans (by
              rw [h24]
              show BinOp.apply .add .W64 (NC5Walks.oS.eval E) (obS.eval E) = _
              rw [hoS, hob]
              simp only [BinOp.apply, low_W64, ext_W64])) hcfS.words))), hcfS.df, hcfS.kept⟩
    refine ⟨hpc1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 8),
      (hm1.regs .rbx _ (beq_iff_eq.mp (List.all_eq_true.mp hkp .rbx (by simp)))).trans hP.rbx, hge, hlt, by omega,
      hcf, ?_, ?_, ?_, hD hP.done, fun p hp' => (hW j hP.frame) p fun hx => hp' (Wr_mono (by omega) hx),
      cur0 hpre hge hlt (hW j hP.frame)⟩
    · rw [hm1.regs .r13 _ h13]
      rfl
    · rw [hm1.regs .r14 _ h14]
      show E.load 1 8 8 = _
      rw [hh 8 (by decide)]
      simp [fS, fA]
    · rw [hm1.regs .r15 _ h15]
      show E.load 0 8 8 = _
      rw [h8]
      simp

end

end

end X86.Pilot.NC5Model
