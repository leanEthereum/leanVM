module

public import X86.Pilot.IsaFromIvTurn

/-!
# `Program::from`: an IV turn's end

From 226 (`AtR`): the IV loop's head at `w + 1`, or after the last word the call `keccak_hash(out + 128, ptr, len)`
(`AtK`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **At the call `keccak_hash`**: the vector holding the IV's bytes, its header's words in the arguments. -/
structure AtK (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Labels.label khL
  ret : retOf st.data = Host.addrOf (k + 235)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 8
  rdi : reg st.data .rdi = outOf m + BitVec.ofNat 64 128
  rsi : reg st.data .rsi = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288)
  rdx : reg st.data .rdx = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 296)
  rbx : reg st.data .rbx = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 280)
  r12 : reg st.data .r12 = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288)
  full : M1 m P (curF m (nOf m) 0) d2
  mid : Mid G (ws2 m P) (vm m d2) (ivB m (16 * nOf m)) st.data
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q

/-- **An IV turn's end.** -/
theorem ivBack {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d2 : MachineData}
    {w : Nat} {st : MachineState} (hA : AtR k m P d2 w st) :
    Eventually (stepX) (fun st' => AtV k m P d2 (w + 1) st' ∨ AtK k m P d2 st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have b16 := g.b16
  have hlt := hA.lt
  have hn := hpre.nLe
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre (hA.full.cf.kept.trans hA.mid.cf.kept)
  let E := Env.ofMachine st.data [(B G m, 464)] (fun _ => 0) (Host.addrOf (k + 235)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data := by match_with using [SF] [hA.rsp] [b16]
  ok_split w226_ok with a1 a2 a3 a4 a5 c1 c2 c3 c4 c5 c6 cw cr
  have hc : (SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .rbx))).eval E =
      decide (w + 1 = 16 * nOf m) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64]
    rw [show E.regs .r15 = BitVec.ofNat 64 (128 * nOf m) from hA.r15,
      show E.regs .rbx = BitVec.ofNat 64 (8 * w) from hA.rbx, BitVec.ofNat_add_ofNat]
    by_cases h : w + 1 = 16 * nOf m
    · simp only [h, decide_true, beq_iff_eq]
      congr 1
      omega_only [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega_only [this, h, hn, hlt]
  refine walk_then hp w226' hwf ⟨trivial, rfl, trivial⟩ hA.ip hm
    ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have h : lC.eval E = true := hc1.1
    rw [show lC.eval E = !(SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .rbx))).eval E from rfl,
      hc, Bool.not_eq_true', decide_eq_false_iff_not] at h
    have hww : writesWithin w226.S0 [] = true := by simp only [writesWithin, a4, List.all_nil]
    have hfw := hm1.sameOutside_within hwf hww
    refine ⟨hpc1, by omega_only [hlt, h], (reg_of hm1 a2).trans (eval_ptr rfl 16), ?_,
      (reg_all hm1 a3 (q := .rbp) (by simp)).trans hA.rbp, (reg_all hm1 a3 (q := .r12) (by simp)).trans hA.r12,
      (reg_all hm1 a3 (q := .r13) (by simp)).trans hA.r13, (reg_all hm1 a3 (q := .r14) (by simp)).trans hA.r14,
      (reg_all hm1 a3 (q := .r15) (by simp)).trans hA.r15, hA.full,
      Mid.walk0 hpre hA.full hA.mid hm1 hwf hww rfl rfl rfl, fun q hq => ?_⟩
    · refine (reg_of hm1 a1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (E.regs .rbx) = _
      rw [show E.regs .rbx = BitVec.ofNat 64 (8 * w) from hA.rbx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add_ofNat]
      congr 1
      omega_only []
    · rw [MallocKit.live_eq hfw (fun i hi ⟨p, hp, _⟩ => by cases hp) q]
      exact hA.lv q hq
  · have h : lC.eval E = false := hc1.1
    rw [show lC.eval E = !(SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 8) (.reg .rbx))).eval E from rfl,
      hc, Bool.not_eq_false', decide_eq_true_eq] at h
    have hfw := frR hm1 hwf cw (r := 0) rfl (by decide)
    have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hfw fun i hi hx => by
      obtain ⟨p, hp, h1, h2⟩ := hx
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      have fG' := (Pre.fr0 hpre (Kept.refl m.dmem)).2.2
      unfold Apart at fG'
      rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      omega_only [h1, h2, fG', hi]
    have hM1 := Mid.walk0 hpre hA.full hA.mid hm1 hwf cw rfl (by decide) (by simp [wordsAvoid, ws2, pushW, hdrW])
    have hfw0 : ∀ o, 16 ≤ o → o + 8 ≤ 464 → _root_.X86.word st1.data.dmem (B G m + BitVec.ofNat 64 o) =
        _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      keepW hfw (by have := fN; unfold NoWrap at this; omega_only [this, h2]) fun q ⟨p, hp, q1, q2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at q1 q2
        omega_only [q1, q2, h1]
    have ld : ∀ o, o + 8 ≤ 464 → E.load 0 o 8 = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl fM ho
    rw [h] at hM1
    obtain ⟨hpc1a, hret1⟩ := hpc1
    refine ⟨hpc1a, hret1, (reg_of hm1 c6).trans (eval_ptr rfl 8), ?_, ?_, ?_, ?_, ?_, hA.full, hM1,
      fun q hq => (hlv q).trans (hA.lv q hq)⟩
    · refine (reg_of hm1 c1).trans ?_
      rw [show (Sym.load 0 64 8).eval E = E.load 0 64 8 from rfl, ld 64 (by decide)]
      exact hA.mid.cf.words (64, outOf m + BitVec.ofNat 64 128)
        (List.mem_append_left _ (List.mem_append_right _ (.head _)))
    · refine (reg_of hm1 c2).trans ?_
      rw [show (Sym.load 0 288 8).eval E = E.load 0 288 8 from rfl, ld 288 (by decide),
        hfw0 288 (by decide) (by decide)]
    · refine (reg_of hm1 c3).trans ?_
      rw [show (Sym.load 0 296 8).eval E = E.load 0 296 8 from rfl, ld 296 (by decide),
        hfw0 296 (by decide) (by decide)]
    · refine (reg_of hm1 c4).trans ?_
      rw [show (Sym.load 0 280 8).eval E = E.load 0 280 8 from rfl, ld 280 (by decide),
        hfw0 280 (by decide) (by decide)]
    · refine (reg_of hm1 c5).trans ?_
      rw [show (Sym.load 0 288 8).eval E = E.load 0 288 8 from rfl, ld 288 (by decide),
        hfw0 288 (by decide) (by decide)]

end

end

end X86.Pilot.IsaFrom
