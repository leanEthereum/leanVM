module

public import X86.Pilot.BSNz68a

/-!
# `deferred::bytecode_sums`: the closures and the blocks' slots

The division (`div68`), the walk `w69` (the width at 176, the closures' words, `blocks = min(n, 128)`),
`__rust_alloc(24 blocks, 8)` by `ralloc_step`: to `A88` (`nz68`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
theorem ws_av69 (m : MachineData) :
    wordsAvoid (ws m) 0 240 [(0, 8, 16), (0, 72, 80), (0, 88, 152), (0, 176, 184)] = true := rfl

omit [XHost] [AllocModel] in
theorem trunc32N {n : Nat} (h : n < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

omit [XHost] [AllocModel] in
theorem mn_eval [Labels] (E : Env) {n : Nat} (hn : n < 2 ^ 64) (hr : E.regs .rcx = BitVec.ofNat 64 n) :
    (Sym.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128)) (.reg .rcx) (.lit 128)).eval E = BitVec.ofNat 64 (min n 128) := by
  show (if CmpOp.apply .ult .W64 (E.regs .rcx) (BitVec.ofNat 64 128) = true then E.regs .rcx
    else BitVec.ofNat 64 128) = _
  rw [hr, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  split
  · next h => simp only [decide_eq_true_eq] at h; congr 1; omega
  · next h => simp only [decide_eq_true_eq] at h; congr 1; omega

omit [XHost] [AllocModel] in
theorem t69_eval [Labels] (E : Env) {n : Nat} (hn : n < 2 ^ 64) (hr : E.regs .rcx = BitVec.ofNat 64 n) :
    t69.eval E = BitVec.ofNat 64 (8 * min n 128) := by
  show UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (Sym.eval E (.ite (.cmp .ult .W64 (.reg .rcx) (.lit 128))
    (.reg .rcx) (.lit 128))) (BitVec.ofNat 64 8)) = _
  rw [mn_eval E hn hr, mulN, trunc32N (by omega)]
  congr 1
  omega

/-- **The division, the closures, `__rust_alloc` of the blocks' slots**: to `A88`. -/
theorem nz68 {k D : Nat} : Nz68 k D := fun ⟨hp, hc⟩ m hpre w st0 h0' =>
  Eventually.bind (div68 hp hpre h0') fun st h => by
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hps := ps_lt hpre
  have hn64 : nW m < 2 ^ 64 := by unfold nW; omega_only [hps]
  have hnb : 0 < nB m := by have := hz.ps0; unfold nB nW; omega_only [this]
  have hnb' : nB m ≤ 128 := by unfold nB; omega_only []
  have hnw : 0 < 16 * nW m := by have := hz.ps0; unfold nW; omega_only [this]
  have hwk := h.wts.bk
  have hapw := hwk.apW hpre hnw
  have hwn := hwk.fresh.1
  have hwg := hwk.fresh.2.2.2
  unfold NoWrap at hwn
  unfold Apart at hapw hwg hBg
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 88)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S69 st.data := by match_with using [S69] [hrsp] [hal]
  ok_split w69_ok with e1kp e1ax e1dx e1si e1sp e1r15 e1ra l104 l96 l88 l144 l136 l128 l120 l112 l72 l176 e1ww e1rg
  ok_split w69_x with x1 x2
  walk_open hp w69 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => ((B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) ∨
      ((B m).toNat + 72 ≤ q.toNat ∧ q.toNat < (B m).toNat + 80) ∨
      ((B m).toNat + 88 ≤ q.toNat ∧ q.toNat < (B m).toNat + 152) ∨
      ((B m).toNat + 176 ≤ q.toNat ∧ q.toNat < (B m).toNat + 184)) :=
    (hm1.sameOutside_within hwf e1ww).mono fun q ⟨w', hw', b', sz', hbq, hq1, hq2⟩ => by
      have hw0 : w'.1 = 0 ∧ ((w'.2.1 = 8 ∧ w'.2.2 = 16) ∨ (w'.2.1 = 72 ∧ w'.2.2 = 80) ∨
          (w'.2.1 = 88 ∧ w'.2.2 = 152) ∨ (w'.2.1 = 176 ∧ w'.2.2 = 184)) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl | rfl | rfl <;> simp
      rw [hw0.1] at hbq
      simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      try simp only at hq1 hq2
      have := hw0.2
      omega_only [hq1, hq2, this]
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0])]
    omega_only [hq]
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf e1ww (r := 0) (sz := 240) rfl (ws_av69 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 e1sp).trans (eval_ptr rfl 8)
  have hrcx : E.regs .rcx = BitVec.ofNat 64 (nW m) := h.rcx
  have h24 : (Sym.bin .add .W64 t69 (.bin .mul .W64 t69 (.lit 2))).eval E = BitVec.ofNat 64 (24 * nB m) := by
    show BinOp.apply .add .W64 (t69.eval E) (BinOp.apply .mul .W64 (t69.eval E) (BitVec.ofNat 64 2)) = _
    rw [t69_eval E hn64 hrcx, mulN, addN]
    unfold nB
    congr 1
    omega
  have hdi1 : (reg st1.data .rdi).toNat = 24 * nB m := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 x1, h24, BitVec.toNat_ofNat]
    omega_only [hnb']
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 8 := reg_of hm1 e1si
  -- A word outside the walk's writes.
  have hkw1 : ∀ a : BitVec 64, a.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ (B m).toNat + 8 ∨ (B m).toNat + 232 ≤ a.toNat ∨
      ((B m).toNat + 16 ≤ a.toNat ∧ a.toNat + 8 ≤ (B m).toNat + 72) ∨ a.toNat = (B m).toNat + 80 ∨
      ((B m).toNat + 152 ≤ a.toNat ∧ a.toNat + 8 ≤ (B m).toNat + 176) ∨ (B m).toNat + 184 ≤ a.toNat) →
      word st1.data.dmem a = word st.data.dmem a := fun a ha ha' =>
    keepW hf1 ha fun q hq => by omega_only [hq, ha']
  have hw1 : ∀ o, o + 8 ≤ 240 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w69.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [e1rg]; rfl) rfl ho
  have hwm1 : Mapped st1.data.dmem w (16 * nW m) := hwk.fresh.2.2.1.of_kept hk1
  refine ralloc_step hpre hc.ra hcf1 hpc1 hsp1 hdi1 hsi1 (by omega_only [hnb])
    fun st2 hpc2 hsp2 hcf2 hcs2 hbk hfr2 hlv2 hk2 hF hwn2 => .done _ ⟨reg st2.data .rax, ?_⟩
  have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 240 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho1 ho2 => alloc_fword hpre hbk hfr2 hwn2 ho1 ho2
  have hfw0 : ∀ o, o + 8 ≤ 240 → (16 ≤ o ∧ o + 8 ≤ 72 ∨ o = 80 ∨ 152 ≤ o ∧ o + 8 ≤ 176 ∨ 184 ≤ o) →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho2 ho3 => by
    have e1 := fa0 hpre (o := o) (by omega_only [ho2])
    rw [hfw o (by omega_only [ho3]) ho2]
    exact hkw1 _ (by omega_only [e1, h0, h1, ho2, hk0]) (by rw [e1, hB]; omega_only [ho3, h0, hk0])
  have hap2 : Apart (reg st2.data .rax) (24 * nB m) w (16 * nW m) := fresh_apart hF (by omega_only [hnb]) hwm1
    hnw hwk.fresh.1
  have hap2' := hap2
  unfold Apart at hap2'
  have hlw : live st2.data.dmem w = some (16 * nW m) := by
    rw [hlv2 w (by have := hwm1 0 hnw; rwa [BitVec.add_zero] at this), hl1]; exact hwk.lv
  refine ⟨hpc2, ⟨hsp2, hcf2, ?_, ?_, (hfw0 80 (by decide) (by decide)).trans h.nf.out⟩, h.nz,
    ⟨⟨(hfw0 152 (by decide) (by decide)).trans h.wts.hd.1, (hfw0 160 (by decide) (by decide)).trans h.wts.hd.2.1,
      (hfw0 168 (by decide) (by decide)).trans h.wts.hd.2.2⟩, hwk.keep (hk1.trans hk2) (hlw.trans hwk.lv.symm), ?_⟩,
    ?_, hbk, hap2, rfl, ?_, ?_⟩
  · refine ((h.nf.fr.trans hf1B).trans hfr2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq)
    · exact hq
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (fresh_in hbk.fresh hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hwn2, h0, h1, hk0]), hwn2] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hlv2 q (hkm q hq), hl1 q]
    exact h.nf.lv q hq
  · intro i hi j hj
    have ea : (w + BitVec.ofNat 64 (16 * i + 8 * j)).toNat = w.toNat + (16 * i + 8 * j) :=
      toNat_add_ofNat _ _ (by omega_only [hwn, hi, hj])
    have e2 : word st2.data.dmem (w + BitVec.ofNat 64 (16 * i + 8 * j)) =
        word st1.data.dmem (w + BitVec.ofNat 64 (16 * i + 8 * j)) := by
      have b0 := base_nw (self := ‹AllocModel›)
      have hbn := hbk.fresh.1
      unfold NoWrap at b0 hbn
      refine keepW hfr2 (by omega_only [ea, hwn, hi, hj]) fun q hq => ?_
      rw [ea]
      rcases hq with hq | hq | hq
      · rw [inRange_iff hbn] at hq; omega_only [hq, hap2', hi, hj]
      · rw [inRange_iff b0] at hq; omega_only [hq, hwg, hi, hj]
      · rw [inRange_iff (by omega_only [hwn2, h0, h1, hk0]), hwn2] at hq
        omega_only [hq, hapw, hW, h0, hk0, hi, hj]
    rw [e2, hkw1 _ (by omega_only [ea, hwn, hi, hj]) (by rw [ea, hB]; omega_only [hapw, hW, h0, hk0, hi, hj])]
    exact h.wts.val i hi j hj
  · intro p hp'
    simp only [cloW, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hfw 72 (by decide) (by decide), hw1 72 (by decide), l72]; exact h.rdi
    · rw [hfw 88 (by decide) (by decide), hw1 88 (by decide), l88]; exact h.rcx
    · rw [hfw 96 (by decide) (by decide), hw1 96 (by decide), l96]; exact eval_ptr rfl 176
    · rw [hfw 104 (by decide) (by decide), hw1 104 (by decide), l104]; exact mn_eval E hn64 hrcx
    · rw [hfw 112 (by decide) (by decide), hw1 112 (by decide), l112]; exact h.rdi
    · rw [hfw 120 (by decide) (by decide), hw1 120 (by decide), l120]; exact h.rcx
    · rw [hfw 128 (by decide) (by decide), hw1 128 (by decide), l128]; exact h.rsi
    · rw [hfw 136 (by decide) (by decide), hw1 136 (by decide), l136]; exact h.r12
    · rw [hfw 144 (by decide) (by decide), hw1 144 (by decide), l144]; exact eval_ptr rfl 176
    · rw [hfw 176 (by decide) (by decide), hw1 176 (by decide), l176]; exact h.rax
  · rw [hcs2 _ rfl, reg_of hm1 x2]; exact h24
  · rw [hcs2 _ rfl, reg_of hm1 e1r15]; exact mn_eval E hn64 hrcx

end

end X86.Pilot.BS
