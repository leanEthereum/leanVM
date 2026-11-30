module

public import X86.Pilot.BSNzKit

/-!
# `deferred::bytecode_sums`: the weights, `from_iter`

The walk `w38` (`eq.len() >= 16 ps` by `NZ.cov`, else a trap), `from_iter(eq[3 ps..16 ps])` by its contract: to
`A50` (`nz38`), the weights the table's entries `3 ps..16 ps`.
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- The weights' slice ends below the top of the address space. `from_iter`'s contract reads the slice's end pointer
as a number above its start (`FromIter4.Pre.le`), which fails only if the eq block ends at `2^64` exactly with
`16 ps = 2^nv`. -/
def EndBelow (k D : Nat) : Prop :=
  ∀ m e st, Pre D m → A38 k D m e st → e.toNat + 16 * (16 * ps m) < 2 ^ 64

/-- **`from_iter`, the weights**: to `A50`. -/
theorem nz38 {k D : Nat} (htop : EndBelow k D) : Nz38 k D := fun ⟨hp, hc⟩ m hpre e st h => by
  have htp := htop m e st hpre h
  obtain ⟨hB, hW, h0, h1⟩ := geo hpre
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.nf.cf.kept
  have hk0 : stack + 1248 ≤ Kw D + 224 := by unfold Kw; omega
  have hz := hpre.nz h.nz
  have hps := ps_lt hpre
  have hps0 := hz.ps0
  have hcov := hz.cov
  have hv : nv m ≤ 58 := by unfold nv; omega_only [hz.p68]
  have hv2 : 2 ^ nv m ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) hv
  have hbk := h.eq.bk
  have hbn : 0 < 16 * 2 ^ nv m := by have := Nat.two_pow_pos (nv m); omega
  have hap := hbk.apW hpre hbn
  have hen := hbk.fresh.1
  have heg := hbk.fresh.2.2.2
  unfold NoWrap at hen
  unfold Apart at hap heg hBg
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm.of_kept hk, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.nf.rsp
  have hm : Match E S38 st.data := by match_with using [S38] [hrsp, h.r13] [hal]
  have hl : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq rfl (hBm.of_kept hk) ho
  have hl24 : E.load 0 24 8 = e := (hl 24 (by decide)).trans h.eq.hd.2.1
  have hl32 : E.load 0 32 8 = BitVec.ofNat 64 (2 ^ nv m) := (hl 32 (by decide)).trans h.eq.hd.2.2
  ok_split w38_ok with a0kp a0sp a0r13 a0mem a0rg a1kp a1dx a1si a1di a1sp a1r13 a1r14 a1ra a1ww a1rg
  walk_open hp w38 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc' : (SBool.and (.not (.cmp .ult .W64 (.reg .r14) (.load 0 32 8)))
        (.not (.cmp .eq .W64 (.reg .r14) (.load 0 32 8)))).eval E = true := hc1.1
    have hlt := ja_lt hc'
    have e1 : (Sym.load 0 32 8).eval E = BitVec.ofNat 64 (2 ^ nv m) := hl32
    have e2 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (16 * ps m) := h.r14
    rw [e1, e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hv2]),
      Nat.mod_eq_of_lt (by omega_only [hps])] at hlt
    omega_only [hlt, hcov]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8) :=
    hm1.sameOutside_range hwf a1ww (r := 0) (sz := 240) (lo := 8) (hi := 16) rfl (hBn.mono (by decide)) (by decide)
  have hf1B : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 232) := hf1.mono fun q hq => by
    rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
    rw [inRange_iff (by omega_only [hB, h0, h1, hk0]), hB]
    omega_only [hq]
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    X86.Cfg.CallFrame.walk1 h.nf.cf hm1 hwf a1ww (r := 0) (sz := 240) rfl (ws_av8 m) rfl
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 a1sp).trans (eval_ptr rfl 8)
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 224 := by
    rw [hsp1, fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 152 := (reg_of hm1 a1di).trans (eval_ptr rfl 152)
  have hsi1 : reg st1.data .rsi = e + BitVec.ofNat 64 (16 * (3 * ps m)) := by
    rw [show reg st1.data .rsi = _ from reg_of hm1 a1si]
    show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.regs .rbp)
      (BinOp.apply .mul .W64 (E.regs .rbp) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
    rw [hl24, show E.regs .rbp = BitVec.ofNat 64 (ps m) from h.rbp, mulN, addN, X86.Pilot.NC15Steps7.shl4,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hps])]
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 2
    omega
  have hdx1 : reg st1.data .rdx = e + BitVec.ofNat 64 (16 * (16 * ps m)) := by
    rw [show reg st1.data .rdx = _ from reg_of hm1 a1dx]
    show BinOp.apply .add .W64 (E.load 0 24 8) (BinOp.apply .shl .W64 (E.regs .r14) (BitVec.ofNat 64 4)) = _
    rw [hl24, show E.regs .r14 = BitVec.ofNat 64 (16 * ps m) from h.r14, X86.Pilot.NC15Steps7.shl4,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hps])]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hsiN : (reg st1.data .rsi).toNat = e.toNat + 16 * (3 * ps m) := by
    rw [hsi1, toNat_add_ofNat _ _ (by omega_only [hen, hcov, hps0])]
  have hdxN : (reg st1.data .rdx).toNat = e.toNat + 16 * (16 * ps m) := by
    rw [hdx1, toNat_add_ofNat _ _ htp]
  have hlen : FromIter4.lenOf st1.data = 16 * nW m := by
    unfold FromIter4.lenOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hsiN, hdxN]; omega_only []), hsiN, hdxN]
    unfold nW
    omega_only []
  have hcnt : FromIter4.cntOf st1.data = nW m := by unfold FromIter4.cntOf; rw [hlen]; omega_only []
  have hnw : 0 < nW m := by unfold nW; omega_only [hps0]
  have hw1 : (FromIter4.W st1.data).toNat = (rspOf m).toNat - 224 - (stack + 296) := by
    unfold FromIter4.W; rw [toNat_below (by omega_only [hs1, h0, hk0]), hs1]
  have hbo : (B m + BitVec.ofNat 64 152).toNat = (rspOf m).toNat - 80 := by
    rw [fa0 hpre (by decide)]; omega_only [h0, hk0]
  have hP : FromIter4.Pre st1.data := by
    refine ⟨by omega_only [hs1, h0, hk0], by rw [hs1]; have := hpre.al; omega_only [this, h0, hk0], ?_, ?_, ?_,
      by unfold FromIter4.srcOf; rw [hsiN, hdxN]; omega_only [], by rw [hlen]; unfold nW; omega_only [hps],
      by rw [hlen]; omega_only [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩
    all_goals try simp only [FromIter4.srcOf, FromIter4.outOf, hlen, hdi1]
    · exact (part_ok hpre.wMap hpre.wNw hkm (by omega_only [hw1, hW, h0, hk0])
        (by omega_only [hw1, hW, h0, hk0])).1
    · unfold NoWrap; omega_only [hw1, h0, h1, hk0]
    · unfold Apart; have := hpre.wG; unfold Apart at this; omega_only [this, hw1, hW, h0, hk0]
    · refine (mapped_sub hbk.fresh.2.2.1 hbk.fresh.1 ?_ ?_).of_kept hk1
      · rw [hsiN]; omega_only []
      · rw [hsiN]; unfold nW; omega_only [hcov]
    · unfold Apart; rw [hsiN, hw1]; unfold nW; omega_only [hap, hW, h0, hk0, hcov]
    · unfold Apart; rw [hsiN]; unfold nW; omega_only [heg, hcov]
    · unfold Apart; rw [hsiN, hbo]; unfold nW; omega_only [hap, hW, h0, h1, hk0, hcov]
    · exact (part_ok hBm hBn hkm (by omega_only [hbo, hB, h0, hk0]) (by omega_only [hbo, hB, h0, hk0])).1
    · unfold NoWrap; omega_only [hbo, h0, h1, hk0]
    · unfold Apart; omega_only [hbo, hw1, h0, hk0]
    · unfold Apart; omega_only [hbo, hBg, hB, h0, hk0]
  have hlen0 : FromIter4.lenOf st1.data ≠ 0 := by rw [hlen]; omega_only [hnw]
  let X : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
    InRange (FromIter4.W st1.data) (stack + 296) q ∨ InRange (B m + BitVec.ofNat 64 152) 24 q
  have hQ : ∀ d', FromIter4.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := by
    intro d' hq
    obtain ⟨-, -, -, hn, hfr, hsv⟩ := hq
    obtain ⟨-, hF, -, -⟩ := hn hlen0
    refine ⟨hfr.mono fun q hq => ?_, hsv⟩
    rcases hq with hq | hq | hq | hq
    · unfold FromIter4.outOf at hq
      rw [hdi1] at hq
      exact .inr (.inr (.inr hq))
    · exact .inl (fresh_in hF hq)
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
  have hlo : ∀ o, 8 ≤ o → (FromIter4.W st1.data).toNat + (stack + 296) ≤ (B m).toNat + o := fun o ho => by
    rw [hw1, hB]; omega_only [ho, h0, hk0]
  refine CallFrame.step (X := X) hcf1 hpc1 hc.fi hP hQ ?_ fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp' j hj
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    obtain ⟨hl1, hl2⟩ : 184 ≤ p.1 ∧ p.1 ≤ 232 := by
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    exact fbyte_miss hpre hkm (a := 152) (c := 24) (by omega_only [hl2, hj]) (by omega_only [hl1]) (by decide)
      (by decide)
      (hlo _ (by omega_only [hl1]))
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := (hQ _ hq).1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hq.2.2.2.2.2.2.1
  obtain ⟨hcap, hlenw, -, hn, -, -⟩ := hq
  obtain ⟨hne, hF, hA, hmv⟩ := hn hlen0
  have hb1 : FromIter4.blk st1.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 160) := by
    unfold FromIter4.blk FromIter4.outOf; rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hb1] at hne
  rw [hb1, hlen] at hF hA
  rw [hb1, hcnt] at hmv
  have hkw : ∀ o, 16 ≤ o → o + 8 ≤ 240 → (o + 8 ≤ 152 ∨ 176 ≤ o) →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho1 ho2 ho3 => (fword_keep hpre hkm hf2 (a := 152) (c := 24) ho2 ho3 (by decide) (by decide)
      (hlo o (by omega_only [ho1])) fun q hq => hq).trans
      (keepW hf1 (by rw [fa0 hpre (by omega_only [ho2])]; omega_only [h0, h1, ho2, hk0]) fun q hq => by
        rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
        rw [fa0 hpre (by omega_only [ho2])]; omega_only [hq, ho1])
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre hf1B
  have hl2 : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq => live_adds hF (by omega_only [hnw]) hA hq
  have hem1 : Mapped st1.data.dmem e (16 * 2 ^ nv m) := hbk.fresh.2.2.1.of_kept hk1
  have he0 : (st1.data.dmem.get? e).isSome := by have := hem1 0 hbn; rwa [BitVec.add_zero] at this
  refine ⟨word st2.data.dmem (B m + BitVec.ofNat 64 160), hpc2,
    ⟨rsp_back hsp1 hsp2, hcf2, ?_, ?_, (hkw 80 (by decide) (by decide) (by decide)).trans h.nf.out⟩, h.nz,
    ⟨⟨(hkw 16 (by decide) (by decide) (by decide)).trans h.eq.hd.1,
      (hkw 24 (by decide) (by decide) (by decide)).trans h.eq.hd.2.1,
      (hkw 32 (by decide) (by decide) (by decide)).trans h.eq.hd.2.2⟩,
      hbk.keep (hk1.trans hk2) ((hl2 e he0).trans (hl1 e))⟩,
    ⟨⟨?_, rfl, ?_⟩, NBlk.of_fresh hkm hF hne hA.1, ?_⟩,
    (fresh_apart hF (by omega_only [hnw]) hem1 hbn hbk.fresh.1).symm, ?_, ?_, ?_, ?_⟩
  · refine ((h.nf.fr.trans hf1B).trans hf2).mono fun q hq => ?_
    rcases hq with ((hq | hq) | hq | hq | hq | hq)
    · exact hq
    · exact .inl (frame_in hpre hq)
    · exact .inr (.inr (born_of hkm hq))
    · exact .inr (.inl hq)
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hw1, h0, h1, hk0]), hw1] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hbo, h0, h1, hk0]), hbo] at hq
      rw [inRange_iff (by omega_only [hW, h0, h1, hk0]), hW]
      omega_only [hq, h0, hk0]
  · intro q hq
    rw [hl2 q (hkm q hq), hl1 q]
    exact h.nf.lv q hq
  · have e1 := hcap
    unfold FromIter4.outOf at e1
    rw [hdi1, hcnt] at e1
    exact e1
  · have e1 := hlenw
    unfold FromIter4.outOf at e1
    rw [hdi1, hcnt, BitVec.add_assoc, ← BitVec.ofNat_add] at e1
    exact e1
  · intro i hi j hj
    rw [hmv i hi j hj]
    unfold FromIter4.srcOf
    rw [hsi1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hx : 3 * ps m + i < 2 ^ nv m := by unfold nW at hi; omega_only [hi, hcov]
    obtain ⟨t0, t1⟩ := h.tbl (3 * ps m + i) hx
    have ha : (e + BitVec.ofNat 64 (16 * (3 * ps m) + (16 * i + 8 * j))).toNat =
        e.toNat + (16 * (3 * ps m) + (16 * i + 8 * j)) := toNat_add_ofNat _ _ (by omega_only [hen, hx, hj])
    rw [keepW hf1 (by omega_only [ha, hen, hx, hj]) fun q hq => by
      rw [inRange_iff (by rw [fa0 hpre (by decide)]; omega_only [h0, h1, hk0]), fa0 hpre (by decide)] at hq
      rw [ha]; omega_only [hq, hap, hW, h0, hk0, hx, hj]]
    rcases j with _ | _ | j
    · rw [show 16 * (3 * ps m) + (16 * i + 8 * 0) = 16 * (3 * ps m + i) by omega, t0]
      simp only [wt, ↓reduceIte]
    · rw [show 16 * (3 * ps m) + (16 * i + 8 * (0 + 1)) = 16 * (3 * ps m + i) + 8 by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, t1]
      unfold wt; split <;> first | omega | rfl
    · omega
  · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.r12
  · rw [hcs2 _ rfl, reg_of hm1 a1r13]; exact hl24
  · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.r15
  · rw [hcs2 _ rfl, reg_all hm1 a1kp (by simp)]; exact h.rbp

end

end X86.Pilot.BS
