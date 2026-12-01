module

public import X86.Cfg.SpecWKeccakOutputsB
public meta import X86.Code.F.New_call_b9e235f4
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# `keccak_outputs`' pool task, every step's writes confined: the chunk loop

The pilot's `chunk_b`, `chunk_c`, `chunks` over `wstep W`, `W` holding the states and the frame (`hW`).
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_b9e235f4
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

sym_walk cZL := run code jumps [30, 140] 130 SC
theorem cZL_ok : (loadSym cZL.S0.mem 0 1024 8 == .bin .add .W64 (.load 0 1048 8) (.load 0 1024 8) &&
    cZL.S0.reg .rdi == some (.bin .sub .W64 (.load 0 1104 8) (.load 0 1064 8)) &&
    cZL.S0.reg .rsi == some (.bin .add .W64 (.load 0 1112 8) (.lit 1)) && cZL.S0.reg .r8 == some (.load 0 1064 8) &&
    cZL.S0.reg .rsp == some (.ptr 0 1024) && cZL.S0.reg .rbx == some (.reg .rbx) &&
    cZL.S0.reg .r13 == some (.reg .r13) && cZL.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel
theorem cZL_ww : writesWithin cZL.S0 [(0, 1024, 1032)] = true := by decide +kernel

section
variable [XHostV]

/-- **A chunk's remainder**: from the remainder's test past the remainder, the chunk done. -/
theorem chunk_bW {k : Nat} (hp : Placed code k) (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s i : Nat} (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState)
    (hH : C114 k m F base w len e s i st) {W : BitVec 64 → Prop}
    (hW : ∀ p, Rg base (s * w) (min (e * w) len) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (C130 k m F base w len e s i) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  obtain ⟨cl, hcl⟩ : ∃ c, c = min w (len - i * w) := ⟨_, rfl⟩
  have hcl1 : cl ≤ len - i * w := hcl ▸ Nat.min_le_right _ _
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ o, o + 8 ≤ 2080 → (EC F st.data).load 0 o 8 = word st.data.dmem (F + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hMs.fMap ho
  have hok := cR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0, hm1'⟩, hRdi⟩, hR14⟩, hsp0⟩, hsp1⟩, hbx0⟩, hbx1⟩, h130⟩, h131⟩, hbp0⟩, hbp1⟩ := hok
  have h72 : (EC F st.data).load 0 1096 8 = BitVec.ofNat 64 cl := (hld 1096 (by decide)).trans (hcl ▸ hH.s72)
  have hcd := hH.cdone
  rw [← hcl] at hcd
  refine walk_thenW hp cR hwf (by walk_ret)
    (allWithin_box cR cR_w (r := 0) (lo := 0) (hi := 2080) rfl (by decide) (covFr hM.fNw fun p h => hW p (.inr h)))
        hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => ?_, trivial⟩
  · -- No remainder.
    have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1096 1) (.lit 3)) (.lit 0)).eval (EC F st.data) = true :=
      hcc.1
    simp only [SBool.eval, CmpOp.apply, beq_iff_eq, Sym.eval, BinOp.apply, low_ext] at hc
    rw [low8_load1, h72] at hc
    have hc' : cl % 4 = 0 := (and3_ofNat8 cl).mp hc
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm0
    refine ⟨hpc1, hlt, hH.ge, hfx.of_dmem hd ((hm1.regs .rsp _ hsp0).trans ((eval_ptr rfl 1024).trans hfx.rsp.symm))
      (hm1.regs .rbx _ hbx0) (hm1.regs .r13 _ h130) (hm1.regs .rbp _ hbp0) hm1.df,
      by rw [← hcl, show i * w + cl = i * w + 4 * (cl / 4) by omega]; exact hcd.of_dmem hd, hd ▸ hH.s80, hd ▸ hH.s88⟩
  · -- The remainder.
    have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1096 1) (.lit 3)) (.lit 0)).eval (EC F st.data) = false :=
      hcc.1
    simp only [SBool.eval, CmpOp.apply, beq_eq_false_iff_ne, ne_eq, Sym.eval, BinOp.apply, low_ext] at hc
    rw [low8_load1, h72] at hc
    have hc' : cl % 4 ≠ 0 := fun h => hc ((and3_ofNat8 cl).mpr h)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm1'
    have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1024 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1024)
    have hfix1 : CFix m F base w len e s i st1.data := hfx.of_dmem hd (hsp1.trans hfx.rsp.symm)
      (hm1.regs .rbx _ hbx1) (hm1.regs .r13 _ h131) (hm1.regs .rbp _ hbp1) hm1.df
    obtain ⟨q, hq⟩ : ∃ q, q = cl / 4 := ⟨_, rfl⟩
    have hr0 : 0 < cl % 4 := Nat.pos_of_ne_zero hc'
    have hMR : MemR F (base + BitVec.ofNat 64 (200 * (i * w + 4 * q))) (cl % 4) st1.data.dmem :=
      (hM.of_sameOutside hfix1.frame hfix1.kept).memR (by omega) (by omega) hr0
    have hR0 : RHead k st1.data F (base + BitVec.ofNat 64 (200 * (i * w + 4 * q))) (cl % 4) 0 st1 := by
      refine ⟨hpc1, hr0, ?_, ?_, hsp1, rfl, rfl, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t),
        fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
      · rw [hm1.regs .rdi _ hRdi]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (EC F st.data).load 0 1032 8 = _ from (hld 1032 (by decide)).trans hH.s8,
          show (EC F st.data).load 0 1040 8 = _ from (hld 1040 (by decide)).trans hH.s16, ← hcl, ← hq,
          ofNat_mul_ofNat (by omega) (by decide), BitVec.add_comm, add_ofNat, add_ofNat]
        congr 2
        omega
      · rw [hm1.regs .r14 _ hR14]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (EC F st.data).load 0 1088 8 = _ from (hld 1088 (by decide)).trans hH.s64, ← hcl, and3_ofNat32,
          ofNat_mul_ofNat (by omega) (by decide), Nat.sub_zero, Nat.mul_comm]
    refine Eventually.monoW (remsW hp hkf hMR st1 hR0
      fun p h => hW p (h.elim (fun h => .inl (rg_of hM.sNw hM.hiLe (by omega) (by omega) h)) .inr)) fun st2 hD => ?_
    have hfr2 := hD.frame
    have hnot : ∀ o, o + 8 ≤ 2080 → 1024 ≤ o → o + 8 ≤ 1120 → word st2.data.dmem (F + BitVec.ofNat 64 o) =
        word st1.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
      hfr2.word fun t ht h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega
    subst hcl
    refine ⟨hD.pc, hlt, hH.ge, ⟨hD.rsp, hD.rbx.trans hfix1.rbx, hD.r13.trans hfix1.r13, hD.rbp.trans hfix1.rbp,
      hD.df.trans hfix1.df, (hnot 1024 (by omega) (by omega) (by omega)).trans hfix1.s0,
      (hnot 1048 (by omega) (by omega) (by omega)).trans hfix1.s24,
      (hnot 1056 (by omega) (by omega) (by omega)).trans hfix1.s32,
      (hnot 1064 (by omega) (by omega) (by omega)).trans hfix1.s40,
      (hnot 1072 (by omega) (by omega) (by omega)).trans hfix1.s48,
      (hnot 1080 (by omega) (by omega) (by omega)).trans hfix1.s56, fun p hp' => (hfr2 p fun h => hp' (h.elim
        (fun h => .inl (rg_of hM.sNw hM.hiLe (by omega) (by omega) h)) (fun h => .inr (frame_of_lo hM.fNw h)))).trans
        (hfix1.frame p hp'), hfix1.kept.trans hD.kept⟩, ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩,
      (hnot 1104 (by omega) (by omega) (by omega)).trans (hd ▸ hH.s80),
      (hnot 1112 (by omega) (by omega) (by omega)).trans (hd ▸ hH.s88)⟩
    · by_cases hti : t < i * w + 4 * q
      · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
        exact (hcd.of_dmem hd).done t hlo (by rw [← hq] at *; omega) j hj
      · have hdn := hD.done (t - (i * w + 4 * q)) (by omega) j hj
        rw [add_ofNat, show 200 * (i * w + 4 * q) + (200 * (t - (i * w + 4 * q)) + 8 * j) = 200 * t + 8 * j by omega]
          at hdn
        have hl : lanesAt st1.data.dmem (base + BitVec.ofNat 64 (200 * (i * w + 4 * q)) +
            BitVec.ofNat 64 (200 * (t - (i * w + 4 * q)))) = lanesAt m.dmem (base + BitVec.ofNat 64 (200 * t)) := by
          unfold lanesAt
          congr 1
          funext j'
          congr 1
          rw [add_ofNat, add_ofNat, add_ofNat,
            show 200 * (i * w + 4 * q) + (200 * (t - (i * w + 4 * q)) + 8 * j'.val) = 200 * t + 8 * j'.val by omega]
          exact (hcd.of_dmem hd).rest t (by omega) (by omega) j'.val j'.isLt
        rw [hdn, hl]
    · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
      exact (hcd.of_dmem hd).rest t (by omega) ht2 j hj

/-- **To the next chunk**: from past chunk `i`'s remainder to the chunk loop's head, chunk `i + 1` next, or past the
loop. -/
theorem chunk_cW {k : Nat} (hp : Placed code k) {m : MachineData} {F base : BitVec 64} {w len e s i : Nat}
    (he : (e - 1) * w < len) (he64 : e < 2 ^ 64) (hlen : len < 2 ^ 56)
    (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState) (hH : C130 k m F base w len e s i st) {W : BitVec 64 → Prop}
    (hW : ∀ p, Rg base (s * w) (min (e * w) len) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (fun st' => (i + 1 < e ∧ CHead k m F base w len e s (i + 1) st') ∨
      (i + 1 = e ∧ CEnd k m F base w len e s st')) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ o, o + 8 ≤ 2080 → (EC F st.data).load 0 o 8 = word st.data.dmem (F + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hMs.fMap ho
  have hok := cZL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1024, hRdi⟩, hRsi⟩, hR8⟩, hRsp⟩, hRbx⟩, hR13⟩, hRbp⟩ := hok
  have hrsi : (Sym.bin .add .W64 (.load 0 1112 8) (.lit 1)).eval (EC F st.data) = BitVec.ofNat 64 (i + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hld 1112 (by decide), hH.s88, BitVec.ofNat_add]
  -- What both leaves keep.
  have post : ∀ d : MachineData, Match (EC F st.data) cZL.S0 d →
      CFix m F base w len e s (i + 1) d ∧ CDone m base (min (e * w) len) (s * w) (i * w + min w (len - i * w)) d ∧
      d.regs.get64 .rsi = BitVec.ofNat 64 (i + 1) ∧ d.regs.get64 .r8 = BitVec.ofNat 64 w ∧
      (i + 1 < e → d.regs.get64 .rdi = BitVec.ofNat 64 (len - (i + 1) * w)) := by
    intro d hm1
    have hfr := frame_EC hwf hM.fNw hm1 cZL_ww (by decide)
    have hfr' : SameOutside st.data.dmem d.dmem (InRange (F + BitVec.ofNat 64 1024) 8) :=
      hfr.mono fun q ⟨p, hp, h⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact h
    have hw8 : ∀ o, o + 8 ≤ 2080 → (1032 ≤ o ∨ o + 8 ≤ 1024) → word d.dmem (F + BitVec.ofNat 64 o) =
        word st.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 => hfr'.word fun t ht h => by revert h; range_omega
    refine ⟨⟨(hm1.regs .rsp _ hRsp).trans (eval_ptr rfl 1024), (hm1.regs .rbx _ hRbx).trans hfx.rbx,
      (hm1.regs .r13 _ hR13).trans hfx.r13, (hm1.regs .rbp _ hRbp).trans hfx.rbp, hm1.df.trans hfx.df, ?_,
      (hw8 1048 (by decide) (by decide)).trans hfx.s24, (hw8 1056 (by decide) (by decide)).trans hfx.s32,
      (hw8 1064 (by decide) (by decide)).trans hfx.s40, (hw8 1072 (by decide) (by decide)).trans hfx.s48,
      (hw8 1080 (by decide) (by decide)).trans hfx.s56, fun q hq => (hfr' q fun h => hq (.inr
        (h.widen (by omega) hM.fNw (by omega)))).trans (hfx.frame q hq), hfx.kept.trans (hm1.kept hwf)⟩,
      ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩, (hm1.regs .rsi _ hRsi).trans hrsi,
      (hm1.regs .r8 _ hR8).trans ((hld 1064 (by decide)).trans hfx.s40), fun hi1 => ?_⟩
    · rw [hm1.word hwf (r := 0) rfl rfl (by decide), h1024]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hld 1048 (by decide), hld 1024 (by decide), hfx.s24, hfx.s0, BitVec.add_comm (BitVec.ofNat 64 (200 * w)),
        add_ofNat, Nat.add_mul, Nat.one_mul]
      congr 2
      omega
    · rw [hfr'.word fun t' ht' h => by revert h; range_omega]
      exact hH.cdone.done t hlo ht j hj
    · rw [hfr'.word fun t' ht' h => by revert h; range_omega]
      exact hH.cdone.rest t ht1 ht2 j hj
    · have hfull : (i + 1) * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i + 1 ≤ e - 1)) he
      rw [hm1.regs .rdi _ hRdi]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hld 1104 (by decide), hld 1064 (by decide), hH.s80, hfx.s40]
      rw [Nat.add_mul, Nat.one_mul] at hfull ⊢
      rw [ofNat_sub_ofNat (by omega) (by omega)]
      congr 1
      omega
  refine walk_thenW hp cZL hwf (by walk_ret)
    (allWithin_box cZL cZ_w (r := 0) (lo := 0) (hi := 2080) rfl (by decide) (covFr hM.fNw fun p h => hW p (.inr h)))
        hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hfix, hcd, hsi, hr8, hdi⟩ := post st1.data hm1
    have hc : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 1112 8) (.lit 1)) (.load 0 1080 8))).eval
        (EC F st.data) = true := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
    rw [hrsi, show (Sym.load 0 1080 8).eval (EC F st.data) = (EC F st.data).load 0 1080 8 from rfl,
      hld 1080 (by decide), hfx.s56] at hc
    have hi1 : i + 1 < e := by
      rcases Nat.lt_or_ge (i + 1) e with h | h
      · exact h
      · exact absurd (by rw [show i + 1 = e by omega]) hc
    have hcl : i * w + min w (len - i * w) = (i + 1) * w := by
      have hfull : (i + 1) * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i + 1 ≤ e - 1)) he
      rw [Nat.add_mul, Nat.one_mul] at hfull ⊢
      omega
    exact .inl ⟨hi1, hpc1, hi1, by have := hH.ge; omega, hsi, hr8, hdi hi1, hfix, hcl ▸ hcd⟩
  · obtain ⟨hfix, hcd, -, -, -⟩ := post st1.data hm1
    have hc : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 1112 8) (.lit 1)) (.load 0 1080 8))).eval
        (EC F st.data) = false := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
    rw [hrsi, show (Sym.load 0 1080 8).eval (EC F st.data) = (EC F st.data).load 0 1080 8 from rfl,
      hld 1080 (by decide), hfx.s56] at hc
    have hi1 : i + 1 = e := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt he64] at this
      exact this
    have hcl : i * w + min w (len - i * w) = min (e * w) len := by
      rw [← hi1, Nat.add_mul, Nat.one_mul]
      omega
    subst hi1
    exact .inr ⟨rfl, hpc1, hfix, hcl ▸ hcd⟩

/-- **The chunk loop**: from its head with chunk `s` next, past it with the chunks from `s` to `e` done. -/
theorem chunksW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    (hkf : SpecW (Labels.label kfL) Permute.Pre Permute.Wt Permute.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s : Nat} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (he64 : e < 2 ^ 64) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState)
    (h0 : CHead k m F base w len e s s st) {W : BitVec 64 → Prop}
    (hW : ∀ p, Rg base (s * w) (min (e * w) len) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (CEnd k m F base w len e s) st :=
  Sym.loop (tr := wstep (W)) (Q := CEnd k m F base w len e s) (fun j st => ∃ i, j = e - i ∧ CHead k m F base w len e s
      i st)
    (fun _ st ⟨i, hj, hH⟩ => Eventually.bindW (chunk_aW hp hms hpm hw hw64 hlen he hM st hH hW) fun st1 h1 =>
      Eventually.bindW (chunk_bW hp hkf hlen he hM st1 h1 hW) fun st2 h2 =>
        Eventually.monoW (chunk_cW hp he he64 hlen hM st2 h2 hW) fun st3 h3 =>
          h3.elim (fun ⟨hi, hH'⟩ => .inr ⟨e - (i + 1), by omega, i + 1, rfl, hH'⟩) fun ⟨_, hE⟩ => .inl hE)
    ⟨s, rfl, h0⟩

/-! ## The task: prologue, chunk loop, epilogueW -/

end

end

end X86.Pilot.KeccakOutputs
