module

public import X86.Pilot.WhirCommitPDMTDefs
public import X86.Pilot.WhirCommitPDMTWalks
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the push

`tD` (`TDOk`): from `P569`, `w569` writes level `n`'s header (`G + 112`'s `Vec`) after the `n` levels and the length
`n + 1` (the overflow to the return refuted), to the loop's head with `n + 1` levels.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDMTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The push.** -/
theorem tD {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {n : Nat}
    {st : MachineState} (hP : P569 SX k m n st) : Eventually stepX (M538 SX k m (n + 1)) st := by
  have g := geo hpre (by omega)
  have hPar := hP.par
  have hL := hPar.lv
  have hfx := hL.fx
  have hk := hfx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hP.rsp.trans (G_B0 m)
  have hn1 := hL.n1
  have hnl := hPar.nld
  have hld := (cwN hpre).ld
  have hgt := hP.gt
  have hlb := hL.lb
  have hcb := hL.cb
  have lnw := hlb.nw
  unfold NoWrap at lnw
  have hlo := blk_out hpre hlb (by omega)
  have hfo := fresh_apart hpre.oMap hpre.oNw hlb.fresh (by decide) (by omega)
  have eS : (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n)).toNat = (fw m st.data.dmem 24).toNat + 24 * n :=
    toNat_add_ofNat _ _ (by omega)
  have mapS := frame_part hlb.map hlb.nw (Kept.refl _) (o := 24 * n) (n := 24) (by omega) (by omega)
  have oMap : Mapped st.data.dmem (outOf m) 64 := hpre.oMap.of_kept hk
  have oNw := hpre.oNw
  have oNw' := oNw
  unfold NoWrap at oNw'
  let E := Env.ofMachine st.data [(B0 m, 1168), (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n), 24),
    (outOf m, 64)] (fun _ => 0) (Host.addrOf (k + 538)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, mapS, ⟨oMap, oNw⟩] [hBn', eS, lnw, hlo, hfo, oNw', hgt, hSX, g.hB, g.hW, g.sp, g.w0, g.oW]
  have hr12 : st.data.regs.get64 .r12 = B0 m + BitVec.ofNat 64 128 := by rw [hP.r12, G_off]
  have hr13 : st.data.regs.get64 .r13 = B0 m + BitVec.ofNat 64 352 := by rw [hP.r13, G_off]
  have hout : E.load 0 296 8 = outOf m := by
    rw [load_eq rfl hBm (by omega), show (296 : Nat) = 280 + 16 from rfl, ← fwB]; exact hfx.w280
  have hm : Match E Z569 st.data := by
    match_with using [Z569] [hr12, hr13, hrsp] [hz0]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
        (st.data.regs.get64 .r14)) = E.base 1 + BitVec.ofInt 64 24
      rw [hP.r15, hP.r14, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 24 = BitVec.ofNat 64 24 from rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
  have fwE : ∀ o, o + 8 ≤ 1152 → E.load 0 (o + 16) 8 = fw m st.data.dmem o := fun o ho =>
    (load_eq rfl hBm (by omega)).trans (fwB m _ o).symm
  ok_split w569_ok with k0 rax0 rbx0 rbp0 sp0 r120 r130 r140 m48 m0 m8 m16 ww0 rg0
  wc_open hp w569 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- the push
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsw := hm1.sameOutside_within hwf ww0
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((B0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 56) ∨
        ((fw m st.data.dmem 24).toNat + 24 * n ≤ q.toNat ∧ q.toNat < (fw m st.data.dmem 24).toNat + 24 * n + 24) :=
      hsw.mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [show E.regions[0]? = some (B0 m, 1168) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          exact .inl ⟨h1, h2⟩
        · simp only [show E.regions[1]? = some (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n), 24) from rfl,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          rw [eS] at h1 h2
          exact .inr ⟨h1, h2⟩
    -- a byte of the window or of a block outside the levels' block misses the writes
    have offW : ∀ q : BitVec 64, (W SX m).toNat ≤ q.toNat → q.toNat < (W SX m).toNat + (SX + 1152) →
        ¬((B0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 56) →
        ¬(((B0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 56) ∨
          ((fw m st.data.dmem 24).toNat + 24 * n ≤ q.toNat ∧ q.toNat < (fw m st.data.dmem 24).toNat + 24 * n + 24)) :=
      fun q h1 h2 h3 hx => hx.elim h3 fun hx => by omega_only [hx, h1, h2, hlo, hgt]
    have offB : ∀ (a : BitVec 64) (N : Nat), Blk m.dmem st.data.dmem a N → 0 < N →
        Apart a N (fw m st.data.dmem 24) (24 * (fw m st.data.dmem 16).toNat) → ∀ i < N,
        ¬(((B0 m).toNat + 48 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < (B0 m).toNat + 56) ∨
          ((fw m st.data.dmem 24).toNat + 24 * n ≤ (a + BitVec.ofNat 64 i).toNat ∧
            (a + BitVec.ofNat 64 i).toNat < (fw m st.data.dmem
              24).toNat + 24 * n + 24)) := fun a N hb hN hap i hi hx => by
      have ho := blk_out hpre hb hN
      have hnw := hb.nw
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [toNat_add_ofNat _ _ (by omega)] at hx
      rcases hx with hx | hx
      · omega_only [hx, ho, hi, g.hB, g.hW, g.sp, hSX]
      · omega
    have fK : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 48 ∨ 56 ≤ o + 16) → fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => hf1.word fun j hj hx => by
        have e := frame_word_nat hBn h1 hj
        refine offW _ (by rw [e]; omega_only [g.hB, g.hW, g.sp, hSX])
          (by rw [e]; have := g.hB; have := g.hW; have := g.sp; omega)
          (by rw [e]; omega) hx
    have hlvq : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi hx => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
      have hr := hlb.rg
      unfold Apart at hr
      rw [e] at hx
      rcases hx with hx | hx
      · omega_only [hx, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
      · omega
    have hcf1 : CallFrame m (G m) (ws m) st1.data := hfx.cf.keep hf1 (fun w hw j hj hx => by
        have ho : 1080 ≤ w.1 ∧ w.1 + 8 ≤ 1152 := by
          simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have e := frame_word_nat hBn ho.2 hj
        exact offW _ (by rw [e]; omega_only [g.hB, g.hW, g.sp, hSX])
          (by rw [e]; have := g.hB; have := g.hW; have := g.sp; omega)
          (by rw [e]; omega) hx) hm1.df hk1
    have f24 := fK 24 (by omega) (by omega)
    have f16 := fK 16 (by omega) (by omega)
    have f40 := fK 40 (by omega) (by omega)
    have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n) +
        BitVec.ofNat 64 o) = (loadSym w569.S0.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 24) (by rw [rg0]; rfl) rfl ho
    have hW0 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym w569.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg0]; rfl) rfl ho
    have aS : ∀ o, fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n + o) =
        fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * n) + BitVec.ofNat 64 o := fun o => add_ofNat_add _ _ _
    -- the headers before the push kept
    have hdrK : ∀ t < n, ∀ o, o + 8 ≤ 24 → word st1.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * t + o)) =
        word st.data.dmem (fw m st.data.dmem 24 + BitVec.ofNat 64 (24 * t + o)) := fun t ht o ho =>
      hf1.word fun j hj hx => by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx
        rcases hx with hx | hx
        · omega_only [hx, hlo, ht, hgt, ho, hj, g.hB, g.hW, g.sp, hSX]
        · omega
    have hlvP : ∀ t < n, lvP st1.data.dmem (fw m st1.data.dmem 24) t = lvP st.data.dmem (fw m st.data.dmem 24) t :=
      fun t ht => by unfold lvP; rw [f24]; exact hdrK t ht 8 (by omega)
    have hpos : 0 < 32 * 2 ^ ((argsOf m).ld - n) := by have := Nat.two_pow_pos ((argsOf m).ld - n); omega
    have hP8 : lvP st1.data.dmem (fw m st1.data.dmem 24) n = fw m st.data.dmem 120 := by
      unfold lvP; rw [f24, aS, hW1 8 (by omega), m8]; exact fwE 120 (by omega)
    have pK : ∀ i < 32 * 2 ^ ((argsOf m).ld - n), st1.data.dmem.get? (fw m st.data.dmem 120 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (fw m st.data.dmem 120 + BitVec.ofNat 64 i) := fun i hi =>
      hf1 _ (offB _ _ hPar.pb hpos hPar.pL.symm i hi)
    have hpb1 : Blk m.dmem st1.data.dmem (fw m st.data.dmem 120) (32 * 2 ^ ((argsOf m).ld - n)) :=
      hPar.pb.keep hk1 (hlvq _)
    have lvN : LevelAt (argsOf m) m.dmem st1.data.dmem (fw m st1.data.dmem 24) n := by
      rw [f24]
      refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
      · rw [show 24 * n = 24 * n + 0 from rfl, aS, hW1 0 (by omega), m0]
        show E.load 0 (112 + 16) 8 = _
        rw [fwE 112 (by omega), hPar.w112]
      · rw [aS, hW1 16 (by omega), m16]
        show E.load 0 (128 + 16) 8 = _
        rw [fwE 128 (by omega), hPar.w128]
      · have := hP8; rw [f24] at this; unfold lvP at this; rw [this]; exact hpb1
      · have := hP8; rw [f24] at this; unfold lvP at this; rw [this, ← hP.nodes t ht j hj]
        exact word_congr fun i hi => by rw [← add_ofNat_add]; exact pK _ (by omega)
    have hcw := (cwN hpre)
    refine .done _ ⟨hpc1, ⟨hcf1, ?_, fun q hq => (hlvq q).trans (hfx.lv q hq), ?_, ?_, rgOf hlvq hk1 ∘ hfx.rg⟩, ?_,
      by omega, by omega,
      ?_, ?_, ?_, ?_, fun t ht => ?_, fun t ht => ?_, fun t u htu hu => ?_, fun t ht => ?_, ?_, ?_, ?_,
      fun i hi => ?_, ?_, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (hfx.fr.trans hf1).mono fun q hq => hq.elim id fun hx => ?_
      rcases hx with hx | hx
      · exact .inl ((inW hpre (by omega)).mpr ⟨by omega_only [hx, g.hB, g.hW, g.sp, hSX],
          by omega_only [hx, g.hB, g.hW, g.sp, hSX]⟩)
      · right; right
        have := hlb.fresh (q.toNat - (fw m st.data.dmem 24).toNat) (by omega)
        rwa [show fw m st.data.dmem 24 + BitVec.ofNat 64 (q.toNat - (fw m st.data.dmem 24).toNat) = q by
          apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    · rw [fK 192 (by omega) (by omega)]; exact hfx.w192
    · rw [fK 280 (by omega) (by omega)]; exact hfx.w280
    · exact (reg_of hm1 sp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [f16]; omega
    · rw [f16]; exact hcb
    · rw [f16, f24]; exact hlb.keep hk1 (hlvq _)
    · rw [show fw m st1.data.dmem 32 = word st1.data.dmem (B0 m + BitVec.ofNat 64 48) by rw [fwB],
        hW0 48 (by omega), m48]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hP.rbp]; simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_add]
    · rcases Nat.lt_or_ge t n with ht' | ht'
      · rw [f24]
        exact (hL.lv t ht').keepL hf1 hk1 (hlvq _) (fun i hi hx => by
            rw [toNat_add_ofNat _ _ (by omega)] at hx
            rcases hx with hx | hx
            · omega_only [hx, hlo, ht', hgt, hi, g.hB, g.hW, g.sp, hSX]
            · omega)
          fun i hi => offB _ _ (hL.lv t ht').blk (by have := Nat.two_pow_pos ((argsOf m).ld - t); omega)
            (hL.apL t ht').symm i hi
      · obtain rfl : t = n := by omega
        exact lvN
    · rcases Nat.lt_or_ge t n with ht' | ht'
      · rw [hlvP t ht', f24, f16]; exact hL.apL t ht'
      · obtain rfl : t = n := by omega
        rw [hP8, f24, f16]; exact hPar.pL
    · rcases Nat.lt_or_ge u n with hu' | hu'
      · rw [hlvP t (by omega), hlvP u hu']; exact hL.apP t u htu hu'
      · obtain rfl : u = n := by omega
        rw [hlvP t htu, hP8]; exact hPar.pP t htu
    · rcases Nat.lt_or_ge t n with ht' | ht'
      · rw [hlvP t ht']; exact hL.lt t ht'
      · obtain rfl : t = n := by omega
        rw [hP8]; exact hPar.plt
    · rw [fK 96 (by omega) (by omega)]; exact hL.ci
    · rw [fK 88 (by omega) (by omega)]; exact hL.cl
    · rw [f40]; exact hL.cB.keep hk1 (hlvq _)
    · rw [f40, ← hL.cw i hi]
      have hit := hcw.it
      exact hf1.word fun j hj => by
        rw [← add_ofNat_add]
        exact offB _ _ hL.cB (by have := hcw.c0; unfold Args.cwCap; omega) hL.apC _
          (by unfold Args.cwCap; unfold Args.items at hit; omega)
    · rw [f40, f24, f16]; exact hL.apC
    · rcases Nat.lt_or_ge t n with ht' | ht'
      · rw [hlvP t ht', f40]; exact hL.apCL t ht'
      · obtain rfl : t = n := by omega
        rw [hP8, f40]; exact hPar.pC
    · rw [fK 272 (by omega) (by omega)]; exact hL.lw
    · rw [reg_of hm1 rax0, f24]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
        (st.data.regs.get64 .r14)) = _
      rw [hP.r15, hP.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * n + 24 = 24 * (n + 1) by omega]
    · rw [reg_of hm1 rbx0, f24]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r14) = _
      rw [hP.r15, hP.r14, show n + 1 - 1 = n by omega]
      rfl
    · rw [reg_of hm1 r140]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st.data.regs.get64 .r14) = _
      rw [hP.r14]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 24 + 24 * n = 24 * (n + 1) by omega]
    · rw [reg_of hm1 rbp0]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hP.rbp]; simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_add]
    · rw [reg_of hm1 r120]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
    · rw [reg_of hm1 r130]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
    · rw [show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 from reg_all hm1 k0 (by simp), hP.r15, f24]
  · -- the length's overflow: refuted
    exfalso
    have h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval E = false := hc1.1
    have e1 : (Sym.bin .add .W64 (.reg .rbp) (.lit 1)).eval E = BitVec.ofNat 64 (n + 1) := by
      show BinOp.apply .add .W64 (E.regs .rbp) (BitVec.ofNat 64 1) = _
      rw [show E.regs .rbp = BitVec.ofNat 64 n from hP.rbp]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    have hne : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 0) = false := by
      simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
      intro h'
      have := congrArg BitVec.toNat h'
      rw [tnl (by omega), tnl (by decide)] at this
      omega
    simp only [SBool.eval, e1] at h
    rw [show (Sym.lit 0).eval E = BitVec.ofNat 64 0 from rfl, hne] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.WhirCommit
