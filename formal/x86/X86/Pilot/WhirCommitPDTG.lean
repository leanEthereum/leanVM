module

public import X86.Pilot.WhirCommitPDTKit8
public import X86.Pilot.WhirCommitPDTE
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: a slab's next run

`tG`: from `P686 b sb u s`, `z686` (region 1 slab `s`'s `ChunksMut`, region 2 the runs' slot `len`): the next chunk
(its words left nonzero, its pointer nonnull: refuted otherwise), the slab advanced, the run pushed (`grow_one`
refuted: `len < cap`), then the next slab (`P686 b sb u (s + 1)`) or run `u` done (`Q718 b sb u`).
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- A slab's first `u` runs are `u` whole runs, `u < n_runs`. -/
theorem TNum.tk_lt {a : Args} (tn : TNum a) {u : Nat} (hu : u < a.nr) : a.tk u = u * a.run ∧ u * a.run < a.slab := by
  have h1 := tn.nrLo
  have h2 : (u + 1) * a.run ≤ a.nr * a.run := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at h2
  refine ⟨?_, by omega⟩
  unfold Args.tk; omega

/-- The next run's words. -/
theorem TNum.tk_succ {a : Args} (tn : TNum a) {u : Nat} (hu : u < a.nr) :
    a.tk (u + 1) = a.tk u + min a.run (a.slab - a.tk u) := by
  obtain ⟨e, h⟩ := tn.tk_lt hu
  rw [e]; unfold Args.tk; rw [Nat.add_mul, Nat.one_mul]; omega

/-- Run `(b n_runs + u) 2^g + s`'s place and length. -/
theorem TNum.run_at {a : Args} (tn : TNum a) {b u s : Nat} (hu : u < a.nr) (hs : s < 2 ^ a.tg) :
    a.rOff ((b * a.nr + u) * 2 ^ a.tg + s) = b * a.blk + s * a.slab + a.tk u ∧
      a.rLen ((b * a.nr + u) * 2 ^ a.tg + s) = min a.run (a.slab - a.tk u) := by
  have hp : 0 < 2 ^ a.tg := Nat.two_pow_pos _
  have hd : ((b * a.nr + u) * 2 ^ a.tg + s) / 2 ^ a.tg = b * a.nr + u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hs, Nat.zero_add]
  have hm : ((b * a.nr + u) * 2 ^ a.tg + s) % 2 ^ a.tg = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have hn0 : 0 < a.nr := by have := tn.nr1; omega
  have hd2 : (b * a.nr + u) / a.nr = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt hu, Nat.zero_add]
  have hm2 : (b * a.nr + u) % a.nr = u := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  unfold Args.rOff Args.rLen
  rw [hd, hm, hd2, hm2, tn.tk_succ hu]
  exact ⟨rfl, by omega⟩

/-- `min` as the walk's `cmov`. -/
theorem ite_min {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true then BitVec.ofNat 64 x
      else BitVec.ofNat 64 y) = BitVec.ofNat 64 (min y x) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, tnl hx, tnl hy, decide_eq_true_eq]
  split <;> (congr 1; omega)

section
variable [XHost] [AllocModel]

/-- **A slab's next run**: `z686`. -/
theorem tG {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {b : Nat} {sb : BitVec 64} {u s : Nat} {st : MachineState}
    (hP : P686 SX k m p q b sb u s st) :
    Eventually stepX (fun st' => P686 SX k m p q b sb u (s + 1) st' ∨ Q718 SX k m p q b sb u st') st := by
  have g := geo hpre (by omega)
  have hn := hP.ln
  have hl := hn.lb
  have hb := hl.tb
  have hsk := hn.sk
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hg7 := tn.g7
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hs := hP.ls
  have hu := hP.lt
  have hlen1 := tn.lenB hl.lt hu (show s + 1 ≤ 2 ^ (argsOf m).tg by omega)
  have hrcl := tn.rcl
  have hsn := hsk.bk.nw
  have hqn := hb.qb.nw
  unfold NoWrap at hsn hqn
  have hsf := blk_out hpre hsk.bk (by omega)
  have hqf := blk_out hpre hb.qb (by have := hb.rc0; omega)
  have e1 : (sb + BitVec.ofNat 64 (24 * s)).toNat = sb.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
  have e2 : (q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s))).toNat =
      q.toNat + 16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) := toNat_add_ofNat _ _ (by omega)
  have map1 := part_ok hsk.bk.map hsk.bk.nw (Kept.refl _) (b := sb + BitVec.ofNat 64 (24 * s)) (n := 24)
    (by rw [e1]; omega) (by rw [e1]; omega)
  have map2 := part_ok hb.qb.map hb.qb.nw (Kept.refl _)
    (b := q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s))) (n := 16)
    (by rw [e2]; omega) (by rw [e2]; omega)
  have asq := hsk.sq
  unfold Apart at asq
  let E := Env.ofMachine st.data [(B0 m, 1168), (sb + BitVec.ofNat 64 (24 * s), 24),
    (q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s)), 16)] (fun _ => 0)
    (Host.addrOf (k + 706)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, map1, map2] [hBn', e1, e2, hsn, hqn, hsf, hqf, asq, g.hB, g.hW, g.sp, hSX, hs, hpg, hlen1,
      hrcl]
  have hm : Match E U686 st.data := by
    match_with using [U686] [hrsp] [hz0]
    · show BinOp.apply .add .W64 (E.regs .rax) (E.regs .r12) = E.base 1 + BitVec.ofInt 64 0
      rw [show E.regs .rax = _ from hP.rax, show E.regs .r12 = _ from hP.r12, Env.base_eq (r := 1) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 (E.regs .r8) (E.regs .r13) = E.base 2 + BitVec.ofInt 64 8
      rw [show E.regs .r8 = _ from hP.r8, show E.regs .r13 = _ from hP.r13, Env.base_eq (r := 2) rfl,
        show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, ← add_ofNat_add]
      simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨tke, tkl⟩ := tn.tk_lt hu
  have tks := tn.tk_succ hu
  obtain ⟨ro, rl⟩ := tn.run_at (b := b) hu hs
  have hrun := tn.run
  have hr7 : 2 ^ 7 ≤ (argsOf m).run := by rw [hrun]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hrun57 : (argsOf m).run ≤ 2 ^ 14 := by rw [hrun]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hoff : (argsOf m).rOff ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) +
      (argsOf m).rLen ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) ≤ (argsOf m).cwLen := by
    rw [ro, rl]
    have hb1 : b + 1 ≤ (argsOf m).nb := hl.lt
    have hnb := tn.nb
    have hcl := tn.cl
    have hblk := tn.blk
    have h1 : (b + 1) * (argsOf m).blk ≤ (argsOf m).nb * (argsOf m).blk := Nat.mul_le_mul_right _ hb1
    have h2 : (s + 1) * (argsOf m).slab ≤ 2 ^ (argsOf m).tg * (argsOf m).slab := Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at h1 h2
    have h3 : (argsOf m).nb * (argsOf m).blk = (argsOf m).cwLen := by rw [hnb, Nat.mul_comm, hcl]
    have h4 : 2 ^ (argsOf m).tg * (argsOf m).slab = (argsOf m).blk := by rw [Nat.mul_comm]; exact hblk
    omega
  obtain ⟨sl0, sl8, sl16⟩ := hP.sl s hs
  simp only [Nat.lt_irrefl, ↓reduceIte] at sl0 sl8
  have l10 : E.load 1 0 8 =
      p + BitVec.ofNat 64 (8 * (b * (argsOf m).blk + s * (argsOf m).slab + (argsOf m).tk u)) := by
    rw [load_eq (r := 1) rfl map1.1 (by omega), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact sl0
  have l18 : E.load 1 8 8 = BitVec.ofNat 64 ((argsOf m).slab - (argsOf m).tk u) := by
    rw [load_eq (r := 1) rfl map1.1 (by omega), ← add_ofNat_add]; exact sl8
  have l116 : E.load 1 16 8 = BitVec.ofNat 64 (argsOf m).run := by
    rw [load_eq (r := 1) rfl map1.1 (by omega), ← add_ofNat_add]; exact sl16
  have l032 : E.load 0 32 8 = BitVec.ofNat 64 (argsOf m).rc := tbl_load rfl hBm hl.tl (by simp [tL]) (by omega)
  have hmin : (Sym.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)).eval E =
      BitVec.ofNat 64 (min (argsOf m).run ((argsOf m).slab - (argsOf m).tk u)) := by
    show (if CmpOp.apply .ult .W64 (E.load 1 8 8) (E.load 1 16 8) = true then E.load 1 8 8 else E.load 1 16 8) = _
    rw [l18, l116, ite_min (by omega) (by omega)]
  have hpn := hb.cb.db.nw
  unfold NoWrap at hpn
  have cn := cwN hpre
  have hit := cn.it
  have hp0 : p.toNat ≠ 0 := fun h0 => hb.cb.db.ne (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have r14E : E.regs .r14 = BitVec.ofNat 64 ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) := hP.r14
  have hptr : BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64
      ((Sym.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)).eval E)
      (BitVec.ofNat 64 8)) =
      p + BitVec.ofNat 64 (8 * (b * (argsOf m).blk + s * (argsOf m).slab + (argsOf m).tk (u + 1))) := by
    rw [l10, hmin, tks]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  have hrem : BinOp.apply .sub .W64 (E.load 1 8 8)
      ((Sym.ite (.cmp .ult .W64 (.load 1 8 8) (.load 1 16 8)) (.load 1 8 8) (.load 1 16 8)).eval E) =
      BitVec.ofNat 64 ((argsOf m).slab - (argsOf m).tk (u + 1)) := by
    rw [l18, hmin, tks]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hrg := hsk.bk.rg
  have hqg := hb.qb.rg
  unfold Apart at hrg hqg
  ok_split z686_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 k2 rcx2 rsi2 rbp2 rsp2 r122 r132 r142 r152
    m48 m28 m20 m18 m10 ww2 rg2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
  have post : ∀ d1 : MachineData, Match E z686.S2 d1 →
      LN SX m p q b sb (((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) + 1) d1 ∧
        Slots (argsOf m) p sb b (2 ^ (argsOf m).tg)
        (fun s' => if s' < s + 1 then u + 1 else u) d1.dmem ∧ fw m d1.dmem 104 = BitVec.ofNat 64 u := by
    intro d1 hm1
    have hso := hm1.sameOutside_within hwf ww2
    have hX : ∀ x, (∃ r ∈ ([(0, 48, 56), (1, 0, 16), (2, 0, 16)] : List (Nat × Nat × Nat)), ∃ bb sz,
        E.regions[r.1]? = some (bb, sz) ∧ bb.toNat + r.2.1 ≤ x.toNat ∧ x.toNat < bb.toNat + r.2.2) →
        ((B0 m).toNat + 48 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 56) ∨ InRange (sb + BitVec.ofNat 64 (24 * s)) 16 x ∨
          InRange (q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s))) 16 x := by
      rintro x ⟨r, hr, bb, sz, hb', h1, h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;>
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb' <;> obtain ⟨rfl, -⟩ := hb' <;> dsimp only at h1 h2
      · exact .inl ⟨h1, h2⟩
      · exact .inr (.inl (by rw [inRange_iff (by rw [e1]; omega), e1]; omega))
      · exact .inr (.inr (by rw [inRange_iff (by rw [e2]; omega), e2]; omega))
    have hcf : CallFrame m (G m) (ws m) d1 := by
      have hw' : WordsAt st.data.dmem (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) := fun pp hp' => by
        obtain ⟨qq, hq, rfl⟩ := List.mem_map.mp hp'
        rw [← hb.fx.cf.words qq hq, G_off]
      have hap : ∀ r ∈ ([(0, 48, 56), (1, 0, 16), (2, 0, 16)] : List (Nat × Nat × Nat)), r.1 ≠ 0 → ∀ bb sz',
          [(B0 m, 1168), ((sb + BitVec.ofNat 64 (24 * s)), 24),
            ((q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s))), 16)][r.1]? =
              some (bb, sz') →
          Apart bb r.2.2 (B0 m) 1168 := by
        intro r hr h0 bb sz' hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact absurd rfl h0
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, -⟩ := hb'
          unfold Apart; rw [e1]; omega_only [hsf, hs, hpg, g.hB, g.hW, g.sp, hSX]
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, -⟩ := hb'
          unfold Apart; rw [e2]; omega_only [hqf, hlen1, hrcl, g.hB, g.hW, g.sp, hSX]
      have hc : CallFrame st.data (B0 m) ((ws m).map fun p => (p.1 + 16, p.2)) d1 :=
        CallFrame.walk (st := ⟨d1, st.pc⟩) ⟨hw', rfl, Kept.refl _⟩ hm1 hwf ww2 (r := 0) (sz := 1168)
          List.getElem?_cons_zero rfl hap
      refine ⟨fun qq hq => ?_, hm1.df.trans hb.fx.cf.df, hb.fx.cf.kept.trans (hm1.kept hwf)⟩
      rw [G_off]
      exact hc.words (qq.1 + 16, qq.2) (List.mem_map.mpr ⟨qq, hq, rfl⟩)
    have hlv : ∀ x, live d1.dmem x = live st.data.dmem x := MallocKit.live_eq hso fun i hi hx => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
      rcases hX _ hx with hx | hx | hx
      · rw [e] at hx; omega_only [hx, hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
      · rw [inRange_iff (by rw [e1]; omega), e1, e] at hx; omega
      · rw [inRange_iff (by rw [e2]; omega), e2, e] at hx; omega
    have hW0 : ∀ o, o + 8 ≤ 1168 → word d1.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym z686.S2.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg2]; rfl) rfl ho
    have hW1 : ∀ o, o + 8 ≤ 24 → word d1.dmem ((sb + BitVec.ofNat 64 (24 * s)) + BitVec.ofNat 64 o) =
        (loadSym z686.S2.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg2]; rfl) rfl ho
    have hW2 : ∀ o, o + 8 ≤ 16 →
        word d1.dmem ((q + BitVec.ofNat 64 (16 * ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s))) +
          BitVec.ofNat 64 o) =
        (loadSym z686.S2.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 16) (by rw [rg2]; rfl) rfl ho
    refine ⟨hn.push hpre (by omega) hcf hso (hm1.kept hwf) (fun x _ => hlv x)
      ((reg_of hm1 rsp2).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) hlen1 hs
      (fun x hx => (hX x hx).imp_right fun h' => h'.imp_left fun h'' => by
        rw [inRange_iff (by rw [e1]; omega), e1] at h'' ⊢; omega) ?_ ?_ ?_ (rgOf hlv (hm1.kept hwf)),
      fun s' hs' => ?_, ?_⟩
    · rw [fwB, hW0 48 (by omega), m48]
      show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
      rw [r14E]; simp only [BinOp.apply, low_W64, ext_W64]; rw [← BitVec.ofNat_add]
    · have := hW2 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m20] at this
      rw [this, ro]; exact l10
    · rw [add_ofNat_add, hW2 8 (by omega), m28, hmin, rl]
    · have kept : ∀ o, o + 8 ≤ 24 → (s' ≠ s ∨ 16 ≤ o) →
          word d1.dmem (sb + BitVec.ofNat 64 (24 * s' + o)) = word st.data.dmem (sb + BitVec.ofNat 64 (24 * s' + o)) :=
        fun o ho hso' => hso.word fun j hj hx => by
          have hxa : (sb + BitVec.ofNat 64 (24 * s' + o) + BitVec.ofNat 64 j).toNat = sb.toNat + (24 * s' + o + j) := by
            rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
          rcases hX _ hx with hx | hx | hx
          · rw [hxa] at hx; omega_only [hx, hsf, hs', hpg, ho, hj, g.hB, g.hW, g.sp, hSX]
          · rw [inRange_iff (by rw [e1]; omega), e1, hxa] at hx; omega
          · rw [inRange_iff (by rw [e2]; omega), e2, hxa] at hx; omega
      obtain ⟨o0, o8, o16⟩ := hP.sl s' hs'
      by_cases hss : s' = s
      · subst hss
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self] at o0 o8 ⊢
        refine ⟨?_, ?_, ?_⟩
        · have := hW1 0 (by omega)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, m10] at this
          rw [this]; exact hptr
        · rw [add_ofNat_add, hW1 8 (by omega), m18]; exact hrem
        · rw [kept 16 (by omega) (.inr (Nat.le_refl _))]; exact o16
      · have hif : (if s' < s + 1 then u + 1 else u) = (if s' < s then u + 1 else u) := by
          by_cases h' : s' < s
          · simp [h', show s' < s + 1 by omega]
          · simp [h', show ¬s' < s + 1 by omega]
        dsimp only
        rw [hif]
        refine ⟨?_, ?_, ?_⟩
        · have := kept 0 (by omega) (.inl hss); rw [Nat.add_zero] at this; rw [this]; exact o0
        · rw [kept 8 (by omega) (.inl hss)]; exact o8
        · rw [kept 16 (by omega) (.inl hss)]; exact o16
    · rw [← hP.w104]
      refine fw_keep hso fun j hj hx => ?_
      have hfr := frame_word_nat hBn (o := 104) (by omega) hj
      rcases hX _ hx with hx | hx | hx
      · rw [hfr] at hx; omega
      · rw [inRange_iff (by rw [e1]; omega), e1, hfr] at hx; omega_only [hx, hsf, hs, hpg, hj, g.hB, g.hW, g.sp, hSX]
      · rw [inRange_iff (by rw [e2]; omega), e2, hfr] at hx
        omega_only [hx, hqf, hlen1, hrcl, hj, g.hB, g.hW, g.sp, hSX]
  have hex : (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 24) (.reg .r12)))).eval E =
      decide (s + 1 ≠ 2 ^ (argsOf m).tg) := by
    simp only [SBool.eval, Sym.eval]
    rw [show E.regs .rbx = _ from hP.rbx, show E.regs .r12 = _ from hP.r12]
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    by_cases h' : s + 1 = 2 ^ (argsOf m).tg
    · simp [h', show 24 * 2 ^ (argsOf m).tg = 24 + 24 * s by omega]
    · have : BitVec.ofNat 64 (24 * 2 ^ (argsOf m).tg) ≠ BitVec.ofNat 64 (24 + 24 * s) := fun e => by
        have := congrArg BitVec.toNat e
        rw [tnl (by omega), tnl (by omega)] at this
        omega
      simp [this, h']
  wc_open hp z686 hwf hP.pc hm [] as st1 hm1 hc1 hpc1
  · -- no words left: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 8 8) (.load 1 8 8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, l18, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- a null chunk: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 0 8) (.load 1 0 8)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, l10, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [toNat_add_ofNat _ _ (by omega), tnl (by decide)] at this
    omega
  · -- the next slab
    have h : (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 24) (.reg .r12)))).eval E = true := hc1.1
    rw [hex] at h
    have hs1 : s + 1 < 2 ^ (argsOf m).tg := by have := of_decide_eq_true h; omega
    obtain ⟨hn1, hsl1, hw1⟩ := post _ hm1
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k2 hr
    refine .done _ (.inl ⟨hpc1, by rw [Nat.add_assoc] at hn1; exact hn1, hu, hs1, hw1, hsl1, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hkp .rax (by simp)]; exact hP.rax
    · rw [hkp .rbx (by simp)]; exact hP.rbx
    · rw [hkp .r8 (by simp)]; exact hP.r8
    · rw [reg_of hm1 r122]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.regs .r12) = _
      rw [show E.regs .r12 = _ from hP.r12]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]; congr 1; omega
    · rw [reg_of hm1 r132]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .r13) = _
      rw [show E.regs .r13 = _ from hP.r13]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]; congr 1; omega
    · rw [reg_of hm1 r142]
      show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
      rw [r14E]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, Nat.add_assoc]
  · -- run `u` done
    have h : (SBool.not (.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.lit 24) (.reg .r12)))).eval E = false := hc1.1
    rw [hex] at h
    have hs1 : s + 1 = 2 ^ (argsOf m).tg := by have := of_decide_eq_false h; omega
    obtain ⟨hn1, hsl1, hw1⟩ := post _ hm1
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rdx, .rdi, .r8, .r9, .r10, .r11] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k2 hr
    have hL : ((b * (argsOf m).nr + u) * 2 ^ (argsOf m).tg + s) + 1 =
        (b * (argsOf m).nr + u + 1) * 2 ^ (argsOf m).tg := by
      rw [Nat.add_mul (b * (argsOf m).nr + u) 1, Nat.one_mul]; omega
    refine .done _ (.inr ⟨hpc1, by rw [← hL]; exact hn1, hu, hw1, fun s' hs' => ?_, ?_, ?_, ?_, ?_⟩)
    · have := hsl1 s' hs'
      simpa only [show s' < s + 1 by omega, ↓reduceIte] using this
    · rw [hkp .rax (by simp)]; exact hP.rax
    · rw [hkp .rbx (by simp)]; exact hP.rbx
    · rw [hkp .r8 (by simp)]; exact hP.r8
    · rw [reg_of hm1 r142, ← hL]
      show BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = _
      rw [r14E]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
  · -- `grow_one`: refuted, `len < cap`
    exfalso
    have h : (SBool.not (.cmp .eq .W64 (.reg .r14) (.load 0 32 8))).eval E = false := hc1.1
    simp only [SBool.eval, Sym.eval, r14E, l032, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by omega)] at this
    omega

/-- **`TopG`**: `tG`. -/
theorem topG {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopG SX k :=
  fun _ _ _ _ _ _ _ hpre _ hP => tG hp hSX hpre hP

end

end

end X86.Pilot.WhirCommit
