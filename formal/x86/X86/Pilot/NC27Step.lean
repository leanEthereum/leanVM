module

public import X86.Pilot.NC27Call
public import X86.Pilot.TfBKit

/-!
# `New_call_27`: the task step

`callStep`: from the head (`Hd`) through the chunk's check and `transform_block` on task `t`'s element to directive 52
(`AtB`).
-/

namespace X86.Pilot.NC27

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_5cc2dc65 X86.Pilot.NC27Walks
open X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

theorem minS_eval [Labels] {E : Env} {c r : Nat} (hb : E.regs .r15 = BitVec.ofNat 64 c)
    (h8 : E.regs .r12 = BitVec.ofNat 64 r) (hc : c < 2 ^ 64) (hr : r < 2 ^ 64) (hle : c ≤ r) :
    minS.eval E = BitVec.ofNat 64 c := by
  show (if CmpOp.apply .ult .W64 (E.regs .r15) (E.regs .r12) = true then E.regs .r15 else E.regs .r12) = _
  rw [hb, h8, ultN, lt64 hc, lt64 hr]
  simp only [decide_eq_true_eq]
  split
  · rfl
  · congr 1; omega

section
variable [AllocModel] [XHostV]
variable {R : Nat}

/-- **A task**: the chunk's check, `transform_block` on its element, the state at directive 52. -/
theorem callStep {L : MachineData → MachineData → Prop} (hL : LvOk L) {TQ : MachineData → MachineData → Prop}
    {k : Nat} (hp : Placed code k) (htf : Spec (Labels.label tfL) TfB.Pre TQ) (hTQ : ∀ a b, TQ a b → TfB.Post a b)
    {m : MachineData} (hLQ : ∀ d1 d2, L m d1 → Kept m.dmem d1.dmem → TQ d1 d2 → L m d2) (hpre : Pre R m) {t : Nat}
    (st : MachineState) (hH : Hd L R k m t st) : Eventually (stepX) (AtB L R k m t) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hH.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have hte : t ≤ eOf m := Nat.le_of_lt hH.lt
  have hc0 := hpre.cs0
  have hcs : cs m * t + cs m ≤ tot m := by
    have := Nat.mul_le_mul_left (cs m) (show t + 1 ≤ eOf m from hH.lt)
    have := hpre.full
    rw [Nat.mul_succ] at *
    omega
  have htl : tot m < 2 ^ 64 := BitVec.isLt _
  have hcl : cs m < 2 ^ 64 := BitVec.isLt _
  have hwf := eh_wf hpre hk hH.lt k
  let E := EH m st.data t k
  have bm : Mapped st.data.dmem (ek m (cs m * t) 0) 32 := (hwf.mapped 1 _ _ rfl)
  have nm := hpre.nnA.map.of_kept hk
  have sm := hpre.spA.map.of_kept hk
  have hl1 : ∀ o, o + 8 ≤ 32 → E.load 1 o 8 = word m.dmem (ek m (cs m * t) o) := fun o ho =>
    (load_eq (r := 1) rfl bm ho).trans (elemW hpre hH.lt hH.fr ho)
  have hl2 : E.load 2 0 8 = word m.dmem (nnP m) := by
    rw [load_eq (r := 2) rfl nm (by decide), BitVec.add_zero, ap_word0 hpre hpre.nnA hte hH.fr (by omega)]
  have hl3 : E.load 3 0 8 = word m.dmem (spP m) := by
    rw [load_eq (r := 3) rfl sm (by decide), BitVec.add_zero, ap_word0 hpre hpre.spA hte hH.fr (by omega)]
  have hl0 : ∀ o, o + 8 ≤ 136 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fm ho
  have h0 : Match E (init [136, 32, 8, 8] [(.rsp, .ptr 0 40)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial
      trivial
  have hm : Match E SH st.data := by
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · show reg st.data .r13 = _
      rw [hH.r13, Env.base_eq (b := ek m (cs m * t) 0) (n := 32) rfl,
        show BitVec.ofInt 64 (24 : Int) = BitVec.ofNat 64 24 from rfl]
      unfold ek
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · show E.load 0 56 8 = _
      rw [hl0 56 (by decide), hH.w56, Env.base_eq (b := nnP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · show E.load 0 48 8 = _
      rw [hl0 48 (by decide), hH.w48, Env.base_eq (b := spP m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
  have hmin : minS.eval E = BitVec.ofNat 64 (cs m) :=
    minS_eval hH.r15 hH.r12 hcl (by omega_only [htl]) (by omega)
  ok_split wH_ok with c0 k1 ax1 bx1 cx1 dx1 si1 di1 sp1 r81 r91 ra1 w81 w161 w241 w321 w401 w481 w561 w641 w721
    ww1 rg1
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (minS.eval E) (minS.eval E)) (BitVec.ofNat 64 0) =
      true := hc.1
    rw [andZ, eqN, hmin, lt64 hcl] at h
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, decide_eq_true_eq] at h
    omega
  -- The call.
  have hfw : SameOutside st.data.dmem st1.data.dmem (fun q => (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 40) :=
    (frR hm1 hwf ww1 (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      exact ⟨by omega, by omega⟩
  have hfK : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (K R m) (wsz R + 128) q) :=
    hfw.mono fun q h => by
      rw [inRange_iff (by omega_only [g0, g2, g3])]
      omega_only [h, g0, g1, g2]
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp1).trans ((eval_ptr (sz := 136) rfl 0).trans (BitVec.add_zero _))
  have hfd : SameOutside m.dmem st1.data.dmem (Wr R m t) := (hH.fr.trans hfK).mono fun q h => h.elim id (.inr ∘ .inl)
  have hW1 : ∀ o, o + 8 ≤ 136 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wH.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 136) (by rw [rg1]; rfl) rfl ho
  have hA : Args R m t st1.data := by
    refine ⟨hH.lo, hH.lt, (reg_of hm1 di1).trans ((hl0 64 (by decide)).trans hH.w64),
      (reg_of hm1 si1).trans ((hl1 0 (by decide)).trans rfl), (reg_of hm1 dx1).trans (hl1 8 (by decide)),
      (reg_of hm1 cx1).trans (hl1 16 (by decide)), (reg_of hm1 r81).trans (hl1 24 (by decide)),
      (reg_of hm1 r91).trans hl2, hsp1, (hW1 8 (by decide)).trans (by rw [w81]; exact hl3),
      (hW1 16 (by decide)).trans (by rw [w161]; exact hH.rax),
      (hW1 24 (by decide)).trans (by rw [w241]; exact (hl0 40 (by decide)).trans hH.w40),
      (hW1 32 (by decide)).trans (by rw [w321]; exact hH.r14),
      hm1.df.trans (hH.cf.df.trans hpre.df), hk1, hfd⟩
  have hcf1 : CallFrame m (B m) (ws m) st1.data := CallFrame.walk1 hH.cf hm1 hwf ww1 (r := 0) rfl rfl rfl
  have hlv1 : L m st1.data := lv_frame hL hpre hH.lv hfK
  have hB : ∀ o, o < 136 → (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, ho])
  refine CallFrame.step hcf1 hpc1 htf (tfbPre hpre hA) (X := TfB.Fr st1.data)
    (fun _ hq => ⟨(hTQ _ _ hq).2.2.1, (hTQ _ _ hq).2.2.2.2⟩) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have ho : 80 ≤ q.1 ∧ q.1 ≤ 128 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [← add_ofNat_add] at hx
    have e := hB (q.1 + j) (by omega)
    exact frNot hpre hA (by omega) (by omega) hx
  obtain ⟨hblk, hdig, hfr2, -, -⟩ := hTQ _ _ hq
  have hW2 : ∀ o, 40 ≤ o → o + 8 ≤ 136 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st1.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h40 ho => hfr2.word fun j hj h => by
      rw [← add_ofNat_add] at h
      have e := hB (o + j) (by omega)
      exact frNot hpre hA (by omega) (by omega) h
  have hfr12 := hfw.trans hfr2
  have hWk : ∀ o, 40 ≤ o → o + 8 ≤ 80 → loadSym wH.S1.mem 0 o 8 = .load 0 o 8 →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o h1 h2 hs => (hW2 o h1 (by omega)).trans ((hW1 o (by omega)).trans (by rw [hs]; exact hl0 o (by omega)))
  have hsi : TfB.blkOf st1.data = bT m t := hA.si
  have hcx : TfB.outOf st1.data = oT m t := hA.cx
  have hrb : rbOf st.data.dmem (hsP m) = 8 * nn m := by
    unfold rbOf; rw [ap_word hpre hpre.hs hte hH.fr (by omega)]; exact hpre.rb
  refine ⟨hpc2, hH.lo, hH.lt, (hcs2 .rbx rfl).trans ((reg_of hm1 bx1).trans ?_),
    (hcs2 .r12 rfl).trans ((reg_all hm1 k1 (q := .r12) (by simp)).trans hH.r12),
    (hcs2 .r13 rfl).trans ((reg_all hm1 k1 (q := .r13) (by simp)).trans hH.r13),
    (hcs2 .r14 rfl).trans ((reg_all hm1 k1 (q := .r14) (by simp)).trans hH.r14),
    (hcs2 .r15 rfl).trans ((reg_all hm1 k1 (q := .r15) (by simp)).trans hH.r15),
    (hcs2 .rbp rfl).trans ((reg_all hm1 k1 (q := .rbp) (by simp)).trans hH.rbp),
    rsp_back (o := 0) (hsp1.trans (BitVec.add_zero _).symm) hsp2,
    (hWk 40 (by decide) (by decide) w401).trans hH.w40,
    (hWk 48 (by decide) (by decide) w481).trans hH.w48,
    (hWk 56 (by decide) (by decide) w561).trans hH.w56,
    (hWk 64 (by decide) (by decide) w641).trans hH.w64,
    (hWk 72 (by decide) (by decide) w721).trans hH.w72,
    hcf2, ?_, (hfd.trans hfr2).mono fun q h => ?_, hLQ _ _ hlv1 hk1 hq⟩
  · show BinOp.apply .add .W64 (E.regs .rax) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rax = _ from hH.rax, addN]
  · -- The blocks and digests: the earlier tasks' kept, task `t`'s from `transform_block`.
    intro t' h1 h2
    rcases Nat.lt_or_ge t' t with hlt | hge
    · have hb := hpre.blk t' h1 (by omega)
      have ho := hpre.out t' h1 (by omega)
      have hbb := hpre.bb t' t h1 (by omega) hH.lo hH.lt (by omega)
      have hbo := hpre.bo t' t h1 (by omega) hH.lo hH.lt
      have hob := (hpre.bo t t' hH.lo hH.lt h1 (by omega)).symm
      have hoo := hpre.oo t' t h1 (by omega) hH.lo hH.lt (by omega)
      have kNw := hpre.kNw
      unfold NoWrap at kNw
      -- A byte of task `t'`'s block or `out` is in neither the walk's frame nor what `transform_block` writes.
      have nX : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Mapped m.dmem a n → Apart a n (K R m) (wsz R + 136) →
          Apart a n base size → Apart a n (bT m t) (8 * bN m R) →
          Apart a n (oT m t) (oN R) → ∀ i < n, ¬((B m).toNat ≤ (a + BitVec.ofNat 64 i).toNat ∧
            (a + BitVec.ofNat 64 i).toNat < (B m).toNat + 40 ∨ TfB.Fr st1.data (a + BitVec.ofNat 64 i)) := by
        intro a n hwn hwm hwk hwg hab hao i hi hx
        have hwN := hwn
        unfold NoWrap at hwN
        have ea : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega_only [hwN, hi])
        rcases hx with hx | hx | hx | hx | hx | hx
        · have hks := hwk
          unfold Apart at hks
          rw [ea] at hx
          omega_only [hx, hks, g0, g1, g2, hi]
        · rw [hsi, hA.lenOf hpre] at hx
          exact not_inRange_of_apart hab hwn (hpre.blk t hH.lo hH.lt).nw hi hx
        · rw [hcx, hA.oN hpre] at hx
          exact not_inRange_of_apart hao hwn (hpre.out t hH.lo hH.lt).nw hi hx
        · rw [hA.W hpre, hA.wsz hpre] at hx
          exact not_inRange_of_apart (hwk.mono (Nat.le_refl _) (by omega)) hwn (hpre.kNw.mono (by omega)) hi hx
        · exact not_inRange_of_apart hwg hwn base_nw hi hx
        · have := (hwm.of_kept hk1) i hi
          rw [hx] at this
          exact absurd this (by decide)
      refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
      · rw [hfr12.word fun b hb' h => ?_]
        · exact (hH.done t' h1 hlt).1 i hi
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          exact nX hb.nw hb.map hb.ks hb.g hbb hbo _ (by omega) h
      · have hlf : leafH st2.data.dmem (hsP m) (bT m t') i = leafH st.data.dmem (hsP m) (bT m t') i := by
          refine TfB.leafH_congr hfr12 (fun o ho => ?_) (fun o ho => ?_)
          · have hs := hpre.hs
            exact nX hs.nw hs.map hs.ks hs.g (hs.b t hH.lo hH.lt) (hs.o t hH.lo hH.lt) o ho
          · rw [hrb] at ho ⊢
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            have := Nat.mul_le_mul_left (8 * nn m) (show i + 1 ≤ 2 ^ R from hi)
            rw [Nat.mul_succ] at this
            exact nX hb.nw hb.map hb.ks hb.g hbb hbo _ (by unfold bN; rw [← Nat.mul_assoc]; omega)
        rw [hfr12.word fun b hb' h => ?_, hlf]
        · exact (hH.done t' h1 hlt).2 i hi j hj
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          exact nX ho.nw ho.map ho.ks ho.g hob hoo _ (by unfold oN; omega) h
    · have he : t' = t := by omega
      subst he
      refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
      · have := hblk i (by rw [hA.lenOf hpre]; exact hi)
        unfold TfB.blkAt at this
        rwa [hsi, T_eq hpre hA hi] at this
      · have := hdig i (by rw [hA.rOf hpre]; exact hi) j hj
        rwa [hcx, hA.hsOf hpre, hsi] at this
  · rcases h with h | h | h | h | h | h
    · exact wr_mono (Nat.le_succ t) h
    · rw [hsi, hA.lenOf hpre] at h
      exact .inl ⟨t, hH.lo, Nat.lt_succ_self _, .inl h⟩
    · rw [hcx, hA.oN hpre] at h
      exact .inl ⟨t, hH.lo, Nat.lt_succ_self _, .inr h⟩
    · rw [hA.W hpre, hA.wsz hpre] at h
      exact .inr (.inl (h.mono (by omega)))
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ?_))
      exact Option.not_isSome_iff_eq_none.mp fun hs => by
        have := hk1 q hs
        rw [h] at this
        exact absurd this (by decide)

end

end

end X86.Pilot.NC27
