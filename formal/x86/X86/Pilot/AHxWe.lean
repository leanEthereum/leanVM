module

public import X86.Pilot.AHxWeLoop

/-!
# `cpu::execute::apply_hint`, arm 12 (`WindowsExp`)

`stepW` (`word_at`), `step205` (`bits_base`), then `step225`: `bits_base`'s box (or `log_at`'s) returned, else the
loop from `i = 0` (`loop`) with its reference memory the entry's (stack destination) or `log_at`'s return (heap), and
`C = base + at`. `body`: the arm's `BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (withMem ws32 r32 exit32 g240 fr240 tag0 bbL inR_eq win240 BoxM)
open X86.Pilot.ExecScalarsDerefA (gpL)
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A box made after `e`, through a walk with no write. -/
theorem box_ret {e d d' : DataMem} {b : BitVec 64} {t : Nat} {Y : BitVec 64 → Prop} (hx : BoxD e d b t)
    (hso : SameOutside e d Y) (lv : ∀ q, (e.get? q).isSome → live d q = live e q)
    (hf : SameOutside d d' (fun _ => False)) (hk : Kept d d') :
    BoxD e d' b t ∧ SameOutside e d' Y ∧ ∀ q, (e.get? q).isSome → live d' q = live e q := by
  have hl : ∀ q, live d' q = live d q := live_eq hf fun _ _ h => h
  obtain ⟨b0, b16, bF, bL, b4⟩ := hx
  exact ⟨⟨b0, b16, ⟨bF.1, bF.2.1, bF.2.2.1.of_kept hk, bF.2.2.2⟩, by rw [hl]; exact bL,
    by rw [hf.wordN fun _ _ h => h]; exact b4⟩, (hso.trans hf).mono fun q h => h.elim id False.elim,
    fun q hq => by rw [hl, lv q hq]⟩

theorem step225 {k : Nat} (hp : Placed code k) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) {m : MachineData} (hb : BP m) {st : MachineState} (hA : A225 k m st) :
    Eventually (stepX) (Ret m) st := by
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF : Mapped st.data.dmem (R 240 m) 248 ∧ NoWrap (R 240 m) 248 := ⟨hA.mp, (fr240 hb.mem hra (Kept.refl _)).2⟩
  have hFn := hF.2
  unfold NoWrap at hFn
  let E := Env.ofMachine st.data [(R 240 m, 248)] (fun _ => 0) (Host.addrOf (k + 232)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S225 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w225_ok with a0 sp0 pop0 ww0 rg0 sp1 r151 bp1 bx1 r121 r131 r141 m48 ww1 rg1
  have hl104 : (Sym.load 0 104 4).eval E = wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 :=
    load_eqN (r := 0) rfl hF.1 (by decide)
  obtain ⟨hpops, hkeep⟩ := exit32 hA.ws
  have hlt := hA.lt
  walk_open hp w225 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the box returned
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hk := hm1.kept hwf
    have hax : reg st1.data .rax = word st.data.dmem (R 240 m + BitVec.ofNat 64 112) :=
      (hm1.regs .rax _ a0).trans (load_eq (r := 0) rfl hF.1 (by decide))
    have no0 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 ≠ 0 := fun t0 =>
      absurd ((tag0 (hl104.trans t0)).symm.trans hc1.1) (by decide)
    refine .done _ ⟨exit_ret (r := 0) rfl hF.1 (o := 240) (by decide) (hA.ws (240, word m.dmem (rspOf m))
        (by simp [ws32])) hpc1,
      exit_rsp hm1 rfl sp0 (k := 248) (by rw [← r_add 240 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun h => absurd hlt (Nat.not_lt.mpr h), fun ht _ hgt => ?_, fun ht _ hle => absurd ((hA.stack ht).1 hle).1 no0,
      fun ht _ => ?_, exit_saved hm1 rfl hF.1 pop0 hpops hkeep, hm1.df.trans hA.df⟩
    · obtain ⟨-, bx, so, -, lv⟩ := (hA.stack ht).2 hgt
      rw [hax]
      exact box_ret bx so lv hf hk
    · obtain ⟨b, dl, e, hBB, hat, hpost, -, hO, hHF, -, -⟩ := hA.heap ht
      refine ⟨b, dl, e, hBB, hat, hpost, hO, fun t1 => ?_, fun t0 => ⟨fun hgt => ?_, fun hle => ?_⟩⟩
      · obtain ⟨-, o2, o3, o4⟩ := hHF.2.2.2 t1
        exact ⟨hax.trans o2, (o3.trans hf).mono fun q h => h.elim id False.elim, o4.trans hk⟩
      · obtain ⟨-, bx, so, -, lv⟩ := hHF.2.2.1 t0 hgt
        rw [hax]
        exact box_ret bx so lv hf hk
      · exact absurd (hHF.2.1 t0 hle).1 no0
  -- the loop from `i = 0`
  have no1 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 104) 4 ≠ 1 := fun t1 => by
    have h : (SBool.cmp .eq .W32 (.load 0 104 4) (.lit 1)).eval E = false := hc1.1
    rw [show (SBool.cmp .eq .W32 (.load 0 104 4) (.lit 1)).eval E =
      CmpOp.apply .eq .W32 ((Sym.load 0 104 4).eval E) (BitVec.ofNat 64 1) from rfl, hl104, t1] at h
    exact absurd h (by decide)
  have hf48 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m + BitVec.ofNat 64 48) 8) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      cases hb'
      dsimp only at h1 h2
      rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      omega
  have hk1 := hm1.kept hwf
  have hk56 : ∀ t, (t < 48 ∨ 56 ≤ t) → t < 248 → st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) =
      st.data.dmem.get? (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => hf48 _ fun hx => by
    rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hwin48 : ∀ q, InRange (R 240 m + BitVec.ofNat 64 48) 8 q → WinN N m q := fun q h => by
    rw [← inR_eq (p := R 240 m) (q := q)]
    refine win240 hb.mem hra ?_
    rw [X86.Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega
  have hat32 : atOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 8) (n' := 4) (by decide))
  have hst32 : stOf m < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide))
  -- the outer head at `i = 0` from a reference memory `e` and base `K`
  have mk : ∀ (e : DataMem) (K : Nat), K < 2 ^ 32 →
      wordN st.data.dmem (R 240 m + BitVec.ofNat 64 108) 4 = BitVec.ofNat 64 K →
      MemAt N (withMem m e) (MOf m) →
      MemEff e st.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) →
      I232 k m e ((K + atOf m) % 2 ^ 32) st1 0 := fun e K hK hv hMA he0 => by
    have hw : ∀ t, (t + 8 ≤ 48 ∨ 56 ≤ t) → t + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 t) =
        word st.data.dmem (R 240 m + BitVec.ofNat 64 t) := fun t h1 h2 => word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk56 _ (by omega) (by omega)
    refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 40).trans (r32 m 8)), (hm1.regs .r15 _ r151).trans rfl,
      (hm1.regs .rbx _ bx1).trans (hA.rbx.trans ?_), (hm1.regs .r12 _ r121).trans hA.r12,
      (hm1.regs .r13 _ r131).trans hA.r13, (hm1.regs .r14 _ r141).trans hA.r14, ⟨?_, ?_, ?_, ?_,
      hm1.df.trans hA.df, Nat.zero_le _, ⟨memOf m.dmem (MOf m), rfl, hMA.walk he0 hf48 hwin48 hk1⟩⟩⟩
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      unfold sI stOf at *
      omega
    · rw [← r32 m 16, hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide), m48]
      show BinOp.apply .add .W32 (E.load 0 108 4) (reg st.data .rbp) = _
      rw [load_eqN (r := 0) rfl hF.1 (by decide), hv, hA.rbp]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold atOf at hat32 ⊢
      omega
    · rw [← r32 m 24, hw 56 (.inr (by decide)) (by decide)]; exact hA.w56
    · rw [← r32 m 56, show wordN st1.data.dmem (R 240 m + BitVec.ofNat 64 (56 + 32)) 4 =
        wordN st.data.dmem (R 240 m + BitVec.ofNat 64 88) 4 from wordN_congr fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk56 _ (by omega) (by omega)]
      exact hA.w88
    · intro p hp
      have hp1 : 160 ≤ p.1 ∧ p.1 ≤ 208 := by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← r32 m p.1, hw _ (.inr (by omega)) (by omega)]
      exact hA.ws (p.1 + 32, p.2) (by
        simp only [ApplyHint.ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | h | h | h | h | h | h <;> rw [h] <;> simp [ws32])
  have tabM : TabAt m m.dmem := ⟨hb.tab.pLo, hb.tab.pHi, hb.tab.pM, fun q hq => (hb.tab.sep q hq).2.1⟩
  by_cases ht : tgOf m = 1
  · -- heap: from `log_at`'s return `e`
    obtain ⟨b, dl, e, hBB, hat, hpost, hMA, hO, hHF, hso, eB⟩ := hA.heap ht
    have hH := hb.heap ht hlt
    have t0 : wordN e.dmem (R 320 m) 4 = 0 := by
      rcases hHF.1 with h | h
      · exact h
      · exact absurd (hHF.2.2.2 h).1 no1
    have hle : (wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + nbE m ≤ 2 ^ 28 :=
      Nat.le_of_not_lt fun hgt => no1 (hHF.2.2.1 t0 hgt).1
    obtain ⟨-, hv, so, kp⟩ := hHF.2.1 t0 hle
    have hpt : ∀ {a : BitVec 64} {bs : List UInt8}, BytesAt m.dmem a bs → NoWrap a bs.length →
        Apart a bs.length (W N m) (stack + N + 8) → (∀ i < bs.length, TabQ (a + BitVec.ofNat 64 i)) →
        BytesAt e.dmem a bs := fun hB hnw hW hq i hi => by
      refine (hso _ fun h => ?_).trans (hB i hi)
      have hs := hb.tab.sep _ (hq i hi)
      rcases h with h | h | h | h | h
      · exact not_inRange_of_apart hW hnw hb.mem.stk.wNw hi h
      · exact hs.2.2.2.1 h
      · exact hs.2.2.2.2 h
      · exact hs.2.2.1 h
      · rw [hB i hi] at h; simp at h
    have tabE : TabAt m e.dmem := ⟨hpt hb.tab.pLo (by rw [tlo_len]; exact hb.tab.lNw) (by rw [tlo_len]; exact hb.tab.lW)
        fun i hi => .inl (AHxBh.inRn _ (by rw [tlo_len] at hi; exact hi)),
      hpt hb.tab.pHi (by rw [thi_len]; exact hb.tab.hNw) (by rw [thi_len]; exact hb.tab.hW)
        fun i hi => .inr (.inl (AHxBh.inRn _ (by rw [thi_len] at hi; exact hi))),
      hpt hb.tab.pM hb.tab.mNw hb.tab.mW fun i hi => .inr (.inr (AHxBh.inRn _ hi)),
      fun q hq => by unfold InMem; rw [eB]; exact (hb.tab.sep q hq).2.1⟩
    have hL : LC m e.dmem (((wordN e.dmem (R 320 m + BitVec.ofNat 64 4) 4).toNat + atOf m) % 2 ^ 32) :=
      ⟨hMA, hO, Nat.mod_lt _ (by decide), hH.fit _ hle, tabE⟩
    have he0 : MemEff e.dmem st.data.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) := by
      have h := hMA.walk (hMA.refl (X := WinN N m)) so (fun _ h => h) kp
      rwa [show memOf (withMem m e.dmem).dmem (MOf m) = memOf m.dmem (MOf m) from hO] at h
    refine (loop hp hgp hput hb hL ⟨0, (Nat.sub_zero _).symm, mk _ _ (by omega) hv hMA he0⟩).mono
      fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h), fun h => absurd ht h,
        fun h => absurd ht h, fun _ _ => ⟨b, dl, e, hBB, hat, hpost, hO, fun t1 => absurd (t0.symm.trans t1)
          (by decide), fun _ => ⟨fun hgt => absurd hle (Nat.not_le.mpr hgt), fun _ => h3⟩⟩, h4⟩
  · -- stack: from the entry
    have hle : bS m + nbE m ≤ 2 ^ 28 := Nat.le_of_not_lt fun hgt => no1 ((hA.stack ht).2 hgt).1
    obtain ⟨-, hv, so, kp⟩ := (hA.stack ht).1 hle
    have hL : LC m m.dmem ((bS m + atOf m) % 2 ^ 32) :=
      ⟨hb.mem, rfl, Nat.mod_lt _ (by decide), hb.fit ht hlt hle, tabM⟩
    refine (loop hp hgp hput hb hL ⟨0, (Nat.sub_zero _).symm, mk _ _ (by omega) hv hb.mem
      (hb.mem.walk hb.mem.refl so (fun _ h => h) kp)⟩).mono
      fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd hlt (Nat.not_lt.mpr h),
        fun _ _ hgt => absurd hle (Nat.not_le.mpr hgt), fun _ _ _ => h3, fun h => absurd h ht, h4⟩

/-- **Arm 12**: `WindowsExp` puts `g_word` of `count` windows of the cell's word into cells from its base. -/
theorem body {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    (hbb : Spec (Labels.label bbL) BitsBase.Pre BitsBase.Post) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hput : PutSpec) : BodyOk k 12 BP Q := fun _ hpre hb _ ha =>
  (stepW hp hwa hpre hb ha).bind fun _ hA => (step205 hp hbb hpre hb hA).bind fun _ h =>
    h.elim (fun h => .done _ h) fun h => step225 hp hgp hput hb h

end

end X86.Pilot.AHxWe
