module

public import X86.Pilot.RV2Entry1
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the entry's walk and `derive_config`

`entryA`: from the entry, `w0` (the pushes, `log_n` at 8), `derive_config` called with `out = B + 64`, back at 13
(`D13`). `words_dc`: frame words through a callee writing in `XT`, the registry and bytes that were not data memory.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

theorem words_dc {m : MachineData} (hpre : Pre m) {t : List (Nat × BitVec 64)} (hok : offOk t = true)
    {d1 d2 : DataMem} (hw : WordsAt d1 (B m) t) (hmap : Mapped d1 (B m) 280)
    (hf2 : SameOutside d1 d2 (fun a => XT m a ∨ InRange base size a ∨ d1.get? a = none)) : WordsAt d2 (B m) t :=
  hw.keep hf2 fun p hp i hi hX => by
    have hpa := List.all_eq_true.mp hok p hp
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpa
    have e : B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i = B m + BitVec.ofNat 64 (p.1 + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rcases hX with hX | hX | hX
    · exact words_XT hpre hok p hp i hi hX
    · rw [e] at hX
      exact nin0 (B_ok hpre (Kept.refl _)).2 base_nw (B_G hpre) (Nat.le_refl _) (by omega) hX
    · have h1 := hmap (p.1 + i) (by omega)
      rw [← e, hX] at h1
      exact absurd h1 (by decide)

omit [AllocModel] [XHostV] in
theorem b64 (m : MachineData) (x : Nat) :
    B m + BitVec.ofNat 64 64 + BitVec.ofNat 64 x = B m + BitVec.ofNat 64 (64 + x) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The entry, to `derive_config`'s return.** -/
theorem entryA {k : Nat} (hp : Placed code k) (hdc : Spec (Labels.label dcL) WdcModel.Pre WdcAp)
    {m : MachineData} (hpre : Pre m) : Eventually stepX (D13 k m) ⟨m, Host.addrOf k⟩ := by
  have hwf := E1_wf hpre (Kept.refl m.dmem) (Host.addrOf (k + 13)).toBitVec
  have hm : Match (E1 m m (Host.addrOf (k + 13)).toBitVec) S0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 272).trans (B_ret m)).symm, trivial⟩ trivial trivial trivial
  ok_split w0_ok with k0 bx0 di0 sp0 r14' ra0 m8 m224 m232 m240 m248 m256 m264 ww0 rg0
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := walk_frame hpre (Kept.refl m.dmem) hm1 ww0 (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hcs : ∀ q ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15],
      reg st1.data q = reg m q := fun q hq => reg_all hm1 k0 hq
  have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di0).trans (eval_ptr rfl 64)
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp0).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hdf1 : st1.data.df = false := hm1.df.trans hpre.stk.df
  have hfr1 : SameOutside m.dmem st1.data.dmem (Fr m) := hf1.mono fun q h => .inr (.inr (.inl (B_in hpre h)))
  have hK1 := w_keepH hpre hf1 fun _ h => B_in hpre h
  -- the words the walk leaves
  have hww : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 280 → (loadSym w0.S0.mem 0 o 8).eval
      (E1 m m (Host.addrOf (k + 13)).toBitVec) = v → X86.word st1.data.dmem (B m + BitVec.ofNat 64 o) = v :=
    fun ho h => (wword hpre (Kept.refl _) hm1 rg0 ho).trans h
  have hw1 : WordsAt st1.data.dmem (B m) ((8, reg m .rsi) :: ws0 m) := by
    intro p hp
    simp only [ws0, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hww (o := 8) (by decide) (by rw [m8]; rfl)
    · exact hww (o := 224) (by decide) (by rw [m224]; rfl)
    · exact hww (o := 232) (by decide) (by rw [m232]; rfl)
    · exact hww (o := 240) (by decide) (by rw [m240]; rfl)
    · exact hww (o := 248) (by decide) (by rw [m248]; rfl)
    · exact hww (o := 256) (by decide) (by rw [m256]; rfl)
    · exact hww (o := 264) (by decide) (by rw [m264]; rfl)
    · show X86.word st1.data.dmem (B m + BitVec.ofNat 64 272) = X86.word m.dmem (rspOf m)
      obtain ⟨hB, hW, h0, w0⟩ := geo hpre
      have e : (B m + BitVec.ofNat 64 272).toNat = (rspOf m).toNat := by rw [B_ret]
      rw [keepW hf1 (by rw [e]; omega_only [hW, h0, w0]) fun p h => by
        rw [inRange_iff (by rw [hB]; omega_only [h0, w0, hW])] at h
        rw [e]; omega_only [h, hB, h0], B_ret]
  refine call_leaf hpc1 hdc (dcPre hpre hk1 hsp1 hdi1 hdf1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨⟨⟨h16, h17, hok, hfr, hsv⟩, hlvi⟩, hap⟩ := hq
  have ho : WdcModel.outOf st1.data = B m + BitVec.ofNat 64 64 := hdi1
  have hn : WdcModel.nOf st1.data = nOf m := by
    unfold WdcModel.nOf nOf; rw [hcs .rsi (by simp)]
  have hr : WdcModel.rOf st1.data = rOf m := by
    unfold WdcModel.rOf rOf; rw [hcs .rdx (by simp)]
  have hsh : WdcModel.Shape st1.data ↔ Shp m := by unfold WdcModel.Shape Shp; rw [hn, hr]
  have hent : WdcModel.ent st1.data = entOf m := by unfold WdcModel.ent entOf; rw [hn, hr]
  have hX : ∀ a, WdcModel.Wr st1.data a → XT m a ∨ InRange base size a ∨ st1.data.dmem.get? a = none :=
    fun a h => by
      unfold WdcModel.Wr at h
      rw [ho] at h
      rcases h with h | h | h | h
      · exact .inl (out_xt (Nat.le_refl _) h)
      · exact .inr (.inl h)
      · exact .inl (win_xt hpre hsp1 (k := stack + 408) (n := stack + 408) (by omega) (by omega) h)
      · exact .inr (.inr h)
  have hf2 := hfr.mono hX
  have hk2 := hsv.2.1
  have hnone : ∀ a, st1.data.dmem.get? a = none → m.dmem.get? a = none := fun a h => by
    cases h0 : m.dmem.get? a with
    | none => rfl
    | some v => have := hk1 a (by rw [h0]; rfl); rw [h] at this; exact absurd this (by decide)
  have hfr2 : SameOutside m.dmem st2.data.dmem (Fr m) := (hfr1.trans hf2).mono fun a ha => ha.elim id fun ha =>
    ha.elim (xt_fr hpre) fun ha => ha.elim (fun hb => .inr (.inr (.inr (.inl hb))))
      fun hn => .inr (.inr (.inr (.inr (hnone a hn))))
  have hko2 : Kept m.dmem st2.data.dmem := hk1.trans hk2
  have hlv2 : Lv m st2.data.dmem := fun a ha => (hlvi a (hk1 a ha)).trans (hK1.2 a)
  have hself : ∀ i < 360, st2.data.dmem.get? (selfOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (selfOf m + BitVec.ofNat 64 i) := fun i hi => by
    rw [hfr _ fun h => ?_, hf1 _ (self_notB hpre hi)]
    unfold WdcModel.Wr at h
    rw [ho] at h
    rcases h with h | h | h | h
    · exact st_self hpre hi (xt_st hpre (.inr (by unfold InRange at *; omega)))
    · exact st_self hpre hi (.inr h)
    · exact st_self hpre hi (.inl (by
        have := win_in hpre hsp1 (k := stack + 408) (n := stack + 408) (by omega) (by omega) h
        unfold InRange at *; omega))
    · have := hk1 _ (hpre.sM i hi); rw [h] at this; exact absurd this (by decide)
  have hgnd : X86.word st2.data.dmem (selfOf m) = 0 := by
    have := word_congr (d := m.dmem) (d' := st2.data.dmem) (a := selfOf m + BitVec.ofNat 64 0)
      fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself _ (by omega)
    rw [add_ofNat_zero] at this
    rw [this]
    exact hpre.ground
  have h64 : ∀ x, WdcModel.outOf st1.data + BitVec.ofNat 64 x = B m + BitVec.ofNat 64 (64 + x) := fun x => by
    rw [ho, b64]
  have hfresh : ∀ {p : BitVec 64} {cp : Nat}, WdcModel.Blk st1.data st2.data.dmem p cp →
      WdcModel.Blk m st2.data.dmem p cp :=
    fun b => ⟨b.nz, b.live, b.map, b.nw, b.ag, fun i hi => hnone _ (b.fr i hi)⟩
  have hqp : Shp m → WdcModel.qp st1.data = qpOf m := fun hs => by
    obtain ⟨s1, s2, s3, s4⟩ := hs
    unfold WdcModel.qp qpOf
    rw [hent]
    exact hpre.tab.word hpre hfr1 (o := 240 * (rOf m - 1) + 16 * (nOf m - 16)) (by omega)
  have hql : Shp m → WdcModel.ql st1.data = qlW m := fun hs => by
    obtain ⟨s1, s2, s3, s4⟩ := hs
    unfold WdcModel.ql qlW
    rw [hent]
    unfold entOf
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hpre.tab.word hpre hfr1 (o := 240 * (rOf m - 1) + 16 * (nOf m - 16) + 8) (by omega)
  refine ⟨hpc2, by rw [hsp2, hsp1], (hsv.1 .rbx rfl).trans ((reg_of hm1 bx0).trans (eval_ptr rfl 64)),
    (hsv.1 .r14 rfl).trans (reg_of hm1 r14'), words_dc hpre (by simp [offOk, ws0]) hw1 (B_ok hpre hk1).1 hf2,
    hsv.2.2.trans hm1.df, hfr2, hko2, hlv2, (mem0 hpre).self hself hfr2 hko2 hlv2, hgnd, fun hb => ?_,
    fun hs hq => ?_, fun hs hq => ?_⟩
  · obtain ⟨a, b⟩ := h16 fun h => hb (hsh.mp h)
    rw [ho] at a
    rw [h64] at b
    exact ⟨a, b⟩
  · obtain ⟨a, b⟩ := h17 (hsh.mpr hs) (by rw [hql hs, hn]; exact hq)
    rw [ho] at a
    rw [h64] at b
    exact ⟨a, b⟩
  · obtain ⟨va, vb, w48', w56'⟩ := hok (hsh.mpr hs) (by rw [hql hs, hn]; exact hq)
    have hap' := hap (hsh.mpr hs) (by rw [hql hs, hn]; exact hq)
    rw [hn, hr] at va
    rw [hn] at vb
    rw [h64, h64, h64, ho] at hap'
    rw [h64, hqp hs] at w48'
    rw [h64, hql hs] at w56'
    have bL := va.blk
    have bF := vb.blk
    rw [h64, h64] at bL bF
    have lnL := va.ln
    have lnF := vb.ln
    rw [h64] at lnL lnF
    have leL := va.le
    have leF := vb.le
    rw [h64] at leL leF
    refine ⟨lnL, lnF, w48', w56', hfresh bL, hfresh bF, hap', leL, leF,
      ⟨(X86.word _ _).isLt, (X86.word _ _).isLt⟩,
      fun i hi => ?_, fun i hi => ?_⟩
    · have := va.vals i hi
      rw [h64] at this
      exact this
    · have := vb.vals i hi
      rw [h64] at this
      exact this

end

end X86.Pilot.RV2
