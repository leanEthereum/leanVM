module

public import X86.Pilot.RegVPadK

/-!
# `Table::padding` with the registry kept: the contract

`specV`: `spec` with `PostV`, every registry entry at a data byte kept but the result buffer's, given
`from_elem`'s `PostLv`.
-/

namespace X86.Pilot.Padding

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Pilot.ExtKit X86.Code.F.Padding_979ccbd7
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)

@[expose] public section

variable [AllocModel] [XHostV]

theorem kExitV {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (ht : tOf m = 5) {p : BitVec 64}
    {c : Nat} {st : MachineState} (hK : K32 k m p c st) (hS : LvP m p st.data.dmem) :
    Eventually (stepX) (RetV m) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hFm : Mapped m.dmem (F m) 520 ∧ NoWrap (F m) 520 :=
    part_ok hpre.wMap hpre.wNw (Kept.refl _) (by omega_only [g1, g2, g3]) (by omega_only [g1, g2, g3, g4])
  have hk0 : Kept m.dmem st.data.dmem := hK.cf.kept
  have c92 := hK.c92
  have c8 := hK.c8
  have hc0 : 0 < c * 8 := by omega_only [c92]
  obtain ⟨e40, apF, -⟩ := lowF hpre hK.fresh hc0
  have aPO : Apart p (c * 8) (outOf m) 24 := AllocZeroed.fresh_apart hK.fresh hc0 hpre.oMap (by decide) hpre.oNw
  have oW := hpre.oW
  have hpn := hK.fresh.1
  unfold Apart at apF aPO oW
  unfold NoWrap at hpn
  have hFst : Mapped st.data.dmem (F m) 520 := hFm.1.of_kept hk0
  have hpm : Mapped st.data.dmem p 520 := hK.fresh.2.2.1.mono (by omega_only [c92])
  let E := Env.ofMachine st.data [(F m, 520), (p, 520), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFst, hFm.2⟩, ⟨hpm, by unfold NoWrap; omega_only [hpn, c92]⟩, ⟨hpre.oMap.of_kept hk0, hpre.oNw⟩]
      [apF, aPO, oW, e40, g1, g2, g3, c92]
  have hld : ∀ o, o + 8 ≤ 520 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl hFst ho
  have hm : Match E S32 st.data := by
    match_with using [S32] [hK.r12, hK.r14, hK.r15, hK.rsp, hK.rbx] []
    show E.load 0 24 8 = _
    rw [hld 24 (by decide), hK.vp, Env.base_eq (b := p) (n := 520) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
  ok_split w32_k with hpop hsp h0 h8 h16 hbuf hww hrg
  have hn : nOf m = 92 := by unfold nOf; rw [ht]; rfl
  walk_open hp w32 hwf hK.pc hm [] [] as st' hm' hc hpc'
  · exfalso
    have h := hc.1
    simp only [SBool.eval, Sym.eval] at h
    rw [show E.load 0 32 8 = _ from (hld 32 (by decide)).trans hK.vl] at h
    exact absurd h (by decide)
  refine .done _ ?_
  have hw2 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w32.S1.mem 2 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 2) (sz := 24) (by rw [hrg]; rfl) rfl ho
  have hcap : capO m st'.data = c := by
    unfold capO capW
    have h := hw2 0 (by decide)
    rw [BitVec.add_zero, h0] at h
    rw [h, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl, hld 16 (by decide), hK.vc, BitVec.toNat_ofNat]
    omega
  have hptr : ptrO m st'.data = p := by
    unfold ptrO ptrW
    rw [hw2 8 (by decide), h8, show (Sym.load 0 24 8).eval E = E.load 0 24 8 from rfl, hld 24 (by decide), hK.vp]
  have hsw := hm'.sameOutside_within hwf hww
  have hpb : ∀ q : BitVec 64, (∃ x ∈ [(0, 256, 264), (1, 320, 520), (2, 0, 24)], ∃ b sz,
      E.regions[x.1]? = some (b, sz) ∧
      b.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + x.2.2) →
      ((F m).toNat + 256 ≤ q.toNat ∧ q.toNat < (F m).toNat + 264) ∨
        (p.toNat + 320 ≤ q.toNat ∧ q.toNat < p.toNat + 520) ∨
        ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 24) := fun q ⟨x, hx, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [E, Env.ofMachine_regions] at hb <;> cases hb <;>
      dsimp only at h1 h2
    · exact .inl ⟨h1, h2⟩
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨by omega, h2⟩)
  have hl' : ∀ q, live st'.data.dmem q = live st.data.dmem q := MallocKit.live_eq hsw fun i hi h => by
    have b0 := base_nw (self := ‹AllocModel›)
    have hG := hpre.wG
    have oG := hpre.oG
    have pG := hK.fresh.2.2.2
    unfold NoWrap at b0
    unfold Apart at hG oG pG
    rcases hpb _ h with h | h | h <;> rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h
    · omega_only [h, hG, hi, g1, g2, g3]
    · omega_only [h, pG, hi, c92]
    · omega_only [h, oG, hi]
  refine ⟨exit_ret (r := 0) (sz := 520) (o := 512) rfl hFst (by decide)
      (hK.cf.words (512, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' (r := 0) rfl hsp (by rw [show BitVec.ofNat 64 520 = BitVec.ofNat 64 512 + 8#64 from rfl,
      ← BitVec.add_assoc, f512]), ?_, fun q h1 hs => (hl' q).trans (hS q (by rw [← hptr]; exact h1) hs)⟩
  unfold Post
  rw [hcap, hptr, hn]
  refine ⟨?_, c92, c8, fun _ => ⟨hK.p0,
    ⟨hK.fresh.1, hK.fresh.2.1, hK.fresh.2.2.1.of_kept (hm'.kept hwf), hK.fresh.2.2.2⟩,
    by rw [hl']; exact hK.plive⟩, fun i hi => ?_, fun q h1 h2 hs => (hl' q).trans (hK.lv q h1 h2 hs),
    (hK.fr.trans hsw).mono fun q hq => ?_, ⟨exit_saved hm' (r := 0) rfl hFst hpop (fun p hp => ?_) (fun q hq hn => ?_),
      hk0.trans (hm'.kept hwf), hm'.df.trans (hK.cf.df.trans rfl)⟩⟩
  · rw [hw2 16 (by decide), h16, show (Sym.load 0 32 8).eval E = E.load 0 32 8 from rfl, hld 32 (by decide), hK.vl]
  · unfold rowV
    by_cases hr : 40 ≤ i ∧ i < 65
    · simp only [ht, hr, and_self, ↓reduceIte]
      have hj : i - 40 < 25 := by omega
      have h := hm'.word hwf (r := 1) (sz := 520) (o := 8 * i) (by rw [hrg]; rfl) rfl (by omega)
      have hb := beq_iff_eq.mp (List.all_eq_true.mp hbuf (i - 40) (List.mem_range.mpr hj))
      rw [show 320 + 8 * (i - 40) = 8 * i by omega] at hb
      rw [h, hb, show (Sym.load 0 (56 + 8 * (i - 40)) 8).eval E = E.load 0 (56 + 8 * (i - 40)) 8 from rfl,
        hld _ (by omega)]
      exact hK.copy (i - 40) hj
    · have hr' : ¬(tOf m = 5 ∧ 40 ≤ i ∧ i < 65) := fun h => hr h.2
      simp only [hr', ↓reduceIte]
      rw [hsw.word fun t ht' h => ?_]
      · exact hK.zero i hi
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
        rcases hpb _ h with h | h | h <;> rw [toNat_add_ofNat _ _ (by omega_only [hpn, c92, hi, ht'])] at h
        · omega_only [h, apF, e40, hi, ht', c92, g2, g3]
        · omega_only [h, hr, hi, ht']
        · omega_only [h, aPO, hi, ht', c92]
  · have hWw : NoWrap (W m) (stack + 1192) := by unfold NoWrap; omega_only [g4]
    rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr hq))
    · rcases hpb _ hq with h | h | h
      · right; right; left; rw [inRange_iff hWw]; omega_only [h, g1, g2, g3]
      · right; right; right
        have e : p + BitVec.ofNat 64 (q.toNat - p.toNat) = q := by
          apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega_only [h, hpn, c92])]; omega
        rw [← e]; exact hK.fresh.2.1 _ (by omega_only [h, c92])
      · left; rw [inRange_iff hpre.oNw]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hK.cf.words (472, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hK.cf.words (480, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hK.cf.words (488, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hK.cf.words (496, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hK.cf.words (504, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact hK.rbp
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn

/-- **`Table::padding`'s contract with the registry kept** (`PostV`), given `from_elem`'s `PostLv`, `keccak_f`'s
and `memcpy`'s. -/
theorem specV {k : Nat} (hp : Placed code k) (hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostLv)
    (hkf : Spec (Labels.label keccakL) Permute.Pre Permute.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) Pre PostV := by
  intro m hpre
  have hwf := env0 (k := k) hpre
  have hm := match0 (k := k) (m := m)
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, cmp5, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact tailLeafV hfe hpre h hm1 hpc1
  · have h := hc1.1
    simp only [SBool.eval, Sym.eval, cmp5, Bool.not_eq_false', decide_eq_true_eq] at h
    exact (kStep1 hkf hpre hm1 hpc1).bind fun st2 h2 => (kStep2V hp hfe hpre h2).bind fun st3 ⟨_, _, h3, s3⟩ =>
      (kStep3V hp hmc hpre h3 s3).bind fun st4 ⟨h4, s4⟩ => kExitV hp hpre h h4 s4

end

end X86.Pilot.Padding
