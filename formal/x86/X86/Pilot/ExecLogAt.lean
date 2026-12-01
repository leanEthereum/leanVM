module

public import X86.Pilot.ExecLogAtTail

/-!
# `cpu::execute::log_at`: the contract

`spec`: the walk to `k_word_at`, its contract, then `tailB`.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.ExecDlogAt (cD loD hiD BoxD G)

@[expose] public section

def kwL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute9k_word_at"

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem w192_in {V V' q : BitVec 64} {r s : Nat} (hV : V.toNat = r - (s + 536)) (hV' : V'.toNat = r - (s + 304))
    (sp : s + 536 ≤ r) (top : r + 24 ≤ 2 ^ 64) (h : InRange V' (s + 192) q) : InRange V (s + 536) q := by
  have a : V'.toNat + (s + 192) ≤ 2 ^ 64 := by clear h; omega
  rw [inRange_iff a] at h
  have b : V.toNat + (s + 536) ≤ 2 ^ 64 := by rw [hV, Nat.sub_add_cancel sp]; omega
  rw [inRange_iff b]
  omega

/-- **The contract**: placed anywhere, `log_at` gives the fault `k_word_at` gives, boxed, or `log_below`'s result
on cell `fp + offset`'s word below `MAX_CELLS`: `Ok` and the exponent, or `Fault::NotAGPower` boxed. -/
theorem spec {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  have hFm : Mapped m.dmem (R 112 m) 136 := by
    have := (frame_ok hpre (Kept.refl _) (o := 0) (n := 136) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  let E := Env.ofMachine m [(R 112 m, 136)] (fun _ => 0) (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 112).trans (r_add 112 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi hsi hdx hcx hbx h12 hsp hbp hpu hra hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = reg m .rsi := hm1.regs .rdi _ hdi
  have hsi1 : reg st1.data .rsi = reg m .rdx := hm1.regs .rsi _ hsi
  have hdx1 : reg st1.data .rdx = UnOp.apply .trunc .W32 (reg m .r8) := hm1.regs .rdx _ hdx
  have hcx1 : reg st1.data .rcx = UnOp.apply .trunc .W32 (reg m .r9) := hm1.regs .rcx _ hcx
  have hbx1 : reg st1.data .rbx = outOf m := hm1.regs .rbx _ hbx
  have h121 : reg st1.data .r12 = gOf m := hm1.regs .r12 _ h12
  have hbp1 : reg st1.data .rbp = reg m .rbp := hm1.regs .rbp _ hbp
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 136) (lo := 0) (hi := 112) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hY1w : SameOutside m.dmem st1.data.dmem (InRange (W 536 m) (stack + 536)) := hf1.mono fun q h =>
    inWin' hpre (o := 0) (n := 112) (by decide) (by rwa [BitVec.add_zero])
  have hW1 : ∀ o, o + 8 ≤ 136 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  simp only [pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hpu
  obtain ⟨p72, p80, p88, p96, p104⟩ := hpu
  have hcf1 : CallFrame m (R 112 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW1 72 (by decide), p72]; rfl
    · rw [hW1 80 (by decide), p80]; rfl
    · rw [hW1 88 (by decide), p88]; rfl
    · rw [hW1 96 (by decide), p96]; rfl
    · rw [hW1 104 (by decide), p104]; rfl
    · rw [hW1 112 (by decide), hra]
      show E.load 0 112 8 = _
      rw [load_eq (r := 0) rfl hFm (by decide), r_add]
  have e192 := w192_nat' hpre hsp1
  have h1 : (W 536 m).toNat ≤ (W 192 st1.data).toNat := by rw [hW, e192]; omega_only [sp]
  have h2 : (W 192 st1.data).toNat + (stack + 200) ≤ (W 536 m).toNat + (stack + 560) := by
    rw [hW, e192]; omega_only [sp]
  obtain ⟨hwm, hwn⟩ := part_ok hpre.wMap hpre.wNw hk1 h1 h2
  have hwg : Apart (W 192 st1.data) (stack + 200) base size := (ExecDlogAt.apart_in hpre.wG.symm h1 h2).symm
  have hcK : KWordAt.cK st1.data = cD m := by
    unfold KWordAt.cK cD
    rw [hdx1, hcx1]
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega_only []
  have hP : KWordAt.Pre st1.data := ⟨⟨by rw [hsp1, hR]; omega_only [sp], hwm, hwn, hwg, hm1.df.trans hpre.df⟩,
    fun hc => (cellK_of hpre (hcK ▸ hc) hsp1 hdi1 hsi1 hdx1 hcx1 hk1 hY1w).2.1⟩
  refine call_leaf hpc1 hkw hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hok, hnk, hoom, hsv⟩ := hq
  have hsp2' : rspOf st2.data = R 112 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans hbx1
  have h122 : reg st2.data .r12 = gOf m := (hsv.1 .r12 rfl).trans h121
  have hbp2 : reg st2.data .rbp = reg m .rbp := (hsv.1 .rbp rfl).trans hbp1
  have hg1 : G m (Y m m.dmem) st1.data.dmem := ⟨hY1w.mono fun q h => .inl h, hk1, fun q _ =>
    live_eq hf1 (fun _ hi h => not_inRange_of_apart (hFG.symm.mono (Nat.le_refl _) (by decide)) base_nw
      (hFn.mono (by decide)) hi h) q⟩
  have hW192 : ∀ q, InRange (W 192 st1.data) (stack + 192) q → InRange (W 536 m) (stack + 536) q :=
    fun q h => w192_in hW e192 sp ht h
  have hbW : ∀ i < size, ¬InRange (W 192 st1.data) (stack + 192) (base + BitVec.ofNat 64 i) := fun i hi h =>
    not_inRange_of_apart (hwg.symm.mono (Nat.le_refl _) (by omega_only [])) base_nw (hwn.mono (by omega_only [])) hi h
  have hwsW : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (W 192 st1.data) (stack + 192) (R 112 m + BitVec.ofNat 64 p.1 +
      BitVec.ofNat 64 j) := fun p hp j hj h => by
    obtain ⟨o1, o2⟩ := ws_off hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have e := frame_off hpre (o := p.1 + j) (by omega_only [o2, hj])
    rw [inRange_iff (x := W 192 st1.data) (n := stack + 192) (by rw [e192]; omega_only [sp, ht]), e192, e] at h
    omega_only [h, o1, sp]
  have hbox : ∀ t, KWordAt.Boxed st1.data st2.data t →
      G m (Y m m.dmem) st2.data.dmem ∧ CallFrame m (R 112 m) (ws m) st2.data := fun t hb => by
    obtain ⟨-, -, hF, hA, -, hfr⟩ := hb
    have hfresh : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rdx := fun q hq he => by
      have := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
    refine ⟨hg1.step hfr (fun q h => ?_) (fun q h => .inr (.inr (.inr h))) hsv.2.1 fun q hq => hA.2 q (hfresh q hq),
      hcf1.call hsv hfr fun p hp j hj hx => ?_⟩
    · rcases h with h | h | h
      · obtain ⟨e, hlt⟩ := Dlog.inRange_at h
        rw [e]
        exact .inr (hF.2.1 _ hlt)
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inl (hW192 q h))
    · obtain ⟨o1, o2⟩ := ws_off hp
      rcases hx with hx | hx | hx
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact RustAlloc.not_fresh hF ((hFm.of_kept hk1) _ (by omega_only [o2, hj])) hx
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega_only [o2, hj]) hx
      · exact hwsW p hp j hj hx
  by_cases hc : cD m < 2 ^ 28
  · obtain ⟨-, -, hlo, hhi'⟩ := cellK_of hpre hc hsp1 hdi1 hsi1 hdx1 hcx1 hk1 hY1w
    by_cases hh : hiD m = 0
    · obtain ⟨hax, hdx2, hfr⟩ := hok (hcK ▸ hc) (hhi' ▸ hh)
      have hg2 : G m (Y m m.dmem) st2.data.dmem := hg1.step hfr (fun q h => .inl (.inl (hW192 q h)))
        (fun q h => .inr (.inr (.inr h))) hsv.2.1 fun q _ => live_eq hfr hbW q
      exact tailB hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 (hcf1.call hsv hfr hwsW) hg2
        (fun h => absurd hc (Nat.not_lt.mpr h)) (fun _ h => absurd hh h)
        fun _ _ => ⟨hax, hdx2.trans hlo, (hY1w.trans hfr).mono fun q h => h.elim id (hW192 q)⟩
    · obtain ⟨hax, hb, -⟩ := hnk (hcK ▸ hc) fun h => hh (hhi'.symm.trans h)
      obtain ⟨hg2, hcf2⟩ := hbox 2 hb
      exact tailB hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 hcf2 hg2 (fun h => absurd hc (Nat.not_lt.mpr h))
        (fun _ _ => ⟨hax, ExecDlogAt.BoxD.of_box hk1 hb⟩) fun _ h => absurd h hh
  · obtain ⟨hax, hb⟩ := hoom (by rw [hcK]; omega_only [hc])
    obtain ⟨hg2, hcf2⟩ := hbox 6 hb
    exact tailB hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 hcf2 hg2 (fun _ => ⟨hax, ExecDlogAt.BoxD.of_box hk1 hb⟩)
      (fun h => absurd h hc) fun h => absurd h hc

end

end

end X86.Pilot.ExecLogAt
