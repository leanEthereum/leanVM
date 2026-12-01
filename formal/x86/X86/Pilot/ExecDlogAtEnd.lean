module

public import X86.Pilot.ExecDlogAtKit

/-!
# `cpu::execute::dlog_at`: back from `dlog`

The `GPow`'s box kept by the steps outside `dlog` (`gkeep`); from `dlog`'s return (`tailC`): `Ok(a << 17 | j)` copied
into the result, or `Fault::NotAGPower` boxed by `fault` and the box returned.
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The `GPow`'s box, if any: `BabyOk`, it and its table apart from the window, the result and the `GPow`. -/
def Box2 (m : MachineData) (d : DataMem) : Prop :=
  Dlog.boxOf d (gOf m) ≠ 0 → Dlog.BabyOk d (Dlog.boxOf d (gOf m)) ∧
    Dlog.Away d (Dlog.boxOf d (gOf m)) (W 400 m) (stack + 432) ∧ Dlog.Away d (Dlog.boxOf d (gOf m)) (outOf m) 32 ∧
    Dlog.Away d (Dlog.boxOf d (gOf m)) (gOf m) 96

/-- **The box kept** by a change in the window, the result, the registry and new bytes. -/
theorem gkeep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hgm : Mapped d (gOf m) 96) (hgp : GPost m d)
    (hb : Box2 m d) (hf : SameOutside d d' (Y m d)) (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    GPost m d' ∧ Box2 m d' := by
  have w' : NoWrap (W 400 m) (stack + 400) := hpre.wNw.mono (by omega)
  have hbox : Dlog.boxOf d' (gOf m) = Dlog.boxOf d (gOf m) := by
    unfold Dlog.boxOf
    refine hf.word fun i hi hx => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with h | h | h | h
    · exact not_inRange_of_apart (i := 88 + i) (hpre.gW.mono (Nat.le_refl _) (by omega)) hpre.gNw w' (by omega) h
    · exact not_inRange_of_apart (i := 88 + i) hpre.gO hpre.gNw hpre.oNw (by omega) h
    · exact not_inRange_of_apart (i := 88 + i) hpre.gG hpre.gNw base_nw (by omega) h
    · exact absurd (hgm (88 + i) (by omega)) (by rw [h]; decide)
  by_cases hB : Dlog.boxOf d (gOf m) = 0
  · exact ⟨⟨fun h => absurd (hbox.trans hB) h, fun h => hbox.trans (hgp.2.1 h),
      fun _ h => absurd (hbox.trans hB) h⟩,
      fun h => absurd (hbox.trans hB) h⟩
  · obtain ⟨hb0, hA, hO, hG⟩ := hb hB
    obtain ⟨hb', hA', hO', hG', hP, hN⟩ :=
      babyKeep hpre.wNw hpre.oNw hpre.gNw hb0 hA hO hG (hf.mono fun q h => .inl h) hl
    rw [← hbox] at hb' hA' hO' hG' hP hN
    refine ⟨⟨fun _ => hb', fun h => hbox.trans (hgp.2.1 h), fun h0 h => ?_⟩, fun _ => ⟨hb', hA', hO', hG'⟩⟩
    rw [hP, hN, hbox]
    exact hgp.2.2 h0 (by rwa [hbox] at h)

omit [XHostV] [AllocModel] in
/-- A caller's word, its offset. -/
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [XHostV] [AllocModel] in
theorem w16_aux {V V' q : BitVec 64} {r s : Nat} (hV : V.toNat = r - (s + 400)) (hV' : V'.toNat = r - 112 - (s + 16))
    (sp : s + 400 ≤ r) (top : r + 32 ≤ 2 ^ 64) (h : InRange V' (s + 16) q) : InRange V (s + 400) q := by
  have a : V'.toNat + (s + 16) ≤ 2 ^ 64 := by clear h; omega
  rw [inRange_iff a] at h
  have b : V.toNat + (s + 400) ≤ 2 ^ 64 := by rw [hV, Nat.sub_add_cancel sp]; omega
  rw [inRange_iff b]
  omega

theorem live_out {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (outOf m) 32)) :
    ∀ q, (d.get? q).isSome → live d' q = live d q := fun q _ =>
  live_eq hf (fun _ hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h) q

/-- **Back from `fault`**: the box written into the result, the return. -/
theorem tailD {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hc : cD m < 2 ^ 28)
    (hhi : hiD m = 0) (hd : Dlog.dlogM (loD m) (nbD m) = none) {d1 : MachineData} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 46)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (hcf : CallFrame m (R 112 m) (ws m) st.data)
    (hbox : BoxD m.dmem st.data.dmem (reg st.data .rax) 3) (hg : G m (Chg m) st.data.dmem)
    (hk1 : Kept m.dmem d1.dmem) (hk1s : Kept d1.dmem st.data.dmem)
    (hf1 : SameOutside d1.dmem st.data.dmem (Y m d1.dmem))
    (hl1 : ∀ q, (d1.dmem.get? q).isSome → live st.data.dmem q = live d1.dmem q)
    (hgp : GPost m d1.dmem) (hb2 : Box2 m d1.dmem) : Eventually stepX (Ret m) st := by
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hg.kp (o := 0) (n := 144) (by decide) (by decide)
  rw [BitVec.add_zero] at hFm hFn
  have hOm : Mapped st.data.dmem (outOf m) 32 := hpre.oMap.of_kept hg.kp
  have hFO : Apart (R 112 m) 144 (outOf m) 32 := by
    have := frame_apart hpre hpre.oW.symm (o := 0) (n := 144) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  let E := Env.ofMachine st.data [(R 112 m, 144), (outOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hFO)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hsp3 hpop3 hax3 h03 h83 hww3 hr3
  refine walk_then hp wD hwf (by walk_ret) hpc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st.data.dmem st3.data.dmem (InRange (outOf m) 32) := by
    have h := hm3.sameOutside_range hwf hww3 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hl3 := live_out hpre hf3
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hw0 : word st3.data.dmem (outOf m) = 1 := by
    have h := hm3.word hwf (r := 1) (o := 0) (by rw [hr3]; rfl) rfl (by decide)
    rw [BitVec.add_zero, h03] at h
    exact h
  have hw8 : word st3.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rax := by
    rw [hm3.word hwf (r := 1) (o := 8) (by rw [hr3]; rfl) rfl (by decide), h83]
    rfl
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf
  obtain ⟨hgp', hb2'⟩ := gkeep hpre (hpre.gMap.of_kept hk1) hgp hb2
    ((hf1.trans hf3).mono fun q h => h.elim id fun h => .inr (.inl h))
    fun q hq => (hl3 q (hk1s q hq)).trans (hl1 q hq)
  have hbm : (st.data.dmem.get? (reg st.data .rax)).isSome := by
    have := hbox.2.2.1.2.2.1 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hbx3 : BoxD m.dmem st3.data.dmem (word st3.data.dmem (outOf m + BitVec.ofNat 64 8)) 3 := by
    rw [hw8]
    exact hbox.keep hf3 (fun i hi h => notIn_fresh hbox.2.2.1 hpre.oMap hi h) hk3 (hl3 _ hbm)
  have hres : ResD m st3.data.dmem := ⟨fun h => absurd h (by omega), fun _ h => absurd hhi h,
    fun _ _ a j h => absurd (hd.symm.trans h) (by simp), fun _ _ _ => ⟨hw0, hbx3⟩⟩
  exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hcf.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hsp3 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    hres, hgp', (hg.so.trans hf3).mono fun q h => h.elim id fun h => .inl (.inr (.inl h)),
    fun q hq => (hl3 q (hg.kp q hq)).trans (hg.lv q hq), exit_saved hm3 rfl hFm hpop3 hpops hkeep,
    hcf.kept.trans hk3, hm3.df.trans hcf.df⟩
end

end

end X86.Pilot.ExecDlogAt
