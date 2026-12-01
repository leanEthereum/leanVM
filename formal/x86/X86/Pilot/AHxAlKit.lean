module

public import X86.Pilot.AHxAlDefs

/-!
# `cpu::execute::alloc`: the frame's geometry and the `Fault::OutOfMemory` exit

`geo`, `fr_win`, `fr_map`: the frame `R 112 m` (120 bytes) inside the window `WinN N m`. `oomA`: from `fault`'s call
leaf (the tag 6 at frame offset 16), `fault` boxes the 56 bytes and `w21` returns the box through the pops: a box
after the entry (`BoxM m m`).
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

theorem ult_ofNat {X c : Nat} (hX : X < 2 ^ 64) (hc : c < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 X) (BitVec.ofNat 64 c) = decide (X < c) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.mod_eq_of_lt hX,
    Nat.mod_eq_of_lt hc]

theorem trunc_nat (x : BitVec 64) : (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp only [UnOp.apply, low, ext, BitVec.toNat_setWidth, Width.bits]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

variable [AllocModel]

section
variable {m : MachineData} {M : BitVec 64}

/-- The stack as numbers. -/
theorem geo (h : MemAt N m M) :
    (W N m).toNat = (rspOf m).toNat - (stack + N) ∧ (R 112 m).toNat = (rspOf m).toNat - 112 ∧
      stack + N ≤ (rspOf m).toNat ∧ (W N m).toNat + (stack + N + 8) ≤ 2 ^ 64 := by
  have hs := h.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  obtain ⟨h1, -⟩ := hs.nat
  have hc : N = 4296 := rfl
  exact ⟨h1, toNat_below (by omega_only [hsp, hc]), hsp, w⟩

/-- A frame byte is a window byte. -/
theorem fr_win (h : MemAt N m M) {t : Nat} (ht : t < 120) : WinN N m (R 112 m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4296 := rfl
  have e : (R 112 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 112 + t :=
    by rw [toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht, hc]), g2]
  unfold WinN
  rw [X86.Sym.inRange_iff g4, e]
  omega_only [g1, g3, ht, hc]

/-- A byte of the frame's range is a window byte. -/
theorem fr_winR (h : MemAt N m M) {q : BitVec 64} (hq : InRange (R 112 m) 120 q) : WinN N m q := by
  obtain ⟨i1, i2⟩ := inRange_eq hq
  rw [← i2]
  exact fr_win h i1

/-- The frame, data memory at an effect from the entry. -/
theorem fr_map (h : MemAt N m M) {d : DataMem} (hk : KeptOut m.dmem d (InMem m.dmem M)) :
    Mapped d (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo h
  have hc : N = 4296 := rfl
  exact ⟨mapped_sub (h.winMap hk) h.stk.wNw (by rw [g1, g2]; omega_only [g3, hc])
    (by rw [g1, g2]; omega_only [g3, hc]), by unfold NoWrap; rw [g2]; omega_only [g3, g4, g1, hc]⟩

end

/-- The return address, outside the frame's writes. -/
theorem ret112 {m : MachineData} (hp : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (InRange (R 112 m) 112)) :
    word d (R 112 m + BitVec.ofNat 64 112) = word m.dmem (rspOf m) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hp.mem
  have hNc : N = 4296 := rfl
  have fN := (fr_map hp.mem (d := m.dmem) fun q _ h => h).2
  rw [hf.word fun i hi hx => ?_, r_add]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.inRange_iff (by omega_only [g2, g3, g4, g1, hNc]),
    frame_nat fN (o := 112 + i) (by omega)] at hx
  omega

omit [AllocModel] in
theorem wordN_of_load {d : DataMem} {a x : BitVec 64} {n : Nat} (h : Mem.loadInt d a n = some (x.toNat : Int)) :
    wordN d a n = x := by
  unfold wordN
  rw [h]
  show BitVec.ofInt 64 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [AllocModel] in
/-- The caller's words through a change missing the frame above its return slot. -/
theorem ws_keep {m : MachineData} {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ t, 8 ≤ t → t < 120 → ¬X (R 112 m + BitVec.ofNat 64 t)) (hws : WordsAt d (R 112 m) (ws m)) :
    WordsAt d' (R 112 m) (ws m) := fun p hp => by
  have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine (hf.word fun i hi => ?_).trans (hws p hp)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hX _ (by omega) (by omega)

theorem slot_notWin {m : MachineData} (hp : Pre m) {i : Nat} (hi : i < 4) : ¬WinN N m (pOf m + BitVec.ofNat 64 i) :=
  not_inRange_of_apart hp.pW hp.pN hp.mem.stk.wNw hi

theorem fr_slot {m : MachineData} (hp : Pre m) : Apart (R 112 m) 120 (pOf m) 4 :=
  apart_symm <| PushKit.apart_of_out hp.pN (by decide) (by decide) fun i hi h => by
    obtain ⟨j1, j2⟩ := inRange_eq h
    have hw := fr_win hp.mem hi
    rw [← j2] at hw
    exact slot_notWin hp j1 hw

section
variable [XHostV]

/-- **The `Fault::OutOfMemory` exit**: from `fault`'s call leaf with the tag at frame offset 16 and the caller's words,
memory changed in the frame only, `fault` and `w21` return a box after the entry. -/
theorem oomA {k : Nat} (hp : Placed code k) (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    {m : MachineData} (hpre : Pre m) {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call WordAt.faultL 21))
    (hsp : rspOf st.data = R 112 m) (hdi : reg st.data .rdi = R 112 m + BitVec.ofNat 64 16)
    (htag : wordN st.data.dmem (R 112 m + BitVec.ofNat 64 16) 4 = BitVec.ofNat 64 6)
    (hws : WordsAt st.data.dmem (R 112 m) (ws m)) (hdf : st.data.df = m.df) (hbp : reg st.data .rbp = reg m .rbp)
    (hf : SameOutside m.dmem st.data.dmem (InRange (R 112 m) 120)) (hk : Kept m.dmem st.data.dmem) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      BoxM m m s.data (reg s.data .rax) 6 ∧ Regs m s.data) st := by
  have hA := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hA
  have hNc : N = 4296 := rfl
  have hs := hA.stk
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have wg := hs.wG
  unfold Apart at wg
  obtain ⟨fM0, fN⟩ := fr_map hA (fun q _ h => hk q h)
  have hFn := fN
  unfold NoWrap at hFn
  have eW : (W 16 st.data).toNat = (rspOf m).toNat - 112 - (stack + 16) := by
    unfold W
    rw [hsp, toNat_below (by rw [g2]; omega_only [g3, hNc]), g2]
  have e16 : (R 112 m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 96 := by
    rw [frame_nat fN (o := 16) (by decide), g2]
    omega_only [g3, hNc]
  have hWp : Mapped st.data.dmem (W 16 st.data) (stack + 24) ∧ NoWrap (W 16 st.data) (stack + 24) :=
    part_ok hs.wMap hs.wNw hk (by rw [eW, g1]; omega_only [g3, hNc]) (by rw [eW, g1]; omega_only [g3, hNc])
  have hP : ExecFault.Pre st.data := by
    refine ⟨⟨by rw [hsp, g2]; omega_only [g3, hNc], hWp.1, hWp.2, ?_, hdf.trans hs.df⟩, ?_, ?_, ?_, ?_⟩
    · unfold Apart; rw [eW]; omega_only [wg, g1, g3, hNc]
    · unfold ExecFault.fOf
      rw [hdi]
      exact (frame_part fM0 fN (Kept.refl _) (o := 16) (n := 56) (by decide) (by decide)).1
    · unfold ExecFault.fOf
      rw [hdi]
      exact (frame_part fM0 fN (Kept.refl _) (o := 16) (n := 56) (by decide) (by decide)).2
    · unfold ExecFault.fOf Apart
      rw [hdi, e16, eW]
      omega_only [g3, hNc]
    · unfold ExecFault.fOf Apart
      rw [hdi, e16]
      omega_only [wg, g1, g3, g4, hNc]
  have hcf : CallFrame m (R 112 m) (ws m) st.data := ⟨hws, hdf, hk⟩
  refine call_leaf hpc hfault hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
  have wnat : ∀ p ∈ ws m, ∀ j < 8, (R 112 m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat =
      (rspOf m).toNat - 112 + p.1 + j := fun p hp j hj => by
    have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, frame_nat fN (o := p.1 + j) (by omega), g2]
    omega_only [g3, hNc]
  have hcf2 : CallFrame m (R 112 m) (ws m) st2.data := hcf.call hsv hfr fun p hp j hj hx => by
    have e := wnat p hp j hj
    have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hx with hx | hx | hx
    · refine RustAlloc.not_fresh hF ?_ hx
      have := fM0.of_kept (Kept.refl _) (p.1 + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    · rw [inRange_iff b0, e] at hx; omega_only [hx, wg, g1, g3, g4, hNc, ho, hj]
    · rw [inRange_iff (by have := hWp.2; unfold NoWrap at this; omega), e, eW] at hx; omega_only [hx, g3, hNc, ho, hj]
  have hsp2' : rspOf st2.data = R 112 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp])
  have hBm2 : Mapped st2.data.dmem (R 112 m) 120 := (fr_map hA fun q _ h => hcf2.kept q h).1
  let EC := Env.ofMachine st2.data [(R 112 m, 120)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hBm2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmC : Match EC S21 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w21_ex with hspC hpopC haxC hwwC hrC
  refine walk_then hp w21 hwfC (by walk_ret) hpc2 hmC ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwfC hwwC).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hax3 : reg st3.data .rax = reg st2.data .rax := hm3.regs .rax _ haxC
  have hc3 : ∀ i < 56, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
      st.data.dmem.get? (R 112 m + BitVec.ofNat 64 (16 + i)) := fun i hi => by
    rw [hf3 _ fun h => h, hcp i hi]
    unfold ExecFault.fOf
    rw [hdi, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hlv1 : ∀ q, live st.data.dmem q = live m.dmem q :=
    live_eq hf fun i hi h => AHxBd.base_notWinN (a := m) hA rfl i hi (fr_winR hA h)
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ h => h
  have hpops : ∀ p ∈ pops, p.2 + 8 ≤ 120 ∧ word st2.data.dmem (R 112 m + BitVec.ofNat 64 p.2) = reg m p.1 := by
    intro p hp
    simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  have hkeep2 : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → reg st2.data q = reg m q := by
    intro q hq hn
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pops]) hn
    · exact (hsv.1 .rbp rfl).trans hbp
    all_goals exact absurd (by simp [pops]) hn
  have hFe : Fresh m.dmem st3.data.dmem (reg st3.data .rax) 56 := by
    rw [hax3]
    exact KWordAt.fresh_of hk ⟨hF.1, hF.2.1, hF.2.2.1.of_kept (hm3.kept hwfC), hF.2.2.2⟩
  refine ⟨exit_ret (r := 0) rfl hBm2 (o := 112) (by decide) (hcf2.word_at (by simp [ws])) hpc3,
    exit_rsp hm3 rfl hspC (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    ⟨⟨by rw [hax3]; exact hp0, by rw [hax3]; exact h16, hFe, by rw [hax3, hlv3]; exact hadd.new, ?_⟩, ?_, ?_⟩,
    exit_saved hm3 rfl hBm2 hpopC hpops hkeep2, hm3.df.trans hcf2.df⟩
  · rw [hax3, KWordAt.wordN_copy (frame_part (fr_map hA fun q _ h => hk q h).1 fN (Kept.refl _) (o := 16) (n := 4)
      (by decide) (by decide)).1 hc3]
    exact htag
  · refine ((hf.trans hfr).trans hf3).mono fun q h => ?_
    rcases h with (h | h | h | h) | h
    · exact .inl (fr_winR hA h)
    · refine .inr (.inr ?_)
      rcases hmq : m.dmem.get? q with _ | x
      · rfl
      · have := hk _ (by rw [hmq]; rfl)
        obtain ⟨i1, i2⟩ := inRange_eq h
        rw [← i2, hF.2.1 _ i1] at this
        exact absurd this (by decide)
    · exact .inr (.inl h)
    · refine .inl ?_
      unfold WinN
      rw [inRange_iff (by have := hWp.2; unfold NoWrap at this; omega)] at h
      rw [inRange_iff g4, g1]
      rw [eW] at h
      omega_only [h, g3, hNc]
    · exact h.elim
  · intro q hq
    have hq' : (st.data.dmem.get? q).isSome := hk q hq
    have hne : q ≠ reg st2.data .rax := fun he => by
      have h0' := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at h0'
      rw [h0'] at hq'
      exact absurd hq' (by decide)
    rw [hlv3, hadd.keep q hne, hlv1]

end

end

end X86.Pilot.AHxAl
