module

public import X86.Pilot.NC18Lane2

/-!
# `build_leaves`' pool task: a lane's call and its leaf stored

`disp2Step`: `leaves` called for `at(8r + j)` at `8r + j - offset`; `after2Step`: its first leaf into lane `j`'s
slot, to lane `j + 1`, or for lane 7 the row out.
-/

namespace X86.Pilot.NC18Lane3

open X86.Sym X86.Code.F.New_call_d408634f X86.Pilot.NC18Model X86.Pilot.NC18Walks X86.Pilot.NC18Kit X86.Pilot.NC18Entry
open X86.Pilot.NC18Row X86.Pilot.NC18Search X86.Pilot.NC18Turn X86.Pilot.NC18Call X86.Pilot.NC18Disp
open X86.Pilot.NC18Out X86.Pilot.NC18After X86.Pilot.NC18Lane X86.Pilot.NC18RowOut X86.Pilot.NC18OutConts
open X86.Pilot.NC18LaneHead X86.Pilot.NC18Lane2 X86.Cfg

@[expose] public section

variable [XHostV]

/-- A lane slot misses a change inside `[B, B + 168)` and below `B`. -/
theorem slot_keep {m : MachineData} (hpre : Pre m) {l c i : Nat} (hl : l < 8) (hc : c < 2) (hi : i < 8) :
    ¬(InRange (B m + BitVec.ofNat 64 40) 128 (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c) + BitVec.ofNat 64 i) ∨
      InRange (B m - BitVec.ofNat 64 1104) 1104 (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c) + BitVec.ofNat 64 i))
      := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hb := (mapB hpre (Kept.refl _)).2
  unfold NoWrap at hb
  rw [← add_ofNat_add, tK hpre]
  rintro (h | h)
  · rw [inRange_iff (by rw [bo hpre (Kept.refl _) (by omega)]; omega), bo hpre (Kept.refl _) (by omega),
      bo hpre (Kept.refl _) (by omega)] at h
    omega
  · rw [inRange_iff (by omega), bo hpre (Kept.refl _) (by omega)] at h
    omega

theorem slot_keep0 {m : MachineData} (hpre : Pre m) {l c i : Nat} (hl : l < 8) (hc : c < 2) (hi : i < 8) :
    ¬InRange (B m + BitVec.ofNat 64 0) 8 (B m + BitVec.ofNat 64 (176 + 16 * l + 8 * c) + BitVec.ofNat 64 i) := by
  have hb := (mapB hpre (Kept.refl _)).2
  unfold NoWrap at hb
  rw [← add_ofNat_add, inRange_iff (by rw [bo hpre (Kept.refl _) (by omega)]; omega), bo hpre (Kept.refl _) (by omega),
    bo hpre (Kept.refl _) (by omega)]
  omega

/-- **A lane's call**: `leaves` for `at(8r + j)` at `8r + j - offset`, its first leaf at 40. -/
theorem disp2Step {k : Nat} (hp : Placed code k) (hlv : Spec (Labels.label leavesL) LeavesModel.Pre LeavesModel.Post)
    {m : MachineData} (hpre : Pre m) {r j : Nat} (st : MachineState) (hD : Disp2 k m r j st) :
    Eventually (stepX) (After2 k m r j) st := by
  have hlf := hD.lf
  have hfx := hlf.fx
  have hk := hfx.cf.kept
  have hr : r ≤ hiN m := Nat.le_of_lt hfx.lt
  obtain ⟨hfn, hof⟩ := hsB hpre (8 * r + j)
  rw [← fi_eq hpre] at hfn hof
  have hrd0 := hD.rdx
  obtain ⟨f, hfe⟩ : ∃ f, fi m (8 * r + j) = f := ⟨_, rfl⟩
  rw [hfe] at hfn hof hrd0
  obtain ⟨bM, bW⟩ := mapB hpre hk
  obtain ⟨fM, fNw, -, -⟩ := mapF hpre hk hfn
  let E := Env.ofMachine st.data [(B m, 360), (fA m f, 64)] (fun _ => 0) (Host.addrOf (k + 116)).toBitVec
  have eR : ∀ q, E.regs q = reg st.data q := fun _ => rfl
  have hwf : E.WF := Env.wf_of ⟨⟨bM, bW⟩, ⟨fM, fNw⟩, trivial⟩ (List.pairwise_pair.mpr (apF hpre hfn))
  have hm : Match E S108 st.data := by
    have h0 : Match E (init [360, 64] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    rw [Env.base_eq (b := fA m f) (n := 64) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [b2S, Sym.eval, eR]
    rw [hD.rax, hrd0]
    exact baseE f
  have ho := offE hpre hfx hfn (E := E) rfl
  ok_split wG2_ok with rg kp ww
  simp only [regsAre, NC18Walks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at rg kp
  obtain ⟨cx1, dx1, si1, di1, sp1, r81⟩ := rg
  obtain ⟨kbp, kbx, k12, k13, k14, k15⟩ := kp
  refine walk_then hp wG2 hwf (by walk_ret) hD.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  have hcf1 : CallFrame m (B m) (ws m) st'.data :=
    hfx.cf.walk hm' hwf ww (r := 0) (sz := 360) rfl rfl fun q hq hne => by
      simp only [List.mem_singleton] at hq
      subst hq
      exact absurd rfl hne
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (B m + BitVec.ofNat 64 0) 8) :=
    hm'.sameOutside_range hwf ww (r := 0) (sz := 360) (lo := 0) (hi := 8) rfl (bW.mono (by omega)) (by decide)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Xk m r) := (hfx.fr.trans hf1).mono fun q h =>
    h.elim id fun h => .inl (inK hpre h (by omega))
  have hz : reg st'.data .r8 = zOf m (8 * r + j) := by
    refine (hm'.regs .r8 _ r81).trans ?_
    simp only [Sym.eval, eR, ho, hD.r8]
    rw [subN hof]
    unfold zOf
    rw [hfe]
  have hW16 : E.load 0 16 8 = colsW m := by
    rw [load_eq (r := 0) rfl bM (by decide)]
    exact hfx.cf.word_at (by simp [ws])
  have hsi : reg st'.data .rsi = fA m f := by
    refine (hm'.regs .rsi _ si1).trans ?_
    simp only [b2S, Sym.eval, eR]
    rw [hD.rax, hrd0]
    exact baseE f
  refine leavesCall hpre hlv hpc' hr hcf1 hfr1 hfn (z := zOf m (8 * r + j))
    ((hm'.regs .rsp _ sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)))
    ((hm'.regs .rdi _ di1).trans (eval_ptr rfl 40)) hsi ((hm'.regs .rdx _ dx1).trans hW16)
    ((hm'.regs .rcx _ cx1).trans hfx.r12) hz fun st2 hpc2 hsp2 hcf2 hcs2 hfr2 hf2 hw2 => .done _ ?_
  have hr1 : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q →
      reg st2.data q = reg st.data q := fun q hq h => (hcs2 q hq).trans h
  have hd1 := done_keep hpre hr hfx.done hf1 fun q h => inK360 hpre (h.widen0 (by omega) bW)
  refine ⟨hpc2, ⟨⟨hcf2, (hr1 .rbx rfl (hm'.regs .rbx _ kbx)).trans hfx.rbx,
    (hr1 .r12 rfl (hm'.regs .r12 _ k12)).trans hfx.r12, (hr1 .r13 rfl (hm'.regs .r13 _ k13)).trans hfx.r13,
    (hr1 .r14 rfl (hm'.regs .r14 _ k14)).trans hfx.r14, hsp2, hfx.ge, hfx.lt,
    done_keep hpre hr hd1 hf2 fun q h => ?_, hfr2⟩, hlf.j8, (hr1 .r15 rfl (hm'.regs .r15 _ k15)).trans hlf.r15,
    (hr1 .rbp rfl (hm'.regs .rbp _ kbp)).trans hlf.rbp, hlf.small, fun l hl c hc => ?_, hlf.live⟩, fun c hc => ?_⟩
  · rcases h with h | h
    · exact inK360 hpre (h.widen (by omega) bW (by decide))
    · rw [tK hpre] at h
      exact h.mono (by omega)
  · have hl8 : l < 8 := by have := hlf.j8; omega
    rw [hf2.word fun i hi hx => slot_keep hpre hl8 hc hi hx, hf1.word fun i hi hx => slot_keep0 hpre hl8 hc hi hx]
    exact hlf.slots l hl c hc
  · have := hw2 0 (by decide) c hc
    rw [show 40 + 16 * 0 + 8 * c = 40 + 8 * c by omega] at this
    rw [this, rowW, hfe]
    simp only [show ¬8 ≤ size m (fi m (8 * r)) by have := hlf.small; omega, hlf.live, ↓reduceIte]

end

end X86.Pilot.NC18Lane3
