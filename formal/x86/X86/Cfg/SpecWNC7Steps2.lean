module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps2
public import X86.Cfg.SpecWNC7Steps1

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps2`

`entry` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps2

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The prologue**: the first task's head, or the exit. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => TH k m (sOf m) st ∨ X593 k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl _)
  have hmC := hpre.cMap
  have hnC := hpre.cNw
  have aGC := apartG hpre hpre.fC hnC (by decide)
  unfold Apart at aGC
  let E0 := Env.ofMachine m [(G m, 41720), (clo m, 32)] (fun _ => 0) 0
  have hwf0 : E0.WF := by env_auto
  have hm0 : Match E0 SE m := by match_auto using [SE] [g_rsp, clo]
  have hl : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval E0 = word m.dmem (clo m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl hmC ho
  have hret : ∀ d : DataMem, SameOutside m.dmem d (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) →
      word d (G m + BitVec.ofNat 64 41712) = word m.dmem (rspOf m) := fun d hf => by
    rw [← g_rsp m]
    have hn := hnG
    unfold NoWrap at hn
    keep_auto [hf]
  walk_leavesWX hp wE hwf0
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hpre)) rfl hm0 [] as st1 hm1 hc1 hpc1
  · ok_split wE_0 with sp0 sv0 ww0 rg0
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) :=
      hm1.sameOutside_range hwf0 ww0 (r := 0) (sz := 41720) (lo := 8) (hi := 41712) rfl (hnG.mono (by omega))
        (by decide)
    have hsv : ∀ i < 6, word st1.data.dmem (G m + BitVec.ofNat 64 (41664 + 8 * i)) =
        reg m (saves.getD i .rax) := fun i hi => by
      rw [hm1.word hwf0 (r := 0) (o := 41664 + 8 * i) (sz := 41720) (by rw [rg0]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp sv0 i (List.mem_range.mpr hi))]
      rfl
    refine .done _ (.inr ⟨hpc1, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, by reg_auto [], fun g h1 h2 => ?_,
      hf1.mono fun p hp => .inl (fr_in hpre hp)⟩)
    · simp only [wsX, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsv 0 (by decide)
      · exact hsv 1 (by decide)
      · exact hsv 2 (by decide)
      · exact hsv 3 (by decide)
      · exact hsv 4 (by decide)
      · exact hsv 5 (by decide)
      · exact hret _ hf1
    · simp only [sOf, eOf, reg] at h1 h2
      have := NC7Conds.nult_t hc1.1
      exact absurd (Nat.lt_of_le_of_lt h1 h2) (by simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at this; omega)
  · ok_split wE_1 with sp1 bx1 w48 w152 w120 w144 w136 w128 w56 w104 sv1 kr1 ww1 rg1
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 8) (41712 - 8)) :=
      hm1.sameOutside_range hwf0 ww1 (r := 0) (sz := 41720) (lo := 8) (hi := 41712) rfl (hnG.mono (by omega))
        (by decide)
    have hw : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E0 :=
      fun o ho => hm1.word hwf0 (r := 0) (sz := 41720) (by rw [rg1]; rfl) rfl ho
    have hsv : ∀ i < 6, word st1.data.dmem (G m + BitVec.ofNat 64 (41664 + 8 * i)) =
        reg m (saves.getD i .rax) := fun i hi => by
      rw [hw _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp sv1 i (List.mem_range.mpr hi))]
      rfl
    have hlt : sOf m < eOf m := NC7Conds.nult_f hc1.1
    refine .done _ (.inl ⟨hpc1, Nat.le_refl _, hlt, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf0⟩, by reg_auto [], ?_,
      fun g h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _),
      hf1.mono fun p hp => .inl (fr_in hpre hp)⟩)
    · simp only [wsG, wsE, wsX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl
      · exact hsv 0 (by decide)
      · exact hsv 1 (by decide)
      · exact hsv 2 (by decide)
      · exact hsv 3 (by decide)
      · exact hsv 4 (by decide)
      · exact hsv 5 (by decide)
      · exact hret _ hf1
      · rw [hw 120 (by decide), w120]; exact hl 24 (by decide)
      · rw [hw 128 (by decide), w128]; exact hl 16 (by decide)
      · rw [hw 136 (by decide), w136]; exact hl 8 (by decide)
      · rw [hw 144 (by decide), w144, hl 0 (by decide), BitVec.add_zero]; rfl
      · rw [hw 152 (by decide), w152]; rfl
      · rw [hw 48 (by decide), w48]; exact toN _
      · rw [hw 56 (by decide), w56]; exact shl_eq _ rfl
      · rw [hw 104 (by decide), w104]; exact mul_eq _ (by decide)
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx1]
      exact shl_eq _ rfl

end

end X86.Pilot.NC7Steps2

end
