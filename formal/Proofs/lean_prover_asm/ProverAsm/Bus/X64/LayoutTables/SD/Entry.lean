module

public import ProverAsm.Bus.X64.LayoutTables.SD.Std
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.SD.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived

/-!
# `state_derived`: the entry

The entry cut from `StateDerivedPre` (`entry_at`: its environment well formed, its label regions' words, its
regions apart from the outer memory, no block allocated yet) and the walk to `malloc(72)` (`entry_step`),
which ends at `post1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.FlushesStateDerived

set_option Elab.async false

@[expose] public section

/-- `.LCPI1181_0`'s words. -/
theorem lcpi_bytes : ∀ j < 4, ∀ i < 8,
    (wordsLE [0, 0, 8, 0])[8 * j + i]? = some (byteOf (BitVec.ofNat 64 ([0, 0, 8, 0].getD j 0)) i) := by
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {fP fF : FormRs} {tP tF : Option Node} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 labs

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 128, 136), (reg m0 .rdi, 48), (reg m0 .rcx, 24), (reg m0 .r8, 24),
        (gotAddr "malloc", 8), (oneAddr, 24), (lcpiAddr, 32)] := by
  show [(g0 m0 17, 136), (g0 m0 5, 48), (g0 m0 2, 24), (g0 m0 8, 24), (g0 m0 18, 8), (g0 m0 19, 24),
    (g0 m0 20, 32)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 128 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdi
  have h2 : g0 m0 2 = reg m0 .rcx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rcx
  have h8 : g0 m0 8 = reg m0 .r8 := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .r8
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = oneAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h20 : g0 m0 20 = lcpiAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  rw [h17, h5, h2, h8, h18, h19, h20]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hmal).2.1
  have hapG : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hmal i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  obtain ⟨hesO, ⟨hnwO, hapO⟩, hORo, -⟩ := one_facts h
  obtain ⟨⟨-, hmapL, hnwL, hapL⟩, hLR, -⟩ := lcpi_facts h
  have hlL : (wordsLE [0, 0, 8, 0]).length = 32 := rfl
  rw [hlL] at hmapL hnwL hapL
  replace hmapL : Mapped m0.dmem lcpiAddr 32 := hmapL
  replace hnwL : NoWrap lcpiAddr 32 := hnwL
  replace hapL : Apart lcpiAddr 32 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hapL
  have hd := pre_disj h
  have hd2 := hd.2
  simp only [rsA, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hd2
  obtain ⟨h1, ⟨h2, ⟨h3, -⟩⟩⟩ := hd2
  have hstk : ∀ r ∈ rsA m0, Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := fun r hr => by
    simp only [rsA, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1 _ (.inr (.inr (.inl rfl)))
    · exact h2 _ (.inr (.inl rfl))
    · exact h3 _ (.inl rfl)
  have hgot : ∀ r ∈ rsA m0, Apart r.1 r.2 (gotAddr "malloc") 8 := fun r hr =>
    apart_of_pt (by simp only [rsA, List.mem_cons, List.not_mem_nil,
        or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp)
      (by decide) fun i hi j hj he =>
      blk_not_got (h.2.2.2.2.2.2.2.2.2.1 r hr).2
          (by have := hd.1 r (List.mem_append_left _ hr); unfold NoWrap at this; omega)
        hi hmal hj he
  have hlo := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 128) 136 := by unfold NoWrap; rw [hlo]; omega
  have hmapS := (pre_rt h).1.2.2
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 128) 136 := fun i hi => by
    have := hmapS (S - 128 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 + i) =
      rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hF : ∀ r ∈ rsA m0, Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 128) 136 :=
    fun r hr => apart_frame hC (hstk r hr)
  have hFG := apart_frame hC hapG
  have hFO := apart_frame hC hapO
  have hFL := apart_frame hC hapL
  have hmR : ∀ r ∈ rsA m0, Mapped m0.dmem r.1 r.2 := fun r hr => (h.2.2.2.2.2.2.2.2.2.1 r hr).1
  have hnR : ∀ r ∈ rsA m0, NoWrap r.1 r.2 := fun r hr => hd.1 r (List.mem_append_left _ hr)
  have m1 : (reg m0 .rdi, 48) ∈ rsA m0 := by simp [rsA]
  have m2 : (reg m0 .rcx, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .r8, 24) ∈ rsA m0 := by simp [rsA]
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnR _ m1
    | 2, hb => cases hb; exact hnR _ m2
    | 3, hb => cases hb; exact hnR _ m3
    | 4, hb => cases hb; exact hnwG
    | 5, hb => cases hb; exact hnwO
    | 6, hb => cases hb; exact hnwL
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmR _ m1
    | 2, hb => cases hb; exact hmR _ m2
    | 3, hb => cases hb; exact hmR _ m3
    | 4, hb => cases hb; exact (hgs.1 _ hmal).1.1
    | 5, hb => cases hb; exact esAt_mapped hesO
    | 6, hb => cases hb; exact hmapL
  · have hro' : r ∉ [4, 5, 6] := hro
    rw [entry_regions] at hb hb'
    have aF := hF; have aG := hgot
    have a12 := h1 _ (.inl rfl); have a13 := h1 _ (.inr (.inl rfl)); have a23 := h2 _ (.inl rfl)
    have hOR : ∀ r ∈ rsA m0, Apart oneAddr 24 r.1 r.2 := fun r hr => hORo r (List.mem_append_left _ hr)
    have hLR' : ∀ r ∈ rsA m0, Apart r.1 r.2 lcpiAddr 32 := fun r hr => hLR r (List.mem_append_left _ hr)
    unfold Apart at hFG hFO hFL aF aG hOR hLR' a12 a13 a23
    dsimp only at a12 a13 a23
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; have := aF _ m1; dsimp only at this; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; have := aF _ m2; dsimp only at this; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; have := aF _ m3; dsimp only at this; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, 5, hb, hb' => cases hb; cases hb'; omega
    | 0, 6, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; have := aF _ m1; dsimp only at this; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 4, hb, hb' => cases hb; cases hb'; have := aG _ m1; dsimp only at this; omega
    | 1, 5, hb, hb' => cases hb; cases hb'; have := hOR _ m1; dsimp only at this; omega
    | 1, 6, hb, hb' => cases hb; cases hb'; have := hLR' _ m1; dsimp only at this; omega
    | 2, 0, hb, hb' => cases hb; cases hb'; have := aF _ m2; dsimp only at this; omega
    | 2, 1, hb, hb' => cases hb; cases hb'; omega
    | 2, 3, hb, hb' => cases hb; cases hb'; omega
    | 2, 4, hb, hb' => cases hb; cases hb'; have := aG _ m2; dsimp only at this; omega
    | 2, 5, hb, hb' => cases hb; cases hb'; have := hOR _ m2; dsimp only at this; omega
    | 2, 6, hb, hb' => cases hb; cases hb'; have := hLR' _ m2; dsimp only at this; omega
    | 3, 0, hb, hb' => cases hb; cases hb'; have := aF _ m3; dsimp only at this; omega
    | 3, 1, hb, hb' => cases hb; cases hb'; omega
    | 3, 2, hb, hb' => cases hb; cases hb'; omega
    | 3, 4, hb, hb' => cases hb; cases hb'; have := aG _ m3; dsimp only at this; omega
    | 3, 5, hb, hb' => cases hb; cases hb'; have := hOR _ m3; dsimp only at this; omega
    | 3, 6, hb, hb' => cases hb; cases hb'; have := hLR' _ m3; dsimp only at this; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, 2, _, _ => exact absurd rfl hne
    | 3, 3, _, _ => exact absurd rfl hne
    | 4, _, _, _ => simp at hro'
    | 5, _, _, _ => simp at hro'
    | 6, _, _, _ => simp at hro'

/-- A word of `.LCPI1181_0` at the entry. -/
theorem lcpi_word (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {j : Nat} (hj : j < 4) :
    ∀ i < 8, m0.dmem.get? (lcpiAddr + BitVec.ofNat 64 (8 * j + i)) =
      some (byteOf (BitVec.ofNat 64 ([0, 0, 8, 0].getD j 0)) i) := fun i hi => by
  have hb := (lcpi_facts h).1.1.1 (8 * j + i) (show 8 * j + i < 32 by omega)
  have := lcpi_bytes j hj i hi
  rw [List.getElem?_eq_getElem (show 8 * j + i < (wordsLE [0, 0, 8, 0]).length from by
    show 8 * j + i < 32; omega), Option.some.injEq] at this
  exact hb.trans (congrArg some this)

/-- The entry's words of the label regions. -/
theorem entry_words (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) :
    ∀ w ∈ labW, ∀ i < w.n, m0.dmem.get? ((entry.envAt k (g0 m0) m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entry.envAt k (g0 m0) m0)) i) := by
  intro wr hw i hi
  have hb4 : (entry.envAt k (g0 m0) m0).base 4 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
  have hb5 : (entry.envAt k (g0 m0) m0).base 5 = oneAddr := entry_label_base (j := 1) (by decide)
  have hb6 : (entry.envAt k (g0 m0) m0).base 6 = lcpiAddr := entry_label_base (j := 2) (by decide)
  have hone := (one_facts h).1
  simp only [labW, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
  · rw [hb4, Nat.zero_add]
    exact GotSlots.byte (pre_rt h).2.2.2.2.1 (by simp [runtimeSyms]) hi
  · rw [hb5]; exact const_word hone (j := 0) (by decide) (fun i hi => one_bytes 0 (by decide) i hi) i hi
  · rw [hb5]; exact const_word hone (j := 1) (by decide) (fun i hi => one_bytes 1 (by decide) i hi) i hi
  · rw [hb5]; exact const_word hone (j := 2) (by decide) (fun i hi => one_bytes 2 (by decide) i hi) i hi
  · rw [hb6]; exact lcpi_word h (j := 0) (by decide) i hi
  · rw [hb6]; exact lcpi_word h (j := 1) (by decide) i hi
  · rw [hb6]; exact lcpi_word h (j := 2) (by decide) i hi
  · rw [hb6]; exact lcpi_word h (j := 3) (by decide) i hi

/-- **At the entry**, no block allocated. -/
theorem entry_at (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx 128 S (old bP bL) σ0 m0) :
    At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) entry (Allocd rt σ0 m0 (old bP bL) [] []) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hrt0 := pre_rt h
  refine At2.entry2 (entry_wf h hC) (entry_words h) (fun r b n hr i hi => ?_)
    ⟨h.2.1, fun _ _ => rfl, nofun, σ0,
      rtOk_entry hrt0, rfl,
      fun _ hb => by cases hb⟩
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  have m1 : (reg m0 .rdi, 48) ∈ rsA m0 := by simp [rsA]
  have m2 : (reg m0 .rcx, 24) ∈ rsA m0 := by simp [rsA]
  have m3 : (reg m0 .r8, 24) ∈ rsA m0 := by simp [rsA]
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (rsA_mine h hC m1 hi).2.not_out hC
  | 2, hr => cases hr; exact (rsA_mine h hC m2 hi).2.not_out hC
  | 3, hr => cases hr; exact (rsA_mine h hC m3 hi).2.not_out hC
  | 4, hr => cases hr; exact (got_mine h hi).not_out hC
  | 5, hr => cases hr; exact (one_mine h hC hi).not_out hC
  | 6, hr => cases hr; exact (lcpi_mine h hC hi).not_out hC

/-! ## `malloc(72)` -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- **From the entry to `post1`**: `malloc(72)`, the push row's buffer. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 128 ≤ S)
    (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) post1
        (AllocdPost rt σ0 m0 (old bP bL) [] [] 21 72) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h (by omega)
  have hA := (entry_at (k := k) h hC).toRel (rel := rtRel σ0.own)
  have hstd := std_cut h hC hA (by decide +kernel)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  exact Eventually.mono (malloc_call_rt hC hSr hmal hA hstd (by decide +kernel) (by decide) hm hpc rfl rfl rfl
    (σs := []) (j := 21) (p := 7) (lim := [(0, 0, 128)]) (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) rfl rfl (by decide +kernel) (by decide) (fix_gC (by decide) hA.p.2.2.1) (by decide)
    (by decide))
    fun st2 h => ⟨_, h⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.SD
