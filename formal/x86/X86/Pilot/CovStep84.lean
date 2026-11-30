module

public import X86.Pilot.CovSlotKit

/-!
# `coverage::sorted_firsts`: a slot's head

`step84`: the right run spent (`j = hi`) takes `src[i]` (90); the left run spent (`i >= mid`) takes `src[j]` (136);
else both are read (101). The bounds checks on `i`, `j` against the source's length refuted. Ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A slot's head**. -/
theorem step84 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g st) :
    Eventually stepX (fun st' => ∃ g', (At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g' st' ∨
      At2H k m0 176 (allocO m0 176 120) c101 (P101 m0) g' st' ∨
      At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g' st') ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j) st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, hsl⟩ := hA.p
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c84) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have h28 : (g 28).toNat = nOf m0 := by rw [hpb.e28]; rfl
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hjhi := hsl.jhi
  have hslt := hsl.slt
  have hsp := hsl.sp
  have hs := hG.ns
  have ht := hG.nt
  have hst := hG.st
  refine hA.walk hp w84 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h1 := cnd_nult (x := g 44) (y := g 28) hc.1
    have h2 := cnd_neq (x := g 42) (y := g 44) hc.2.2.1
    simp only [Bool.true_eq_false, iff_false] at h1 h2
    have : (g 44).toNat ≠ (g 42).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h.symm)
    omega
  rotate_left
  · have h1 := cnd_nult (x := g 43) (y := g 28) hc.1
    have h2 := cnd_le (x := g 41) (y := g 43) hc.2.1
    simp only [Bool.true_eq_false, iff_false, Bool.false_eq_true] at h1 h2
    omega
  · have h1 := cnd_nult (x := g 44) (y := g 28) hc.1
    have h2 := cnd_neq (x := g 42) (y := g 44) hc.2.2.2.1
    simp only [Bool.true_eq_false, iff_false] at h1 h2
    have : (g 44).toNat ≠ (g 42).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h.symm)
    omega
  rotate_left
  · have h1 := cnd_nult (x := g 43) (y := g 28) hc.1
    have h2 := cnd_neq (x := g 42) (y := g 44) hc.2.1
    simp only [Bool.true_eq_false, iff_false, iff_true] at h1 h2
    have : (g 44).toNat = (g 42).toNat := by rw [h2]
    omega
  rotate_left
  · -- 136: the left run spent
    have h1 := cnd_nult (x := g 44) (y := g 28) hc.1
    have h3 := cnd_le (x := g 41) (y := g 43) hc.2.1
    have h4 := cnd_neq (x := g 42) (y := g 44) hc.2.2.1
    simp at h1 h3 h4
    have hj : (g 44).toNat < (g 42).toNat := by
      have : (g 44).toNat ≠ (g 42).toNat := fun h => h4 (BitVec.eq_of_toNat_eq h.symm)
      omega
    let E := c84.envAt k g st.data
    have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcJ), (46, .var 39)] c84 c136 w84.S0 E j = g j :=
      g'_keeps (by rw [i84c]; decide)
    obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim84c fit84c (fun q hq => by cases hq) hpb
      (fun j h1 h2 => he j h1 (by omega))
    obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
    have e45 : At2H.g' [(45, srcJ), (46, .var 39)] c84 c136 w84.S0 E 45 =
        BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 8)) := g'_lit (v := srcJ) i84c rfl
    have e46 : At2H.g' [(45, srcJ), (46, .var 39)] c84 c136 w84.S0 E 46 = g 39 := g'_lit (v := .var 39) i84c rfl
    have h45 : (At2H.g' [(45, srcJ), (46, .var 39)] c84 c136 w84.S0 E 45).toNat = (g 25).toNat + 8 * (g 44).toNat := by
      rw [e45]
      exact srcAt_toNat hs (by omega) rfl
    have h46 : (At2H.g' [(45, srcJ), (46, .var 39)] c84 c136 w84.S0 E 46).toNat =
        (g 26).toNat + 8 * slotOf g := by rw [e46, hsp]
    refine .done _ ⟨_, .inr (.inr (hA.next (B := c136) (P' := P136 m0) (σ0 := [(45, srcJ), (46, .var 39)]) (p := 1)
      hm hpc ok84c
      (hel_two (B := c136) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
      (pw_two (B := c136) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al84c)
      ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩)), he⟩
    · show ¬((At2H.g' _ c84 c136 w84.S0 E 44).toNat = (At2H.g' _ c84 c136 w84.S0 E 42).toNat ∨
        ((At2H.g' _ c84 c136 w84.S0 E 43).toNat < (At2H.g' _ c84 c136 w84.S0 E 41).toNat ∧ _))
      rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide), he 43 (by decide) (by decide),
        he 41 (by decide) (by decide)]
      omega
    · show (At2H.g' _ c84 c136 w84.S0 E 44).toNat < (At2H.g' _ c84 c136 w84.S0 E 42).toNat
      rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]
      exact hj
  · -- 101: both runs
    have h1 := cnd_nult (x := g 44) (y := g 28) hc.1
    have h2 := cnd_nult (x := g 43) (y := g 28) hc.2.1
    have h3 := cnd_le (x := g 41) (y := g 43) hc.2.2.1
    have h4 := cnd_neq (x := g 42) (y := g 44) hc.2.2.2.1
    simp at h1 h2 h3 h4
    have hj : (g 44).toNat < (g 42).toNat := by
      have : (g 44).toNat ≠ (g 42).toNat := fun h => h4 (BitVec.eq_of_toNat_eq h.symm)
      omega
    let E := c84.envAt k g st.data
    have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcI), (46, srcJ)] c84 c101 w84.S0 E j = g j :=
      g'_keeps (by rw [i84b]; decide)
    obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim84b fit84b (fun q hq => by cases hq) hpb
      (fun j h1 h2 => he j h1 (by omega))
    obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
    have e45 : At2H.g' [(45, srcI), (46, srcJ)] c84 c101 w84.S0 E 45 =
        BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) := g'_lit (v := srcI) i84b rfl
    have e46 : At2H.g' [(45, srcI), (46, srcJ)] c84 c101 w84.S0 E 46 =
        BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 8)) := g'_lit (v := srcJ) i84b rfl
    have h45 : (At2H.g' [(45, srcI), (46, srcJ)] c84 c101 w84.S0 E 45).toNat = (g 25).toNat + 8 * (g 43).toNat := by
      rw [e45]
      exact srcAt_toNat hs (by omega) rfl
    have h46 : (At2H.g' [(45, srcI), (46, srcJ)] c84 c101 w84.S0 E 46).toNat = (g 25).toNat + 8 * (g 44).toNat := by
      rw [e46]
      exact srcAt_toNat hs (by omega) rfl
    refine .done _ ⟨_, .inr (.inl (hA.next (B := c101) (P' := P101 m0) (σ0 := [(45, srcI), (46, srcJ)]) (p := 1)
      hm hpc ok84b
      (hel_two (B := c101) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
      (pw_two (B := c101) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al84b)
      ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩)), he⟩
    · show (At2H.g' _ c84 c101 w84.S0 E 43).toNat < (At2H.g' _ c84 c101 w84.S0 E 41).toNat
      rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]
      omega
    · show (At2H.g' _ c84 c101 w84.S0 E 44).toNat < (At2H.g' _ c84 c101 w84.S0 E 42).toNat
      rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]
      exact hj
  · -- 90: the right run spent
    have h1 := cnd_nult (x := g 43) (y := g 28) hc.1
    have h2 := cnd_neq (x := g 42) (y := g 44) hc.2.1
    simp at h1 h2
    have hj : (g 44).toNat = (g 42).toNat := by rw [h2]
    have hil : (g 43).toNat < (g 41).toNat := by omega
    let E := c84.envAt k g st.data
    have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcI), (46, .var 39)] c84 c90 w84.S1 E j = g j :=
      g'_keeps (by rw [i84a]; decide)
    obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim84a fit84a (fun q hq => by cases hq) hpb
      (fun j h1 h2 => he j h1 (by omega))
    obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
    have e45 : At2H.g' [(45, srcI), (46, .var 39)] c84 c90 w84.S1 E 45 =
        BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) := g'_lit (v := srcI) i84a rfl
    have e46 : At2H.g' [(45, srcI), (46, .var 39)] c84 c90 w84.S1 E 46 = g 39 := g'_lit (v := .var 39) i84a rfl
    have h45 : (At2H.g' [(45, srcI), (46, .var 39)] c84 c90 w84.S1 E 45).toNat = (g 25).toNat + 8 * (g 43).toNat := by
      rw [e45]
      exact srcAt_toNat hs (by omega) rfl
    have h46 : (At2H.g' [(45, srcI), (46, .var 39)] c84 c90 w84.S1 E 46).toNat =
        (g 26).toNat + 8 * slotOf g := by rw [e46, hsp]
    refine .done _ ⟨_, .inl (hA.next (B := c90) (P' := P90 m0) (σ0 := [(45, srcI), (46, .var 39)]) (p := 1) hm hpc ok84a
      (hel_two (B := c90) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
        ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
      (pw_two (B := c90) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al84a)
      ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩), he⟩
    · show (At2H.g' _ c84 c90 w84.S1 E 44).toNat = (At2H.g' _ c84 c90 w84.S1 E 42).toNat ∨ _
      rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]
      exact .inl hj
    · show (At2H.g' _ c84 c90 w84.S1 E 43).toNat < (At2H.g' _ c84 c90 w84.S1 E 41).toNat
      rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]
      exact hil

end

end

end X86.Pilot.CovPass
