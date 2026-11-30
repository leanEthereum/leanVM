module

public import X86.Pilot.CovAdvKit

/-!
# `coverage::sorted_firsts`: a slot written

`step90` (`step136`): `src[i]` (`src[j]`) to the slot, `i` (`j`) one more (`adv_left`, `adv_right`); then the next
slot, or at the block's end (RAX reaching RBX, `end_iff`) the block done with the merge spent.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **A slot from the left run**: `src[43]` written to the slot; the next slot (84) or the block's end (143). -/
theorem step90 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g st) :
    Eventually stepX (fun st' => ∃ g', ((At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g' st' ∧
      (g' 42).toNat - slotOf g' < (g 42).toNat - slotOf g) ∨ At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g' st') ∧
      g' 32 = g 32 ∧ g' 33 = g 33) st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, hsl, htk, hil⟩ := hA.p
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have ht := hG.nt
  have hslt := hsl.slt
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hjhi := hsl.jhi
  have hilo := hsl.ilo
  have hxn : (g 43).toNat < nOf m0 := by omega
  let E := c90.envAt k g st.data
  have hb1 : (c90.regions g)[1]? = some (g 45, 8) := rfl
  have hb2 : (c90.regions g)[2]? = some (g 46, 8) := rfl
  have a45 : g 45 = BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 43) (BitVec.ofNat 64 8)) := by
    have := hA.m.aliases srcI 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have a46 : g 46 = g 39 := by
    have := hA.m.aliases (.var 39) 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have h45 : (g 45).toNat = (g 25).toNat + 8 * (g 43).toNat := by rw [a45]; exact srcAt_toNat hs hxn rfl
  have h46 : (g 46).toNat = (g 26).toNat + 8 * slotOf g := by rw [a46]; exact hsl.sp
  have hval : E.load 1 0 8 = BitVec.ofNat 64 (ord.getD (g 43).toNat 0) := by
    have e45 : g 45 = g 25 + BitVec.ofNat 64 (8 * (g 43).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [h45, toNat_add_ofNat _ _ (by omega)]
    have hl := load_eq (m := st.data) (R := c90.regions g) (vars := g) (ret := (Host.addrOf (k + c90.ret)).toBitVec)
      (r := 1) (off := 0) hb1 (hA.wf.mapped 1 _ _ hb1) (by decide)
    rw [BitVec.add_zero, e45] at hl
    exact hl.trans (hsrc.2 _ hxn)
  obtain ⟨hnx, hrest⟩ := adv_left hsl.rest hil htk
  refine hA.walk hp w90 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hwr : word st1.data.dmem (g 46) = BitVec.ofNat 64 (ord.getD (g 43).toNat 0) := by
      rw [leaf_word hm hA.wf hb2 (Nat.le_refl 8), ld90]
      exact hval
    have hc1 := cnd_neq (x := BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 39)) (y := g 40) hc.1
    rw [end_iff hsl.sp hsl.ep hslt hhi (by omega)] at hc1
    simp at hc1
    have hdw : Words st1.data (g 26) (passOf m0 ord (wOf g)) (slotOf g + 1) := by
      obtain ⟨-, -, hk⟩ := pb_slot hA rfl rfl rfl rfl hm lim90a fit90a hpb hsn h46
        (g' := g) (fun _ _ _ => rfl)
      intro s hs'
      rcases Nat.lt_or_ge s (slotOf g) with h | h
      · exact hk _ _ (Nat.le_refl _) hsl.dw s h
      · obtain rfl : s = slotOf g := by omega
        rw [show g 26 + BitVec.ofNat 64 (8 * slotOf g) = g 46 from BitVec.eq_of_toNat_eq (by
          rw [h46, toNat_add_ofNat _ _ (by omega)]), hwr, hnx]
  · -- the next slot
    have hne : slotOf g + 1 < (g 42).toNat := by omega
    have hk1 : ∀ j, 25 ≤ j → j ≤ 38 → At2H.g' [] c90 c84 w90.S0 E j = g j :=
      g'_keeps (by rw [i90a]; decide)
    have hk2 : ∀ j, 40 ≤ j → j ≤ 42 → At2H.g' [] c90 c84 w90.S0 E j = g j :=
      g'_keeps (by rw [i90a]; decide)
    have hk3 : ∀ j, 44 ≤ j → j ≤ 44 → At2H.g' [] c90 c84 w90.S0 E j = g j :=
      g'_keeps (by rw [i90a]; decide)
    have e39 : At2H.g' [] c90 c84 w90.S0 E 39 = BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 39) :=
      g'_lit (v := .bin .add .W64 (.lit 8) (.var 39)) i90a rfl
    have e43 : At2H.g' [] c90 c84 w90.S0 E 43 = BinOp.apply .add .W64 (g 43) (BitVec.ofNat 64 1) :=
      g'_lit (v := .bin .add .W64 (.var 43) (.lit 1)) i90a rfl
    have t43 : (At2H.g' [] c90 c84 w90.S0 E 43).toNat = (g 43).toNat + 1 := by
      rw [e43, add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)]
      rfl
    have t39 : (At2H.g' [] c90 c84 w90.S0 E 39).toNat = (g 26).toNat + 8 * (slotOf g + 1) := by
      rw [e39, add_toNat (by rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl, hsl.sp]; omega), hsl.sp]
      show 8 + _ = _
      omega
    obtain ⟨hpb', hws, -⟩ := pb_slot hA rfl rfl rfl rfl hm lim90a fit90a hpb hsn h46
      (fun j h1 h2 => hk1 j h1 (by omega))
    have hw' : wOf (At2H.g' [] c90 c84 w90.S0 E) = wOf g := by
      show (At2H.g' [] c90 c84 w90.S0 E 32).toNat = _
      rw [hk1 32 (by decide) (by decide)]
    have hsl' : slotOf (At2H.g' [] c90 c84 w90.S0 E) = slotOf g + 1 := by
      unfold slotOf
      rw [hk3 44 (by decide) (by decide), hk2 41 (by decide) (by decide), t43]
      omega
    refine .done _ ⟨_, .inl ⟨hA.next (B := c84) (P' := P84 m0) (σ0 := []) (p := 1) hm hpc ok90a
      (fun q hq => by cases hq) (pw_one (by decide)) (fun q hq => by cases hq)
      ⟨hpb', ord, t, lo, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩,
      hk1 32 (by decide) (by decide), hk1 33 (by decide) (by decide)⟩
    · rw [hw']; exact hsrc.1
    · rw [hk1 25 (by decide) (by decide)]; exact hws _ _ (Nat.le_refl _) hsrc.2
    · rw [hk1 35 (by decide) (by decide), hw']; exact hblk.e35
    · rw [hw']; exact hblk.lo
    · rw [hk1 33 (by decide) (by decide), hw']; exact hblk.rsi
    · rw [hk1 33 (by decide) (by decide)]; exact hblk.pos
    · rw [hk1 34 (by decide) (by decide), hw']; exact hsl.r11
    · rw [hk2 41 (by decide) (by decide), hw']; exact hsl.mid
    · rw [hk2 42 (by decide) (by decide), hw']; exact hsl.hi
    · rw [t43]; omega
    · rw [t43, hk2 41 (by decide) (by decide)]; omega
    · rw [hk2 41 (by decide) (by decide), hk3 44 (by decide) (by decide)]; exact hjmid
    · rw [hk3 44 (by decide) (by decide), hk2 42 (by decide) (by decide)]; exact hjhi
    · rw [hsl', hk2 42 (by decide) (by decide)]; exact hne
    · rw [hsl', t39, hk1 26 (by decide) (by decide)]
    · rw [hk2 40 (by decide) (by decide), hk1 26 (by decide) (by decide), hk2 42 (by decide) (by decide)]
      exact hsl.ep
    · rw [hsl', hk1 26 (by decide) (by decide), hw']; exact hdw
    · rw [hsl', hw', hk2 41 (by decide) (by decide), hk2 42 (by decide) (by decide), hk3 44 (by decide) (by decide),
        t43, hrest]
    · rw [hsl', hk2 42 (by decide) (by decide)]
      omega
  · -- the block's end
    have hend : slotOf g + 1 = (g 42).toNat := by omega
    have hk1 : ∀ j, 25 ≤ j → j ≤ 35 → At2H.g' [] c90 c143 w90.S0 E j = g j :=
      g'_keeps (by rw [i90b]; decide)
    obtain ⟨hpb', hws, -⟩ := pb_slot hA rfl rfl rfl rfl hm lim90b fit90b hpb hsn h46
      (fun j h1 h2 => hk1 j h1 (by omega))
    have hw' : wOf (At2H.g' [] c90 c143 w90.S0 E) = wOf g := by
      show (At2H.g' [] c90 c143 w90.S0 E 32).toNat = _
      rw [hk1 32 (by decide) (by decide)]
    have hm0 : (g 41).toNat - ((g 43).toNat + 1) + ((g 42).toNat - (g 44).toNat) = 0 := by omega
    have hhi' : min (lo + 2 * wOf g) (nOf m0) = slotOf g + 1 := by rw [hend, hsl.hi]
    refine .done _ ⟨_, .inr (hA.next (B := c143) (P' := P143 m0) (σ0 := []) (p := 1) hm hpc ok90b
      (fun q hq => by cases hq) (pw_one (by decide)) (fun q hq => by cases hq) ⟨hpb', ord, t, lo, ⟨?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩), hk1 32 (by decide) (by decide), hk1 33 (by decide) (by decide)⟩
    · rw [hw']; exact hsrc.1
    · rw [hk1 25 (by decide) (by decide)]; exact hws _ _ (Nat.le_refl _) hsrc.2
    · rw [hk1 35 (by decide) (by decide), hw']; exact hblk.e35
    · rw [hw']; exact hblk.lo
    · rw [hk1 33 (by decide) (by decide), hw']; exact hblk.rsi
    · rw [hk1 33 (by decide) (by decide)]; exact hblk.pos
    · rw [hk1 34 (by decide) (by decide), hw']; exact hsl.r11
    · rw [hk1 26 (by decide) (by decide), hw', hhi']; exact hdw
    · rw [hw', hhi', hrest, hm0]
      rfl

/-- **A slot from the right run**: `src[44]` written to the slot; the next slot (84) or the block's end (143). -/
theorem step136 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g st) :
    Eventually stepX (fun st' => ∃ g', ((At2H k m0 176 (allocO m0 176 120) c84 (P84 m0) g' st' ∧
      (g' 42).toNat - slotOf g' < (g 42).toNat - slotOf g) ∨ At2H k m0 176 (allocO m0 176 120) c143 (P143 m0) g' st') ∧
      g' 32 = g 32 ∧ g' 33 = g 33) st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, hsl, htk, hil⟩ := hA.p
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have ht := hG.nt
  have hslt := hsl.slt
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hjhi := hsl.jhi
  have hilo := hsl.ilo
  have hxn : (g 44).toNat < nOf m0 := by omega
  let E := c136.envAt k g st.data
  have hb1 : (c136.regions g)[1]? = some (g 45, 8) := rfl
  have hb2 : (c136.regions g)[2]? = some (g 46, 8) := rfl
  have a45 : g 45 = BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 44) (BitVec.ofNat 64 8)) := by
    have := hA.m.aliases srcJ 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have a46 : g 46 = g 39 := by
    have := hA.m.aliases (.var 39) 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact this.symm
  have h45 : (g 45).toNat = (g 25).toNat + 8 * (g 44).toNat := by rw [a45]; exact srcAt_toNat hs hxn rfl
  have h46 : (g 46).toNat = (g 26).toNat + 8 * slotOf g := by rw [a46]; exact hsl.sp
  have hval : E.load 1 0 8 = BitVec.ofNat 64 (ord.getD (g 44).toNat 0) := by
    have e45 : g 45 = g 25 + BitVec.ofNat 64 (8 * (g 44).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [h45, toNat_add_ofNat _ _ (by omega)]
    have hl := load_eq (m := st.data) (R := c136.regions g) (vars := g) (ret := (Host.addrOf (k + c136.ret)).toBitVec)
      (r := 1) (off := 0) hb1 (hA.wf.mapped 1 _ _ hb1) (by decide)
    rw [BitVec.add_zero, e45] at hl
    exact hl.trans (hsrc.2 _ hxn)
  obtain ⟨hnx, hrest⟩ := adv_right hsl.rest hil htk
  refine hA.walk hp w136 (by walk_ret) ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have hwr : word st1.data.dmem (g 46) = BitVec.ofNat 64 (ord.getD (g 44).toNat 0) := by
      rw [leaf_word hm hA.wf hb2 (Nat.le_refl 8), ld136]
      exact hval
    have hc1 := cnd_neq (x := BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 39)) (y := g 40) hc.1
    rw [end_iff hsl.sp hsl.ep hslt hhi (by omega)] at hc1
    simp at hc1
    have hdw : Words st1.data (g 26) (passOf m0 ord (wOf g)) (slotOf g + 1) := by
      obtain ⟨-, -, hk⟩ := pb_slot hA rfl rfl rfl rfl hm lim136a fit136a hpb hsn h46
        (g' := g) (fun _ _ _ => rfl)
      intro s hs'
      rcases Nat.lt_or_ge s (slotOf g) with h | h
      · exact hk _ _ (Nat.le_refl _) hsl.dw s h
      · obtain rfl : s = slotOf g := by omega
        rw [show g 26 + BitVec.ofNat 64 (8 * slotOf g) = g 46 from BitVec.eq_of_toNat_eq (by
          rw [h46, toNat_add_ofNat _ _ (by omega)]), hwr, hnx]
  · -- the next slot
    have hne : slotOf g + 1 < (g 42).toNat := by omega
    have hk1 : ∀ j, 25 ≤ j → j ≤ 38 → At2H.g' [] c136 c84 w136.S0 E j = g j :=
      g'_keeps (by rw [i136a]; decide)
    have hk2 : ∀ j, 40 ≤ j → j ≤ 42 → At2H.g' [] c136 c84 w136.S0 E j = g j :=
      g'_keeps (by rw [i136a]; decide)
    have hk3 : ∀ j, 43 ≤ j → j ≤ 43 → At2H.g' [] c136 c84 w136.S0 E j = g j :=
      g'_keeps (by rw [i136a]; decide)
    have e39 : At2H.g' [] c136 c84 w136.S0 E 39 = BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 39) :=
      g'_lit (v := .bin .add .W64 (.lit 8) (.var 39)) i136a rfl
    have e44 : At2H.g' [] c136 c84 w136.S0 E 44 = BinOp.apply .add .W64 (g 44) (BitVec.ofNat 64 1) :=
      g'_lit (v := .bin .add .W64 (.var 44) (.lit 1)) i136a rfl
    have t44 : (At2H.g' [] c136 c84 w136.S0 E 44).toNat = (g 44).toNat + 1 := by
      rw [e44, add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)]
      rfl
    have t39 : (At2H.g' [] c136 c84 w136.S0 E 39).toNat = (g 26).toNat + 8 * (slotOf g + 1) := by
      rw [e39, add_toNat (by rw [show (BitVec.ofNat 64 8).toNat = 8 from rfl, hsl.sp]; omega), hsl.sp]
      show 8 + _ = _
      omega
    obtain ⟨hpb', hws, -⟩ := pb_slot hA rfl rfl rfl rfl hm lim136a fit136a hpb hsn h46
      (fun j h1 h2 => hk1 j h1 (by omega))
    have hw' : wOf (At2H.g' [] c136 c84 w136.S0 E) = wOf g := by
      show (At2H.g' [] c136 c84 w136.S0 E 32).toNat = _
      rw [hk1 32 (by decide) (by decide)]
    have hsl' : slotOf (At2H.g' [] c136 c84 w136.S0 E) = slotOf g + 1 := by
      unfold slotOf
      rw [hk3 43 (by decide) (by decide), hk2 41 (by decide) (by decide), t44]
      omega
    refine .done _ ⟨_, .inl ⟨hA.next (B := c84) (P' := P84 m0) (σ0 := []) (p := 1) hm hpc ok136a
      (fun q hq => by cases hq) (pw_one (by decide)) (fun q hq => by cases hq)
      ⟨hpb', ord, t, lo, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩,
      hk1 32 (by decide) (by decide), hk1 33 (by decide) (by decide)⟩
    · rw [hw']; exact hsrc.1
    · rw [hk1 25 (by decide) (by decide)]; exact hws _ _ (Nat.le_refl _) hsrc.2
    · rw [hk1 35 (by decide) (by decide), hw']; exact hblk.e35
    · rw [hw']; exact hblk.lo
    · rw [hk1 33 (by decide) (by decide), hw']; exact hblk.rsi
    · rw [hk1 33 (by decide) (by decide)]; exact hblk.pos
    · rw [hk1 34 (by decide) (by decide), hw']; exact hsl.r11
    · rw [hk2 41 (by decide) (by decide), hw']; exact hsl.mid
    · rw [hk2 42 (by decide) (by decide), hw']; exact hsl.hi
    · rw [hk3 43 (by decide) (by decide)]; exact hilo
    · rw [hk3 43 (by decide) (by decide), hk2 41 (by decide) (by decide)]; exact himid
    · rw [hk2 41 (by decide) (by decide), t44]; omega
    · rw [t44, hk2 42 (by decide) (by decide)]; omega
    · rw [hsl', hk2 42 (by decide) (by decide)]; exact hne
    · rw [hsl', t39, hk1 26 (by decide) (by decide)]
    · rw [hk2 40 (by decide) (by decide), hk1 26 (by decide) (by decide), hk2 42 (by decide) (by decide)]
      exact hsl.ep
    · rw [hsl', hk1 26 (by decide) (by decide), hw']; exact hdw
    · rw [hsl', hw', hk2 41 (by decide) (by decide), hk2 42 (by decide) (by decide), hk3 43 (by decide) (by decide),
        t44, hrest]
    · rw [hsl', hk2 42 (by decide) (by decide)]
      omega
  · -- the block's end
    have hend : slotOf g + 1 = (g 42).toNat := by omega
    have hk1 : ∀ j, 25 ≤ j → j ≤ 35 → At2H.g' [] c136 c143 w136.S0 E j = g j :=
      g'_keeps (by rw [i136b]; decide)
    obtain ⟨hpb', hws, -⟩ := pb_slot hA rfl rfl rfl rfl hm lim136b fit136b hpb hsn h46
      (fun j h1 h2 => hk1 j h1 (by omega))
    have hw' : wOf (At2H.g' [] c136 c143 w136.S0 E) = wOf g := by
      show (At2H.g' [] c136 c143 w136.S0 E 32).toNat = _
      rw [hk1 32 (by decide) (by decide)]
    have hm0 : (g 41).toNat - (g 43).toNat + ((g 42).toNat - ((g 44).toNat + 1)) = 0 := by omega
    have hhi' : min (lo + 2 * wOf g) (nOf m0) = slotOf g + 1 := by rw [hend, hsl.hi]
    refine .done _ ⟨_, .inr (hA.next (B := c143) (P' := P143 m0) (σ0 := []) (p := 1) hm hpc ok136b
      (fun q hq => by cases hq) (pw_one (by decide)) (fun q hq => by cases hq) ⟨hpb', ord, t, lo, ⟨?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩), hk1 32 (by decide) (by decide), hk1 33 (by decide) (by decide)⟩
    · rw [hw']; exact hsrc.1
    · rw [hk1 25 (by decide) (by decide)]; exact hws _ _ (Nat.le_refl _) hsrc.2
    · rw [hk1 35 (by decide) (by decide), hw']; exact hblk.e35
    · rw [hw']; exact hblk.lo
    · rw [hk1 33 (by decide) (by decide), hw']; exact hblk.rsi
    · rw [hk1 33 (by decide) (by decide)]; exact hblk.pos
    · rw [hk1 34 (by decide) (by decide), hw']; exact hsl.r11
    · rw [hk1 26 (by decide) (by decide), hw', hhi']; exact hdw
    · rw [hw', hhi', hrest, hm0]
      rfl

end

end

end X86.Pilot.CovPass
