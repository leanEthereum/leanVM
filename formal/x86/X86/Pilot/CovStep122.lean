module

public import X86.Pilot.CovCmpKit
public import X86.Pilot.CovCmpWalks

/-!
# `coverage::sorted_firsts`: a byte of the comparison

`step122`: the two claims' byte `p = 32 h + t` (R8 + R15, RCX + R15). Equal: the next byte (122), the next half
(122), or after all 64 the left run's head (90: `le_eq`). Differing: the left's below the right's takes the left run's
head (90), else the right's (136) (`le_diff`). The bounds checks refuted; ghosts 25 to 44 kept.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

/-- The comparison's byte. -/
abbrev posOf (g : Nat → BitVec 64) : Nat := 32 * ((g 53).toNat - 1) + (g 52).toNat

/-- The next half's byte regions. -/
def σ122b : List (Nat × Sym) := [(47, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)),
  (48, .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0))]

/-- The next byte's regions. -/
def σ122c : List (Nat × Sym) := [(47, .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))),
  (48, .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1)))]

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}
  {P : (Nat → BitVec 64) → MachineData → Prop}

theorem e122a (hA : At2H k m0 176 (allocO m0 176 120) c122 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (hsl : Sl m0 g st.data ord lo)
    (hil : (g 43).toNat < (g 41).toNat) (hjh : (g 44).toNat < (g 42).toNat) (hle : leK m0 (ord.getD (g 43).toNat 0)
      (ord.getD (g 44).toNat 0) = true) {st1 : MachineState}
    (hm : Match (c122.envAt k g st.data) w122.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + 90)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g' st1 ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j := by
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  let E := c122.envAt k g st.data
  have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcI), (46,
    .var 39)] c122 c90 w122.S0 E j = g j := g'_keeps (by rw [i122a]; decide)
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim122a fit122a (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
  have h45 : (At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S0 E 45).toNat = (g 25).toNat + 8 * (g 43).toNat := by
    rw [show At2H.g' [(45, srcI), (46,
      .var 39)] c122 c90 w122.S0 E 45 = BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 43)
      (BitVec.ofNat 64 8)) from g'_lit (v := srcI) i122a rfl]
    exact srcAt_toNat hs (by omega) rfl
  have h46 : (At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S0 E 46).toNat = (g 26).toNat + 8 * slotOf g := by
    rw [show At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S0 E 46 = g 39 from g'_lit (v := .var 39) i122a rfl, hsp]
  refine ⟨_, (hA.next (B := c90) (P' := P90 m0) (σ0 := [(45, srcI), (46, .var 39)]) (p := 1) hm hpc ok122a
    (hel_two (B := c90) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
    (pw_two (B := c90) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al122a)
    ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩), he⟩
  · show (At2H.g' _ c122 c90 w122.S0 E 44).toNat = (At2H.g' _ c122 c90 w122.S0 E 42).toNat ∨
      ((At2H.g' _ c122 c90 w122.S0 E 43).toNat < (At2H.g' _ c122 c90 w122.S0 E 41).toNat ∧ _)
    rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide), he 43 (by decide) (by decide),
      he 41 (by decide) (by decide)]
    exact .inr ⟨hil, hle⟩
  · rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]; exact hil

theorem e122d (hA : At2H k m0 176 (allocO m0 176 120) c122 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (hsl : Sl m0 g st.data ord lo)
    (hil : (g 43).toNat < (g 41).toNat) (hjh : (g 44).toNat < (g 42).toNat) (hle : leK m0 (ord.getD (g 43).toNat 0)
      (ord.getD (g 44).toNat 0) = true) {st1 : MachineState}
    (hm : Match (c122.envAt k g st.data) w122.S3 st1.data) (hpc : st1.pc = Host.addrOf (k + 90)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g' st1 ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j := by
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  let E := c122.envAt k g st.data
  have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcI), (46,
    .var 39)] c122 c90 w122.S3 E j = g j := g'_keeps (by rw [i122d]; decide)
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim122d fit122d (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
  have h45 : (At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S3 E 45).toNat = (g 25).toNat + 8 * (g 43).toNat := by
    rw [show At2H.g' [(45, srcI), (46,
      .var 39)] c122 c90 w122.S3 E 45 = BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 43)
      (BitVec.ofNat 64 8)) from g'_lit (v := srcI) i122d rfl]
    exact srcAt_toNat hs (by omega) rfl
  have h46 : (At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S3 E 46).toNat = (g 26).toNat + 8 * slotOf g := by
    rw [show At2H.g' [(45, srcI), (46, .var 39)] c122 c90 w122.S3 E 46 = g 39 from g'_lit (v := .var 39) i122d rfl, hsp]
  refine ⟨_, (hA.next (B := c90) (P' := P90 m0) (σ0 := [(45, srcI), (46, .var 39)]) (p := 1) hm hpc ok122d
    (hel_two (B := c90) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
    (pw_two (B := c90) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al122d)
    ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩), he⟩
  · show (At2H.g' _ c122 c90 w122.S3 E 44).toNat = (At2H.g' _ c122 c90 w122.S3 E 42).toNat ∨
      ((At2H.g' _ c122 c90 w122.S3 E 43).toNat < (At2H.g' _ c122 c90 w122.S3 E 41).toNat ∧ _)
    rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide), he 43 (by decide) (by decide),
      he 41 (by decide) (by decide)]
    exact .inr ⟨hil, hle⟩
  · rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]; exact hil

theorem e122e (hA : At2H k m0 176 (allocO m0 176 120) c122 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (hsl : Sl m0 g st.data ord lo)
    (hil : (g 43).toNat < (g 41).toNat) (hjh : (g 44).toNat < (g 42).toNat) (hle : leK m0 (ord.getD (g 43).toNat 0)
      (ord.getD (g 44).toNat 0) = false) {st1 : MachineState}
    (hm : Match (c122.envAt k g st.data) w122.S4 st1.data) (hpc : st1.pc = Host.addrOf (k + 136)) :
    ∃ g', At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g' st1 ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j := by
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  let E := c122.envAt k g st.data
  have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' [(45, srcJ), (46,
    .var 39)] c122 c136 w122.S4 E j = g j := g'_keeps (by rw [i122e]; decide)
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim122e fit122e (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
  have h45 : (At2H.g' [(45, srcJ), (46, .var 39)] c122 c136 w122.S4 E 45).toNat = (g 25).toNat + 8 * (g 44).toNat := by
    rw [show At2H.g' [(45, srcJ), (46,
      .var 39)] c122 c136 w122.S4 E 45 = BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 44)
      (BitVec.ofNat 64 8)) from g'_lit (v := srcJ) i122e rfl]
    exact srcAt_toNat hs (by omega) rfl
  have h46 : (At2H.g' [(45, srcJ), (46, .var 39)] c122 c136 w122.S4 E 46).toNat = (g 26).toNat + 8 * slotOf g := by
    rw [show At2H.g' [(45, srcJ), (46, .var 39)] c122 c136 w122.S4 E 46 = g 39 from g'_lit (v := .var 39) i122e rfl,
      hsp]
  refine ⟨_, (hA.next (B := c136) (P' := P136 m0) (σ0 := [(45, srcJ), (46, .var 39)]) (p := 1) hm hpc ok122e
    (hel_two (B := c136) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h45]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [h46]; omega⟩)
    (pw_two (B := c136) rfl rfl rfl (by unfold Apart; rw [h45, h46]; omega)) (At2H.aliases_of al122e)
    ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_⟩), he⟩
  · show ¬((At2H.g' _ c122 c136 w122.S4 E 44).toNat = (At2H.g' _ c122 c136 w122.S4 E 42).toNat ∨
      ((At2H.g' _ c122 c136 w122.S4 E 43).toNat < (At2H.g' _ c122 c136 w122.S4 E 41).toNat ∧ _))
    rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide), he 43 (by decide) (by decide),
      he 41 (by decide) (by decide), hle]
    simp only [Bool.false_eq_true, and_false, or_false]
    omega
  · rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]; exact hjh


theorem e122b (hA : At2H k m0 176 (allocO m0 176 120) c122 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (hsl : Sl m0 g st.data ord lo)
    (hil : (g 43).toNat < (g 41).toNat) (hjh : (g 44).toNat < (g 42).toNat)
    (_hh : (g 53).toNat = 1 ∨ (g 53).toNat = 2) (_htt : (g 52).toNat < 32)
    (hca : (g 50).toNat = (clOf m0).toNat + 64 * ord.getD (g 43).toNat 0 + 32 * ((g 53).toNat - 1))
    (hcb : (g 51).toNat = (clOf m0).toNat + 64 * ord.getD (g 44).toNat 0 + 32 * ((g 53).toNat - 1))
    (hag : ∀ s < posOf g, keyB m0 (ord.getD (g 43).toNat 0) s = keyB m0 (ord.getD (g 44).toNat 0) s)
    (h4 : keyB m0 (ord.getD (g 43).toNat 0) (posOf g) = keyB m0 (ord.getD (g 44).toNat 0) (posOf g))
    (h53 : (g 53).toNat = 1) (t3 : (g 52).toNat + 1 = 32) {st1 : MachineState}
    (hm : Match (c122.envAt k g st.data) w122.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + 122)) :
    ∃ g', (At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g' st1 ∧ 64 - posOf g' <
      64 - posOf g) ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j := by
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  have hpos : posOf g < 64 := by unfold posOf; omega
  let E := c122.envAt k g st.data
  rw [h53] at hca hcb
  have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' σ122b c122 c122 w122.S1 E j = g j :=
    g'_keeps (by unfold σ122b; rw [i122b]; decide)
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim122b fit122b (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
  have e50 : At2H.g' σ122b c122 c122 w122.S1 E 50 = BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 50) :=
    g'_lit (v := .bin .add .W64 (.lit 32) (.var 50)) i122b rfl
  have e51 : At2H.g' σ122b c122 c122 w122.S1 E 51 = BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 51) :=
    g'_lit (v := .bin .add .W64 (.lit 32) (.var 51)) i122b rfl
  have e47 : At2H.g' σ122b c122 c122 w122.S1 E 47 =
      BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 50)) (BitVec.ofNat 64 0) :=
    g'_lit (v := .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 50)) (.lit 0)) i122b rfl
  have e48 : At2H.g' σ122b c122 c122 w122.S1 E 48 =
      BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 51)) (BitVec.ofNat 64 0) :=
    g'_lit (v := .bin .add .W64 (.bin .add .W64 (.lit 32) (.var 51)) (.lit 0)) i122b rfl
  have e52 : At2H.g' σ122b c122 c122 w122.S1 E 52 = BitVec.ofNat 64 0 := g'_lit (v := .lit 0) i122b rfl
  have e53 : At2H.g' σ122b c122 c122 w122.S1 E 53 = BinOp.apply .add .W64 (g 53) (BitVec.ofNat 64 1) :=
    g'_lit (v := .bin .add .W64 (.var 53) (.lit 1)) i122b rfl
  have h32 : (BitVec.ofNat 64 32).toNat = 32 := rfl
  have t50 : (At2H.g' σ122b c122 c122 w122.S1 E 50).toNat = (g 50).toNat + 32 := by
    rw [e50, add_toNat (by rw [h32, hca]; omega), h32]
    omega
  have t51 : (At2H.g' σ122b c122 c122 w122.S1 E 51).toNat = (g 51).toNat + 32 := by
    rw [e51, add_toNat (by rw [h32, hcb]; omega), h32]
    omega
  have t47 : (At2H.g' σ122b c122 c122 w122.S1 E 47).toNat = (g 50).toNat + 32 := by
    rw [e47, add0_eq, ← e50, t50]
  have t48 : (At2H.g' σ122b c122 c122 w122.S1 E 48).toNat = (g 51).toNat + 32 := by
    rw [e48, add0_eq, ← e51, t51]
  have t52 : (At2H.g' σ122b c122 c122 w122.S1 E 52).toNat = 0 := by rw [e52]; rfl
  have t53 : (At2H.g' σ122b c122 c122 w122.S1 E 53).toNat = 2 := by
    rw [e53, add_toNat (by rw [h53]; decide), h53]
    rfl
  have hpos' : posOf (At2H.g' σ122b c122 c122 w122.S1 E) = posOf g + 1 := by
    unfold posOf
    rw [t52, t53]
    omega
  refine ⟨_, ⟨hA.next (B := c122) (P' := P122 m0) (σ0 := σ122b) (p := 1) hm hpc ok122b
    (hel_two (B := c122) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩)
    (pw_two (B := c122) rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)) (At2H.aliases_of al122b)
    ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, by rw [hpos']; omega⟩, he⟩
  · rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]; exact hil
  · rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]; exact hjh
  · rw [t53]; omega
  · rw [t52]; omega
  · rw [t50, t53, he 43 (by decide) (by decide)]; omega
  · rw [t51, t53, he 44 (by decide) (by decide)]; omega
  · intro s hs'
    rw [he 43 (by decide) (by decide), he 44 (by decide) (by decide)]
    have hs'' : s < posOf g + 1 := by rw [← hpos']; exact hs'
    rcases Nat.lt_or_ge s (posOf g) with h | h
    · exact hag s h
    · obtain rfl : s = posOf g := by omega
      exact h4

theorem e122c (hA : At2H k m0 176 (allocO m0 176 120) c122 P g st) {ord : List Nat} {t lo : Nat}
    (hpb : PB m0 g st.data) (hsrc : Src m0 g st.data ord) (hblk : Blk m0 g t lo) (hsl : Sl m0 g st.data ord lo)
    (hil : (g 43).toNat < (g 41).toNat) (hjh : (g 44).toNat < (g 42).toNat)
    (hh : (g 53).toNat = 1 ∨ (g 53).toNat = 2) (htt : (g 52).toNat < 32)
    (hca : (g 50).toNat = (clOf m0).toNat + 64 * ord.getD (g 43).toNat 0 + 32 * ((g 53).toNat - 1))
    (hcb : (g 51).toNat = (clOf m0).toNat + 64 * ord.getD (g 44).toNat 0 + 32 * ((g 53).toNat - 1))
    (hag : ∀ s < posOf g, keyB m0 (ord.getD (g 43).toNat 0) s = keyB m0 (ord.getD (g 44).toNat 0) s)
    (h4 : keyB m0 (ord.getD (g 43).toNat 0) (posOf g) = keyB m0 (ord.getD (g 44).toNat 0) (posOf g))
    (t3 : (g 52).toNat + 1 ≠ 32) {st1 : MachineState}
    (hm : Match (c122.envAt k g st.data) w122.S2 st1.data) (hpc : st1.pc = Host.addrOf (k + 122)) :
    ∃ g', (At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g' st1 ∧ 64 - posOf g' <
      64 - posOf g) ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j := by
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  have hpos : posOf g < 64 := by unfold posOf; omega
  let E := c122.envAt k g st.data
  have he : ∀ j, 25 ≤ j → j ≤ 44 → At2H.g' σ122c c122 c122 w122.S2 E j = g j :=
    g'_keeps (by unfold σ122c; rw [i122c]; decide)
  obtain ⟨hpb', hwk⟩ := pb_frame hA rfl rfl rfl hm lim122c fit122c (fun q hq => by cases hq) hpb
    (fun j h1 h2 => he j h1 (by omega))
  obtain ⟨hsrc', hblk', hsl'⟩ := slot_congr he hwk hsrc hblk hsl
  have e52 : At2H.g' σ122c c122 c122 w122.S2 E 52 = BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 1) :=
    g'_lit (v := .bin .add .W64 (.var 52) (.lit 1)) i122c rfl
  have t52 : (At2H.g' σ122c c122 c122 w122.S2 E 52).toNat = (g 52).toNat + 1 := by
    rw [e52, add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)]
    rfl
  have k53 : ∀ j, 53 ≤ j → j ≤ 53 → At2H.g' σ122c c122 c122 w122.S2 E j = g j :=
    g'_keeps (by unfold σ122c; rw [i122c]; decide)
  have k50 : ∀ j, 50 ≤ j → j ≤ 51 → At2H.g' σ122c c122 c122 w122.S2 E j = g j :=
    g'_keeps (by unfold σ122c; rw [i122c]; decide)
  have t53 : (At2H.g' σ122c c122 c122 w122.S2 E 53).toNat = (g 53).toNat := by rw [k53 53 (by decide) (by decide)]
  have t50 : (At2H.g' σ122c c122 c122 w122.S2 E 50).toNat = (g 50).toNat := by rw [k50 50 (by decide) (by decide)]
  have t51 : (At2H.g' σ122c c122 c122 w122.S2 E 51).toNat = (g 51).toNat := by rw [k50 51 (by decide) (by decide)]
  have t47 : (At2H.g' σ122c c122 c122 w122.S2 E 47).toNat = (g 50).toNat + ((g 52).toNat + 1) := by
    rw [show At2H.g' σ122c c122 c122 w122.S2 E 47 = BinOp.apply .add .W64 (g 50) (BinOp.apply .add .W64 (g 52)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 50) (.bin .add .W64 (.var 52) (.lit 1))) i122c rfl,
      ← e52, add_toNat (by rw [t52, hca]; omega), t52]
  have t48 : (At2H.g' σ122c c122 c122 w122.S2 E 48).toNat = (g 51).toNat + ((g 52).toNat + 1) := by
    rw [show At2H.g' σ122c c122 c122 w122.S2 E 48 = BinOp.apply .add .W64 (g 51) (BinOp.apply .add .W64 (g 52)
      (BitVec.ofNat 64 1)) from g'_lit (v := .bin .add .W64 (.var 51) (.bin .add .W64 (.var 52) (.lit 1))) i122c rfl,
      ← e52, add_toNat (by rw [t52, hcb]; omega), t52]
  have hpos' : posOf (At2H.g' σ122c c122 c122 w122.S2 E) = posOf g + 1 := by
    unfold posOf
    rw [t52, t53]
    omega
  refine ⟨_, ⟨hA.next (B := c122) (P' := P122 m0) (σ0 := σ122c) (p := 1) hm hpc ok122c
    (hel_two (B := c122) rfl rfl rfl ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t47]; omega⟩
      ⟨_, by rw [hH]; rfl, by unfold Within; dsimp only; rw [t48]; omega⟩)
    (pw_two (B := c122) rfl rfl rfl (by unfold Apart; rw [t47, t48]; omega)) (At2H.aliases_of al122c)
    ⟨hpb', ord, t, lo, hsrc', hblk', hsl', ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩, by rw [hpos']; omega⟩, he⟩
  · rw [he 43 (by decide) (by decide), he 41 (by decide) (by decide)]; exact hil
  · rw [he 44 (by decide) (by decide), he 42 (by decide) (by decide)]; exact hjh
  · rw [t53]; omega
  · rw [t52]; omega
  · rw [t50, t53, he 43 (by decide) (by decide)]; omega
  · rw [t51, t53, he 44 (by decide) (by decide)]; omega
  · intro s hs'
    rw [he 43 (by decide) (by decide), he 44 (by decide) (by decide)]
    have hs'' : s < posOf g + 1 := by rw [← hpos']; exact hs'
    rcases Nat.lt_or_ge s (posOf g) with h | h
    · exact hag s h
    · obtain rfl : s = posOf g := by omega
      exact h4

/-- **A byte of the comparison**. -/
theorem step122 (hp : Placed code k) (hA : At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g st) :
    Eventually stepX (fun st' => ∃ g', ((At2H k m0 176 (allocO m0 176 120) c122 (P122 m0) g' st' ∧
      64 - posOf g' < 64 - posOf g) ∨ At2H k m0 176 (allocO m0 176 120) c90 (P90 m0) g' st' ∨
      At2H k m0 176 (allocO m0 176 120) c136 (P136 m0) g' st') ∧ ∀ j, 25 ≤ j → j ≤ 44 → g' j = g j) st := by
  obtain ⟨hpb, ord, t, lo, hsrc, hblk, hsl, hil, hjh, hcmp⟩ := hA.p
  obtain ⟨hlen, hlt, hne⟩ := ord_facts hsrc.1
  have hG := geo hA rfl rfl rfl (by have := hpb.n2; omega) hpb.nlt
  have hH := H_P (k := k) (d := st.data) (c := c122) rfl hA.fixed hpb.nlt
  obtain ⟨hhi, hmh, hsl3, hsn⟩ := slot_bounds hsl
  have hnlt := hpb.nlt
  have hs := hG.ns
  have hnc := hG.nc
  have hst := hG.st
  have hsp := hsl.sp
  have himid := hsl.imid
  have hjmid := hsl.jmid
  have h28 : (g 28).toNat = nOf m0 := by rw [hpb.e28]; rfl
  have hin : (g 43).toNat < nOf m0 := by omega
  have hjn : (g 44).toNat < nOf m0 := by omega
  have ha := hlt _ hin
  have hb := hlt _ hjn
  have hab := hne _ _ hin hjn (by omega)
  obtain ⟨hh, htt, hca, hcb, hag⟩ := hcmp
  have hpos : posOf g < 64 := by unfold posOf; omega
  let E := c122.envAt k g st.data
  have hb1 : (c122.regions g)[1]? = some (g 47, 1) := rfl
  have hb2 : (c122.regions g)[2]? = some (g 48, 1) := rfl
  have a47 : (g 47).toNat = (clOf m0).toNat + (64 * ord.getD (g 43).toNat 0 + posOf g) := by
    have := hA.m.aliases (.bin .add .W64 (.var 50) (.var 52)) 1 0 rfl
    rw [Env.base_eq (env := E) hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 50) (g 52)).toNat = _
    rw [add_toNat (by omega), hca]
    unfold posOf
    omega
  have a48 : (g 48).toNat = (clOf m0).toNat + (64 * ord.getD (g 44).toNat 0 + posOf g) := by
    have := hA.m.aliases (.bin .add .W64 (.var 51) (.var 52)) 2 0 rfl
    rw [Env.base_eq (env := E) hb2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [← this]
    show (BinOp.apply .add .W64 (g 51) (g 52)).toNat = _
    rw [add_toNat (by omega), hcb]
    unfold posOf
    omega
  have hbA : E.load 1 0 1 = BitVec.ofNat 64 (keyB m0 (ord.getD (g 43).toNat 0) (posOf g)).toNat :=
    load_byte (d := st.data) (R := c122.regions g) (vars := g) (ret := (Host.addrOf (k + c122.ret)).toBitVec)
      hb1 a47 hpos ha hpb.cl
  have hbB : E.load 2 0 1 = BitVec.ofNat 64 (keyB m0 (ord.getD (g 44).toNat 0) (posOf g)).toNat :=
    load_byte (d := st.data) (R := c122.regions g) (vars := g) (ret := (Host.addrOf (k + c122.ret)).toBitVec)
      hb2 a48 hpos hb hpb.cl
  -- the byte compare's outcome
  have beq : ∀ {v : Bool}, CmpOp.apply .eq .W8 (E.load 1 0 1) (BinOp.apply .merge .W8 ((Sym.reg .r14).eval E)
      (UnOp.apply .trunc .W8 (E.load 2 0 1))) = v →
      decide (keyB m0 (ord.getD (g 43).toNat 0) (posOf g) = keyB m0 (ord.getD (g 44).toNat 0) (posOf g)) = v := by
    intro v h
    rw [hbA, hbB, beq8] at h
    exact h
  have bult : ∀ {v : Bool}, (CmpOp.apply .ult .W8 (E.load 1 0 1) (BinOp.apply .merge .W8 ((Sym.reg .r14).eval E)
      (UnOp.apply .trunc .W8 (E.load 2 0 1))) || CmpOp.apply .eq .W8 (E.load 1 0 1) (BinOp.apply .merge .W8
      ((Sym.reg .r14).eval E) (UnOp.apply .trunc .W8 (E.load 2 0 1)))) = v →
      (decide (keyB m0 (ord.getD (g 43).toNat 0) (posOf g) < keyB m0 (ord.getD (g 44).toNat 0) (posOf g)) ||
        decide (keyB m0 (ord.getD (g 43).toNat 0) (posOf g) = keyB m0 (ord.getD (g 44).toNat 0) (posOf g))) = v := by
    intro v h
    rw [hbA, hbB, bult8, beq8] at h
    exact h
  refine hA.walk hp w122 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h1 := cnd_nult (x := g 43) (y := g 28) hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h2 := eq_of (x := g 53) (y := BitVec.ofNat 64 2) hc.2.1
    have h3 := eq_of (x := BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 1)) (y := BitVec.ofNat 64 32) hc.2.2.1
    have h4 := beq hc.2.2.2.1
    simp only [decide_eq_true_eq] at h2 h3 h4
    have t3 := congrArg BitVec.toNat h3
    rw [add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)] at t3
    have t2 := congrArg BitVec.toNat h2
    change (g 52).toNat + 1 = 32 at t3
    change (g 53).toNat = 2 at t2
    have hle : leK m0 (ord.getD (g 43).toNat 0) (ord.getD (g 44).toNat 0) = true := le_eq fun s hs' => by
      rcases Nat.lt_or_ge s (posOf g) with h | h
      · exact hag s h
      · obtain rfl : s = posOf g := by unfold posOf at h ⊢; omega
        exact h4
    obtain ⟨g', h1, h2⟩ := e122a hA hpb hsrc hblk hsl hil hjh hle hm hpc
    exact .done _ ⟨g', .inr (.inl h1), h2⟩
  · have h2 := eq_of (x := g 53) (y := BitVec.ofNat 64 2) hc.1
    have h3 := eq_of (x := BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 1)) (y := BitVec.ofNat 64 32) hc.2.1
    have h4 := beq hc.2.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h2 h3 h4
    have t3 := congrArg BitVec.toNat h3
    rw [add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)] at t3
    change (g 52).toNat + 1 = 32 at t3
    have t2 : (g 53).toNat ≠ 2 := fun h => h2 (BitVec.eq_of_toNat_eq h)
    obtain ⟨g', h1, h2⟩ := e122b hA hpb hsrc hblk hsl hil hjh hh htt hca hcb hag h4 (by omega) t3 hm hpc
    exact .done _ ⟨g', .inl h1, h2⟩
  · have h3 := eq_of (x := BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 1)) (y := BitVec.ofNat 64 32) hc.1
    have h4 := beq hc.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h3 h4
    have t3 : (g 52).toNat + 1 ≠ 32 := fun h => h3 (BitVec.eq_of_toNat_eq (by
      rw [add_toNat (by rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl]; omega)]; exact h))
    obtain ⟨g', h1, h2⟩ := e122c hA hpb hsrc hblk hsl hil hjh hh htt hca hcb hag h4 t3 hm hpc
    exact .done _ ⟨g', .inl h1, h2⟩
  · have h1 := cnd_nult (x := g 43) (y := g 28) hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h2 := bult hc.2.1
    have h4 := beq hc.2.2.1
    simp only [decide_eq_false_iff_not] at h4
    simp only [Bool.or_eq_true, decide_eq_true_eq, h4, or_false] at h2
    have hle : leK m0 (ord.getD (g 43).toNat 0) (ord.getD (g 44).toNat 0) = true := by
      rw [le_diff hpos hag h4, decide_eq_true_eq]
      exact h2
    obtain ⟨g', h1, h2⟩ := e122d hA hpb hsrc hblk hsl hil hjh hle hm hpc
    exact .done _ ⟨g', .inr (.inl h1), h2⟩
  · have h1 := cnd_nult (x := g 44) (y := g 28) hc.1
    simp only [Bool.true_eq_false, iff_false] at h1
    omega
  · have h2 := bult hc.2.1
    have h4 := beq hc.2.2.1
    simp only [decide_eq_false_iff_not] at h4
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
    have hle : leK m0 (ord.getD (g 43).toNat 0) (ord.getD (g 44).toNat 0) = false := by
      rw [le_diff hpos hag h4, decide_eq_false_iff_not]
      exact h2.1
    obtain ⟨g', h1, h2⟩ := e122e hA hpb hsrc hblk hsl hil hjh hle hm hpc
    exact .done _ ⟨g', .inr (.inr h1), h2⟩

end

end

end X86.Pilot.CovPass
