module

public import X86Bridge.BatchADField
public import X86Bridge.HashAbsorb

/-!
# `aggregate_deferred_claims`' sumcheck rounds: the x86 model's are `formal/`'s

`formal/`'s `FvEntry.Batch.sumcheckRounds` is a loop over arrays with an early exit when a round's grind finds no
nonce; a round grinds `grindingBits 2 = 0` bits, so it never exits (`grind0`) and the loop is `roundsF`, the rounds
one after another (`sumcheckRounds_eq`). `ADModel.roundsM` runs the same rounds over the prover's Fiat-Shamir state
`Fs` and lists of registers; from related states (`FsRel`) and tables (`ARel`), `rounds_rel` gives `roundsF`'s
messages (two words a round), challenges, sponge and folded tables.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.FvEntry.Batch (roundMessage foldTable observe sample sumcheckRounds grind)
open X86.Model (V pair)
open X86.Pilot.SampleVecModel (Fs)
open X86.Pilot.ADModel (obs sampleV roundsM roundMsg foldT)
open X86Bridge.Hash (FsRel fs_absorb_rel fs_sample_rel kf)

/-- `G_SPILL`'s value (`ADCallees.gS`). -/
local notation "gS" => X86Bridge.Field.gSpill

/-! ## `formal/`'s rounds, recursively -/

/-- **`count` rounds**: the message, observed; the challenge sampled; both tables folded. The messages, the
challenges, the sponge, the tables. -/
def roundsF : Nat → Sponge → Array E → Array E → List (E × E) × List E × Sponge × Array E × Array E
  | 0, sp, u, m => ([], [], sp, u, m)
  | k + 1, sp, u, m =>
    let g := roundMessage u m
    let s := sample (observe (observe sp g.1) g.2)
    let r := roundsF k s.2 (foldTable u s.1) (foldTable m s.1)
    (g :: r.1, s.1 :: r.2.1, r.2.2)

/-- A round grinds no bits. -/
theorem grind0 (sp : Sponge) : grind (grindingBits 2) sp = some (none, sp) := by
  have h : grindingBits 2 = 0 := by decide
  simp only [grind, h, ↓reduceIte]

/-- The loop's state: the sponge, the tables, the messages and the challenges so far. -/
abbrev St : Type := Sponge × Array E × Array E × Array (E × E) × Array E

/-- One turn of the loop. -/
def stepS (s : St) : St :=
  let g := roundMessage s.2.1 s.2.2.1
  let c := sample (observe (observe s.1 g.1) g.2)
  (c.2, foldTable s.2.1 c.1, foldTable s.2.2.1 c.1, s.2.2.2.1.push g, s.2.2.2.2.push c.1)

theorem foldl_none {α S R : Type} (g : Option R × S → α → Option R × S) (F : S → S)
    (hg : ∀ b a, g b a = (none, F b.2)) : ∀ (l : List α) (s : S), l.foldl g (none, s) = (none, F^[l.length] s)
  | [], _ => rfl
  | a :: l, s => by
    rw [List.foldl_cons, hg, foldl_none g F hg l, List.length_cons, Function.iterate_succ_apply]

theorem push_append {α : Type} (a : Array α) (x : α) (l : List α) : a.push x ++ l.toArray = a ++ (x :: l).toArray := by
  apply Array.toList_inj.mp
  simp

theorem stepS_iter : ∀ (k : Nat) (sp : Sponge) (u m : Array E) (ms : Array (E × E)) (cs : Array E),
    stepS^[k] (sp, u, m, ms, cs) = ((roundsF k sp u m).2.2.1, (roundsF k sp u m).2.2.2.1,
      (roundsF k sp u m).2.2.2.2, ms ++ (roundsF k sp u m).1.toArray, cs ++ (roundsF k sp u m).2.1.toArray)
  | 0, _, _, _, ms, cs => by simp [roundsF]
  | k + 1, sp, u, m, ms, cs => by
    rw [Function.iterate_succ_apply]
    exact (stepS_iter k _ _ _ _ _).trans (by simp only [roundsF, push_append])

/-- **`sumcheckRounds` is `roundsF`**: no round exits. -/
theorem sumcheckRounds_eq (count : Nat) (sp : Sponge) (u m : Array E) :
    sumcheckRounds count sp u m = some (roundsF count sp u m) := by
  unfold sumcheckRounds
  simp only [grind0, Std.Legacy.Range.forIn_eq_forIn_range']
  rw [List.forIn_pure_yield_eq_foldl, foldl_none _ stepS ?hg, List.length_range', Std.Legacy.Range.size, stepS_iter]
  · simp
  · exact fun _ _ => rfl

/-! ## The x86 rounds -/

theorem squeeze_pending (sp : Sponge) : (Id.run (squeeze kf sp)).2.pending.length ≤ sp.pending.length := by
  obtain ⟨st, pd, g⟩ := sp
  cases g with
  | none => exact Nat.zero_le _
  | some c => exact Nat.le_refl _

/-- **`observe` keeps the relation.** -/
theorem obs_rel {f : Fs} {sp : Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4) (x : V) :
    FsRel (obs f x) (observe sp (vE x)) ∧ (observe sp (vE x)).pending.length ≤ 4 :=
  fs_absorb_rel h hl (X86.Pilot.ADModel.lo x) (X86.Pilot.ADModel.hi x) 1

/-- **`sample` keeps the relation**, the challenge `formal/`'s. -/
theorem sample_rel {f : Fs} {sp : Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4) :
    FsRel (sampleV f).1 (sample sp).2 ∧ (sample sp).2.pending.length ≤ 4 ∧ vE (sampleV f).2 = (sample sp).1 := by
  obtain ⟨h1, h2⟩ := fs_sample_rel h
  refine ⟨h1, Nat.le_trans (squeeze_pending sp) hl, ?_⟩
  rw [sampleV, vE_pair]
  exact h2

/-- What `roundsM` and `roundsF` keep related. -/
structure RRel (X : List V × List V × Fs × List V × List V)
    (Y : List (E × E) × List E × Sponge × Array E × Array E) : Prop where
  msgs : X.1.map vE = Y.1.flatMap fun g => [g.1, g.2]
  chs : X.2.1.map vE = Y.2.1
  fs : FsRel X.2.2.1 Y.2.2.1
  pend : Y.2.2.1.pending.length ≤ 4
  u : ARel Y.2.2.2.1 X.2.2.2.1
  m : ARel Y.2.2.2.2 X.2.2.2.2

/-- **The x86 rounds are `formal/`'s**, from related states and tables. -/
theorem rounds_rel : ∀ (k : Nat) {f : Fs} {sp : Sponge} {U M : List V} {u m : Array E},
    FsRel f sp → sp.pending.length ≤ 4 → ARel u U → ARel m M → RRel (roundsM gS k f U M) (roundsF k sp u m)
  | 0, _, _, _, _, _, _, h, hl, hu, hm => ⟨rfl, rfl, h, hl, hu, hm⟩
  | k + 1, f, sp, U, M, u, m, h, hl, hu, hm => by
    have hg := roundMessage_eq hu hm
    obtain ⟨o1, l1⟩ := obs_rel h hl (roundMsg gS U M).1
    obtain ⟨o2, l2⟩ := obs_rel o1 l1 (roundMsg gS U M).2
    obtain ⟨s1, s2, s3⟩ := sample_rel o2 l2
    have hfu := foldTable_eq hu (sampleV (obs (obs f (roundMsg gS U M).1) (roundMsg gS U M).2)).2
    have hfm := foldTable_eq hm (sampleV (obs (obs f (roundMsg gS U M).1) (roundMsg gS U M).2)).2
    rw [s3] at hfu hfm
    have ih := rounds_rel k s1 s2 hfu hfm
    simp only [roundsM, roundsF, hg]
    exact ⟨by rw [List.map_cons, List.map_cons, ih.msgs]; rfl, by rw [List.map_cons, ih.chs, s3],
      ih.fs, ih.pend, ih.u, ih.m⟩

theorem roundsM_m_length : ∀ (k : Nat) (f : Fs) (U M : List V),
    (roundsM gS k f U M).2.2.2.2.length = M.length / 2 ^ k
  | 0, _, _, _ => by simp [roundsM]
  | k + 1, f, U, M => by
    simp only [roundsM]
    rw [roundsM_m_length k, foldT_length, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

end X86Bridge.BatchAD

end
