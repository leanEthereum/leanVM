/-
  LeanVM.Guest.B1.Digest.MonoBodyRef

  `child_claim_list_mono`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.MonoLoop
public import LeanVM.Guest.B1.Digest.MonoLast
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`, from its source

`mbRef W` is `child_claim_list_mono` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`). Its record chain `chain` is a heap buffer (a hint): its first record is
the zero state (`zero_state`), then the walk's slot `region` and entry `entries`; `mid = chain ·
bigs^MONO_REC` and `last = mid · groups^MONO_REC`. The big frames' loop from `1` on `chain`, the
groups' loop from `1` on `mid`, and the last claims (`child_claim_list_mono_last__L{k}`) from `last`;
`bigs` and `groups` are read through (`assert_gpow`). `mbRef_fwd` gives its meaning `MonoBodyM W`,
`mbRef_bwd` back.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nc : ℕ} {W : ListFns}

/-- The names of `child_claim_list_mono`. -/
inductive MbName where
  | e | reg | base | lim | b | g | r | chain | tb | tg | d0 | d1
  deriving DecidableEq

instance : Coded MbName where
  code
    | .e => 0
    | .reg => 1
    | .base => 2
    | .lim => 3
    | .b => 4
    | .g => 5
    | .r => 6
    | .chain => 7
    | .tb => 8
    | .tg => 9
    | .d0 => 10
    | .d1 => 11

/-- `mid = chain · bigs^MONO_REC`. -/
def mbMid : Tm MbName := .mul (.v .chain) ((Tm.v .b).powC monoRec)

/-- `last = mid · groups^MONO_REC`. -/
def mbLast : Tm MbName := .mul mbMid ((Tm.v .g).powC monoRec)

/-- `1`. -/
def mbOne : Tm MbName := .const (word 1 0)

/-- Arm `k` of the dispatch on `rest`: the call of `child_claim_list_mono_last__L{k}`. -/
def mbArm (W : ListFns) (k : ℕ) : List (Cmd MbName) :=
  [.call (W.monoLast.getD k 0) (MonoLastM W.cells k) [mbLast, .v .reg, .v .base, .v .lim] [.v .d0, .v .d1]]

/-- A loop's call from `1` over `n` frames, records from `c`. -/
def mbLoop (f : FnId) (n c : Tm MbName) : Cmd MbName :=
  .ifNz (.add mbOne n) [] [.call f (fun rd => coreProgram.Rel rd f) [mbOne, n, c, .v .base] []]

/-- **`child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`.** -/
def mbRef (W : ListFns) : Func MbName where
  params := [.e, .reg, .base, .lim, .b, .g, .r]
  body := zeroLoads (.v .chain) ++
    [.load (.v .reg) (.v .chain) keccakState, .load (.v .e) (.v .chain) (keccakState + 1),
      mbLoop W.monoLoop0 (.v .b) (.v .chain),
      mbLoop W.monoLoop1 (.v .g) mbMid,
      .match_ (.v .r) ((List.range claimGroup).map (mbArm W)),
      .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0]
  rets := [.v .d0, .v .d1]

/-- **`child_claim_list_mono(entries, region, base, limit_g, bigs, groups, rest)`'s meaning**, its
calls read as `C`: a record chain `chain` whose first record holds the zero state, then `region` and
`entries`; the big frames' loop from `1` on it, the groups' loop from `1` on `mid = chain ·
bigs^MONO_REC`, the last claims from `last = mid · groups^MONO_REC`; `bigs` and `groups` addresses
of the memory. `MonoBodyAt` names the record chain. -/
def MonoBodyAt (W : ListFns) (C : CallRel) (rd : Reader) (chain : E) : List E → List E → Prop
  | [e, reg, base, lim, b, g, r], [d0, d1] => RecAt rd chain zeroRec ∧
      LoadHolds rd chain keccakState reg ∧ LoadHolds rd chain (keccakState + 1) e ∧
      IsInK (1 + b) ∧ (1 + b ≠ 0 → C W.monoLoop0 [1, b, chain, base] []) ∧
      IsInK (1 + g) ∧
      (1 + g ≠ 0 → C W.monoLoop1 [1, g, chain * b ^ monoRec, base] []) ∧
      (∃ k < claimGroup, r = ofK (addressOfIndex k) ∧
        C (W.monoLast.getD k 0) [chain * b ^ monoRec * g ^ monoRec, reg, base, lim] [d0, d1]) ∧
      (∃ t, LoadHolds rd b 0 t) ∧ ∃ t, LoadHolds rd g 0 t
  | _, _ => False

/-- See `MonoBodyAt`. -/
def MonoBodyM (W : ListFns) (C : CallRel) (rd : Reader) (args rets : List E) : Prop :=
  ∃ chain, MonoBodyAt W C rd chain args rets

variable {rd : Reader} {C : CallRel}

theorem mbLast_eval (ρ : MbName → E) :
    mbLast.eval ρ = ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec := by
  rw [mbLast, Tm.eval, mbMid, Tm.eval, Tm.powC_eval ρ _ (by decide), Tm.powC_eval ρ _ (by decide)]; rfl

theorem mbMid_eval (ρ : MbName → E) : mbMid.eval ρ = ρ .chain * ρ .b ^ monoRec := by
  rw [mbMid, Tm.eval, Tm.powC_eval ρ _ (by decide)]; rfl

private theorem one_eval (ρ : MbName → E) : mbOne.eval ρ = 1 := by
  rw [mbOne, Tm.eval, word_one]

private theorem mbLoop_iff (ρ : MbName → E) (f : FnId) (n c : Tm MbName) :
    Cmd.SatC C rd ρ (mbLoop f n c) ↔
      IsInK (1 + n.eval ρ) ∧ (1 + n.eval ρ ≠ 0 → C f [1, n.eval ρ, c.eval ρ, ρ .base] []) := by
  simp only [mbLoop, Cmd.SatC, Cmd.SatListC, and_true, Tm.eval, List.map_cons, List.map_nil, one_eval]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => trivial, h.2⟩⟩

private theorem mbDisp_iff (ρ : MbName → E) :
    Cmd.SatC C rd ρ (.match_ (.v .r) ((List.range claimGroup).map (mbArm W))) ↔
      ∃ k < claimGroup, ρ .r = ofK (addressOfIndex k) ∧
        C (W.monoLast.getD k 0) [ρ .chain * ρ .b ^ monoRec * ρ .g ^ monoRec, ρ .reg, ρ .base, ρ .lim]
          [ρ .d0, ρ .d1] := by
  simp only [Cmd.SatC, Tm.eval, Cmd.satArmsC_iff_exists, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range, mbArm, Cmd.satListC_cons, Cmd.satListC_nil, and_true,
    List.map_cons, List.map_nil, mbLast_eval]
  exact ⟨fun ⟨k, hk, hw, ha⟩ => ⟨k, hk, by simpa using hw, ha⟩,
    fun ⟨k, hk, hw, ha⟩ => ⟨k, hk, by simpa using hw, ha⟩⟩

/-- **`mbRef`'s commands, its calls read as `C`, are `MonoBodyAt`** at the valuation's record chain. -/
theorem mbRef_body_iff (ρ : MbName → E) :
    Cmd.SatListC C rd ρ (mbRef W).body ↔ MonoBodyAt W C rd (ρ .chain)
      [ρ .e, ρ .reg, ρ .base, ρ .lim, ρ .b, ρ .g, ρ .r] [ρ .d0, ρ .d1] ∧
      LoadHolds rd (ρ .b) 0 (ρ .tb) ∧ LoadHolds rd (ρ .g) 0 (ρ .tg) := by
  have hz : Cmd.SatListC C rd ρ (zeroLoads (.v .chain)) ↔ RecAt rd (ρ .chain) zeroRec := by
    rw [Cmd.satListC_iff _ (Cmd.callsOk_of_noCalls _ (by decide +kernel)), zeroLoads_iff]; rfl
  simp only [mbRef, Cmd.satListC_append, hz, Cmd.satListC_cons, Cmd.satListC_nil, and_true, mbLoop_iff,
    mbDisp_iff, mbMid_eval]
  simp only [Cmd.SatC, Tm.eval, MonoBodyAt]
  constructor
  · rintro ⟨hz, hreg, he, ⟨hK0, h0⟩, ⟨hK1, h1⟩, ht, htb, htg⟩
    exact ⟨⟨hz, hreg, he, hK0, h0, hK1, h1, ht, ⟨_, htb⟩, ⟨_, htg⟩⟩, htb, htg⟩
  · rintro ⟨⟨hz, hreg, he, hK0, h0, hK1, h1, ht, -, -⟩, htb, htg⟩
    exact ⟨hz, hreg, he, ⟨hK0, h0⟩, ⟨hK1, h1⟩, ht, htb, htg⟩

/-- **`child_claim_list_mono`'s commands, its calls read as `C`, give its meaning.** -/
theorem mbRef_fwd {ρ : MbName → E} (h : Cmd.SatListC C rd ρ (mbRef W).body) :
    MonoBodyM W C rd ((mbRef W).params.map ρ) ((mbRef W).rets.map (Tm.eval ρ)) :=
  ⟨ρ .chain, ((mbRef_body_iff ρ).mp h).1⟩

/-- **`MonoBodyAt` gives `mbRef`'s commands**, its calls read as `C`, at a valuation naming its
arguments, record chain and returns. -/
theorem mbRef_bwd {chain e reg base lim b g r d0 d1 : E}
    (h : MonoBodyAt W C rd chain [e, reg, base, lim, b, g, r] [d0, d1]) :
    ∃ ρ : MbName → E, (mbRef W).params.map ρ = [e, reg, base, lim, b, g, r] ∧ ρ .chain = chain ∧
      Cmd.SatListC C rd ρ (mbRef W).body ∧ (mbRef W).rets.map (Tm.eval ρ) = [d0, d1] := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨tb, htb⟩, ⟨tg, htg⟩⟩ := id h
  let ρ : MbName → E := fun
    | .e => e | .reg => reg | .base => base | .lim => lim | .b => b | .g => g | .r => r
    | .chain => chain | .tb => tb | .tg => tg | .d0 => d0 | .d1 => d1
  exact ⟨ρ, rfl, rfl, (mbRef_body_iff ρ).mpr ⟨h, htb, htg⟩, rfl⟩

end
end LeanVM.Guest.B1.Digest
