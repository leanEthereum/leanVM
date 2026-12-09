/-
  LeanVM.Guest.B1.Digest.ChildAnyRef

  `child_claim_list_any`'s reference function and its meaning.
-/

module

public import LeanVM.Guest.B1.Digest.CaLoop
public import LeanVM.Guest.B1.Digest.ChildLast
public import LeanVM.Guest.B1.Digest.Interface
import Mathlib.Data.List.GetD

/-!
# `child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`, from its source

`anyRef` is `child_claim_list_any` of `guests/lean_ethereum.py` read line by line
(`LeanVM.Guest.Ref.Lang`): `last_g = limit_g / g`; the record chain `chain`, a heap buffer (a hint);
`mid = chain · bigs^KECCAK_STATE`, `last = mid · groups^KECCAK_STATE`, the marks after the big frames
`base · bigs^CLAIM_BIG` and after the groups `· groups^CLAIM_GROUP`. With `bigs ≠ 1`, the first big
frame (`any_frame`: its claims at hinted indices marked from `base`, hashed fresh, the token in the
record after `chain`), the big frames' loop from `g`, the groups' loop from `1` on `mid`, and the
last claims (`child_claim_list_last__L{k}_L0`) from `last`. With `bigs = 1` and `groups ≠ 1` the
first group frame, the groups' loop from `g`, the last claims. With both `1`, the last claims fresh
(`__L{k}_L1`). Last, `bigs` and `groups` are read through (`assert_gpow`). `anyRef_fwd` gives its
meaning `ChildAnyM`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The names of `child_claim_list_any`. Branch `br`: `0` fresh, `1` after the first group, `2` after
the big frames. -/
inductive AnName where
  | e | reg | base | lim | b | g | r | lastg | chain | tb | tg | d0 | d1
  | res (br j : ℕ)
  | off (br j : ℕ) | ry (br j : ℕ) | rt1 (br j : ℕ) | rt2 (br j : ℕ)
  | cell (br i : ℕ) | run (br j : ℕ) | out (br j : ℕ)
  deriving DecidableEq

instance : Coded AnName where
  code
    | .e => 0
    | .reg => 1
    | .base => 2
    | .lim => 3
    | .b => 4
    | .g => 5
    | .r => 6
    | .lastg => 7
    | .chain => 8
    | .tb => 9
    | .tg => 10
    | .d0 => 11
    | .d1 => 12
    | .res br j => 32 * j + 13 + br
    | .off br j => 32 * j + 16 + br
    | .ry br j => 32 * j + 19 + br
    | .rt1 br j => 32 * j + 22 + br
    | .rt2 br j => 32 * j + 25 + br
    | .cell br i => 32 * i + 28 + br
    | .run br j => 32 * j + 31 + br
    | .out br j => 32 * j + 34 + br

/-- `mid = chain · bigs^KECCAK_STATE`. -/
def anMid : Tm AnName := .mul (.v .chain) ((Tm.v .b).powC keccakState)

/-- The marks after the big frames, `base · bigs^CLAIM_BIG`. -/
def anMidB : Tm AnName := .mul (.v .base) ((Tm.v .b).powC claimBig)

/-- `last = mid · groups^KECCAK_STATE`. -/
def anLast : Tm AnName := .mul anMid ((Tm.v .g).powC keccakState)

/-- The marks after the groups, `mid_base · groups^CLAIM_GROUP`. -/
def anLastB : Tm AnName := .mul anMidB ((Tm.v .g).powC claimGroup)

/-- `1`, `g`. -/
def anOne : Tm AnName := .const (word 1 0)
/-- See `anOne`. -/
def anGen : Tm AnName := .const (word 2 0)

/-- `base · g^j`, claim `j`'s mark in a first frame, as the source forms it. -/
def anMark : ℕ → Tm AnName
  | 0 => .v .base
  | j + 1 => .mul (anMark j) (.const (word 2 0))

/-- Claim `j` of a first frame (branch `br`): its offset range checked, its coverage slot marked,
its cells read at `entries · (off j)^CLAIM_CELLS`. -/
def anClaim (br j : ℕ) : List (Cmd AnName) :=
  [.range (.v (.off br j)) (.v (.ry br j)) (.v (.rt1 br j)) (.v (.rt2 br j)) (.v .lastg),
    .load (anMark j) (.mul (.v .reg) (.v (.off br j))) 0] ++
    unroll 0 claimCells fun c =>
      [.load (.v (.cell br (claimCells * j + c))) (.mul (.v .e) ((Tm.v (.off br j)).powC claimCells)) c]

/-- A first frame's `n` claim cells. -/
def anMsg (br n : ℕ) : List (Tm AnName) := (List.range n).map fun i => .v (.cell br i)

/-- **A first frame** (`any_frame(entries, region, base, last_g, blk, G, chain · g^KECCAK_STATE,
chain, 1)`): `G` claims, their `nb` whole blocks hashed fresh, the token stored in the record after
`chain`. -/
def anFrame (br G nb : ℕ) : List (Cmd AnName) :=
  unroll 0 G (anClaim br) ++
    chainC none (fun j => .v (.run br j)) (anMsg br (claimCells * G)) nb false
      [.v (.out br 0), .v (.out br 1), .v (.out br 2)] ++
    [.load (.v (.out br 2)) (.v .chain) (keccakState + fsToken)]

/-- Arm `k` of dispatch `br` at `fresh = f`: the call of `child_claim_list_last__L{k}_L{f}`. -/
def anArm (br f k : ℕ) : List (Cmd AnName) :=
  [.call (cclNames.getD (17 * f + k) 0) (ChildLastM k f) [anLast, .v .e, .v .reg, anLastB, .v .lastg]
    [.v (.res br 0), .v (.res br 1)]]

/-- Dispatch `br` on `rest`, its digest returned. -/
def anDisp (br f : ℕ) : List (Cmd AnName) :=
  [.match_ (.v .r) ((List.range claimGroup).map (anArm br f)), .eq (.v .d0) (.v (.res br 0)),
    .eq (.v .d1) (.v (.res br 1))]

/-- A loop's call from `x` over `n` records from `c`, marks from `mk`. -/
def anLoop (f : FnId) (x n c mk : Tm AnName) : Cmd AnName :=
  .ifNz (.add x n) [] [.call f (fun rd => coreProgram.Rel rd f) [x, n, c, .v .e, .v .reg, mk, .v .lastg] []]

/-- **`child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`.** -/
def anyRef : Func AnName where
  params := [.e, .reg, .base, .lim, .b, .g, .r]
  body := [.eq (.v .lim) (.mul (.v .lastg) anGen),
    .ifNz (.add (.v .b) anOne)
      [.ifNz (.add (.v .g) anOne) (anDisp 0 1)
        (anFrame 1 claimGroup 4 ++
          [anLoop fn_idx% «child_claim_list_any_loop0» anGen (.v .g) (.v .chain) (.v .base)] ++ anDisp 1 0)]
      (anFrame 2 claimBig 32 ++
        [anLoop fn_idx% «child_claim_list_any_loop1» anGen (.v .b) (.v .chain) (.v .base),
          anLoop fn_idx% «child_claim_list_any_loop2» anOne (.v .g) anMid anMidB] ++ anDisp 2 0),
    .load (.v .tb) (.v .b) 0, .load (.v .tg) (.v .g) 0]
  rets := [.v .d0, .v .d1]

/-- **A first frame of the walk by hinted indices**: `G` claims at offsets `offs` (`ChildClaimAt`,
marks from `base`), their cells hashed fresh in `nb` whole blocks, the token they end on in the
record after `chain`. -/
def AnyFirstM (G nb : ℕ) (rd : Reader) (chain ent reg base lastg : E) : Prop :=
  ∃ offs cells : List E, offs.length = G ∧ cells.length = claimCells * G ∧
    (∀ j < G, ChildClaimAt rd ent reg base lastg j (offs.getD j 0) cells) ∧
    ∃ o0 o1 t, ChainR rd none cells nb false [o0, o1, t] ∧ LoadHolds rd chain (keccakState + fsToken) t

/-- A loop's call with the claims of `entries`, `region`, `last_g`: unless `x + n = 0`, its relation. -/
def AnyCallM (rd : Reader) (f : FnId) (x n c ent reg mk lastg : E) : Prop :=
  IsInK (x + n) ∧ (x + n ≠ 0 → coreProgram.Rel rd f [x, n, c, ent, reg, mk, lastg] [])

/-- The last claims at `fresh = f`: `rest = g^k`, `k < CLAIM_GROUP`, and `ChildLastM k f`. -/
def AnyTailM (f : ℕ) (rd : Reader) (last ent reg mk lastg r d0 d1 : E) : Prop :=
  ∃ k < claimGroup, r = ofK (addressOfIndex k) ∧ ChildLastM k f rd [last, ent, reg, mk, lastg] [d0, d1]

/-- **`child_claim_list_any(entries, region, base, limit_g, bigs, groups, rest)`'s meaning**:
`limit_g = last_g · g`; a record chain `chain`; at `bigs ≠ 1` the first big frame, the big frames'
loop from `g` and the groups' loop from `1` on `mid` marking from `base · bigs^CLAIM_BIG`, the last
claims from `last`; at `bigs = 1`, `groups ≠ 1`, the first group frame, the groups' loop from `g`, the
last claims; at both `1` the last claims fresh; `bigs` and `groups` addresses of the memory. -/
def ChildAnyM (rd : Reader) : List E → List E → Prop
  | [e, reg, base, lim, b, g, r], [d0, d1] => ∃ lastg chain, lim = lastg * gen ∧ IsInK (b + 1) ∧
      (b + 1 = 0 → IsInK (g + 1) ∧
        (g + 1 = 0 → AnyTailM 1 rd (chain * b ^ keccakState * g ^ keccakState) e reg
          (base * b ^ claimBig * g ^ claimGroup) lastg r d0 d1) ∧
        (g + 1 ≠ 0 → AnyFirstM claimGroup 4 rd chain e reg base lastg ∧
          AnyCallM rd fn_idx% «child_claim_list_any_loop0» gen g chain e reg base lastg ∧
          AnyTailM 0 rd (chain * b ^ keccakState * g ^ keccakState) e reg
            (base * b ^ claimBig * g ^ claimGroup) lastg r d0 d1)) ∧
      (b + 1 ≠ 0 → AnyFirstM claimBig 32 rd chain e reg base lastg ∧
        AnyCallM rd fn_idx% «child_claim_list_any_loop1» gen b chain e reg base lastg ∧
        AnyCallM rd fn_idx% «child_claim_list_any_loop2» 1 g (chain * b ^ keccakState) e reg
          (base * b ^ claimBig) lastg ∧
        AnyTailM 0 rd (chain * b ^ keccakState * g ^ keccakState) e reg
          (base * b ^ claimBig * g ^ claimGroup) lastg r d0 d1) ∧
      (∃ t, LoadHolds rd b 0 t) ∧ ∃ t, LoadHolds rd g 0 t
  | _, _ => False

variable {rd : Reader}

private theorem pw (ρ : AnName → E) (x : AnName) (k : ℕ) (hk : 1 ≤ k) :
    ((Tm.v x).powC k).eval ρ = ρ x ^ k := Tm.powC_eval ρ _ hk

private theorem evals (ρ : AnName → E) :
    anMid.eval ρ = ρ .chain * ρ .b ^ keccakState ∧ anMidB.eval ρ = ρ .base * ρ .b ^ claimBig ∧
      anLast.eval ρ = ρ .chain * ρ .b ^ keccakState * ρ .g ^ keccakState ∧
      anLastB.eval ρ = ρ .base * ρ .b ^ claimBig * ρ .g ^ claimGroup ∧
      anOne.eval ρ = 1 ∧ anGen.eval ρ = gen := by
  refine ⟨?_, ?_, ?_, ?_, word_one, word_gen⟩
  · rw [anMid, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [anMidB, Tm.eval, pw ρ .b _ (by decide)]; rfl
  · rw [anLast, Tm.eval, anMid, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl
  · rw [anLastB, Tm.eval, anMidB, Tm.eval, pw ρ .b _ (by decide), pw ρ .g _ (by decide)]; rfl

private theorem anMark_eval (ρ : AnName → E) (j : ℕ) : (anMark j).eval ρ = ρ .base * gen ^ j := by
  induction j with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ j ih => rw [anMark, Tm.eval, ih, pow_succ, mul_assoc, ← word_gen]; rfl

private theorem anMsg_eval (ρ : AnName → E) (br n : ℕ) :
    (anMsg br n).map (Tm.eval ρ) = (List.range n).map fun i => ρ (.cell br i) := by
  simp [anMsg, Tm.eval]

/-- A first frame calls no function. -/
theorem anFrame_callsOk {C : CallRel} (br G nb : ℕ) : Cmd.CallsOk C rd (anFrame br G nb) := by
  simp only [anFrame, chainC, Cmd.callsOk_append, Cmd.callsOk_unroll]
  refine ⟨⟨fun j _ _ => ?_, fun _ _ _ => ⟨trivial, trivial⟩⟩, trivial, trivial⟩
  simp only [anClaim, Cmd.callsOk_append, Cmd.callsOk_unroll]
  exact ⟨⟨trivial, trivial, trivial⟩, fun _ _ _ => ⟨trivial, trivial⟩⟩

/-- **A first frame's commands give its meaning.** -/
theorem anFrame_fwd {ρ : AnName → E} {br G nb : ℕ} (h : Cmd.SatList rd ρ (anFrame br G nb)) :
    AnyFirstM G nb rd (ρ .chain) (ρ .e) (ρ .reg) (ρ .base) (ρ .lastg) := by
  rw [anFrame, Cmd.satList_append, Cmd.satList_append, Cmd.satList_unroll] at h
  obtain ⟨⟨hcl, hch⟩, hs⟩ := h
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at hs
  refine ⟨(List.range G).map fun j => ρ (.off br j),
    (List.range (claimCells * G)).map fun i => ρ (.cell br i), by simp, by simp, fun j hj => ?_,
    ρ (.out br 0), ρ (.out br 1), ρ (.out br 2), ?_, hs⟩
  · have h := hcl j (Nat.zero_le j) hj
    rw [anClaim, List.cons_append, List.cons_append, List.nil_append, Cmd.satList_cons,
      Cmd.satList_cons, Cmd.satList_unroll] at h
    simp only [Cmd.Sat, Tm.eval, anMark_eval, Tm.powC_eval ρ _ (show 1 ≤ claimCells by decide),
      Cmd.satList_cons, Cmd.satList_nil, and_true] at h
    obtain ⟨hr, hm, hc⟩ := h
    have ho : ((List.range G).map fun j => ρ (.off br j)).getD j 0 = ρ (.off br j) := by
      simp [List.getD_eq_getElem?_getD, hj]
    rw [ho]
    refine ⟨⟨ρ (.ry br j), ρ (.rt1 br j), ρ (.rt2 br j), hr⟩, hm, fun c hc4 => ?_⟩
    have hlt : claimCells * j + c < claimCells * G := by
      have : claimCells * (j + 1) ≤ claimCells * G := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at this; omega
    simpa [List.getD_eq_getElem?_getD, hlt] using hc c (Nat.zero_le c) hc4
  · have := chainC_chainR hch
    rwa [anMsg_eval] at this

private theorem anDisp_fwd {ρ : AnName → E} {br f : ℕ} (h : Cmd.SatList rd ρ (anDisp br f)) :
    AnyTailM f rd (anLast.eval ρ) (ρ .e) (ρ .reg) (anLastB.eval ρ) (ρ .lastg) (ρ .r) (ρ .d0)
      (ρ .d1) := by
  simp only [anDisp, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval,
    Cmd.satArms_iff] at h
  obtain ⟨⟨i, hi, hw, ha⟩, h0, h1⟩ := h
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, anArm, Cmd.satList_cons, Cmd.satList_nil,
    and_true, Cmd.Sat, List.map, Tm.eval] at ha
  rw [h0, h1]
  exact ⟨i, hi, by simpa using hw, ha⟩

private theorem anLoop_fwd {ρ : AnName → E} {f : FnId} {x n c mk : Tm AnName}
    (h : Cmd.SatList rd ρ [anLoop f x n c mk]) :
    AnyCallM rd f (x.eval ρ) (n.eval ρ) (c.eval ρ) (ρ .e) (ρ .reg) (mk.eval ρ) (ρ .lastg) := by
  simp only [anLoop, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval, List.map_cons,
    List.map_nil] at h
  exact ⟨h.1, h.2.2⟩

/-- **`anyRef`'s relation gives its meaning.** -/
theorem anyRef_fwd {args rets : List E} (h : anyRef.Sem rd args rets) : ChildAnyM rd args rets := by
  obtain ⟨ρ, rfl, hb, rfl⟩ := h
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := evals ρ
  simp only [anyRef, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at hb
  obtain ⟨hlim, ⟨hKb, hb1, hbn⟩, htb, htg⟩ := hb
  refine ⟨ρ .lastg, ρ .chain, by rw [hlim, ← e6], hKb, fun hb0 => ?_, fun hb0 => ?_, ⟨_, htb⟩,
    ⟨_, htg⟩⟩
  · obtain ⟨hKg, hg1, hgn⟩ := hb1 hb0
    refine ⟨hKg, fun hg0 => ?_, fun hg0 => ?_⟩
    · have := anDisp_fwd (hg1 hg0)
      rwa [e3, e4] at this
    · have h := hgn hg0
      rw [Cmd.satList_append, Cmd.satList_append] at h
      obtain ⟨⟨hf, hl⟩, ht⟩ := h
      have hl' := anLoop_fwd hl
      have ht' := anDisp_fwd ht
      rw [e6] at hl'
      rw [e3, e4] at ht'
      exact ⟨anFrame_fwd hf, hl', ht'⟩
  · have h := hbn hb0
    rw [Cmd.satList_append, Cmd.satList_append] at h
    obtain ⟨⟨hf, hl⟩, ht⟩ := h
    rw [show ∀ a b : Cmd AnName, [a, b] = [a] ++ [b] from fun _ _ => rfl, Cmd.satList_append] at hl
    have hl1 := anLoop_fwd hl.1
    have hl2 := anLoop_fwd hl.2
    have ht' := anDisp_fwd ht
    rw [e6] at hl1
    rw [e5, e1, e2] at hl2
    rw [e3, e4] at ht'
    exact ⟨anFrame_fwd hf, hl1, hl2, ht'⟩

end
end LeanVM.Guest.B1.Digest
