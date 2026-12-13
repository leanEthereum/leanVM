module

import Zkvm.Cost.Price.Extractor.LinkKeys
public import Zkvm.Cost.Extractor.CompiledEntry
public import Zkvm.Cost.Price.Extractor.AsmSponge
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
import Zkvm.Cost.Price.Extractor.LinkAsmBytes
import Zkvm.Cost.Price.Extractor.LinkAsmRead
public import Zkvm.Cost.Price.Extractor.LinkKit

/-!
# Compiled prices within the models: the sponge, the bytecode's words, Keccak-256's parts

The compiled prices of `AgreementSet/Fast/Sponge.lean` within the models of `AsmSponge.lean`, on a
dictionary whose forward table holds packed states (`FwdOK`) and a sponge the replay reaches
(`SpOK`):

* the keys: `tagKey` within `gTagKey`, `packLanes` within `gPack`, `unpackState` within
  `gUnpack`, a forward lookup `fwdD` within `gFwd` (`22000`);
* the duplex `48700` (`duplexM = 64729`), and `absorbD`, `squeezeD`, `absorbNonceD`, which the
  partial replay calls (`LinkAsmUpTo.lean`);
* **`skelReplayD_roots`**, `skelReplayD_spOK`: a replay appends its skeleton's commitments' shapes
  (`commitShapes`) and keeps the sponge reachable;
* **`bytecodeWordsF_price_le`**: within `bytecodeWordsM_le`'s bound;
* Keccak-256's parts the hash on its own table reads (`LinkAsmHash.lean`): `blockLanes`,
  `blockInput`, `padBlock`, `seedInput`, the seed's bytes' loops.
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Extractor
open Cost.Ram.Lang
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine
open Cost.Machine (limbs)
open LeanVM.Extraction.AgreementSet.Direct LeanVM.Semantics _root_.LeanVM.Parameters
  _root_.LeanVM.Protocol Cost.Ram.Auto.LeanVM.Protocol Common Common.Parameters Cost.Ram.Auto.Common
open _root_.LeanVM.Protocol.Compile _root_.Iop _root_.LeanVM.Protocol.Verifier
  Cost.Ram.Auto.LeanVM.Protocol.Verifier _root_.LeanVM.Protocol.EndToEnd.Sound
  Cost.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound Common.Transcript Cost.Ram.Auto.Common.Transcript

@[expose] public section

/-! ## Generic -/

theorem flatten_map_length_le {α β : Type} (f : α → List β) {k : ℕ}
    (h : ∀ x, (f x).length ≤ k) : ∀ l : List α, (l.map f).flatten.length ≤ k * l.length
  | [] => by simp
  | x :: l => by
    have := flatten_map_length_le f h l
    have := h x
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    rw [Nat.mul_succ]
    omega

theorem optCases_le {α : Type} {o : Option α} {f : α → ℕ} {c : ℕ} (h : ∀ v, f v ≤ c) :
    Option.casesOn (motive := fun _ ↦ ℕ) o 0 f ≤ c := by
  cases o
  · exact Nat.zero_le _
  · exact h _

/-- The constants this file reads, beyond `kit_atoms`. -/
theorem sponge_atoms : Cost.Ram.Price.closure 0 = 20 ∧ Cost.Ram.Price.closure 1 = 32 ∧ Cost.Ram.Price.closure 2 = 44 ∧ Cost.Ram.Price.closure 3 = 56 ∧
    arrToList 25 = 829 ∧ fetch = 6 ∧ put = 6 ∧ arrOfList 25 = 659 ∧ Cost.Ram.Price.field = 18 ∧ arrGet = 41 ∧
    dget = 103 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ arrOfList 4 = 134 ∧ loop 4 0 = 2005 ∧ loop 0 0 = 249 ∧
    nth 15 = 7273 ∧ loop 64 0 = 28345 ∧ call 4 = 69 ∧ capture 0 = 0 ∧ capture 1 = 17 ∧
    capture 2 = 34 ∧ capture 3 = 51 ∧ gTagKey = 256 ∧ gPack = 8192 ∧ gUnpack = 32768 ∧
    gFwd = 32768 := by
  and_intros <;> rfl

/-! ## Keys -/

/-- `tagKey t k` on a tag and a packed state. -/
theorem sponge_tagKey_price_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * 25)) :
    Cost.Ram.Auto.Cost.Ram.tagKey.c0.price t k ≤ gTagKey := by
  have h1 : k <<< 8 < 2 ^ (64 * 26) := shl_lt hk (by norm_num)
  have h2 : (k <<< 8) ^^^ t < 2 ^ (64 * 26) :=
    xor_lt_pow h1 (lt_pow (show t < 2 ^ 8 by omega) (by norm_num))
  have h3 : (k <<< 8) &&& t < 2 ^ (64 * 26) := lt_of_le_of_lt Nat.and_le_left h1
  have := limbs_le (by decide) h1
  have := limbs_le (by decide) h2
  have := limbs_le (by decide) h3
  have := limbs_le (by decide) (xor_lt_pow h2 h3)
  have := limbs_le (m := 26) (by decide) (lt_pow hk (by norm_num))
  have := limbs_le (m := 1) (by decide) (lt_pow (show t < 2 ^ 8 by omega)
    (by norm_num))
  have : limbs 8 = 1 := limbs_eq_one (by decide)
  rw [Cost.Ram.Auto.Cost.Ram.tagKey.c0.price_eq]
  simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, body, leaf, A,
    gTagKey]
  omega

/-- `unpackState n`, `n` a packed state. -/
theorem unpackState_price_le {n : ℕ} (hn : n < 2 ^ (64 * 25)) :
    unpackState.c0.price n ≤ 14097 := by
  have hl (i : Fin 25) : laneOf.c0.price n i ≤ 133 := by
    have h1 : n >>> (64 * (i : ℕ)) < 2 ^ (64 * 25) := lt_of_le_of_lt (Nat.shiftRight_le _ _) hn
    have := limbs_le (by omega) h1
    have := limbs_le (by omega)
      (lt_of_le_of_lt (Nat.and_le_left (m := 18446744073709551615)) h1)
    have := limbs_le (m := 25) (by omega) hn
    have := limbs_le (m := 1) (by omega) (show 64 * (i : ℕ) < 2 ^ 64 by omega)
    have : limbs 18446744073709551615 = 1 := limbs_eq_one (by decide)
    have := op_le_word (o := .multiply) (a := 64) (b := i) (by omega) (by omega)
    have e1 : op .shiftRight n (64 * (i : ℕ)) ≤ 43 := by
      simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
    have e2 : op .bitwiseAnd (n >>> (64 * (i : ℕ))) 18446744073709551615 ≤ 43 := by
      simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
    rw [laneOf.c0.price_eq]
    kit_omega [sponge_atoms]
  have := ofFnFrom_zero_le (fun i : Fin 25 ↦ laneOf n i)
    (fun i ↦ unpackState.c0.lam0.price n i + capture 1) (c := 84) (by norm_num) fun i ↦ by
      rw [unpackState.c0.lam0.price_eq]; have := hl i; kit_omega [sponge_atoms]
  rw [unpackState.c0.price_eq, length_ofFnFrom]
  simp only [loop] at this
  kit_omega [sponge_atoms]

/-- The table `tagFwd` holds packed states plus one, or nothing. -/
def FwdOK (d : Dict) : Prop := ∀ k, d.get (tagKey tagFwd k) ≤ 2 ^ (64 * 25)

theorem tagKey_succ_le {t k a : ℕ} (ht : t < 256) (hk : k < 2 ^ a) :
    tagKey t k + 1 ≤ 2 ^ (a + 8) := by
  rw [tagKey_eq ht]
  calc k * 256 + t + 1 ≤ (k + 1) * 256 := by omega
    _ ≤ 2 ^ a * 2 ^ 8 := Nat.mul_le_mul_right _ hk
    _ = 2 ^ (a + 8) := (pow_add _ _ _).symm

/-- **`fwdD d x`**: the state packed, its key, the entry read, the answer unpacked. -/
theorem fwdD_price_le {d : Dict} (hd : FwdOK d) (x : KeccakState) :
    fwdD.c0.price d x ≤ 22000 := by
  have hx := packState_lt x
  have hp := packLanes_price_le x.toList (by simp)
  have ht := sponge_tagKey_price_le (t := tagFwd) (by decide) hx
  have hg := dictGet_le (k := tagKey tagFwd (packState x))
    (lt_pow_of_le (tagKey_succ_le (by decide) hx) (by norm_num [keyLimbs]))
  have hv : d.get (tagKey tagFwd (packState x)) < 2 ^ (64 * 26) :=
    lt_pow_of_le (hd (packState x)) (by norm_num)
  have l1 := limbs_le (by omega) hv
  have l2 := limbs_le (by omega) (lt_of_le_of_lt (Nat.sub_le _ 1) hv)
  have l3 := limbs_le (m := 26) (by omega)
    (show d.get (tagKey tagFwd (packState x)) ^^^ 0 < _ by rw [Nat.xor_zero]; exact hv)
  have : limbs 0 = 1 := limbs_eq_one (by decide)
  have : limbs 1 = 1 := limbs_eq_one (by decide)
  have e1 : op .equal (d.get (tagKey tagFwd (packState x))) 0 ≤ 47 := by
    simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
  have e2 : op .truncatedSubtract (d.get (tagKey tagFwd (packState x))) 1 ≤ 44 := by
    simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval, fetch, put, A]; omega
  rw [fwdD.c0.price_eq]
  simp only [Vector.length_toList] at hp
  split_ifs with h0
  · kit_omega [sponge_atoms]
  · have := unpackState_price_le (n := d.get (tagKey tagFwd (packState x)) - 1) (by
      have := hd (packState x); omega)
    kit_omega [sponge_atoms]

/-! ## The duplex -/

/-- A sponge the replay reaches: at most `rateScalars` pending scalars, their tags words. -/
def SpOK (sp : Sponge) : Prop := sp.pending.length ≤ 4 ∧ ∀ p ∈ sp.pending, p.2 < 2 ^ 64

/-- `f` mapped then flattened, `f` of at most `k` values, each within `c` and a closure. -/
theorem mapFlatten_le {α β : Type} (f : α → List β) (pf : α → ℕ) {c k : ℕ} (l : List α)
    (hk : ∀ x, (f x).length ≤ k) (hc : ∀ x ∈ l, pf x ≤ c + capture cap) :
    List.map.c0.price f pf l + List.flatten.c0.price (l.map f) ≤
      loop l.length c + loop (k * l.length) 0 + loop l.length stop := by
  have := map_le f pf l hc
  have hf := flatten_le (l.map f)
  have := loop_mono (c := 0) (flatten_map_length_le f hk l) le_rfl
  rw [List.length_map] at hf
  omega

/-- `pendingLanes`'s shape: a map of four lanes a scalar, flattened. -/
theorem pendingLanes_shape {f : E × ℕ → List UInt64} {pf : E × ℕ → ℕ} {pending : List (E × ℕ)}
    (hl : pending.length ≤ 4) (hk : ∀ x, (f x).length ≤ 4)
    (hc : ∀ x ∈ pending, pf x ≤ 148 + capture cap) :
    Cost.Ram.Price.closure 0 + List.map.c0.price f pf pending + call 2 + List.flatten.c0.price
      (pending.map f) + call 1 + body ≤ 12994 := by
  have h := mapFlatten_le f pf pending hk hc
  have h1 := loop_mono (c := 148) hl le_rfl
  have h2 := loop_mono (c := 0) (show 4 * pending.length ≤ 16 by omega) le_rfl
  have h3 := loop_mono (c := stop) hl le_rfl
  simp only [loop] at h h1 h2 h3
  kit_omega [sponge_atoms]

/-- `pendingLanes`: four lanes a scalar. -/
theorem pendingLanes_price_le {pending : List (E × ℕ)} (hl : pending.length ≤ 4)
    (ht : ∀ p ∈ pending, p.2 < 2 ^ 64) : pendingLanes.c0.price pending ≤ 12994 := by
  rw [pendingLanes.c0.price_eq]
  exact pendingLanes_shape hl (fun x ↦ by cases x; simp) fun x hx ↦ by
    obtain ⟨a, b⟩ := x
    have := op_le_word (o := .bitwiseAnd) (ht _ hx) (show 18446744073709551615 < 2 ^ 64 by
      norm_num)
    rw [pendingLanes.c0.lam0.price_eq]
    dsimp only at this ⊢
    kit_omega [sponge_atoms]

theorem pendingLanes_length (l : List (E × ℕ)) : (pendingLanes l).length = 4 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, t⟩ := p
    simp only [pendingLanes, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

/-- `duplexInputD sp`: the waiting scalars' lanes once, then per lane an entry or the state's. -/
theorem duplexInputD_price_le {sp : Sponge} (h : SpOK sp) : duplexInputD.c0.price sp ≤ 26400 := by
  have := pendingLanes_price_le h.1 h.2
  have := pendingLanes_length sp.pending
  have := h.1
  rw [duplexInputD.c0.price_eq, length_ofFnFrom]
  calc _ ≤ Cost.Ram.Price.field + 12994 + call 1 + arrOfList (pendingLanes sp.pending).length + Cost.Ram.Price.closure 2 +
        loop 25 33 + call 3 + arrOfList 25 + letIn + body := by
        gcongr
        refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
        have := op_lt_le_word (a := i) (show 16 < 2 ^ 64 by norm_num)
        rw [duplexInputD.c0.lam0.price_eq]
        split_ifs <;> kit_omega [sponge_atoms]
    _ ≤ 26400 := by simp only [loop, arrOfList, A] at *; kit_omega [sponge_atoms]

/-- `duplexD d sp`: the input, the lookup. -/
theorem duplexD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) :
    duplexD.c0.price d sp ≤ 48700 := by
  have := duplexInputD_price_le h
  have := fwdD_price_le hd (duplexInputD sp)
  rw [duplexD.c0.price_eq]
  rcases fwdD d (duplexInputD sp) with _ | v <;> dsimp only <;> kit_omega [sponge_atoms]

theorem duplexD_some {d : Dict} {sp v : Sponge} (h : duplexD d sp = some v) :
    v.pending = [] ∧ v.ground = sp.ground := by
  unfold duplexD at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem spOK_of_duplexD {d : Dict} {sp v : Sponge} (h : duplexD d sp = some v) : SpOK v := by
  have := (duplexD_some h).1
  exact ⟨by simp [this], by simp [this]⟩

/-- `absorbD d sp x tag`: a duplex if the pending list is full, the scalar appended. -/
theorem absorbD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) (x : E)
    (tag : ℕ) : absorbD.c0.price d sp x tag ≤ 51500 := by
  have h1 := (length_le sp.pending (by have := h.1; omega)).trans (loop_mono h.1 le_rfl)
  have h2 := (append_le [(x, tag)] sp.pending).trans (loop_mono h.1 le_rfl)
  have h3 := op_le_word (o := .equal) (a := sp.pending.length) (b := rateScalars)
    (by have := h.1; omega) (by decide)
  have h4 := duplexD_price_le hd h
  rw [absorbD.c0.price_eq]
  split_ifs
  · rcases hv : duplexD d sp with _ | v
    · dsimp only; kit_omega [sponge_atoms]
    · have := append_le [(x, tag)] v.pending
      rw [(duplexD_some hv).1, List.length_nil] at this
      dsimp only
      rw [(duplexD_some hv).1]
      kit_omega [sponge_atoms]
  · kit_omega [sponge_atoms]

theorem spOK_of_absorbD {d : Dict} {sp v : Sponge} {x : E} {tag : ℕ} (h : SpOK sp)
    (ht : tag < 2 ^ 64) (hv : absorbD d sp x tag = some v) : SpOK v := by
  unfold absorbD at hv
  split_ifs at hv with hl
  · rcases hw : duplexD d sp with _ | w
    · rw [hw] at hv; cases hv
    · rw [hw] at hv
      cases hv
      have := (duplexD_some hw).1
      refine ⟨by simp [this], fun p hp ↦ ?_⟩
      simp only [this, List.nil_append, List.mem_singleton] at hp
      subst hp
      exact ht
  · cases hv
    have := h.1
    simp only [rateScalars] at hl
    refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun p hp ↦ ?_⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.2 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact ht

/-- `squeezeD d sp`: the ground challenge, or a duplex. -/
theorem squeezeD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) :
    squeezeD.c0.price d sp ≤ 49100 := by
  have := duplexD_price_le hd h
  rw [squeezeD.c0.price_eq]
  rcases sp.ground with _ | g
  · rcases duplexD d sp with _ | v <;> dsimp only <;> kit_omega [sponge_atoms]
  · dsimp only; kit_omega [sponge_atoms]

theorem spOK_of_squeezeD {d : Dict} {sp : Sponge} {c : E × Sponge} (h : SpOK sp)
    (hc : squeezeD d sp = some c) : SpOK c.2 := by
  unfold squeezeD at hc
  split at hc
  · cases hc; exact h
  · split at hc
    · cases hc; exact spOK_of_duplexD ‹_›
    · cases hc

/-- `absorbNonceD d sp n`: an absorption, a duplex. -/
theorem absorbNonceD_price_le {d : Dict} (hd : FwdOK d) {sp : Sponge} (h : SpOK sp) (n : E) :
    absorbNonceD.c0.price d sp n ≤ 100900 := by
  have := absorbD_price_le hd h n dsPowNonce
  rw [absorbNonceD.c0.price_eq]
  rcases hv : absorbD d sp n dsPowNonce with _ | v
  · dsimp only; kit_omega [sponge_atoms]
  · have := duplexD_price_le hd (spOK_of_absorbD h (by decide) hv)
    dsimp only
    rcases duplexD d v with _ | w <;> dsimp only <;> kit_omega [sponge_atoms]

theorem spOK_of_absorbNonceD {d : Dict} {sp : Sponge} {n : E} {c : UInt64 × Sponge}
    (hc : absorbNonceD d sp n = some c) : SpOK c.2 := by
  unfold absorbNonceD at hc
  split at hc
  · split at hc
    · cases hc
      have := (duplexD_some ‹_›).1
      exact ⟨by simp [this], by simp [this]⟩
    · cases hc
  · cases hc

/-! ## The skeleton's replay -/

theorem digestFromHalves_price_le (h : E × E) :
    KeccakHash.digestFromHalves.c0.price h ≤ 451 := by
  rw [KeccakHash.digestFromHalves.c0.price_eq]; kit_omega [sponge_atoms]

/-- The roots a replay's price reads: at most `64` high, rows of at most `64` words. -/
def RootsSmall (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ roots, x.2.1 ≤ 64 ∧ x.2.2.2 ≤ 64

/-- **A replay keeps the sponge reachable.** -/
theorem skelReplayD_spOK {d : Dict} : ∀ (sk : List EndToEnd.Sound.Op) (cs : List E) (s : ReplayState)
    (r : List EvP × ReplayState), skelReplayD d sk cs s = some r → SpOK s.sponge →
      SpOK r.2.sponge
  | [], _, s, r, h, h0 => by
    simp only [skelReplayD, Option.some.injEq] at h
    subst h
    exact h0
  | op :: sk, cs, ⟨sp, proof, roots⟩, r, h, h0 => by
    cases op with
    | read =>
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · simp [skelReplayD, ht] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbD d sp x dsObserve with _ | v
        · simp [skelReplayD, ht, hg, hv] at h
        · simp only [skelReplayD, ht, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          exact skelReplayD_spOK sk _ _ r' h' (spOK_of_absorbD h0 (by decide) hv)
      · simp [skelReplayD, ht, hg] at h
    | sample =>
      simp only [skelReplayD] at h
      rcases hv : squeezeD d sp with _ | c
      · simp [hv] at h
      · simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        exact skelReplayD_spOK sk _ _ r' h' (spOK_of_squeezeD h0 hv)
    | grind b =>
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · simp [skelReplayD, ht] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbNonceD d sp x with _ | c
        · simp [skelReplayD, ht, hg, hv] at h
        · simp only [skelReplayD, ht, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          exact skelReplayD_spOK sk _ _ r' h' (spOK_of_absorbNonceD hv)
      · simp [skelReplayD, ht, hg] at h
    | commit ht w row =>
      rcases ht0 : takeScalar proof with _ | ⟨x0, rest0⟩
      · simp [skelReplayD, ht0] at h
      rcases hg : sp.ground with _ | g
      · rcases ht1 : takeScalar rest0 with _ | ⟨x1, rest⟩
        · simp [skelReplayD, ht0, hg, ht1] at h
        rcases hv : absorbD d sp x0 dsObserve with _ | v
        · simp [skelReplayD, ht0, hg, ht1, hv] at h
        rcases hu : absorbD d v x1 dsObserve with _ | u
        · simp [skelReplayD, ht0, hg, ht1, hv, hu] at h
        simp only [skelReplayD, ht0, hg, ht1, hv, hu, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        exact skelReplayD_spOK sk _ _ r' h'
          (spOK_of_absorbD (spOK_of_absorbD h0 (by decide) hv) (by decide) hu)
      · simp [skelReplayD, ht0, hg] at h
    | query i depth count =>
      rcases hri : roots[i]? with _ | ⟨root, height, width, row⟩
      · simp [skelReplayD, hri] at h
      rcases hsk : Snark.Rom.skipOpeningBytes height row
          (Snark.Rom.positionsOf depth count count cs.reverse) proof with _ | rest
      · simp [skelReplayD, hri, hsk] at h
      simp only [skelReplayD, hri, hsk, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      exact skelReplayD_spOK sk _ _ r' h' h0

/-- **The replay's roots**: it appends its skeleton's commitments' heights and widths. -/
theorem skelReplayD_roots {d : Dict} {sk : List EndToEnd.Sound.Op} {cs : List E} {s : ReplayState}
    {r : List EvP × ReplayState} (h : skelReplayD d sk cs s = some r) :
    r.2.roots.map rootShape = s.roots.map rootShape ++ commitShapes sk := by
  have e := congrArg (List.map fun t : ℕ × ℕ × ℕ ↦ (t.1, t.2.1)) (skelReplayD_spec sk cs s h).2.1
  rw [List.map_append, ← commitShapes_eq_skelShapes, List.map_map, List.map_map] at e
  exact e

theorem commitShapes_skSizes : commitShapes skSizes = [] := by
  unfold skSizes
  generalize 2 + tables.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, commitShapes, ih]
    intro _ _ _ h
    cases h

theorem queryShapes_skSizes : queryShapes skSizes = [] := by
  unfold skSizes
  generalize 2 + tables.length = n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, queryShapes_read, ih]

/-! ## Small constants -/

theorem finOfNat4_price_le {a : ℕ} (ha : a < 4) : Fin.ofNat.c0.price a ≤ 47 := by
  have := op_le_word (o := .modulo) (a := a) (b := 4) (by omega) (by decide)
  rw [Fin.ofNat.c0.price_eq]; price_omega

/-- **`publicInputDigest`**: four lanes. -/
theorem publicInputDigest_price_le (input : PublicInput) :
    Cost.Ram.Auto.LeanVM.publicInputDigest.c0.price input ≤ 863 := by
  have := finOfNat4_price_le (a := 0) (by decide)
  have := finOfNat4_price_le (a := 1) (by decide)
  have := finOfNat4_price_le (a := 2) (by decide)
  have := finOfNat4_price_le (a := 3) (by decide)
  rw [Cost.Ram.Auto.LeanVM.publicInputDigest.c0.price_eq]; price_omega

/-! ## The bytecode's words -/

theorem busEntry_price_le (i : LeanIsaInstruction) :
    Cost.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price i ≤ 6200 := by
  have hd (m : DerefMode) :
      Cost.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price m ≤ 91 := by
    rw [Cost.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price_eq]
    cases m <;> dsimp only <;> price_omega
  rw [Cost.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price_eq]
  cases i with
  | deref o1 o2 o3 mode => have := hd mode; dsimp only; price_omega
  | keccak om otail ob8 ocap oout ox flags =>
    have h2 (a : ℕ) (ha : a < 2) : Fin.ofNat.c1.price a ≤ 47 := by
      have := op_le_word (o := .modulo) (a := a) (b := 2) (by omega) (by decide)
      rw [Fin.ofNat.c1.price_eq]; price_omega
    have := h2 0 (by decide); have := h2 1 (by decide)
    have := finOfNat4_price_le (a := 0) (by decide)
    have := finOfNat4_price_le (a := 1) (by decide)
    have := finOfNat4_price_le (a := 2) (by decide)
    have := finOfNat4_price_le (a := 3) (by decide)
    have := flagBitsNat_price_le flags.toKeccakFlagBits
    have := op_le_word (o := .bitwiseAnd)
      ((LeanVM.Ram.Extractor.flagBitsNat_lt flags.toKeccakFlagBits).trans (by norm_num))
      (b := 18446744073709551615) (by norm_num)
    dsimp only; price_omega
  | _ => dsimp only; price_omega

/-- `instructionSlots`: its bus entry, sixteen slots. -/
theorem instructionSlots_price_le (i : LeanIsaInstruction) :
    Cost.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price i ≤ 7911 := by
  have := busEntry_price_le i
  rw [Cost.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price_eq]; price_omega

/-- **The bytecode's words**: within the model (`bytecodeWordsM_le`'s bound). -/
theorem bytecodeWordsF_price_le (prog : LeanIsaProgram) :
    bytecodeWordsFC.price prog ≤ 2 ^ prog.logSize * bcPerM + bcBaseM := by
  have hℓ := prog.logSize_le
  have hN : 2 ^ prog.logSize < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by norm_num) (by unfold maxLogBytecode at hℓ; omega)
  have e1 : op .shiftLeft 1 prog.logSize ≤ 22 := by
    have : limbs (1 <<< prog.logSize) = 1 := limbs_eq_one (by rw [Nat.one_shiftLeft]; exact hN)
    have : limbs 1 = 1 := limbs_eq_one (by decide)
    have : limbs prog.logSize = 1 := limbs_eq_one (by unfold maxLogBytecode at hℓ; omega)
    simp only [op, opBody, Cost.Machine.Op.price, Cost.Machine.Op.eval]
    price_omega
  rw [bytecodeWordsFC.price_eq, length_ofFnFrom]
  refine le_trans (b := Cost.Ram.Price.field + 22 + Cost.Ram.Price.closure 1 + loop (2 ^ prog.logSize) 7909 + call 3 +
    arrOfList (2 ^ prog.logSize) + Cost.Ram.Price.field + 22 + loop (2 ^ prog.logSize) 0 + call 2 +
    Cost.Ram.Price.closure 3 + loop 16 0 + call 2 + loop 16 (674 * 2 ^ prog.logSize + 290) + call 2 +
    (loop (16 * 2 ^ prog.logSize) 0 + loop 16 stop) + call 1 + letIn + letIn + body) ?_ ?_
  · gcongr
    · exact ofFnFrom_zero_le _ _ hN fun i ↦ by
        rw [bytecodeWordsFC.lam0.price_eq]
        have := instructionSlots_price_le (prog.instructions i)
        price_omega
    · exact finRangeFrom_le hN _ 0 (Nat.sub_zero _)
    · exact finRangeFrom_le (by norm_num) _ 0 rfl
    · refine (map_le _ _ _ fun s _ ↦ ?_).trans_eq (by rw [List.length_finRange])
      rw [bytecodeWordsFC.lam1.price_eq]
      refine le_trans (b := Cost.Ram.Price.closure 3 + loop (2 ^ prog.logSize) 235 + call 2 + body + capture 3)
        ?_ ?_
      · gcongr
        refine (map_le _ _ _ fun i _ ↦ ?_).trans_eq (by rw [List.length_finRange])
        rw [bytecodeWordsFC.lam1.lam0.price_eq]
        price_omega
      · simp only [loop]
        price_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 2 ^ prog.logSize) (fun s ↦ by simp) _).trans ?_
        rw [List.length_finRange, Nat.mul_comm]
      · simp
  · have h1 := Nat.one_le_two_pow (n := prog.logSize)
    generalize 2 ^ prog.logSize = N at *
    simp only [bcPerM, bcBaseM, gInstr, gSlots, Ext.get, loop, Nat.mul_add]
    price_omega

/-! ## Keccak-256 -/

theorem blockLanes_length : ∀ (n : ℕ) (bs : List UInt8), (blockLanes n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by rw [blockLanes, List.length_cons, blockLanes_length]

/-- `blockLanes n bs`: per lane a word of eight bytes, eight bytes dropped. -/
theorem blockLanes_price_le : ∀ (n : ℕ) (bs : List UInt8), n < 2 ^ 64 →
    blockLanes.c0.price n bs ≤ n * 7231 + 76
  | 0, bs, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [blockLanes.c0.price_eq]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, bs, hn => by
    have ih := blockLanes_price_le n (bs.drop 8) (by omega)
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by norm_num)
    have := leWordGo_price_le 8 bs 0 0 (by norm_num)
    have := drop_le 8 bs (by norm_num)
    rw [blockLanes.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, loop] at *
    price_omega

/-- `blockInput state lane`, lane `i < 17` its closure applied within `83`. -/
theorem blockInput_price_le (state : KeccakState) (lane : ℕ → UInt64) {plane : ℕ → ℕ}
    (hp : ∀ i, plane i ≤ 83) : blockInput.c0.price state lane plane ≤ 16584 := by
  rw [blockInput.c0.price_eq, length_ofFnFrom]
  calc _ ≤ Cost.Ram.Price.closure 2 + loop 25 183 + call 3 + arrOfList 25 + body := by
        gcongr
        refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
        have := op_lt_le_word (a := i) (show 17 < 2 ^ 64 by norm_num)
        have := hp i
        rw [blockInput.c0.lam0.price_eq]
        split_ifs <;> price_omega
    _ ≤ 16584 := by simp only [loop]; price_omega

/-- `List.modifyHead f l`. -/
theorem modifyHead_le {α : Type} (f : α → α) (pf : α → ℕ) {c : ℕ} (l : List α)
    (h : ∀ x, pf x ≤ c) : List.modifyHead.c0.price f pf l ≤ c + 2 * Ext.step := by
  rw [List.modifyHead.c0.price_eq]
  cases l with
  | nil => simp only []; kit_omega
  | cons x l => have := h x; simp only []; kit_omega

/-- `List.modifyTailIdx`'s walk to index `n`, then `f` on the tail. -/
theorem modifyTailIdxGo_le {α : Type} (f : List α → List α) (pf : List α → ℕ) {c : ℕ}
    (h : ∀ x, pf x ≤ c) : ∀ (n : ℕ) (l : List α), n < 2 ^ 64 →
      List.modifyTailIdx.go.c0.price f pf n l ≤ loop n 0 + c + Ext.step
  | 0, l, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    have := h l
    rw [List.modifyTailIdx.go.c0.price_eq]
    simp only [Nat.rec_zero, loop]
    kit_omega
  | n + 1, l, hn => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    rw [List.modifyTailIdx.go.c0.price_eq]
    cases l with
    | nil => simp only [loop_succ]; simp only [loop]; kit_omega
    | cons x l =>
      have ih := modifyTailIdxGo_le f pf h n l (by omega)
      simp only [Nat.lt_add_one, ↓reduceIte, loop_succ]
      kit_omega

/-- A padding closure (`padBlock`'s `modifyHead`): at most `1015`. -/
theorem padStep_le {f : UInt8 → UInt8} {pf : UInt8 → ℕ} (hpf : ∀ x, pf x ≤ 47)
    (a : List UInt8) :
    Cost.Ram.Price.closure 0 + List.modifyHead.c0.price f pf a + call 2 + body + capture 0 ≤ 1015 := by
  have := modifyHead_le f pf (c := 47) a hpf
  price_omega

/-- `padBlock rem`, at most `135` bytes left. -/
theorem padBlock_price_le {rem : List UInt8} (hl : rem.length ≤ 135) :
    Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.price rem ≤ 360810 := by
  have h64 : rem.length < 2 ^ 64 := lt_of_le_of_lt hl (by norm_num)
  have hL := (length_le rem h64).trans (loop_mono hl le_rfl)
  rw [Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.price_eq]
  refine le_trans (b := Cost.Ram.Price.closure 0 + 22 + Cost.Ram.Price.closure 0 + loop 135 0 + call 1 + loop 135 0 + call 1 +
    22 + loop 136 0 + call 2 + loop 135 0 + call 2 + (loop 135 0 + 1015 + Ext.step) + call 3 +
    (loop 135 0 + 1015 + Ext.step) + call 3 + body) ?_ (by simp only [loop]; price_omega)
  gcongr
  · exact op_le_word (by unfold Common.KeccakHash.rate; norm_num) (by norm_num)
  · exact op_le_word (by unfold Common.KeccakHash.rate; norm_num) h64
  · exact (replicate_le _ _ (by unfold Common.KeccakHash.rate; omega)).trans
      (loop_mono (by unfold Common.KeccakHash.rate; omega) le_rfl)
  · exact (append_le _ rem).trans (loop_mono hl le_rfl)
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ h64).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (loop_mono hl le_rfl) _) _)
    rw [Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.lam1.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.lam1.lam0.price_eq]
    price_omega
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ (by unfold Common.KeccakHash.rate; omega)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right
        (loop_mono (by unfold Common.KeccakHash.rate; omega) le_rfl) _) _)
    rw [Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.lam0.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [Cost.Ram.Auto.Common.KeccakHash.padBlock.c0.lam0.lam0.price_eq]
    price_omega

/-- The loops `absorbWithHD` and `keccak256HD` read. -/
theorem keccak_loops : loop 136 0 = 59953 ∧ nth 136 = 60392 ∧ loop 25 0 = 11224 ∧
    padBlockM = 377816 := ⟨rfl, rfl, rfl, rfl⟩

/-- `seedInput iv pd`. -/
theorem seedInput_price_le (iv pd : Digest256) :
    Cost.Ram.Auto.Common.Transcript.seedInput.c0.price iv pd ≤ 14209 := by
  rw [Cost.Ram.Auto.Common.Transcript.seedInput.c0.price_eq, length_ofFnFrom]
  refine le_trans (b := Cost.Ram.Price.closure 2 + loop 25 88 + call 3 + arrOfList 25 + body) ?_
    (by simp only [loop]; price_omega)
  gcongr
  refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
  have hi := i.isLt
  have := op_lt_le_word (a := i) (b := 4) (by norm_num)
  have := op_lt_le_word (a := i) (b := 8) (by norm_num)
  have := op_le_word (o := .truncatedSubtract) (a := i) (b := 4) (by omega) (by norm_num)
  rw [Cost.Ram.Auto.Common.Transcript.seedInput.c0.lam0.price_eq]
  split_ifs <;> price_omega

theorem flatMap_toBytes_length : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_toBytes_length l, List.length_cons]
    simp [K.toBytes, Common.KeccakHash.wordBytes]
    ring

theorem bytecodeWordsF_length (prog : LeanIsaProgram) :
    (bytecodeWordsF prog).length = 16 * 2 ^ prog.logSize := by
  simp only [bytecodeWordsF, Array.getD_eq_getD_getElem?, Array.size_ofFn, Fin.is_lt,
    getElem?_pos, Array.getElem_ofFn, Fin.eta, Option.getD_some, Fin.getElem_fin,
    List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.reduceReplicate, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- The seed's bytes' loops within the model's: a word's bytes and the flattening of its eight. -/
theorem seedWords_le (N : ℕ) :
    loop (16 * N) 7719 + (loop (128 * N) 0 + loop (16 * N) stop) ≤
      loop (16 * N) (toBytesM + nth 8) + 2 * stop := by
  have : toBytesM + nth 8 = 12740 := rfl
  rw [this]
  simp only [loop, show Ext.step = 439 from rfl, show stop = 249 from rfl]
  ring_nf
  omega

theorem seedLen_eq (prog : LeanIsaProgram) :
    (versionTag ++ (bytecodeWordsF prog).flatMap K.toBytes).length = seedLen prog.logSize := by
  rw [List.length_append, flatMap_toBytes_length, bytecodeWordsF_length, versionTag_eq, seedLen,
    pow_add]
  simp only [List.length_cons, List.length_nil]
  omega

end

end LeanVM.Ram.Price.Ext
