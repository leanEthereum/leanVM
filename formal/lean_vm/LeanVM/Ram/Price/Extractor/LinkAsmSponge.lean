module

public import LeanVM.Ram.Price.Extractor.LinkKeys
public import LeanVM.Ram.Extractor.CompiledEntry
public import LeanVM.Ram.Price.Extractor.AsmSponge
public import LeanVM.Ram.Price.Extractor.LinkAsmBytes

/-!
# Compiled prices within the models: the sponge, the seed, the skeleton's replay

The compiled prices of `AS/Fast/Sponge.lean` (`ram_compile`, `Ram/Extractor/CompiledSponge.lean`)
within the models of `AsmSponge.lean`, on a dictionary whose forward table holds packed states
(`FwdOK`, kept by `fwdIndexD`) and a sponge the replay reaches (`SpOK`):

* the keys: `tagKey` within `gTagKey`, `packLanes` within `gPack`, `unpackState` within
  `gUnpack`, a forward lookup `fwdD` within `gFwd` (`22000`);
* **`bytecodeWordsF_price_le`**, **`seedD_price_le`**: within `bytecodeWordsM_le`'s and
  `seedM_le`'s bounds; `absorbBlockD`, `absorbWithD` and `keccak256D` within their models;
* the duplex `48700` (`duplexM = 64729`), hence **`skelReplayD_price_le`**: within the model's
  `skelOpM` an operation, `commitOpM 64` a commitment and `queryOpM` an opening besides, a step a
  challenge kept and `dropByteM` a byte of the proof left (the openings' bytes,
  `LinkAsmBytes.lean`), on small operations (`OpSmall`) with at most `64` roots;
* **`skelReplayD_roots`**, `skelReplayD_spOK`: a replay appends its skeleton's commitments' shapes
  (`commitShapes`) and keeps the sponge reachable.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (limbs)
open LeanVM.Extraction.AS.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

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
theorem sponge_atoms : closure 0 = 20 ∧ closure 1 = 32 ∧ closure 2 = 44 ∧ closure 3 = 56 ∧
    arrToList 25 = 829 ∧ fetch = 6 ∧ put = 6 ∧ arrOfList 25 = 659 ∧ field = 18 ∧ arrGet = 41 ∧
    dget = 103 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧ arrOfList 4 = 134 ∧ loop 4 0 = 2005 ∧ loop 0 0 = 249 ∧
    nth 15 = 7273 ∧ loop 64 0 = 28345 ∧ call 4 = 69 ∧ capture 0 = 0 ∧ capture 1 = 17 ∧
    capture 2 = 34 ∧ capture 3 = 51 ∧ gTagKey = 256 ∧ gPack = 8192 ∧ gUnpack = 32768 ∧
    gFwd = 32768 := by
  and_intros <;> rfl

/-! ## Keys -/

/-- `tagKey t k` on a tag and a packed state. -/
theorem sponge_tagKey_price_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * 25)) :
    Auto.LeanVM.Ram.tagKey.c0.price t k ≤ gTagKey := by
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
  rw [Auto.LeanVM.Ram.tagKey.c0.price_eq]
  simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, fetch, put, body, leaf, A,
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
      simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, fetch, put, A]; omega
    have e2 : op .bitwiseAnd (n >>> (64 * (i : ℕ))) 18446744073709551615 ≤ 43 := by
      simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, fetch, put, A]; omega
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

theorem fwdOK_empty : FwdOK Dict.empty := fun _ ↦ by rw [Dict.get_empty]; exact Nat.zero_le _

theorem fwdOK_fwdIndexD : ∀ (qs : List (Common.PermutationQuery KeccakState × KeccakState))
    {d : Dict}, FwdOK d → FwdOK (fwdIndexD qs d)
  | [], _, h => h
  | (q, y) :: qs, d, h => by
    refine fwdOK_fwdIndexD qs fun k ↦ ?_
    cases q with
    | inverse z => exact h k
    | forward z =>
      simp only [fwdStepD]
      split_ifs
      · rw [get_set_tagKey d (by decide) (by decide)]
        split_ifs
        · exact packState_lt y
        · exact h k
      · exact h k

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
    simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, fetch, put, A]; omega
  have e2 : op .truncatedSubtract (d.get (tagKey tagFwd (packState x))) 1 ≤ 44 := by
    simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval, fetch, put, A]; omega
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
    closure 0 + List.map.c0.price f pf pending + call 2 + List.flatten.c0.price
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
  calc _ ≤ field + 12994 + call 1 + arrOfList (pendingLanes sp.pending).length + closure 2 +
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

theorem skelLam0_price_le (x : E) (r : List EvP × ReplayState) :
    skelReplayDC.lam0.price x r + capture 1 ≤ 214 := by
  rw [skelReplayDC.lam0.price_eq]; kit_omega [sponge_atoms]

theorem skelLam1_price_le (c : E × Sponge) (r : List EvP × ReplayState) :
    skelReplayDC.lam1.price c r + capture 1 ≤ 232 := by
  rw [skelReplayDC.lam1.price_eq]; kit_omega [sponge_atoms]

theorem skelLam2_price_le (r : List EvP × ReplayState) :
    skelReplayDC.lam2.price r + capture 0 ≤ 172 := by
  rw [skelReplayDC.lam2.price_eq]; kit_omega [sponge_atoms]

theorem digestFromHalves_price_le (h : E × E) :
    KeccakHash.digestFromHalves.c0.price h ≤ 451 := by
  rw [KeccakHash.digestFromHalves.c0.price_eq]; kit_omega [sponge_atoms]

/-- The roots a replay's price reads: at most `64` high, rows of at most `64` words. -/
def RootsSmall (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ roots, x.2.1 ≤ 64 ∧ x.2.2.2 ≤ 64

/-- **The skeleton's replay**: within the model's operation (`skelOpM`), a commitment
(`commitOpM 64`) and an opening (`queryOpM`) besides, a step a challenge kept and `dropByteM` a
byte of the proof left; its sponge reachable, its operations small, at most `64` roots in all. -/
theorem skelReplayD_price_le {d : Dict} (hd : FwdOK d) : ∀ (sk : List Op) (cs : List E)
    (s : ReplayState), SpOK s.sponge →
      s.roots.length + (commitShapes sk).length ≤ 64 → RootsSmall s.roots →
      (∀ op ∈ sk, OpSmall op) →
      skelReplayDC.price d sk cs s ≤ sk.length * skelOpM + (commitShapes sk).length * commitOpM 64 +
        (queryShapes sk).length * queryOpM + cs.length * step + s.proof.length * dropByteM + 116
  | [], cs, s, _, _, _, _ => by rw [skelReplayDC.price_eq]; dsimp only; kit_omega [sponge_atoms]
  | op :: sk, cs, ⟨sp, proof, roots⟩, hs, hr, hro, hsk => by
    have ih := skelReplayD_price_le hd sk
    have hsk' : ∀ op ∈ sk, OpSmall op := fun o ho ↦ hsk o (List.mem_cons_of_mem _ ho)
    have hop := hsk op List.mem_cons_self
    have hO (f : List EvP × ReplayState → List EvP × ReplayState)
        (pf : List EvP × ReplayState → ℕ) (c : ℕ) (h : ∀ r, pf r ≤ c) o :=
      optionMap_le f pf o h
    have hm : skelOpM = 154969 := sponge_eq.2.2.2.2.2.2.1
    have hc : commitOpM 64 = 207142 := sponge_eq.2.2.2.2.2.2.2
    have hq : queryOpM = 70000000 := rfl
    have hb : dropByteM = 210 := rfl
    have hst : step = 439 := rfl
    rw [skelReplayDC.price_eq]
    rw [hm, hc, hq, hb, hst] at ih ⊢
    cases op with
    | read =>
      dsimp only at hs hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_read]
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      have hrest : rest.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih cs ⟨v, rest, roots⟩ (spOK_of_absorbD hs (by decide) hv)
            (by simpa [commitShapes] using hr) hro hsk'
          have := hO (fun r ↦ ((some x, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam0.price x r + capture 1) _ (skelLam0_price_le x)
            (skelReplayD d sk cs ⟨v, rest, roots⟩)
          dsimp only at *
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | sample =>
      dsimp only at hs hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_sample]
      have hS := squeezeD_price_le hd hs
      rcases hv : squeezeD d sp with _ | c
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih (c.1 :: cs) ⟨c.2, proof, roots⟩ (spOK_of_squeezeD hs hv)
          (by simpa [commitShapes] using hr) hro hsk'
        have := hO (fun r ↦ ((none, some c.1) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam1.price c r + capture 1) _ (skelLam1_price_le c)
          (skelReplayD d sk (c.1 :: cs) ⟨c.2, proof, roots⟩)
        dsimp only at *
        simp only [List.length_cons] at *
        kit_omega [sponge_atoms]
    | grind b =>
      dsimp only at hs hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_grind]
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      have hrest : rest.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hA := absorbNonceD_price_le hd hs x
        dsimp only
        rcases hv : absorbNonceD d sp x with _ | c
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih [] ⟨c.2, rest, roots⟩ (spOK_of_absorbNonceD hv)
            (by simpa [commitShapes] using hr) hro hsk'
          have := hO (fun r ↦ ((none, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
            (skelReplayD d sk [] ⟨c.2, rest, roots⟩)
          dsimp only at *
          simp only [List.length_nil] at *
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | commit h w row =>
      dsimp only at hs hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, queryShapes_commit]
      simp only [commitShapes, List.length_cons] at hr ⊢
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest0⟩
      · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
      have hrest0 : rest0.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hT' := takeScalar_le rest0
        dsimp only
        rcases ht' : takeScalar rest0 with _ | ⟨y, rest⟩
        · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
        have hrest : rest.length ≤ rest0.length := by
          obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht'
          simp
        have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
        have hv' := spOK_of_absorbD hs (by decide) hv
        have hB := absorbD_price_le hd hv' y dsObserve
        dsimp only
        rcases hw : absorbD d v y dsObserve with _ | u
        · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
        have hl : (roots ++ [(KeccakHash.digestFromHalves (x, y), h, w, row)]).length +
            (commitShapes sk).length ≤ 64 := by
          rw [List.length_append, List.length_singleton]
          omega
        have hro' : RootsSmall (roots ++ [(KeccakHash.digestFromHalves (x, y), h, w, row)]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hro z hz
          · rw [List.mem_singleton] at hz
            subst hz
            exact hop
        have hR := ih [] ⟨u, rest, roots ++ [(KeccakHash.digestFromHalves (x, y), h, w, row)]⟩
          (spOK_of_absorbD hv' (by decide) hw) hl hro' hsk'
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk [] ⟨u, rest, roots ++
            [(KeccakHash.digestFromHalves (x, y), h, w, row)]⟩)
        have := digestFromHalves_price_le (x, y)
        have := (append_le [(KeccakHash.digestFromHalves (x, y), h, w, row)] roots).trans
          (loop_mono (show roots.length ≤ 64 by omega) le_rfl)
        dsimp only at *
        simp only [List.length_nil] at *
        kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
      · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
    | query i depth count =>
      dsimp only at hs hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_query]
      obtain ⟨hi, hdep, hcnt⟩ := hop
      have hG := (getInternal_le roots i (by omega)).trans
        (Nat.add_le_add_right (loop_mono (n' := 64) hi le_rfl) _)
      rcases hri : roots[i]? with _ | ⟨root, height, width, row⟩
      · dsimp only; kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
      obtain ⟨hht, hrow⟩ : height ≤ 64 ∧ row ≤ 64 := hro _ (List.mem_of_getElem? hri)
      have hrev := reverseAux_le cs []
      have hpos := positionsOf_price_le hdep count count cs.reverse (by omega) (by omega)
      have hpl := (length_positionsOf_le depth count count cs.reverse).trans hcnt
      have hpm : ∀ p ∈ positionsOf depth count count cs.reverse, p < 2 ^ 64 := fun p hp ↦
        lt_of_lt_of_le (positionsOf_lt depth _ _ _ p hp) (Nat.pow_le_pow_right (by norm_num) hdep)
      have hol := openingLength_price_le hht hrow hpl hpm
      have hn : openingLength height row (positionsOf depth count count cs.reverse) < 2 ^ 64 := by
        have h1 := openingLength_le height row (positionsOf depth count count cs.reverse)
        have h2 := Nat.mul_le_mul hpl (show 8 * row + 32 * height ≤ 2560 by omega)
        omega
      have hdrop := dropBytesWalk_le
        (openingLength height row (positionsOf depth count count cs.reverse)) proof hn
      dsimp only
      rcases hsk : skipOpeningBytes height row (positionsOf depth count count cs.reverse) proof
        with _ | rest
      · have := Nat.min_le_right
          (openingLength height row (positionsOf depth count count cs.reverse)) proof.length
        dsimp only
        simp only [loop_eq] at *
        kit_omega [sponge_atoms, show fields 3 = 36 from rfl]
      · have hrest : proof.length =
            openingLength height row (positionsOf depth count count cs.reverse) + rest.length := by
          obtain ⟨pre, hpre, rfl⟩ := dropBytes_eq_some hsk
          rw [List.length_append, hpre]
        have := ih [] ⟨sp, rest, roots⟩ hs (by simpa [commitShapes] using hr) hro hsk'
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk [] ⟨sp, rest, roots⟩)
        have := Nat.min_le_left
          (openingLength height row (positionsOf depth count count cs.reverse)) proof.length
        dsimp only at *
        simp only [loop_eq, List.length_nil] at *
        kit_omega [sponge_atoms, show fields 3 = 36 from rfl]

/-- **A replay keeps the sponge reachable.** -/
theorem skelReplayD_spOK {d : Dict} : ∀ (sk : List Op) (cs : List E) (s : ReplayState)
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
      rcases hsk : skipOpeningBytes height row (positionsOf depth count count cs.reverse) proof
        with _ | rest
      · simp [skelReplayD, hri, hsk] at h
      simp only [skelReplayD, hri, hsk, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      exact skelReplayD_spOK sk _ _ r' h' h0

/-- **The replay's roots**: it appends its skeleton's commitments' heights and widths. -/
theorem skelReplayD_roots {d : Dict} {sk : List Op} {cs : List E} {s : ReplayState}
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

theorem skSizes_length : skSizes.length = 2 + tables.length := List.length_replicate

/-! ## Small constants -/

theorem finOfNat_price_le {a : ℕ} (ha : a < 4) : Fin.ofNat.c0.price a ≤ 47 := by
  have := op_le_word (o := .modulo) (a := a) (b := 4) (by omega) (by decide)
  rw [Fin.ofNat.c0.price_eq]; price_omega

/-- **`publicInputDigest`**: four lanes. -/
theorem publicInputDigest_price_le (input : PublicInput) :
    LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price input ≤ 863 := by
  have := finOfNat_price_le (a := 0) (by decide)
  have := finOfNat_price_le (a := 1) (by decide)
  have := finOfNat_price_le (a := 2) (by decide)
  have := finOfNat_price_le (a := 3) (by decide)
  rw [LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price_eq]; price_omega

/-! ## The bytecode's words -/

theorem layoutFlagWord_price_le (b : Bool) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.layoutFlagWord.c0.price b ≤ 54 := by
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.layoutFlagWord.c0.price_eq]; split <;> price_omega

theorem busEntry_price_le (i : LeanIsaInstruction) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price i ≤ 2193 := by
  have h0 := finOfNat_price_le (a := 0) (by decide)
  have h1 := finOfNat_price_le (a := 1) (by decide)
  have h2 := finOfNat_price_le (a := 2) (by decide)
  have h3 := finOfNat_price_le (a := 3) (by decide)
  have hf := layoutFlagWord_price_le
  have hd (m : DerefMode) :
      LeanVM.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price m ≤ 91 := by
    rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.derefFlags.c0.price_eq]
    cases m <;> dsimp only <;> price_omega
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.busEntry.c0.price_eq]
  cases i with
  | deref o1 o2 o3 mode => have := hd mode; dsimp only; price_omega
  | keccak om otail ob8 ocap oout inOdd outOdd outCells =>
    have := hf inOdd; have := hf outOdd; have := hf true; have := hf false
    cases outCells <;> dsimp only <;> price_omega
  | _ => dsimp only; price_omega

/-- `instructionSlots`: its bus entry, sixteen slots. -/
theorem instructionSlots_price_le (i : LeanIsaInstruction) :
    LeanVM.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price i ≤ 3904 := by
  have := busEntry_price_le i
  rw [LeanVM.Ram.Auto.LeanVM.Arithmetization.instructionSlots.c0.price_eq]; price_omega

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
    simp only [op, opBody, LeanVM.CostMachine.Op.price, LeanVM.CostMachine.Op.eval]
    price_omega
  rw [bytecodeWordsFC.price_eq, length_ofFnFrom]
  refine le_trans (b := field + 22 + closure 1 + loop (2 ^ prog.logSize) 3902 + call 3 +
    arrOfList (2 ^ prog.logSize) + field + 22 + loop (2 ^ prog.logSize) 0 + call 2 +
    closure 3 + loop 16 0 + call 2 + loop 16 (674 * 2 ^ prog.logSize + 290) + call 2 +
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
      refine le_trans (b := closure 3 + loop (2 ^ prog.logSize) 235 + call 2 + body + capture 3)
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
    simp only [bcPerM, bcBaseM, gInstr, gSlots, get, loop, Nat.mul_add]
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
  calc _ ≤ closure 2 + loop 25 183 + call 3 + arrOfList 25 + body := by
        gcongr
        refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
        have := op_lt_le_word (a := i) (show 17 < 2 ^ 64 by norm_num)
        have := hp i
        rw [blockInput.c0.lam0.price_eq]
        split_ifs <;> price_omega
    _ ≤ 16584 := by simp only [loop]; price_omega

/-- **`absorbBlockD d state block`**: within `absorbBlockM`. -/
theorem absorbBlockD_price_le {d : Dict} (hd : FwdOK d) (state : KeccakState)
    (block : List UInt8) : absorbBlockD.c0.price d state block ≤ absorbBlockM := by
  have := blockLanes_price_le 17 block (by norm_num)
  have := blockInput_price_le state (fun i ↦ (blockLanes 17 block).toArray.getD i 0)
    (plane := fun i ↦ absorbBlockD.c0.lam0.price (blockLanes 17 block).toArray i + capture 1)
    fun i ↦ by rw [absorbBlockD.c0.lam0.price_eq]; price_omega
  have := fwdD_price_le hd (blockInput state fun i ↦ (blockLanes 17 block).toArray.getD i 0)
  rw [absorbBlockD.c0.price_eq, blockLanes_length, sponge_eq.2.1]
  price_omega

/-- A padding closure (`padBlock`'s `modifyHead`): at most `1015`. -/
theorem padStep_le {f : UInt8 → UInt8} {pf : UInt8 → ℕ} (hpf : ∀ x, pf x ≤ 47)
    (a : List UInt8) :
    closure 0 + List.modifyHead.c0.price f pf a + call 2 + body + capture 0 ≤ 1015 := by
  have := modifyHead_le f pf (c := 47) a hpf
  price_omega

/-- `padBlock rem`, at most `135` bytes left. -/
theorem padBlock_price_le {rem : List UInt8} (hl : rem.length ≤ 135) :
    LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.price rem ≤ 360810 := by
  have h64 : rem.length < 2 ^ 64 := lt_of_le_of_lt hl (by norm_num)
  have hL := (length_le rem h64).trans (loop_mono hl le_rfl)
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.price_eq]
  refine le_trans (b := closure 0 + 22 + closure 0 + loop 135 0 + call 1 + loop 135 0 + call 1 +
    22 + loop 136 0 + call 2 + loop 135 0 + call 2 + (loop 135 0 + 1015 + step) + call 3 +
    (loop 135 0 + 1015 + step) + call 3 + body) ?_ (by simp only [loop]; price_omega)
  gcongr
  · exact op_le_word (by unfold KeccakHash.rate; norm_num) (by norm_num)
  · exact op_le_word (by unfold KeccakHash.rate; norm_num) h64
  · exact (replicate_le _ _ (by unfold KeccakHash.rate; omega)).trans
      (loop_mono (by unfold KeccakHash.rate; omega) le_rfl)
  · exact (append_le _ rem).trans (loop_mono hl le_rfl)
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ h64).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (loop_mono hl le_rfl) _) _)
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.lam0.price_eq]
    price_omega
  · refine (modifyTailIdxGo_le _ _ (fun a ↦ ?_) _ _ (by unfold KeccakHash.rate; omega)).trans
      (Nat.add_le_add_right (Nat.add_le_add_right
        (loop_mono (by unfold KeccakHash.rate; omega) le_rfl) _) _)
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.price_eq]
    refine padStep_le (fun x ↦ ?_) a
    rw [LeanVM.Ram.Auto.LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.lam0.price_eq]
    price_omega

/-- The loops `absorbWithD` and `keccak256D` read. -/
theorem keccak_loops : loop 136 0 = 59953 ∧ nth 136 = 60392 ∧ loop 25 0 = 11224 ∧
    padBlockM = 377816 := ⟨rfl, rfl, rfl, rfl⟩

/-- **`absorbWithD`**: within `absorbWithM`, the data shorter than `136·(n + 1)`. -/
theorem absorbWithD_price_le {d : Dict} (hd : FwdOK d) : ∀ (n : ℕ) (st : KeccakState)
    (data : List UInt8), n < 2 ^ 64 → data.length < 136 * (n + 1) →
      absorbWithD.c0.price d n st data ≤ absorbWithM n
  | 0, st, data, _, hl => by
    have := padBlock_price_le (rem := data) (by omega)
    have := absorbBlockD_price_le hd st (KeccakHash.padBlock data)
    have := op_eq0_le_word (a := 0) (by norm_num)
    have := keccak_loops
    rw [absorbWithD.c0.price_eq, absorbWithM]
    simp only [Nat.rec_zero]
    price_omega
  | n + 1, st, data, hn, hl => by
    have := op_eq0_le_word hn
    have := op_le_word (o := .truncatedSubtract) hn (b := 1) (by decide)
    have := drop_le KeccakHash.rate data (by unfold KeccakHash.rate; norm_num)
    have := absorbBlockD_price_le hd st data
    have := keccak_loops
    rw [absorbWithD.c0.price_eq, absorbWithM]
    simp only [Nat.lt_add_one, ↓reduceIte]
    rcases absorbBlockD d st data with _ | v
    · dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega
    · have := absorbWithD_price_le hd n v (data.drop KeccakHash.rate) (by omega) (by
        rw [List.length_drop]; unfold KeccakHash.rate; omega)
      dsimp only
      unfold KeccakHash.rate at *
      simp only [opt, natCase] at *
      price_omega

/-- **`keccak256D d data`**: within `keccak256M`. -/
theorem keccak256D_price_le {d : Dict} (hd : FwdOK d) {data : List UInt8}
    (hl : data.length < 2 ^ 64) : keccak256D.c0.price d data ≤ keccak256M data.length := by
  have := length_le data hl
  have : loop data.length 0 ≤ nth data.length := loop_mono (by omega) le_rfl
  have := op_le_word (o := .divide) hl (b := KeccakHash.rate) (by unfold KeccakHash.rate; norm_num)
  have := absorbWithD_price_le hd (data.length / KeccakHash.rate) (Vector.replicate 25 0) data
    (lt_of_le_of_lt (Nat.div_le_self _ _) hl) (by unfold KeccakHash.rate; omega)
  have := optCases_le (o := absorbWithD d (data.length / KeccakHash.rate) (Vector.replicate 25 0)
    data) (c := 483) (f := fun _ ↦ arrGet + arrGet + arrGet + arrGet + ctor 2 + ctor 2 + ctor 2 +
      ctor 2 + arrOfList 4 + ctor 1 + fields 1) (fun _ ↦ by price_omega)
  have := keccak_loops
  rw [keccak256D.c0.price_eq]
  unfold keccak256M
  unfold KeccakHash.rate at *
  simp only [opt, num, laneM, get] at *
  price_omega

/-- `seedInput iv pd`. -/
theorem seedInput_price_le (iv pd : Digest256) :
    LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.price iv pd ≤ 14209 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.price_eq, length_ofFnFrom]
  refine le_trans (b := closure 2 + loop 25 88 + call 3 + arrOfList 25 + body) ?_
    (by simp only [loop]; price_omega)
  gcongr
  refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
  have hi := i.isLt
  have := op_lt_le_word (a := i) (b := 4) (by norm_num)
  have := op_lt_le_word (a := i) (b := 8) (by norm_num)
  have := op_le_word (o := .truncatedSubtract) (a := i) (b := 4) (by omega) (by norm_num)
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.Compile.seedInput.c0.lam0.price_eq]
  split_ifs <;> price_omega

theorem flatMap_toBytes_length : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_toBytes_length l, List.length_cons]
    simp [K.toBytes, KeccakHash.wordBytes]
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
  simp only [loop, show step = 439 from rfl, show stop = 249 from rfl]
  ring_nf
  omega

theorem seedLen_eq (prog : LeanIsaProgram) :
    (versionTag ++ (bytecodeWordsF prog).flatMap K.toBytes).length = seedLen prog.logSize := by
  rw [List.length_append, flatMap_toBytes_length, bytecodeWordsF_length, versionTag_eq, seedLen,
    pow_add]
  simp only [List.length_cons, List.length_nil]
  omega

/-- **The seed**: within the model (`seedM_le`'s bound), on every dictionary whose forward table
holds packed states. -/
theorem seedD_price_le {d : Dict} (hd : FwdOK d) (prog : LeanIsaProgram) (pd : Digest256) :
    seedDC.price d (bytecodeWordsF prog) pd ≤ 2 ^ prog.logSize * seedPerM + seedBaseM := by
  refine le_trans ?_ (seedM_le prog.logSize)
  have hN := bytecodeWordsF_length prog
  have hℓ' := prog.logSize_le
  unfold maxLogBytecode at hℓ'
  have hℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hdl := seedLen_eq prog
  rw [seedDC.price_eq]
  refine le_trans (b := ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 + ctor 2 +
    ctor 2 + closure 0 + loop (16 * 2 ^ prog.logSize) 7719 + call 2 +
    (loop (128 * 2 ^ prog.logSize) 0 + loop (16 * 2 ^ prog.logSize) stop) + call 1 + loop 9 0 +
    call 2 + keccak256M (seedLen prog.logSize) + call 2 + 36311 + LeanVM.Ram.Price.case + body)
    ?_ ?_
  · gcongr
    · refine (map_le _ _ _ fun a _ ↦ ?_).trans_eq (by rw [hN])
      rw [seedDC.lam0.price_eq]
      have := wordBytes_price_le a.lane
      price_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 8) (fun a ↦ ?_) _).trans (by rw [hN]; omega)
        simp [K.toBytes, KeccakHash.wordBytes]
      · simp [hN]
    · exact (append_le _ _).trans_eq (by rw [versionTag_eq]; rfl)
    · exact (keccak256D_price_le hd (by
        rw [hdl, seedLen, pow_add, show (2 : ℕ) ^ 7 = 128 from rfl]; omega)).trans_eq (by rw [hdl])
    · refine optCases_le fun iv ↦ ?_
      have := seedInput_price_le iv pd
      have := fwdD_price_le hd (seedInput iv pd)
      price_omega
  · have := seedWords_le (2 ^ prog.logSize)
    have : nth 9 = loop 10 0 := rfl
    have : loop 9 0 = 4200 := rfl
    have : loop 10 0 = 4639 := rfl
    have : seedInputM = 16628 := rfl
    unfold seedM
    simp only [opt, gVersion, gFwd] at *
    price_omega

/-! ## The extractor's two replays -/

/-- **The sizes' replay**, from the start state: reads only. -/
theorem skelReplayD_sizes_price_le {d : Dict} (hd : FwdOK d) (π : Proof) (seed : KeccakState) :
    skelReplayDC.price d skSizes [] ⟨⟨seed, [], none⟩, π, []⟩ ≤
      skSizes.length * skelOpM + π.length * dropByteM + 116 := by
  have h := skelReplayD_price_le hd skSizes [] ⟨⟨seed, [], none⟩, π, []⟩ ⟨by simp, by simp⟩
    (by simp [commitShapes_skSizes]) (fun _ h ↦ absurd h List.not_mem_nil) fun op hop ↦ by
      rw [skSizes, List.mem_replicate] at hop
      rw [hop.2]
      trivial
  rw [commitShapes_skSizes, queryShapes_skSizes] at h
  simpa using h

/-- **The body's replay**, from where the sizes' replay left: small operations, at most `64`
commitments. -/
theorem skelReplayD_body_price_le {d : Dict} (hd : FwdOK d) {π : Proof} {seed : KeccakState}
    {r₁ : List EvP × ReplayState}
    (h₁ : skelReplayD d skSizes [] ⟨⟨seed, [], none⟩, π, []⟩ = some r₁)
    (sk : List Op) (hc : (commitShapes sk).length ≤ 64) (hsk : ∀ op ∈ sk, OpSmall op) :
    skelReplayDC.price d sk [] r₁.2 ≤ sk.length * skelOpM +
      (commitShapes sk).length * commitOpM 64 + (queryShapes sk).length * queryOpM +
      π.length * dropByteM + 116 := by
  have e := skelReplayD_roots h₁
  rw [commitShapes_skSizes] at e
  have hroots : r₁.2.roots = [] := by simpa using e
  have hp : r₁.2.proof.length ≤ π.length := by
    obtain ⟨pre, hpre⟩ := (skelReplayD_spec _ _ _ h₁).2.2
    have := congrArg List.length hpre
    simp only [List.length_append] at this
    omega
  have h := skelReplayD_price_le hd sk [] r₁.2
    (skelReplayD_spOK _ _ _ _ h₁ ⟨by simp, by simp⟩) (by rw [hroots]; simpa using hc)
    (by rw [hroots]; intro x hx; cases hx) hsk
  have := Nat.mul_le_mul_right dropByteM hp
  rw [List.length_nil, Nat.zero_mul, Nat.add_zero] at h
  omega

end

end LeanVM.Ram.Price.Ext
