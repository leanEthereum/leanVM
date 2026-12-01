module

public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.LinkGraph
public import LeanVM.Ram.Extractor.CompiledEntry
public import LeanVM.Ram.Price.Extractor.AsmSponge

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 forward256 RATE_256)

/-!
# Compiled prices within the models: the sponge, the seed, the skeleton's replay

The compiled prices of `AS/Fast/Sponge.lean` (`ram_compile`, `Ram/Extractor/CompiledSponge.lean`)
within the models of `AsmSponge.lean`, on a store that a transcript fills (`Vals d m`, `m < 2^129`;
`LinkGraph.lean`) and a sponge the replay reaches (`SpOK`). A forward lookup is EthLib's
`forward256`, priced at most `14000` there (`forward256C_price_le`).

* the duplex, within `duplexM = 41111`: the waiting scalars' lanes, one forward lookup;
* **`skelReplayD_price_le`**: an operation within `skelOpM 64 = 121969`, at most `64` roots;
* **`skelReplayD_roots`**: a replay appends its skeleton's commitments' shapes (`commitShapes`);
* **`bytecodeWordsF_price_le`**: within `bcPerM` an instruction and `bcBaseM`;
* **`seedD_price_le`**: EthLib's Keccak-256 of the message, a block of `136` bytes at most per
  instruction (`seedBlockM = 47851`: a block read through its closure, one forward lookup), the
  message built (`seedPerM = 139083` an instruction), the squeeze and the first permutation
  (`seedBaseM = 79067`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor
open LeanVM.Ram.Price.Ext.Gr (Vals forward256C_price_le)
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
    capture 2 = 34 ∧ capture 3 = 51 ∧ fwd256M = 14000 ∧ pendingLanesM = 13538 ∧
    duplexInputM = 26869 ∧ challengeOfM = 405 ∧ duplexM = 41111 ∧ absorbM = 45548 ∧
    squeezeM = 41936 ∧ absorbNonceM = 87637 ∧ skelOpM 64 = 121969 := by
  and_intros <;> rfl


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
      (pending.map f) + call 1 + body ≤ pendingLanesM := by
  have h := mapFlatten_le f pf pending hk hc
  have h1 := loop_mono (c := 148) hl le_rfl
  have h2 := loop_mono (c := 0) (show 4 * pending.length ≤ 16 by omega) le_rfl
  have h3 := loop_mono (c := stop) hl le_rfl
  simp only [loop, pendingLanesM] at h h1 h2 h3 ⊢
  kit_omega [sponge_atoms]

/-- `pendingLanes`: four lanes a scalar. -/
theorem pendingLanes_price_le {pending : List (E × ℕ)} (hl : pending.length ≤ 4)
    (ht : ∀ p ∈ pending, p.2 < 2 ^ 64) : pendingLanes.c0.price pending ≤ pendingLanesM := by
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
theorem duplexInputD_price_le {sp : Sponge} (h : SpOK sp) :
    duplexInputD.c0.price sp ≤ duplexInputM := by
  have := pendingLanes_price_le h.1 h.2
  have := pendingLanes_length sp.pending
  have := h.1
  rw [duplexInputD.c0.price_eq, length_ofFnFrom]
  calc _ ≤ field + pendingLanesM + call 1 + arrOfList (pendingLanes sp.pending).length + closure 2 +
        loop 25 33 + call 3 + arrOfList 25 + letIn + body := by
        gcongr
        refine ofFnFrom_zero_le _ _ (by norm_num) fun i ↦ ?_
        have := op_lt_le_word (a := i) (show 16 < 2 ^ 64 by norm_num)
        rw [duplexInputD.c0.lam0.price_eq]
        split_ifs <;> kit_omega [sponge_atoms]
    _ ≤ duplexInputM := by
      simp only [duplexInputM, loop, arrOfList, A] at *
      kit_omega [sponge_atoms]

/-- `duplexD d sp`: the input, the lookup. -/
theorem duplexD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129) {sp : Sponge}
    (h : SpOK sp) :
    duplexD.c0.price d sp ≤ duplexM := by
  have := duplexInputD_price_le h
  have := forward256C_price_le hd hm (duplexInputD sp)
  rw [duplexD.c0.price_eq]
  rcases forward256 d (duplexInputD sp) with _ | v <;> dsimp only <;> kit_omega [sponge_atoms]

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
theorem absorbD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129) {sp : Sponge}
    (h : SpOK sp) (x : E)
    (tag : ℕ) : absorbD.c0.price d sp x tag ≤ absorbM := by
  have h1 := (length_le sp.pending (by have := h.1; omega)).trans (loop_mono h.1 le_rfl)
  have h2 := (append_le [(x, tag)] sp.pending).trans (loop_mono h.1 le_rfl)
  have h3 := op_le_word (o := .equal) (a := sp.pending.length) (b := rateScalars)
    (by have := h.1; omega) (by decide)
  have h4 := duplexD_price_le hd hm h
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

/-- `challengeOf s`: two lanes read, two limbs. -/
theorem challengeOf_price_le (s : State) :
    Auto.LeanVM.Protocol.Compile.challengeOf.c0.price s ≤ challengeOfM := by
  have h0 : Fin.ofNat.c2.price 0 = 46 := by rfl
  have h1 : Fin.ofNat.c2.price 1 = 46 := by rfl
  rw [Auto.LeanVM.Protocol.Compile.challengeOf.c0.price_eq, h0, h1]
  decide

/-- `squeezeD d sp`: the ground challenge, or a duplex. -/
theorem squeezeD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129) {sp : Sponge}
    (h : SpOK sp) :
    squeezeD.c0.price d sp ≤ squeezeM := by
  have := duplexD_price_le hd hm h
  rw [squeezeD.c0.price_eq]
  rcases sp.ground with _ | g
  · rcases hv : duplexD d sp with _ | v <;> dsimp only
    · kit_omega [sponge_atoms]
    · have := challengeOf_price_le v.state
      kit_omega [sponge_atoms]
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
theorem absorbNonceD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129)
    {sp : Sponge} (h : SpOK sp) (n : E) :
    absorbNonceD.c0.price d sp n ≤ absorbNonceM := by
  have := absorbD_price_le hd hm h n dsPowNonce
  rw [absorbNonceD.c0.price_eq]
  rcases hv : absorbD d sp n dsPowNonce with _ | v
  · dsimp only; kit_omega [sponge_atoms]
  · have := duplexD_price_le hd hm (spOK_of_absorbD h (by decide) hv)
    dsimp only
    rcases hw : duplexD d v with _ | w <;> dsimp only
    · kit_omega [sponge_atoms]
    · have := challengeOf_price_le w.state
      kit_omega [sponge_atoms]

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

theorem skelLam0_price_le (x : E) (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam0.price x r + capture 1 ≤ 214 := by
  rw [skelReplayDC.lam0.price_eq]; kit_omega [sponge_atoms]

theorem skelLam1_price_le (c : E × Sponge) (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam1.price c r + capture 1 ≤ 232 := by
  rw [skelReplayDC.lam1.price_eq]; kit_omega [sponge_atoms]

theorem skelLam2_price_le (r : List EvP × VerifierProgramState) :
    skelReplayDC.lam2.price r + capture 0 ≤ 172 := by
  rw [skelReplayDC.lam2.price_eq]; kit_omega [sponge_atoms]

theorem digestFromHalves_price_le (h : E × E) :
    KeccakHash.digestFromHalves.c0.price h ≤ 451 := by
  rw [KeccakHash.digestFromHalves.c0.price_eq]; kit_omega [sponge_atoms]

/-- **The skeleton's replay**: within the model's operation (`skelOpM 64`), its sponge reachable,
at most `64` roots in all. -/
theorem skelReplayD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129) :
    ∀ (sk : List Op)
    (s : VerifierProgramState), SpOK s.sponge →
      s.roots.length + (commitShapes sk).length ≤ 64 →
      skelReplayDC.price d sk s ≤ sk.length * skelOpM 64 + 116
  | [], s, _, _ => by rw [skelReplayDC.price_eq]; dsimp only; kit_omega [sponge_atoms]
  | op :: sk, ⟨sp, stream, openings, roots⟩, hs, hr => by
    have ih := skelReplayD_price_le hd hm sk
    have hO (f : List EvP × VerifierProgramState → List EvP × VerifierProgramState)
        (pf : List EvP × VerifierProgramState → ℕ) (c : ℕ) (h : ∀ r, pf r ≤ c) o :=
      optionMap_le f pf o h
    have hop : skelOpM 64 = 121969 := rfl
    rw [skelReplayDC.price_eq]
    rw [hop] at ih ⊢
    cases op with
    | read =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases stream with _ | ⟨x, xs⟩
      · dsimp only; kit_omega [sponge_atoms]
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hm hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih ⟨v, xs, openings, roots⟩ (spOK_of_absorbD hs (by decide) hv)
            (by simpa [commitShapes] using hr)
          have := hO (fun r ↦ ((some x, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam0.price x r + capture 1) _ (skelLam0_price_le x)
            (skelReplayD d sk ⟨v, xs, openings, roots⟩)
          dsimp only
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | sample =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      have hS := squeezeD_price_le hd hm hs
      rcases hv : squeezeD d sp with _ | c
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih ⟨c.2, stream, openings, roots⟩ (spOK_of_squeezeD hs hv)
          (by simpa [commitShapes] using hr)
        have := hO (fun r ↦ ((none, some c.1) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam1.price c r + capture 1) _ (skelLam1_price_le c)
          (skelReplayD d sk ⟨c.2, stream, openings, roots⟩)
        dsimp only
        kit_omega [sponge_atoms]
    | grind b =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases stream with _ | ⟨x, xs⟩
      · dsimp only; kit_omega [sponge_atoms]
      rcases hg : sp.ground with _ | g
      · have hA := absorbNonceD_price_le hd hm hs x
        dsimp only
        rcases hv : absorbNonceD d sp x with _ | c
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih ⟨c.2, xs, openings, roots⟩ (spOK_of_absorbNonceD hv)
            (by simpa [commitShapes] using hr)
          have := hO (fun r ↦ ((none, none) :: r.1, r.2))
            (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
            (skelReplayD d sk ⟨c.2, xs, openings, roots⟩)
          dsimp only
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | commit h w =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      simp only [commitShapes, List.length_cons] at hr
      rcases stream with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · dsimp only; kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hm hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms]
        have hv' := spOK_of_absorbD hs (by decide) hv
        have hB := absorbD_price_le hd hm hv' y dsObserve
        dsimp only
        rcases hw : absorbD d v y dsObserve with _ | u
        · dsimp only; kit_omega [sponge_atoms]
        have hl : (roots ++ [(KeccakHash.digestFromHalves (x, y), h, w)]).length +
            (commitShapes sk).length ≤ 64 := by
          rw [List.length_append, List.length_singleton]
          omega
        have hR := ih ⟨u, ys, openings, roots ++ [(KeccakHash.digestFromHalves (x, y), h, w)]⟩
          (spOK_of_absorbD hv' (by decide) hw) hl
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk ⟨u, ys, openings, roots ++
            [(KeccakHash.digestFromHalves (x, y), h, w)]⟩)
        have := digestFromHalves_price_le (x, y)
        have := (append_le [(KeccakHash.digestFromHalves (x, y), h, w)] roots).trans
          (loop_mono (show roots.length ≤ 64 by omega) le_rfl)
        dsimp only
        kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | query =>
      dsimp only at hs hr ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
      rcases openings with _ | ⟨o, os⟩
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih ⟨sp, stream, os, roots⟩ hs (by simpa [commitShapes] using hr)
        have := hO (fun r ↦ ((none, none) :: r.1, r.2))
          (fun r ↦ skelReplayDC.lam2.price r + capture 0) _ skelLam2_price_le
          (skelReplayD d sk ⟨sp, stream, os, roots⟩)
        dsimp only
        kit_omega [sponge_atoms]

/-- **The replay's roots**: it appends its skeleton's commitments' shapes, and keeps the sponge
reachable. -/
theorem skelReplayD_roots {d : Dict} : ∀ (sk : List Op) (s : VerifierProgramState)
    (r : List EvP × VerifierProgramState), skelReplayD d sk s = some r →
      r.2.roots.map Prod.snd = s.roots.map Prod.snd ++ commitShapes sk ∧
        (SpOK s.sponge → SpOK r.2.sponge)
  | [], s, r, h => by
    simp only [skelReplayD, Option.some.injEq] at h
    subst h
    exact ⟨by simp [commitShapes], id⟩
  | op :: sk, ⟨sp, stream, openings, roots⟩, r, h => by
    cases op with
    | read =>
      rcases stream with _ | ⟨x, xs⟩
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbD d sp x dsObserve with _ | v
        · simp [skelReplayD, hg, hv] at h
        · simp only [skelReplayD, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
          exact ⟨by simpa [commitShapes] using e,
            fun h0 ↦ hs (spOK_of_absorbD h0 (by decide) hv)⟩
      · simp [skelReplayD, hg] at h
    | sample =>
      simp only [skelReplayD] at h
      rcases hv : squeezeD d sp with _ | c
      · simp [hv] at h
      · simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
        exact ⟨by simpa [commitShapes] using e, fun h0 ↦ hs (spOK_of_squeezeD h0 hv)⟩
    | grind b =>
      rcases stream with _ | ⟨x, xs⟩
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbNonceD d sp x with _ | c
        · simp [skelReplayD, hg, hv] at h
        · simp only [skelReplayD, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
          exact ⟨by simpa [commitShapes] using e, fun _ ↦ hs (spOK_of_absorbNonceD hv)⟩
      · simp [skelReplayD, hg] at h
    | commit ht w =>
      rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp [skelReplayD] at h
      · simp [skelReplayD] at h
      rcases hg : sp.ground with _ | g
      · rcases hv : absorbD d sp x0 dsObserve with _ | v
        · simp [skelReplayD, hg, hv] at h
        rcases hu : absorbD d v x1 dsObserve with _ | u
        · simp [skelReplayD, hg, hv, hu] at h
        simp only [skelReplayD, hg, hv, hu, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
        refine ⟨by simpa [commitShapes] using e, fun h0 ↦ hs ?_⟩
        exact spOK_of_absorbD (spOK_of_absorbD h0 (by decide) hv) (by decide) hu
      · simp [skelReplayD, hg] at h
    | query =>
      rcases openings with _ | ⟨o, os⟩
      · simp [skelReplayD] at h
      simp only [skelReplayD, Option.map_eq_some_iff] at h
      obtain ⟨r', h', rfl⟩ := h
      obtain ⟨e, hs⟩ := skelReplayD_roots sk _ r' h'
      exact ⟨by simpa [commitShapes] using e, hs⟩

theorem startState_roots (π : Proof) (seed : State) : (startState π seed).roots = [] := rfl

theorem spOK_startState (π : Proof) (seed : State) : SpOK (startState π seed).sponge :=
  ⟨by simp [startState], by simp [startState]⟩

theorem commitShapes_skSizes : commitShapes skSizes = [] := by
  unfold skSizes
  generalize 2 + tables.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, commitShapes, ih]
    intro _ _ h
    cases h

theorem skSizes_length : skSizes.length = 2 + tables.length := List.length_replicate

/-! ## Small constants -/

theorem finOfNat_price_le {a : ℕ} (ha : a < 4) : Fin.ofNat.c1.price a ≤ 47 := by
  have := op_le_word (o := .modulo) (a := a) (b := 4) (by omega) (by decide)
  rw [Fin.ofNat.c1.price_eq]; price_omega

/-- **`publicInputDigest`**: four lanes. -/
theorem publicInputDigest_price_le (input : PublicInput) :
    LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price input ≤ 863 := by
  have := finOfNat_price_le (a := 0) (by decide)
  have := finOfNat_price_le (a := 1) (by decide)
  have := finOfNat_price_le (a := 2) (by decide)
  have := finOfNat_price_le (a := 3) (by decide)
  rw [LeanVM.Ram.Auto.LeanVM.publicInputDigest.c0.price_eq]; price_omega

/-- **`startState`**. -/
theorem startState_price_le (π : Proof) (seed : State) :
    LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price π seed ≤ 171 := by
  rw [LeanVM.Ram.Auto.LeanVM.Protocol.EndToEnd.Sound.startState.c0.price_eq]; price_omega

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


/-! ## The seed -/

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- `laneAt bytes i`: eight bytes at `i`. -/
theorem laneAt_price_le (bytes : ByteArray) {i : ℕ} (hi : i < 2 ^ 64) :
    laneAt.c0.price bytes i ≤ laneAtM := by
  have h (k : ℕ) (hk : k < 2 ^ 64 := by norm_num) := op_le_word (o := .add) (a := i) (b := k) hi hk
  rw [laneAt.c0.price_eq]
  unfold laneAtM
  have := h 1; have := h 2; have := h 3; have := h 4; have := h 5; have := h 6; have := h 7
  price_omega

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- `blockLane` of a lane in the rate: the read of the message. -/
theorem blockLane_price_le {rate : ℕ} (hr : rate = 136) (read : ℕ → UInt64) {pread : ℕ → ℕ}
    {start i : ℕ} (hs : start + 8 * i + 8 < 2 ^ 64) (hi : 8 * i + 8 ≤ rate)
    (hp : ∀ j < 2 ^ 64, pread j ≤ readLaneM) :
    blockLane.c0.price rate read pread start i ≤ blockLaneM := by
  have h1 := op_le_word (o := .multiply) (a := 8) (b := i) (by omega) (by omega)
  have h2 := op_le_word (o := .add) (a := 8 * i) (b := 8) (by omega) (by omega)
  have h3 := op_le_word (o := .lessThan) (a := rate) (b := 8 * i + 8) (by omega) (by omega)
  have h4 := op_le_word (o := .add) (a := start) (b := 8 * i) (by omega) (by omega)
  have h5 := hp (start + 8 * i) (by omega)
  rw [blockLane.c0.price_eq]
  simp only [hi, ↓reduceIte]
  unfold blockLaneM
  price_omega

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- `blockLane` of a lane in the capacity. -/
theorem blockLaneZero_price_le {rate : ℕ} (hr : rate = 136) (read : ℕ → UInt64) {pread : ℕ → ℕ}
    {start i : ℕ} (hi : i < 25) (hn : ¬ 8 * i + 8 ≤ rate) :
    blockLane.c0.price rate read pread start i ≤ blockLaneZeroM := by
  have h1 := op_le_word (o := .multiply) (a := 8) (b := i) (by omega) (by omega)
  have h2 := op_le_word (o := .add) (a := 8 * i) (b := 8) (by omega) (by omega)
  have h3 := op_le_word (o := .lessThan) (a := rate) (b := 8 * i + 8) (by omega) (by omega)
  rw [blockLane.c0.price_eq]
  simp only [hn, ↓reduceIte]
  unfold blockLaneZeroM
  price_omega

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- **`absorbBlock` at the rate `136`**: `17` lanes read, `8` zero. -/
theorem absorbBlock_price_le {rate : ℕ} (hr : rate = 136) (S : State) (read : ℕ → UInt64)
    {pread : ℕ → ℕ} {start : ℕ} (hs : start + 200 < 2 ^ 64)
    (hp : ∀ j < 2 ^ 64, pread j ≤ readLaneM) :
    absorbBlock.c0.price rate S read pread start ≤ absorbBlockM := by
  have f (i : ℕ) (hi : i < 17) := blockLane_price_le hr read (pread := pread) (start := start)
    (i := i) (by omega) (by omega) hp
  have z (i : ℕ) (hi : 17 ≤ i) (hj : i < 25) := blockLaneZero_price_le hr read (pread := pread)
    (start := start) hj (by omega)
  rw [absorbBlock.c0.price_eq]
  unfold absorbBlockM
  have := f 0 (by norm_num); have := f 1 (by norm_num); have := f 2 (by norm_num)
  have := f 3 (by norm_num); have := f 4 (by norm_num); have := f 5 (by norm_num)
  have := f 6 (by norm_num); have := f 7 (by norm_num); have := f 8 (by norm_num)
  have := f 9 (by norm_num); have := f 10 (by norm_num); have := f 11 (by norm_num)
  have := f 12 (by norm_num); have := f 13 (by norm_num); have := f 14 (by norm_num)
  have := f 15 (by norm_num); have := f 16 (by norm_num)
  have := z 17 (by norm_num) (by norm_num); have := z 18 (by norm_num) (by norm_num)
  have := z 19 (by norm_num) (by norm_num); have := z 20 (by norm_num) (by norm_num)
  have := z 21 (by norm_num) (by norm_num); have := z 22 (by norm_num) (by norm_num)
  have := z 23 (by norm_num) (by norm_num); have := z 24 (by norm_num) (by norm_num)
  price_omega

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- **`xorBlockByte` at the rate `136`**, a byte of the block: its lane `i = p / 8 < 17`, the
`25` lanes each tested against `i` (`Rewrite.stateXorLane`), one of them XORed. -/
theorem xorBlockByte_price_le {rate : ℕ} (hr : rate = 136) (S : State) {p : ℕ} (hp : p < 136)
    (b : UInt8) : xorBlockByte.c0.price rate S p b ≤ xorByteM := by
  have h1 := op_le_word (o := .divide) (a := p) (b := 8) (by omega) (by omega)
  have h2 := op_le_word (o := .multiply) (a := 8) (b := p / 8) (by omega) (by omega)
  have h3 := op_le_word (o := .add) (a := 8 * (p / 8)) (b := 8) (by omega) (by omega)
  have h4 := op_le_word (o := .lessThan) (a := rate) (b := 8 * (p / 8) + 8) (by omega) (by omega)
  have h5 := op_le_word (o := .modulo) (a := p) (b := 8) (by omega) (by omega)
  have h6 := op_le_word (o := .multiply) (a := 8) (b := p % 8) (by omega) (by omega)
  have h7 := op_le_word (o := .bitwiseAnd) (a := 8 * (p % 8)) (b := 18446744073709551615)
    (by omega) (by norm_num)
  have e (k : ℕ) (hk : k < 2 ^ 64 := by norm_num) : op .equal (p / 8) k ≤ word :=
    op_le_word (o := .equal) (a := p / 8) (b := k) (by omega) hk
  have := e 0; have := e 1; have := e 2; have := e 3; have := e 4; have := e 5; have := e 6
  have := e 7; have := e 8; have := e 9; have := e 10; have := e 11; have := e 12; have := e 13
  have := e 14; have := e 15; have := e 16; have := e 17; have := e 18; have := e 19; have := e 20
  have := e 21; have := e 22; have := e 23; have := e 24
  rw [xorBlockByte.c0.price_eq]
  unfold xorByteM xorLaneM
  simp only [show 8 * (p / 8) + 8 ≤ rate by omega, ↓reduceIte]
  have hi : p / 8 < 17 := by omega
  generalize p / 8 = i at *
  interval_cases i <;> simp only [Nat.reduceEqDiff, ↓reduceIte] <;> price_omega

theorem bytesOfLane_price_eq (v : UInt64) :
    LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal.bytesOfLane.c0.price v =
      22 * word + 8 * ctor 2 + body := by
  rw [LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal.bytesOfLane.c0.price_eq]
  omega

theorem flatMap_toBytes_length : ∀ l : List K, (l.flatMap K.toBytes).length = 8 * l.length
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.length_append, flatMap_toBytes_length l, List.length_cons]
    simp [K.toBytes]
    ring

theorem bytecodeWordsF_length (prog : LeanIsaProgram) :
    (bytecodeWordsF prog).length = 16 * 2 ^ prog.logSize := by
  simp only [bytecodeWordsF, Array.getD_eq_getD_getElem?, Array.size_ofFn, Fin.is_lt,
    getElem?_pos, Array.getElem_ofFn, Fin.eta, Option.getD_some, Fin.getElem_fin,
    List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
    List.reduceReplicate, List.sum_cons, List.sum_nil, add_zero]
  omega

theorem seedLen_eq (prog : LeanIsaProgram) :
    (versionTag ++ (bytecodeWordsF prog).flatMap K.toBytes).length =
      9 + 2 ^ (prog.logSize + 7) := by
  rw [List.length_append, flatMap_toBytes_length, bytecodeWordsF_length, versionTag_eq, pow_add]
  simp only [List.length_cons, List.length_nil]
  omega

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- **The blocks of the absorption**: a forward lookup and a block each. -/
theorem absorbBlocks_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129)
    (read : ℕ → UInt64) {pread : ℕ → ℕ} (hp : ∀ j < 2 ^ 64, pread j ≤ readLaneM) :
    ∀ (n start : ℕ) (S : State), start + 136 * n + 200 < 2 ^ 64 →
      absorbBlocks.ramSpecD_0.c0.price d RATE_256 read pread n
        start S ≤ n * seedBlockM + (word + ctor 1 + case + body)
  | 0, start, S, _ => by
    have := op_eq0_le_word (a := 0) (by norm_num)
    rw [absorbBlocks.ramSpecD_0.c0.price_eq]
    simp only [Nat.rec_zero, Nat.zero_mul, Nat.zero_add]
    price_omega
  | n + 1, start, S, hs => by
    have ha := absorbBlock_price_le (rate := RATE_256) rfl S read
      (pread := pread) (start := start) (by omega) hp
    have hf := forward256C_price_le hd hm
      (EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock
        RATE_256 S read start)
    have h1 := op_eq0_le_word (a := n + 1) (by omega)
    have h2 := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by norm_num)
    have h3 := op_le_word (o := .add) (a := start) (b := RATE_256)
      (by omega) (by norm_num [RATE_256])
    rw [absorbBlocks.ramSpecD_0.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    have hB : seedBlockM = 47851 := rfl
    have hA : absorbBlockM = 33471 := rfl
    rw [hA] at ha
    rw [hB]
    rcases forward256 d (EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock
        RATE_256 S read start) with _ | v
    · price_omega
    · have ih := absorbBlocks_price_le hd hm read hp n
        (start + RATE_256) v (by
          have : RATE_256 = 136 := rfl
          omega)
      rw [hB] at ih
      price_omega

theorem bytes_size (l : List UInt8) : ({ data := List.toArray l } : ByteArray).size = l.length := by
  simp [ByteArray.size]

open LeanVM.Ram.Auto.EthLib.Cryptography.Hash.Keccak.Internal in
/-- The seed's message is read through a closure over its bytes: a lane costs `readLaneM`. -/
theorem seedRead_le (bytes : ByteArray) : ∀ j < 2 ^ 64,
    seedDC.lam1.price bytes j + capture 1 ≤ readLaneM := fun j hj ↦ by
  have := laneAt_price_le bytes hj
  rw [seedDC.lam1.price_eq]
  unfold readLaneM
  price_omega

/-- **The seed**: within the model, on every store a transcript fills. -/
theorem seedD_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129)
    (prog : LeanIsaProgram) (pd : Lanes4) :
    seedDC.price d (bytecodeWordsF prog) pd ≤ 2 ^ prog.logSize * seedPerM + seedBaseM := by
  have hN := bytecodeWordsF_length prog
  have hℓ' := prog.logSize_le
  unfold maxLogBytecode at hℓ'
  have hℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hℓ'
  have hdl := seedLen_eq prog
  have h128 : 2 ^ (prog.logSize + 7) = 128 * 2 ^ prog.logSize := by rw [pow_add]; ring
  rw [h128] at hdl
  have hsz : ({ data := List.toArray (versionTag ++ List.flatMap K.toBytes
      (bytecodeWordsF prog)) } : ByteArray).size = 9 + 128 * 2 ^ prog.logSize := by
    rw [bytes_size, hdl]
  rw [seedDC.price_eq]
  generalize hBdef : ({ data := List.toArray (versionTag ++ List.flatMap K.toBytes
    (bytecodeWordsF prog)) } : ByteArray) = B at hsz ⊢
  have hrate : RATE_256 = 136 := rfl
  have hn : B.size / RATE_256 ≤ 2 ^ prog.logSize := by
    rw [hrate]; omega
  have hn' : 136 * (B.size / RATE_256) + 200 < 2 ^ 64 := by
    rw [hrate]; omega
  refine le_trans (b := 9 * ctor 2 + closure 0 + loop (16 * 2 ^ prog.logSize) toBytesM +
    call 2 + (loop (128 * 2 ^ prog.logSize) 0 + loop (16 * 2 ^ prog.logSize) stop) + call 1 +
    loop 9 0 + call 2 + arrOfList (9 + 128 * 2 ^ prog.logSize) + ctor 1 + (arrSize + fields 1) +
    case + word + closure 1 + arrReplicate 25 +
    (2 ^ prog.logSize * seedBlockM + (word + ctor 1 + case + body)) + call 6 + seedTailM + case +
    letIn + letIn + (fwd256M + call 2 + fields 1) + case +
    (4 * arrGet + ctor 4 + ctor 1 + fields 1) + case + letIn +
    (8 * field + 25 * ctor 2 + arrOfList 25 + fwd256M + call 2 + fields 1) + case + body) ?_ ?_
  · gcongr
    · omega
    · refine (map_le _ _ _ fun a _ ↦ ?_).trans_eq (by rw [hN])
      rw [seedDC.lam0.price_eq, bytesOfLane_price_eq]
      unfold toBytesM
      price_omega
    · refine (flatten_le _).trans (Nat.add_le_add (loop_mono ?_ le_rfl) (loop_mono ?_ le_rfl))
      · refine (flatten_map_length_le _ (k := 8) (fun a ↦ ?_) _).trans (by rw [hN]; omega)
        simp [K.toBytes]
      · simp [hN]
    · exact (append_le _ _).trans_eq (by rw [versionTag_eq]; rfl)
    · exact le_of_eq (by rw [hdl])
    · exact op_le_word (by omega) (by norm_num [RATE_256])
    · exact (absorbBlocks_price_le hd hm _ (seedRead_le B) _ 0 State.zero (by omega)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _)
    · refine optCases_le fun val ↦ ?_
      have h1 := op_le_word (o := .multiply) (a := RATE_256)
        (b := B.size / RATE_256) (by rw [hrate]; omega) (by rw [hrate]; omega)
      have h2 := absorbBlock_price_le (rate := RATE_256) rfl val
        (EthLib.Cryptography.Hash.Keccak.Internal.laneAt B) (start := RATE_256 *
          (B.size / RATE_256)) (by rw [hrate]; omega) (seedRead_le B)
      have h3 := op_le_word (o := .modulo) (a := B.size) (b := RATE_256)
        (by omega) (by rw [hrate]; omega)
      have h4 := xorBlockByte_price_le (rate := RATE_256) rfl
        (EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock RATE_256
          val (EthLib.Cryptography.Hash.Keccak.Internal.laneAt B)
          (RATE_256 * (B.size / RATE_256)))
        (p := B.size % RATE_256) (by rw [hrate]; omega) 1
      have h5 := op_le_word (o := .truncatedSubtract) (a := RATE_256)
        (b := 1) (by rw [hrate]; omega) (by omega)
      have h6 := xorBlockByte_price_le (rate := RATE_256) rfl
        (EthLib.Cryptography.Hash.Keccak.Internal.xorBlockByte RATE_256
          (EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock
            RATE_256 val (EthLib.Cryptography.Hash.Keccak.Internal.laneAt B)
            (RATE_256 * (B.size / RATE_256)))
          (B.size % RATE_256) 1)
        (p := RATE_256 - 1) (by rw [hrate]; omega) 128
      unfold seedTailM
      price_omega
    · exact optCases_le fun val ↦ by
        have := forward256C_price_le hd hm val
        unfold fwd256M
        price_omega
    · exact optCases_le fun val ↦ le_rfl
    · exact optCases_le fun val ↦ by
        have := forward256C_price_le hd hm (seedInput val pd)
        unfold fwd256M
        price_omega
  · have hP : seedPerM = 139083 := rfl
    have hBase : seedBaseM = 79067 := rfl
    have hbw : toBytesM = 863 := rfl
    have hbl : seedBlockM = 47851 := rfl
    have htl : seedTailM = 42463 := rfl
    rw [hP, hBase]
    simp only [hbw, hbl, htl, fwd256M, loop]
    generalize 2 ^ prog.logSize = N
    price_omega

/-! ## The extractor's two replays -/

/-- **The sizes' replay**, from the start state. -/
theorem skelReplayD_sizes_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129)
    (π : Proof) (seed : State) :
    skelReplayDC.price d skSizes (startState π seed) ≤ skSizes.length * skelOpM 64 + 116 :=
  skelReplayD_price_le hd hm _ _ (spOK_startState π seed) (by
    rw [startState_roots, commitShapes_skSizes]; decide)

/-- **The body's replay**, from where the sizes' replay left: at most `64` commitments. -/
theorem skelReplayD_body_price_le {d : Dict} {m : ℕ} (hd : Vals d m) (hm : m < 2 ^ 129)
    {π : Proof} {seed : State}
    {r₁ : List EvP × VerifierProgramState}
    (h₁ : skelReplayD d skSizes (startState π seed) = some r₁)
    (sk : List Op) (hc : (commitShapes sk).length ≤ 64) :
    skelReplayDC.price d sk r₁.2 ≤ sk.length * skelOpM 64 + 116 := by
  obtain ⟨e, hs⟩ := skelReplayD_roots _ _ _ h₁
  rw [startState_roots, commitShapes_skSizes] at e
  have : r₁.2.roots.length = 0 := by
    rw [← List.length_map (f := Prod.snd), e]; rfl
  exact skelReplayD_price_le hd hm _ _ (hs (spOK_startState π seed)) (by omega)

end

end LeanVM.Ram.Price.Ext
