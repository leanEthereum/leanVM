/-
  LeanVM.Guest.B1.KeccakClaims.CompleteAt

  `keccak_claims` complete, placed, within its frame and its `HeapBuf`: from a run of the sponge's
  state it returns a pointer to the run of the state after its squeezes and the two sums.
-/

module

public import LeanVM.Guest.B1.KeccakClaims.Complete
public import LeanVM.Guest.B1.Fs.LeafPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Core.Value.KeccakDuplex

/-!
# `keccak_claims`, placed

Its body is straight: its `HeapBuf` `r_w` of seven words (`.n 3`), then atoms loading the input
run, the words and the weights, the seven squeezes' permutations (`kc_perms`) and their challenges
(`kc_chs`), each stored in `r_w` and read back, its one frame run the last permutation's outputs from
`.n 110`
(`kc_ok`, by the kernel). On a memory holding the input run, the words, the weights, `r_w`'s
challenges and the output run, its relation holds (`keccak_claims_complete`), and every valuation of
it computes the squeezes' states (`kc_chain`), so the words it loads through `r_w` are the
challenges and `completeAtDTB_of_bufLeaf` places it with `r_w` past its frame.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- `keccak_claims`' atoms after its `HeapBuf` hint. -/
noncomputable def kcAtoms : List Atom := ((straightBody (fn% «keccak_claims»).body).getD ([], [])).1.tail

theorem kc_straight : straightBody (fn% «keccak_claims»).body =
    some (.hint (.alloc (.n 3) 7) :: kcAtoms, [.n 471, .n 472, .n 473]) := by decide +kernel

theorem kc_params : (fn% «keccak_claims»).params = [.n 0, .n 1, .n 2] := by decide +kernel

theorem kc_ok : bufLeafB (fn% «keccak_claims») kcAtoms [.n 471, .n 472, .n 473] [(0, 13), (1, 63), (2, 63)]
    3 7 470 110 471 0 13 = true := by decide +kernel

/-- The capacity cells permutation `k` reads: the five loaded through `fs0`, then the last five
outputs of the permutation before. -/
def kcCapV : ℕ → List V
  | 0 => [.n 4, .n 5, .n 6, .n 7, .n 8]
  | k + 1 => [.n (22 + 16 * k), .n (23 + 16 * k), .n (24 + 16 * k), .n (25 + 16 * k), .n (26 + 16 * k)]

/-- The seventeen inputs of permutation `k`: the zero rate, the capacity, the zero value slots. -/
def kcIns (k : ℕ) : List V :=
  [.n 10, .n 10, .n 10, .n 10, .n 10, .n 11, .n 12, .n 13] ++ kcCapV k ++ [.n 10, .n 11, .n 10, .n 11]

/-- The thirteen outputs of permutation `k`. -/
def kcOuts (k : ℕ) : List V := (List.range 13).map fun c => V.n (14 + 16 * k + c)

theorem kc_loads0 : ∀ j < 5, kcAtoms[j]? = some (.load (.n (4 + j)) (.n 0) (8 + j)) := by decide +kernel

theorem kc_consts : ∀ c < 4, kcAtoms[6 + c]? = some (.const (.n (10 + c)) 0) := by decide +kernel

theorem kc_perms : ∀ k < 7, kcAtoms[10 + 5 * k]? = some (.keccak (kcIns k) (kcOuts k) fsFlags) := by
  decide +kernel

/-- Permutation `k`'s challenge (`challenge_from_state`): `y²` at `27 + 16k`, its product with cell
`1` at `28 + 16k`, the challenge at `29 + 16k`. -/
theorem kc_chs : ∀ k < 7, kcAtoms[11 + 5 * k]? = some (.const (.n (27 + 16 * k)) (word 0 0 1)) ∧
    kcAtoms[12 + 5 * k]? = some (.mul (.n (28 + 16 * k)) (.n (27 + 16 * k)) (.n (15 + 16 * k))) ∧
    kcAtoms[13 + 5 * k]? = some (.add (.n (29 + 16 * k)) (.n (14 + 16 * k)) (.n (28 + 16 * k))) := by
  decide +kernel

/-- Every load through `r_w` is below `7`, of its challenge or of a word the challenge's store reads. -/
noncomputable def kcStoreB : Bool := kcAtoms.all fun a => match a with
  | .load d p off => decide (p ≠ .n 3) || (decide (off < 7) && (decide (d = .n (29 + 16 * off)) ||
      decide (Atom.load (.n (29 + 16 * off)) (.n 3) off ∈ kcAtoms)))
  | _ => true

theorem kc_store_ok : kcStoreB = true := by decide +kernel

theorem kc_store {d : V} {off : ℕ} (h : Atom.load d (.n 3) off ∈ kcAtoms) :
    off < 7 ∧ (d = .n (29 + 16 * off) ∨ Atom.load (.n (29 + 16 * off)) (.n 3) off ∈ kcAtoms) := by
  have := List.all_eq_true.mp kc_store_ok _ h
  dsimp only at this
  rcases Bool.or_eq_true_iff.mp this with h1 | h2
  · exact absurd rfl (of_decide_eq_true h1)
  · simpa only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] using h2

theorem sq_snoc (n : ℕ) : ∀ s : Fs, (s.squeezeN (n + 1)).2 = (s.squeezeN n).2.squeeze.2 := by
  induction n with
  | zero => intro s; rw [Fs.squeezeN_succ, Fs.squeezeN.eq_1, Fs.squeezeN.eq_1]
  | succ n ih => intro s; rw [Fs.squeezeN_succ (n + 1) s, ih, Fs.squeezeN_succ n s]

theorem sq_get (n : ℕ) : ∀ (k : ℕ) (s : Fs), k < n →
    (s.squeezeN n).1.getD k 0 = challengeOf (s.squeezeN (k + 1)).2.state := by
  induction n with
  | zero => intro k s h; omega
  | succ n ih =>
    intro k s h
    cases k with
    | zero =>
      rw [Fs.squeezeN_succ n s, Fs.squeezeN_succ 0 s, Fs.squeezeN.eq_1, List.getD_cons_zero]
      simp only [Fs.squeeze]
    | succ k =>
      rw [Fs.squeezeN_succ n s, Fs.squeezeN_succ (k + 1) s, List.getD_cons_succ]
      exact ih k s.squeeze.2 (by omega)

theorem sq_perm (k : ℕ) (s : Fs) :
    (s.squeezeN (k + 1 + 1)).2.state = (⟨(s.squeezeN (k + 1)).2.state, []⟩ : Fs).perm := by
  have hp : (s.squeezeN (k + 1)).2.pend = [] := by rw [sq_snoc, Fs.squeeze_pend]
  have e : (s.squeezeN (k + 1)).2 = ⟨(s.squeezeN (k + 1)).2.state, []⟩ := by rw [← hp]
  rw [sq_snoc (k + 1), e, Fs.squeeze]

private theorem rateOf_nil' : rateOf [] = [0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [rateOf_eq_cells [] (by simp)]
  rfl

/-- A permutation of the zero rate over `capOf X` is `X`'s sponge's. -/
theorem permOf_zeroRate (X : KeccakState) (rest : List E) :
    permOf ([0, 0, 0, 0, 0, 0, 0, 0] ++ capOf X ++ rest) = (⟨X, []⟩ : Fs).perm := by
  rw [permOf_append (by simp [capOf]), ← rateOf_nil', permOf_carried]

/-- **Every valuation of `keccak_claims`' atoms computes its squeezes**: permutation `k`'s outputs
are the cells of the state after `k + 1` squeezes from `⟨S, []⟩`, its input run's state at `fs0`. -/
theorem kc_chain {rd : Reader} {σ : Val} {S : KeccakState} (has : ∀ a ∈ kcAtoms, a.Holds rd σ)
    (hS : ReadsAt rd (σ (.n 0)) (cellsList S)) :
    ∀ k < 7, ∀ c : Fin 13, σ (.n (14 + 16 * k + c.val)) =
      cellsOfState ((⟨S, []⟩ : Fs).squeezeN (k + 1)).2.state false c := by
  have hz : ∀ c < 4, σ (.n (10 + c)) = 0 := fun c hc => has _ (List.mem_of_getElem? (kc_consts c hc))
  have hz0 : σ (.n 10) = 0 := hz 0 (by omega)
  have hz1 : σ (.n 11) = 0 := hz 1 (by omega)
  have hz2 : σ (.n 12) = 0 := hz 2 (by omega)
  have hz3 : σ (.n 13) = 0 := hz 3 (by omega)
  have hl : ∀ j < 5, σ (.n (4 + j)) = (cellsList S).getD (8 + j) 0 := fun j hj => by
    have h1 : LoadHolds rd (σ (.n 0)) (8 + j) (σ (.n (4 + j))) := has _ (List.mem_of_getElem? (kc_loads0 j hj))
    have h2 := hS (8 + j) (by simp [cellsList]; omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [cellsList]; omega), Option.getD_some]
    exact Option.some.inj (h1.2.symm.trans h2.2)
  have hstep : ∀ k < 7, ∀ X : KeccakState, (kcCapV k).map σ = capOf X →
      ∀ c : Fin 13, σ (.n (14 + 16 * k + c.val)) = cellsOfState (⟨X, []⟩ : Fs).perm false c := by
    intro k hk X hX c
    have hK : (Atom.keccak (kcIns k) (kcOuts k) fsFlags).Holds rd σ :=
      has _ (List.mem_of_getElem? (kc_perms k hk))
    have hlc : (kcCapV k).length = 5 := by cases k <;> rfl
    rw [holds_keccak_fs (by simp [kcIns, hlc]) (by simp [kcOuts])] at hK
    have hc := hK.2.2 c
    have hins : (kcIns k).map σ = [0, 0, 0, 0, 0, 0, 0, 0] ++ capOf X ++ [0, 0, 0, 0] := by
      simp only [kcIns, List.map_append, hX, List.map_cons, List.map_nil, hz0, hz1, hz2, hz3]
    rw [hins, permOf_zeroRate] at hc
    simpa [kcOuts] using hc
  intro k hk
  induction k with
  | zero =>
    refine hstep 0 (by omega) S ?_
    have hl0 : σ (.n 4) = (cellsList S).getD 8 0 := hl 0 (by omega)
    have hl1 : σ (.n 5) = (cellsList S).getD 9 0 := hl 1 (by omega)
    have hl2 : σ (.n 6) = (cellsList S).getD 10 0 := hl 2 (by omega)
    have hl3 : σ (.n 7) = (cellsList S).getD 11 0 := hl 3 (by omega)
    have hl4 : σ (.n 8) = (cellsList S).getD 12 0 := hl 4 (by omega)
    simp only [kcCapV, List.map_cons, List.map_nil, hl0, hl1, hl2, hl3, hl4]
    rfl
  | succ k ih =>
    have ih := ih (by omega)
    rw [sq_perm]
    refine hstep (k + 1) hk _ ?_
    have e : ∀ (c : Fin 13) (n : ℕ), n = 14 + 16 * k + c.val → σ (.n n) =
        cellsOfState ((⟨S, []⟩ : Fs).squeezeN (k + 1)).2.state false c := fun c n hn => hn ▸ ih c
    simp only [kcCapV, List.map_cons, List.map_nil, capOf, e 8 (22 + 16 * k) (by simp; omega),
      e 9 (23 + 16 * k) (by simp; omega), e 10 (24 + 16 * k) (by simp; omega),
      e 11 (25 + 16 * k) (by simp; omega), e 12 (26 + 16 * k) (by simp; omega)]

/-- **Every valuation of `keccak_claims`' atoms computes its challenges**: the value `29 + 16k` is
the challenge of the state after `k + 1` squeezes from `⟨S, []⟩`. -/
theorem kc_challenge {rd : Reader} {σ : Val} {S : KeccakState} (has : ∀ a ∈ kcAtoms, a.Holds rd σ)
    (hS : ReadsAt rd (σ (.n 0)) (cellsList S)) {k : ℕ} (hk : k < 7) :
    σ (.n (29 + 16 * k)) = challengeOf ((⟨S, []⟩ : Fs).squeezeN (k + 1)).2.state := by
  obtain ⟨h1, h2, h3⟩ := kc_chs k hk
  have a1 : σ (.n (27 + 16 * k)) = word 0 0 1 := has _ (List.mem_of_getElem? h1)
  have a2 : σ (.n (28 + 16 * k)) = σ (.n (27 + 16 * k)) * σ (.n (15 + 16 * k)) :=
    has _ (List.mem_of_getElem? h2)
  have a3 : σ (.n (29 + 16 * k)) = σ (.n (14 + 16 * k)) + σ (.n (28 + 16 * k)) :=
    has _ (List.mem_of_getElem? h3)
  have c0 := kc_chain has hS k hk 0
  have c1 := kc_chain has hS k hk 1
  simp only [Fin.val_zero, Fin.val_one, Nat.add_zero] at c0 c1
  rw [show 14 + 16 * k + 1 = 15 + 16 * k by omega] at c1
  rw [a3, a2, a1, c0, c1, word_y_sq, ← Value.Keccak.challengeOf_cells]

/-- The challenges `keccak_claims` squeezes from `⟨S, []⟩`, and the sponge after them. -/
def kcRs (S : KeccakState) : List E × Fs := (⟨S, []⟩ : Fs).squeezeN keccakWordBits

/-- The output words' weights. -/
def kcCs (S : KeccakState) : List E := (eqKernel (kcRs S).1).take keccakOutputWords

/-- The input words' weights. -/
def kcEs (S : KeccakState) : List E := ((eqKernel (kcRs S).1).drop keccakInputBase).take keccakInputWords

/-- **`keccak_claims` is complete, placed, within its frame and its `HeapBuf` of the seven
challenges**: on a memory holding the run of `S`'s cells at `g^fsE`, the output and input words at
`g^wE` and their weights from `⟨S, []⟩` at `g^wtE` (`kcCs`, `kcEs`), it returns a pointer to the run
of the state after the squeezes, then the input and the output sums (`runsTo_keccakClaims`: the
run of `keccakClaims outs ins` from `⟨S, []⟩`). -/
theorem keccak_claims_completeAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (hfit : Lift.RunsFit fs cert)
    (κ : ℕ) (S : KeccakState) {outs ins : List E} (ho : outs.length = keccakOutputWords)
    (hi : ins.length = keccakInputWords) (fsE wE wtE : ℕ) :
    CompleteAtDTB fs cert κ fn_idx% «keccak_claims» [(fsE, cellsList S), (wE, outs ++ ins), (wtE, kcCs S ++ kcEs S)]
      [ofK (addressOfIndex fsE), ofK (addressOfIndex wE), ofK (addressOfIndex wtE)]
      (RunOut (kcRs S).2.state [] [dot (kcEs S) ins, dot (kcCs S) outs]) (fun _ => True)
      (fs fn_idx% «keccak_claims» + 7) := by
  have hcl : (kcCs S).length = 36 := by
    simp only [kcCs, kcRs, List.length_take, eqKernel_length, squeezeN_length]; rfl
  have hel : (kcEs S).length = 27 := by
    simp only [kcEs, kcRs, List.length_take, List.length_drop, eqKernel_length, squeezeN_length]; rfl
  have hol : outs.length = 36 := ho
  have hil : ins.length = 27 := hi
  refine completeAtDTB_of_bufLeaf (coreProgram_find?_at (j := idx% «keccak_claims») rfl) kc_straight kc_ok κ
    le_rfl (fun q hq t ht => ?_) hfit fun fp =>
    ⟨[ofK (addressOfIndex (fp + cert fn_idx% «keccak_claims» (.n 110))), dot (kcEs S) ins, dot (kcCs S) outs],
      cellsList (kcRs S).2.state, (kcRs S).1, ⟨_, rfl, rfl⟩, by simp [cellsList],
      squeezeN_length _ _, rfl, fun rd _ hm => ⟨?_, fun σ hp has d off hd => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨fsE + t, Main.addr_ofK _ _, ⟨_, .head _, by simp,
        by simp only [cellsList, List.length_cons, List.length_nil]; omega⟩⟩
    · exact ⟨wE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.head _), by simp, by simp [hol, hil]; omega⟩⟩
    · exact ⟨wtE + t, Main.addr_ofK _ _, ⟨_, .tail _ (.tail _ (.head _)), by simp, by simp [hcl, hel]; omega⟩⟩
  · exact keccak_claims_complete ho hi (ptrAt_of_reads (hm (fsE, cellsList S) (by simp)))
      (hm (wE, outs ++ ins) (by simp)) (hm (fp + fs fn_idx% «keccak_claims», (kcRs S).1) (by simp)) (hm (wtE, kcCs S ++ kcEs S) (by simp))
      (stateAt_of_readsAt (hm (fp + cert fn_idx% «keccak_claims» (.n 110), cellsList (kcRs S).2.state)
        (by simp)))
  · rw [kc_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp
    have hS : ReadsAt rd (σ (.n 0)) (cellsList S) := by rw [hp.1]; exact hm (fsE, cellsList S) (by simp)
    obtain ⟨hoff, hd' | hst⟩ := kc_store hd
    · subst hd'
      rw [kc_challenge has hS hoff, kcRs, sq_get _ _ _ (by exact hoff)]
    · have h1 : LoadHolds rd (σ (.n 3)) off (σ d) := has _ hd
      have h2 : LoadHolds rd (σ (.n 3)) off (σ (.n (29 + 16 * off))) := has _ hst
      rw [Option.some.inj (h1.2.symm.trans h2.2), kc_challenge has hS hoff, kcRs,
        sq_get _ _ _ (by exact hoff)]

end
end LeanVM.Guest.B1.VerifySub
