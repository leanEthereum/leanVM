module

public import LeanCircuitFormal.Hash.Lanes
public import LeanCircuitFormal.Spec.Statement
public import LeanCircuit.Circuits.Common
public import Statement.Fast.Keccak

/-!
# The generator's Keccak constants

The statement seed and the empty list's digest the generator computes with its own Keccak are the
statement's. The generator's permutation `keccakF` is Keccak-f[1600] (`keccakF_toArray`, round by
round against `roundLanes`), so each constant reduces to its one padded block, which the kernel
compares.
-/

@[expose] public section

namespace LeanCircuitFormal.Hash

open LeanCircuit.Keccak LeanVM.Semantics

/-- One round of the generator's `keccakF`. -/
def genRound (a : Array UInt64) (rcr : UInt64) : Array UInt64 := Id.run do
    let mut a := a
    let mut c : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      c := c.set! x (a[x]! ^^^ a[x + 5]! ^^^ a[x + 10]! ^^^ a[x + 15]! ^^^ a[x + 20]!)
    let mut d : Array UInt64 := Array.replicate 5 0
    for x in [:5] do
      d := d.set! x (c[(x + 4) % 5]! ^^^ rotl64 c[(x + 1) % 5]! 1)
    for x in [:5] do
      for y in [:5] do
        let idx := x + 5 * y
        a := a.set! idx (a[idx]! ^^^ d[x]!)
    let mut b : Array UInt64 := Array.replicate 25 0
    for x in [:5] do
      for y in [:5] do
        let idx := x + 5 * y
        let dst := y + 5 * ((2 * x + 3 * y) % 5)
        b := b.set! dst (rotl64 a[idx]! rho[idx]!)
    for y in [:5] do
      for x in [:5] do
        let idx := x + 5 * y
        let b1 := b[((x + 1) % 5) + 5 * y]!
        let b2 := b[((x + 2) % 5) + 5 * y]!
        a := a.set! idx (b[idx]! ^^^ ((~~~b1) &&& b2))
    a := a.set! 0 (a[0]! ^^^ rcr)
    return a

/-- The generator's rotation is the statement's. -/
theorem rotl64_eq (x n : UInt64) (h : n.toNat < 64) : rotl64 x n = Keccak.rot x n.toNat := by
  unfold rotl64 Keccak.rot
  by_cases h0 : n = 0
  · subst h0; simp
  · have h1 : n.toNat ≠ 0 := by
      intro h1; apply h0; exact UInt64.toNat_inj.mp (by simpa using h1)
    simp only [beq_iff_eq, h0, ↓reduceIte, h1]
    congr 2
    · simp
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp

/-- A loop that always continues is a fold. -/
theorem forIn_id_yield {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : β → α → β) (h : ∀ a b, f a b = .yield (g b a)) : forIn l init f = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => rw [List.forIn_cons, h, List.foldl_cons, ← ih]; rfl

/-- The generator's permutation, round by round. -/
theorem keccakF_eq_foldl (a : Array UInt64) :
    keccakF a = (List.range' 0 24).foldl (fun a r ↦ genRound a rc[r]!) a := by
  dsimp only [keccakF]
  rw [Std.Legacy.Range.forIn_eq_forIn_range',
    forIn_id_yield _ _ _ (fun a r ↦ genRound a rc[r]!) (fun _ _ ↦ ?_)]
  · rfl
  · rfl

/-- **A round of the generator's `keccakF` is `roundLanes`**, on any state. -/
theorem genRound_vec (v : Vector UInt64 25) (rcr : UInt64) :
    genRound v.toArray rcr = (LeanVM.Fast.Keccak.roundLanes v rcr).toArray := by
  have hv : v = #v[v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12],
      v[13], v[14], v[15], v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23], v[24]] := by
    ext i hi; interval_cases i <;> rfl
  rw [hv]
  simp only [genRound, List.getElem!_toArray, List.getElem!_eq_getElem?_getD,
    List.getElem?_cons_succ, Array.set!_eq_setIfInBounds, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, tsub_zero, Nat.reduceAdd, Nat.add_one_sub_one, Nat.div_one,
    List.range'_succ, zero_add, List.range'_zero, List.forIn_pure_yield_eq_foldl, List.foldl_cons,
    List.length_cons, List.length_nil, Nat.ofNat_pos, getElem?_pos, List.getElem_cons_zero,
    Option.getD_some, Nat.one_lt_ofNat, List.getElem_cons_succ, Nat.reduceLT, Nat.lt_add_one,
    List.foldl_nil, UInt64.reduceToNat, rotl64_eq, Nat.mod_succ, Nat.one_mod, Nat.mod_self,
    Nat.reduceMod, mul_zero, add_zero, mul_one, Nat.reduceMul, bind_pure_comp, map_pure,
    List.size_toArray, getElem!_pos, List.getElem_toArray, List.setIfInBounds_toArray,
    List.set_cons_zero, List.set_cons_succ, rho, Nat.zero_mod, UInt64.toNat_zero,
    Array.size_setIfInBounds, Array.size_replicate, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    Array.getElem_setIfInBounds_ne, one_ne_zero, Array.getElem_setIfInBounds_self,
    OfNat.ofNat_ne_one, Nat.reduceEqDiff, Nat.succ_ne_self, OfNat.one_ne_ofNat, Id.run_pure,
    LeanVM.Fast.Keccak.roundLanes, Keccak.lane, Array.getD_eq_getD_getElem?]

theorem foldl_genRound (l : List Nat) : ∀ v : Vector UInt64 25,
    l.foldl (fun a r ↦ genRound a rc[r]!) v.toArray =
      ((l.map (rc[·]!)).foldl LeanVM.Fast.Keccak.roundLanes v).toArray := by
  induction l with
  | nil => intro v; rfl
  | cons r l ih => intro v; rw [List.foldl_cons, genRound_vec, ih]; rfl

theorem rc_eq : (List.range' 0 24).map (rc[·]!) = LeanVM.Parameters.keccakRC := by decide

/-- **The generator's permutation is Keccak-f[1600].** -/
theorem keccakF_toArray (v : Vector UInt64 25) : keccakF v.toArray = (keccakF1600 v).toArray := by
  rw [keccakF_eq_foldl, foldl_genRound, rc_eq, LeanVM.Fast.Keccak.keccakF_eq_keccakFLanes,
    LeanVM.Fast.Keccak.keccakFLanes, LeanVM.Fast.Keccak.round_eq_roundLanes]

theorem keccakF_dite (a : Array UInt64) :
    keccakF a = if h : a.size = 25 then (keccakF1600 ⟨a, h⟩).toArray else keccakF a := by
  split
  · exact keccakF_toArray ⟨a, ‹_›⟩
  · rfl

theorem size_foldl_setIfInBounds {α : Type} (g : Array α → Nat → α) (l : List Nat) :
    ∀ xs : Array α, (l.foldl (fun b a ↦ b.setIfInBounds a (g b a)) xs).size = xs.size := by
  induction l with
  | nil => intro xs; rfl
  | cons a l ih => intro xs; rw [List.foldl_cons, ih, Array.size_setIfInBounds]

/-- The generator's digest lanes of a permuted state are the statement's. -/
theorem extract_digest (v w : KeccakState) (h : v = w) :
    (keccakF1600 v).toArray.extract 0 4 =
      #v[Keccak.lane (keccakF1600 w) 0, Keccak.lane (keccakF1600 w) 1,
        Keccak.lane (keccakF1600 w) 2, Keccak.lane (keccakF1600 w) 3].toArray := by
  subst h
  apply Array.ext (by simp)
  intro i h1 h2
  simp at h1
  interval_cases i <;> simp [Keccak.lane]

open LeanVM.Protocol.KeccakHash in
/-- The state Keccak-256 permutes on a one-block input. -/
def stmtState (data : List UInt8) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then
    Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
  else Keccak.lane (Vector.replicate 25 0) i

/-- Keccak-256 of a one-block input: the first four lanes of its permuted padded block. -/
theorem keccak256_short (data : List UInt8) (h : data.length < 136) :
    LeanVM.Protocol.KeccakHash.keccak256 data =
      #v[Keccak.lane (keccakF1600 (stmtState data)) 0,
        Keccak.lane (keccakF1600 (stmtState data)) 1,
        Keccak.lane (keccakF1600 (stmtState data)) 2,
        Keccak.lane (keccakF1600 (stmtState data)) 3] := by
  simp only [LeanVM.Protocol.KeccakHash.keccak256, LeanVM.Protocol.KeccakHash.keccak256With,
    LeanVM.Protocol.KeccakHash.rate, Nat.div_eq_of_lt h, LeanVM.Protocol.KeccakHash.absorbWith,
    LeanVM.Protocol.KeccakHash.absorbBlockWith]
  rfl

theorem statementSeed_eq :
    LeanCircuit.Circuits.Common.statementSeed = LeanCircuitFormal.statementSeed.toArray := by
  have hn : "leanCircuit statement v1".toUTF8.size = 24 := by decide
  simp only [LeanCircuit.Circuits.Common.statementSeed, keccak256Lanes, hn, Nat.reduceDiv,
    zero_add, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, List.range'_one, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceDiv, List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds, Id.run_pure,
    bind_pure_comp, map_pure]
  rw [keccakF_dite]
  simp only [size_foldl_setIfInBounds, Array.size_replicate, ↓reduceDIte]
  rw [LeanCircuitFormal.statementSeed, keccak256_short _ (by decide +kernel)]
  refine extract_digest _ _ ?_
  decide +kernel

theorem emptyListDigest_eq :
    LeanCircuit.Circuits.Common.emptyListDigest =
      (LeanVM.Protocol.KeccakHash.keccak256 []).toArray := by
  simp only [LeanCircuit.Circuits.Common.emptyListDigest, keccak256Lanes, ByteArray.size_empty,
    Nat.zero_div, zero_add, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, List.range'_one, Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub,
    Nat.reduceDiv, List.foldl_cons, List.foldl_nil, Array.set!_eq_setIfInBounds, Id.run_pure,
    bind_pure_comp, map_pure]
  rw [keccakF_dite]
  simp only [size_foldl_setIfInBounds, Array.size_replicate, ↓reduceDIte]
  rw [keccak256_short _ (by decide)]
  refine extract_digest _ _ ?_
  decide +kernel

end LeanCircuitFormal.Hash

end
