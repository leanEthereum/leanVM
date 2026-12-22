module

public import ProverAsm.Model.Ntt.Drivers.Encode
public import Mathlib.Data.List.Forall2

/-!
# The rows read back

`AdditiveNttF64::rows(codeword, msg, positions)` (`crates/prover/pcs/src/ntt/openings.rs`): the rows
at the sorted `positions` of what an encode kept, back to back.

- `Codeword::Whole`: the rows copied out (`gather_rows`).
- `Codeword::BeforeDeep`: each sub-block of `2^log_sub` rows holding a queried row finishes its deep
  layers in scratch, only the blocks of the queried rows (`run_layers` with `live`), and the queried
  rows are copied out (`finished_rows`, `built_rows`).

`built_rows` groups the positions by their block (`chunk_by`, `blockRuns`) and runs one pool task per
group (`parallel::chunks_mut` over the groups): the site's disjointness obligation is that group `i`
writes only its own rows of the output, from its own scratch. A task's scratch on entry is the
pool's (`scratch i`), and no result depends on it.

`rows_whole` and `rows_beforeDeep`: the rows read back are the codeword's.
-/

@[expose] public section

namespace ProverAsm.Model.Ntt

open LeanVM.Parameters LeanVM.Prover

/-- A row: its words by lane. -/
abbrev Row := Nat → K

/-- The key of a run: its first element's. -/
def runKey {α : Type} (key : α → Nat) (run : List α) : Nat := (run.head?.map key).getD 0

/-- `chunk_by(|a, b| key(a) == key(b))`: the maximal runs of consecutive elements with one key. -/
def blockRuns {α : Type} (key : α → Nat) : List α → List (List α)
  | [] => []
  | q :: rest =>
    match blockRuns key rest with
    | run :: runs => if runKey key run = key q then (q :: run) :: runs else [q] :: run :: runs
    | [] => [[q]]

/-- `Vec::dedup`: consecutive equal elements kept once. -/
def dedupConsec : List Nat → List Nat
  | [] => []
  | a :: rest =>
    match dedupConsec rest with
    | b :: bs => if a = b then b :: bs else a :: b :: bs
    | [] => [a]

/-! ## The runs -/

theorem flatten_blockRuns {α : Type} (key : α → Nat) : ∀ l : List α, (blockRuns key l).flatten = l
  | [] => rfl
  | q :: rest => by
    have ih := flatten_blockRuns key rest
    unfold blockRuns
    split
    · rename_i run runs h
      rw [h] at ih
      split <;> simp_all
    · rename_i h
      rw [h] at ih
      simp_all

theorem ne_nil_of_mem_blockRuns {α : Type} (key : α → Nat) :
    ∀ (l : List α), ∀ run ∈ blockRuns key l, run ≠ []
  | [], _, h => absurd h List.not_mem_nil
  | q :: rest, run', hrun => by
    have ih := ne_nil_of_mem_blockRuns key rest
    unfold blockRuns at hrun
    split at hrun
    · rename_i run runs h
      rw [h] at ih
      split at hrun
      · rcases List.mem_cons.1 hrun with rfl | hrun
        · simp
        · exact ih run' (List.mem_cons_of_mem _ hrun)
      · rcases List.mem_cons.1 hrun with rfl | hrun
        · simp
        · exact ih run' hrun
    · simp at hrun; subst hrun; simp

theorem key_of_mem_blockRuns {α : Type} (key : α → Nat) :
    ∀ (l : List α), ∀ run ∈ blockRuns key l, ∀ q ∈ run, key q = runKey key run
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | q :: rest, run', hrun, x, hx => by
    have ih := key_of_mem_blockRuns key rest
    unfold blockRuns at hrun
    split at hrun
    · rename_i run runs h
      rw [h] at ih
      split at hrun
      · rename_i hk
        rcases List.mem_cons.1 hrun with rfl | hrun
        · rcases List.mem_cons.1 hx with rfl | hx
          · rfl
          · rw [ih run List.mem_cons_self x hx, hk]; rfl
        · exact ih run' (List.mem_cons_of_mem _ hrun) x hx
      · rcases List.mem_cons.1 hrun with rfl | hrun
        · simp at hx; subst hx; rfl
        · exact ih run' hrun x hx
    · simp at hrun; subst hrun; simp at hx; subst hx; rfl

theorem map_runKey_blockRuns (key : Nat → Nat) :
    ∀ l : List Nat, (blockRuns key l).map (runKey key) = dedupConsec (l.map key)
  | [] => rfl
  | q :: rest => by
    have ih := map_runKey_blockRuns key rest
    simp only [blockRuns, List.map_cons, dedupConsec]
    split
    · rename_i run runs h
      rw [h, List.map_cons] at ih
      rw [← ih]
      split
      · rename_i hk
        simp only [runKey] at hk
        simp [runKey, hk]
      · rename_i hk
        simp only [runKey] at hk
        simp [runKey, Ne.symm hk]
    · rename_i h
      rw [h, List.map_nil] at ih
      rw [← ih]
      rfl

/-! ## `built_rows` and `finished_rows` -/

/-- `built_rows(n, lb, positions, build)`: run `i`'s block built into scratch by
`build i block live scratch`, then its rows copied out, in order. -/
def builtRows (lb : Nat) (positions : List Nat) (build : Nat → Nat → List Nat → Buf → Buf)
    (scratch : Nat → Buf) : List Row :=
  ((blockRuns (· / 2 ^ lb) positions).zipIdx).flatMap fun (run, i) ↦
    let live := run.map (· % 2 ^ lb)
    let out := build i (runKey (· / 2 ^ lb) run) live (scratch i)
    live.map fun pl l ↦ out pl l

/-- `finished_rows`: each queried sub-block, the `i`-th from `src i sub`, through its deep layers. -/
def finishedRows (p : Plan) (positions : List Nat) (src : Nat → Nat → Buf) (scratch : Nat → Buf) :
    List Row :=
  builtRows p.logSub positions (fun i sub live scr ↦
    runLayersSub (AdditiveNtt.standard p.logD) scr (some (src i sub)) p.logD p.deepStart p.deepStart sub
      (some live)) scratch

/-- **The rows `built_rows` copies out are the target's**, when each run's build leaves its live
rows holding them. -/
theorem builtRows_eq (lb numNtts : Nat) (positions : List Nat) (build : Nat → Nat → List Nat → Buf → Buf)
    (scratch : Nat → Buf) (T : Buf)
    (hb : ∀ run i, (run, i) ∈ (blockRuns (· / 2 ^ lb) positions).zipIdx → ∀ q ∈ run, ∀ l, l < numNtts →
      build i (runKey (· / 2 ^ lb) run) (run.map (· % 2 ^ lb)) (scratch i) (q % 2 ^ lb) l = T q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = T q l)
      (builtRows lb positions build scratch) positions := by
  unfold builtRows
  conv_rhs => rw [← flatten_blockRuns (· / 2 ^ lb) positions]
  have key : ∀ (runs : List (List Nat)) (i0 : Nat),
      (∀ run i, (run, i) ∈ runs.zipIdx i0 → (run, i) ∈ (blockRuns (· / 2 ^ lb) positions).zipIdx) →
      List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = T q l)
        ((runs.zipIdx i0).flatMap fun (run, i) ↦
          (run.map (· % 2 ^ lb)).map fun pl l ↦
            build i (runKey (· / 2 ^ lb) run) (run.map (· % 2 ^ lb)) (scratch i) pl l) runs.flatten := by
    intro runs
    induction runs with
    | nil => intro _ _; simp
    | cons run rest ih =>
      intro i0 hrs
      simp only [List.zipIdx_cons, List.flatMap_cons, List.flatten_cons]
      refine List.rel_append ?_ (ih (i0 + 1) fun r i h ↦ hrs r i (by simp [List.zipIdx_cons, h]))
      rw [List.map_map, List.forall₂_map_left_iff]
      exact List.forall₂_same.2 fun q hq l hl ↦
        hb run i0 (hrs run i0 (by simp [List.zipIdx_cons])) q hq l hl
  exact key _ 0 fun _ _ h ↦ h

/-- The run's sub-block lies in the domain: it holds a queried row. -/
theorem runKey_lt (lb D : Nat) (hlb : lb ≤ D) (positions : List Nat) (hpos : ∀ q ∈ positions, q < 2 ^ D)
    (run : List Nat) (hrun : run ∈ blockRuns (· / 2 ^ lb) positions) (r : Nat) (hr : r < 2 ^ lb) :
    runKey (· / 2 ^ lb) run * 2 ^ lb + r < 2 ^ D := by
  obtain ⟨q, rest, rfl⟩ : ∃ q rest, run = q :: rest := by
    cases run with
    | nil => exact absurd rfl (ne_nil_of_mem_blockRuns _ positions [] hrun)
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hq := hpos q (flatten_blockRuns (· / 2 ^ lb) positions ▸ List.mem_flatten_of_mem hrun List.mem_cons_self)
  have hk : q / 2 ^ lb < 2 ^ (D - lb) :=
    Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add, show lb + (D - lb) = D by omega]; exact hq)
  have := mul_add_lt hk hr
  rw [← Nat.pow_add, show D - lb + lb = D by omega] at this
  exact this

/-- **The rows `finished_rows` reads back are the layers from `deep_start` on `G`**, when the
sub-block of run `i` comes from `src i` holding `G`'s rows. -/
theorem finishedRows_eq (p : Plan) (hds : p.deepStart ≤ p.logD) (positions : List Nat)
    (hpos : ∀ q ∈ positions, q < 2 ^ p.logD) (src : Nat → Nat → Buf) (scratch : Nat → Buf) (numNtts : Nat)
    (G : Buf)
    (hsrc : ∀ run i, (run, i) ∈ (blockRuns (· / 2 ^ p.logSub) positions).zipIdx → ∀ r l, r < 2 ^ p.logSub →
      l < numNtts → src i (runKey (· / 2 ^ p.logSub) run) r l =
        G (runKey (· / 2 ^ p.logSub) run * 2 ^ p.logSub + r) l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts →
        row l = layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) G q l)
      (finishedRows p positions src scratch) positions := by
  refine builtRows_eq _ _ _ _ _ _ fun run i hrun q hq l hl ↦ ?_
  have hrun' : run ∈ blockRuns (· / 2 ^ p.logSub) positions := List.fst_mem_of_mem_zipIdx hrun
  have hkq : q / 2 ^ p.logSub = runKey (· / 2 ^ p.logSub) run := key_of_mem_blockRuns _ positions run hrun' q hq
  set sub := runKey (· / 2 ^ p.logSub) run
  have hls : p.logD - p.deepStart = p.logSub := rfl
  have hq' : q = sub * 2 ^ p.logSub + q % 2 ^ p.logSub := by
    rw [← hkq]; exact (Nat.div_add_mod' q _).symm
  have hqD := hpos q (flatten_blockRuns (· / 2 ^ p.logSub) positions ▸ List.mem_flatten_of_mem hrun' hq)
  set f : Buf := fun q l ↦ src i sub (q - sub * 2 ^ p.logSub) l
  have e := runLayersSub_live p.logD p.logD p.deepStart p.deepStart sub 0 (fun _ ↦ 0) id
    (fun _ ↦ pow_pos' 0) (by omega) le_rfl hds (scratch i) (some (src i sub)) f (run.map (· % 2 ^ p.logSub))
    (fun r l' _ ↦ by simp [f, view, hls])
    (q % 2 ^ p.logSub) (List.mem_map_of_mem hq) l
  rw [e]
  simp only [view, hls, Nat.pow_zero, Nat.mul_one, Nat.add_zero, id]
  rw [← hq']
  refine layers_congr _ _ _ _ f G q l (by omega) fun q' hq'' ↦ ?_
  have hb : q' / 2 ^ p.logSub = sub := by
    unfold SameBlock at hq''
    rw [hls] at hq''
    rw [hq'', hkq]
  have hr := Nat.mod_lt q' (pow_pos' p.logSub)
  have hq'2 : q' = sub * 2 ^ p.logSub + q' % 2 ^ p.logSub := by
    rw [← hb]; exact (Nat.div_add_mod' q' _).symm
  simp only [f]
  rw [hq'2, Nat.add_sub_cancel_left, hsrc run i hrun _ l hr hl]

/-! ## The rows are the codeword's -/

/-- `rows` of a codeword kept whole or before its deep layers, at the sorted `positions`. -/
def rowsOf (cw : Codeword) (positions : List Nat) (scratch : Nat → Buf) : List Row :=
  match cw with
  | .whole w _ => positions.map fun q l ↦ w q l
  | .beforeDeep w lr p => finishedRows p positions (fun _ sub r l ↦ w (sub * 2 ^ p.logSub % 2 ^ lr + r) l) scratch
  | .nothing _ _ => []

/-- **Rows read back from a codeword kept whole are the codeword's.** -/
theorem rows_whole (w : Buf) (p : Plan) (positions : List Nat) (scratch : Nat → Buf) (numNtts : Nat)
    (C : Buf) (hw : ∀ q ∈ positions, ∀ l, l < numNtts → w q l = C q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts → row l = C q l)
      (rowsOf (.whole w p) positions scratch) positions := by
  simp only [rowsOf]
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.2 fun q hq l hl ↦ hw q hq l hl

/-- **Rows read back from a codeword kept before its deep layers are the codeword's**: each queried
sub-block finishes its deep layers from what the encode kept. -/
theorem rows_beforeDeep (w : Buf) (lr : Nat) (p : Plan) (hds : p.deepStart ≤ p.logD) (hlr : p.logSub ≤ lr)
    (positions : List Nat) (hpos : ∀ q ∈ positions, q < 2 ^ p.logD) (scratch : Nat → Buf) (numNtts : Nat)
    (G : Buf) (hw : ∀ q l, q < 2 ^ p.logD → l < numNtts → w (q % 2 ^ lr) l = G q l) :
    List.Forall₂ (fun (row : Row) q ↦ ∀ l, l < numNtts →
        row l = layers (AdditiveNtt.standard p.logD).twiddle p.logD p.deepStart (p.logD - p.deepStart) G q l)
      (rowsOf (.beforeDeep w lr p) positions scratch) positions := by
  refine finishedRows_eq p hds positions hpos _ scratch numNtts G fun run i hrun r l hr hl ↦ ?_
  have hrun' : run ∈ blockRuns (· / 2 ^ p.logSub) positions := List.fst_mem_of_mem_zipIdx hrun
  rw [← mod_pow_add _ r _ _ hlr hr]
  exact hw _ l (runKey_lt _ _ (by unfold Plan.logSub; omega) positions hpos run hrun' r hr) hl

end ProverAsm.Model.Ntt

end
