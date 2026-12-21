module

public import ProverAsm.Runtime.Sites.KeccakGkr

/-!
# The dispatch sites of WHIR, the ring switch and the stacked opening (C10)

The sixteen dispatches of `crates/prover/pcs/src/{whir,whir_induce,whir_lanes,ring_switch}.rs` and
`stack_open/basis.rs` in the pinned prover, at the model level (`ProverAsm/Runtime/Sites-A-sites-c10.md`).
`open_batch_mixed_whir_stacked` (`stack_open.rs`) dispatches only through these. Every combine is XOR
on words: `F192`'s addition, `Acc8`'s `^=` on a pair (`CommOp.prod`), `xor_accs` on 64 slots
(`CommOp.pi`).

- Chunks updated in place (`chunks_mut`): `glue`, `fold_lsb`, `induce_basis` (twice),
  `fold_lanes`, `Terms::lift` (twice).
- One slot per task (`map_collect`): `equal_blocks`, `Terms::project`, `prove_prepare`.
  `Terms::project`'s ranges depend on the pool's size; the sum the dispatcher forms of a lane's
  parts does not (`rangeFolds_eq`).
- Reductions (`map_reduce`, `fold_reduce`): `round_msg_lsb`, the OOD value of
  `recursive_prover_with_prepared_basis`, `fold_1b_rows`.
- A reduction over the chunks it writes (`map_reduce_chunks_mut`): `fold_and_msg_lsb`'s
  `accumulate_msg_chunks`.
- Windows and strips that own scattered slots (`for_each_chunk`): the two passes of
  `transpose_forward_ntt_sparse_ext`. Each slot has one owner (`mapOwner`), the window or the strip
  that writes it (`stageOwner_iff`, `keptOwner_iff`).
-/

namespace ProverAsm.Runtime

@[expose] public section

variable {β : Type} {op : β → β → β} {e : β}

/-! ## Combines on pairs and on arrays -/

/-- Two commutative operations, componentwise on pairs: `(Acc8, Acc8)`'s XOR. -/
theorem CommOp.prod {γ : Type} {op' : γ → γ → γ} {e' : γ} (h : CommOp op e) (h' : CommOp op' e') :
    CommOp (fun a b : β × γ ↦ (op a.1 b.1, op' a.2 b.2)) (e, e') :=
  ⟨fun _ _ _ ↦ Prod.ext (h.assoc ..) (h'.assoc ..), fun _ _ ↦ Prod.ext (h.comm ..) (h'.comm ..),
    fun _ ↦ Prod.ext (h.e_op _) (h'.e_op _)⟩

/-- A commutative operation, pointwise on arrays: `xor_accs` on `[F192; 64]`. -/
theorem CommOp.pi {ι : Type} (h : CommOp op e) :
    CommOp (fun (a b : ι → β) i ↦ op (a i) (b i)) (fun _ ↦ e) :=
  ⟨fun _ _ _ ↦ funext fun _ ↦ h.assoc .., fun _ _ ↦ funext fun _ ↦ h.comm ..,
    fun _ ↦ funext fun _ ↦ h.e_op _⟩

/-! ## Slots with one owner -/

/-- A task that updates each slot it owns by `g j`, in place: slot `j` belongs to task `t` when
`owner j = some t`, to no task when it is `none`. -/
def mapOwner (owner : Nat → Option Nat) (g : Nat → β → β) (t : Nat) (v : Nat → β) : Nat → β :=
  fun j ↦ if owner j = some t then g j (v j) else v j

theorem mapOwner_comm (owner : Nat → Option Nat) (g : Nat → β → β) :
    ∀ t t', t ≠ t' → ∀ v, mapOwner owner g t (mapOwner owner g t' v) =
      mapOwner owner g t' (mapOwner owner g t v) := by
  intro t t' htt v
  funext j
  simp only [mapOwner]
  by_cases h : owner j = some t
  · have h' : ¬ owner j = some t' := fun h' ↦ htt (Option.some.inj (h.symm.trans h'))
    rw [ite_eq_left h, ite_eq_right h', ite_eq_right h', ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

theorem mapOwner_prefix (owner : Nat → Option Nat) (g : Nat → β → β) :
    ∀ (n : Nat) (v : Nat → β),
      (List.range n).foldl (fun d t ↦ mapOwner owner g t d) v =
        fun j ↦ if ∃ t, t < n ∧ owner j = some t then g j (v j) else v j
  | 0, v => by funext j; simp
  | n + 1, v => by
    rw [List.range_succ, List.foldl_append, mapOwner_prefix owner g n v, List.foldl_cons,
      List.foldl_nil]
    funext j
    simp only [mapOwner]
    by_cases h : owner j = some n
    · have hn : ¬ ∃ t, t < n ∧ owner j = some t := fun ⟨t, ht, h'⟩ ↦
        absurd (Option.some.inj (h.symm.trans h')) (by omega)
      rw [ite_eq_left h, ite_eq_right hn, ite_eq_left ⟨n, by omega, h⟩]
    · have he : (∃ t, t < n + 1 ∧ owner j = some t) ↔ ∃ t, t < n ∧ owner j = some t :=
        ⟨fun ⟨t, ht, h'⟩ ↦ ⟨t, by
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
          · exact ht
          · exact absurd h' h, h'⟩,
          fun ⟨t, ht, h'⟩ ↦ ⟨t, by omega, h'⟩⟩
      rw [ite_eq_right h]
      by_cases h' : ∃ t, t < n ∧ owner j = some t
      · rw [ite_eq_left h', ite_eq_left (he.mpr h')]
      · rw [ite_eq_right h', ite_eq_right (fun h'' ↦ h' (he.mp h''))]

/-- **Tasks that update the slots they own are deterministic**: every tiling of the `n` tasks
among `T` workers, in every order that keeps each worker's claims in order, updates each slot that
a task below `n` owns by `g`, and leaves the others. -/
theorem mapOwner_deterministic (owner : Nat → Option Nat) (g : Nat → β → β) {T n : Nat}
    {cs π : List Claim} (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapOwner owner g)) π v =
      fun j ↦ if ∃ t, t < n ∧ owner j = some t then g j (v j) else v j := by
  rw [forEach_deterministic _ (mapOwner_comm owner g) ht hr, mapOwner_prefix]

/-! ## Mixed-radix positions -/

private theorem radix_div {a r b : Nat} (h : r < b) : (a * b + r) / b = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

private theorem radix_mod {a r b : Nat} (h : r < b) : (a * b + r) % b = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem radix_lt {x y a b : Nat} (hx : x < a) (hy : y < b) : x * b + y < a * b :=
  calc x * b + y < x * b + b := by omega
    _ = (x + 1) * b := (Nat.succ_mul x b).symm
    _ ≤ a * b := Nat.mul_le_mul_right b hx

private theorem radix_lt_iff {x y a b : Nat} (hy : y < b) : x * b + y < a * b ↔ x < a := by
  refine ⟨fun h ↦ ?_, fun h ↦ radix_lt h hy⟩
  have hb : 0 < b := by omega
  have := (Nat.div_lt_iff_lt_mul hb).mpr h
  rwa [radix_div hy] at this

/-! ## `transpose_forward_ntt_sparse_ext` -/

/-- Pass 1's address: window `w` (replica `w / rows`, row `w % rows`) writes its element
`i < strips · strip` (strip `c = i / strip`, element `i % strip`) at
`replica · n_keep + (c · rows + row) · strip + i % strip`, with `n_keep = rows · strips · strip`, in
mixed radix. -/
def stagePos (rows strips strip w i : Nat) : Nat :=
  ((w / rows * strips + i / strip) * rows + w % rows) * strip + i % strip

/-- The window that owns stage slot `p`. -/
def stageOwner (rows strips strip p : Nat) : Option Nat :=
  some (p / strip / rows / strips * rows + p / strip % rows)

/-- **Pass 1's windows own the slots they write**: window `w` owns slot `p` exactly when it writes
`p`, as one of its `strips · strip` elements. -/
theorem stageOwner_iff {rows strips strip : Nat} (hr : 0 < rows) (hst : 0 < strips)
    (hs : 0 < strip) (w p : Nat) :
    stageOwner rows strips strip p = some w ↔
      ∃ i, i < strips * strip ∧ stagePos rows strips strip w i = p := by
  have hwr := Nat.mod_lt w hr
  constructor
  · intro h
    have hw : p / strip / rows / strips * rows + p / strip % rows = w := (Option.some.inj h)
    have hps := Nat.mod_lt p hs
    have hpr := Nat.mod_lt (p / strip) hr
    have hpq := Nat.mod_lt (p / strip / rows) hst
    refine ⟨p / strip / rows % strips * strip + p % strip, radix_lt hpq hps, ?_⟩
    simp only [stagePos]
    rw [radix_div hps, radix_mod hps, ← hw, radix_div hpr, radix_mod hpr, Nat.div_add_mod',
      Nat.div_add_mod', Nat.div_add_mod']
  · rintro ⟨i, hi, rfl⟩
    have hc : i / strip < strips := (Nat.div_lt_iff_lt_mul hs).mpr hi
    simp only [stageOwner, stagePos]
    rw [radix_div (Nat.mod_lt i hs), radix_div hwr, radix_mod hwr, radix_div hc, Nat.div_add_mod']

/-- Pass 1's `replicas · rows` windows own every slot of the stage, `replicas · n_keep` of them. -/
theorem stageOwner_covered {rows strips strip : Nat} (hr : 0 < rows) (hst : 0 < strips)
    (hs : 0 < strip) (replicas p : Nat) :
    (∃ w, w < replicas * rows ∧ stageOwner rows strips strip p = some w) ↔
      p < replicas * strips * rows * strip := by
  simp only [stageOwner, Option.some.injEq]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have h1 := (radix_lt_iff (Nat.mod_lt (p / strip) hr)).mp hw
    have h2 := (Nat.div_lt_iff_lt_mul hst).mp h1
    have h3 := (Nat.div_lt_iff_lt_mul hr).mp h2
    exact (Nat.div_lt_iff_lt_mul hs).mp h3
  · intro hp
    have h3 := (Nat.div_lt_iff_lt_mul hs).mpr hp
    have h2 := (Nat.div_lt_iff_lt_mul hr).mpr h3
    have h1 := (Nat.div_lt_iff_lt_mul hst).mpr h2
    exact ⟨_, radix_lt h1 (Nat.mod_lt (p / strip) hr), rfl⟩

/-- **Pass 1 of `transpose_forward_ntt_sparse_ext` is deterministic**: every tiling of its
`replicas · rows` windows updates each slot of the stage by `g`, which writes the transposed window
when it is occupied and leaves the slot otherwise. -/
theorem transposeWindows_deterministic {rows strips strip : Nat} (hr : 0 < rows)
    (hst : 0 < strips) (hs : 0 < strip) (g : Nat → β → β) {replicas T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (replicas * rows) cs) (hrr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapOwner (stageOwner rows strips strip) g)) π v =
      fun p ↦ if p < replicas * strips * rows * strip then g p (v p) else v p := by
  rw [mapOwner_deterministic _ g ht hrr]
  funext p
  by_cases h : p < replicas * strips * rows * strip
  · rw [ite_eq_left h, ite_eq_left ((stageOwner_covered hr hst hs replicas p).mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h ((stageOwner_covered hr hst hs replicas p).mp h'))]

/-- Pass 2's address: strip `c` writes its element `i < rows · strip` (row `r = i / strip`, element
`i % strip`) at `r · window + c · strip + i % strip`, with `window = strips · strip`, in mixed
radix. -/
def keptPos (strips strip c i : Nat) : Nat := (i / strip * strips + c) * strip + i % strip

/-- The strip that owns output slot `p`, among `rows · window`. -/
def keptOwner (rows strips strip p : Nat) : Option Nat :=
  if p < rows * strips * strip then some (p / strip % strips) else none

/-- **Pass 2's strips own the slots they write**: strip `c` owns slot `p` exactly when it is one of
the `strips` strips and writes `p`, as one of its `rows · strip` elements. -/
theorem keptOwner_iff {rows strips strip : Nat} (hs : 0 < strip) (c p : Nat) :
    keptOwner rows strips strip p = some c ↔
      c < strips ∧ ∃ i, i < rows * strip ∧ keptPos strips strip c i = p := by
  constructor
  · intro h
    simp only [keptOwner] at h
    split at h
    · rename_i hp
      have hc : p / strip % strips = c := Option.some.inj h
      have hq := (Nat.div_lt_iff_lt_mul hs).mpr hp
      have hst : 0 < strips := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hq)
      have hps := Nat.mod_lt p hs
      have hcs := Nat.mod_lt (p / strip) hst
      have hr := (Nat.div_lt_iff_lt_mul hst).mpr hq
      refine ⟨hc ▸ hcs, p / strip / strips * strip + p % strip, radix_lt hr hps, ?_⟩
      simp only [keptPos]
      rw [radix_div hps, radix_mod hps, ← hc, Nat.div_add_mod', Nat.div_add_mod']
    · exact absurd h (by simp)
  · rintro ⟨hc, i, hi, rfl⟩
    have hps := Nat.mod_lt i hs
    have hr : i / strip < rows := (Nat.div_lt_iff_lt_mul hs).mpr hi
    have hlt : keptPos strips strip c i < rows * strips * strip := radix_lt (radix_lt hr hc) hps
    rw [keptOwner, ite_eq_left hlt, keptPos, radix_div hps, radix_mod hc]

/-- **Pass 2 of `transpose_forward_ntt_sparse_ext` is deterministic**: every tiling of its
`strips` strips (`window / STRIP`) updates each of the `rows · window` output slots by `g`. -/
theorem transposeStrips_deterministic {rows strips strip : Nat} (g : Nat → β → β) {T : Nat}
    {cs π : List Claim} (ht : Tiles T 0 strips cs) (hr : Reorder cs π) (v : Nat → β) :
    runClaims (loopEff (mapOwner (keptOwner rows strips strip) g)) π v =
      fun p ↦ if p < rows * strips * strip then g p (v p) else v p := by
  rw [mapOwner_deterministic _ g ht hr]
  funext p
  have hcov : (∃ c, c < strips ∧ keptOwner rows strips strip p = some c) ↔
      p < rows * strips * strip := by
    constructor
    · rintro ⟨c, -, h⟩
      simp only [keptOwner] at h
      split at h
      · assumption
      · exact absurd h (by simp)
    · intro hp
      have hst : 0 < strips := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hp)
      exact ⟨p / strip % strips, Nat.mod_lt _ hst, by rw [keptOwner, ite_eq_left hp]⟩
  by_cases h : p < rows * strips * strip
  · rw [ite_eq_left h, ite_eq_left (hcov.mpr h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hcov.mp h'))]

/-! ## Chunks updated in place -/

variable {F : Type}

/-- **`glue` is deterministic**: every tiling of its chunks of `w > 0` entries
(`recommended_chunk_size(len)`, a function of the pool's size) adds each entry's scaled pending
weights (`add j`) to it, for every entry below `len`. -/
theorem glue_deterministic (add : Nat → F → F) {w len T : Nat} (hw : 0 < w) {cs π : List Claim}
    (ht : Tiles T 0 ((len + w - 1) / w) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo w) (chunkHi w len) add)) π v =
      fun j ↦ if j < len then add j (v j) else v j :=
  chunks_deterministic hw add ht hr v

/-- **`fold_lsb` is deterministic**: every tiling of its chunks of `ROUND_CHUNK = 2048` outputs
writes output `j < half` as `x`'s pair `2j, 2j + 1` folded at `r` (`folded j`). -/
theorem foldLsb_deterministic (folded : Nat → F) {half T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((half + 2048 - 1) / 2048) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo 2048) (chunkHi 2048 half) (fun j _ ↦ folded j))) π v =
      fun j ↦ if j < half then folded j else v j :=
  chunks_deterministic (by decide) _ ht hr v

/-- **`induce_basis`'s packed weights are deterministic**: every tiling of its chunks of
`groups > 0` entries writes entry `j < len` as `packed j`, the `Weights8` of the queries
`8 · (j % groups) ..` at high index `j / groups`. -/
theorem inducePacked_deterministic {W : Type} (packed : Nat → W) {groups len T : Nat}
    (hg : 0 < groups) {cs π : List Claim} (ht : Tiles T 0 ((len + groups - 1) / groups) cs)
    (hr : Reorder cs π) (v : Nat → W) :
    runClaims (loopEff (mapRange (chunkLo groups) (chunkHi groups len) (fun j _ ↦ packed j))) π v =
      fun j ↦ if j < len then packed j else v j :=
  chunks_deterministic hg _ ht hr v

/-- **`induce_basis`'s output is deterministic**: every tiling of its chunks of `2^lo` entries
writes entry `j < len` as `basis j`, the dot of the packed row `j / 2^lo` with the low row
`j % 2^lo`. -/
theorem induceBasis_deterministic (basis : Nat → F) {lo len T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + 2 ^ lo - 1) / 2 ^ lo) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo (2 ^ lo)) (chunkHi (2 ^ lo) len)
        (fun j _ ↦ basis j))) π v =
      fun j ↦ if j < len then basis j else v j :=
  chunks_deterministic (Nat.two_pow_pos lo) _ ht hr v

/-- **`fold_lanes` is deterministic**: every tiling of its chunks of `8 · CHUNK = 512` words writes
word `j < lane_block` as `Σ_l weights[l] · lane_l[j]` (`folded j`). -/
theorem foldLanes_deterministic (folded : Nat → F) {laneBlock T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((laneBlock + 512 - 1) / 512) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo 512) (chunkHi 512 laneBlock)
        (fun j _ ↦ folded j))) π v =
      fun j ↦ if j < laneBlock then folded j else v j :=
  chunks_deterministic (by decide) _ ht hr v

/-- **`Terms::lift`'s pattern weights are deterministic**: every tiling of its chunks of
`max n_patterns 1` entries writes entry `j < len` as `weight j`, pattern `j % n_patterns`'s
`Σ_c a[c] · γ_c(h)` at block `h = j / n_patterns`. -/
theorem liftPatterns_deterministic (weight : Nat → F) {patterns len T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + max patterns 1 - 1) / max patterns 1) cs) (hr : Reorder cs π)
    (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo (max patterns 1)) (chunkHi (max patterns 1) len)
        (fun j _ ↦ weight j))) π v =
      fun j ↦ if j < len then weight j else v j :=
  chunks_deterministic (by omega) _ ht hr v

/-- **`Terms::lift`'s weight is deterministic**: every tiling of its chunks of `2^low_vars` words
(one block each) writes word `j < len` as `lifted j`: its block's live patterns' products, then
the ring weights that cover it. -/
theorem liftBlocks_deterministic (lifted : Nat → F) {low len T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + 2 ^ low - 1) / 2 ^ low) cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange (chunkLo (2 ^ low)) (chunkHi (2 ^ low) len)
        (fun j _ ↦ lifted j))) π v =
      fun j ↦ if j < len then lifted j else v j :=
  chunks_deterministic (Nat.two_pow_pos low) _ ht hr v

/-! ## One slot per task -/

/-- **`equal_blocks` is deterministic**: every tiling of the `n` blocks writes block `b`'s tag as
`repeat b` (`b > 0` and block `b` equals block `b - 1`). -/
theorem equalBlocks_deterministic (rep : Nat → Bool) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → Bool) :
    runClaims (loopEff (mapRange id (· + 1) (fun b _ ↦ rep b))) π v =
      fun b ↦ if b < n then rep b else v b :=
  slots_deterministic _ ht hr v

/-- **`Terms::project`'s dispatch is deterministic**: every tiling of its `n_lanes · n_ranges`
tasks writes part `t` as `part t`, lane `t / n_ranges`'s projection over its range of blocks
`t % n_ranges`. `n_ranges` depends on the pool's size (`basis.rs:186`); the lane's row, which the
dispatcher sums from its parts, does not (`rangeFolds_eq`). -/
theorem project_deterministic {Q : Type} (part : Nat → Q) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → Q) :
    runClaims (loopEff (mapRange id (· + 1) (fun t _ ↦ part t))) π v =
      fun t ↦ if t < n then part t else v t :=
  slots_deterministic _ ht hr v

/-- **`prove_prepare`'s table is deterministic**: every tiling of the `n` words writes entry `y` as
`eq_lo[y & mask] · eq_hi[y >> shift]` (`entry y`). -/
theorem eqFull_deterministic (entry : Nat → F) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) (v : Nat → F) :
    runClaims (loopEff (mapRange id (· + 1) (fun y _ ↦ entry y))) π v =
      fun y ↦ if y < n then entry y else v y :=
  slots_deterministic _ ht hr v

private theorem range'_join (per n m : Nat) :
    List.range' 0 (min (m * per) n) ++ List.range' (m * per) (min ((m + 1) * per) n - m * per) =
      List.range' 0 (min ((m + 1) * per) n) := by
  rw [show (m + 1) * per = m * per + per from Nat.succ_mul m per]
  by_cases h : m * per ≤ n
  · have := List.range'_append (s := 0) (m := m * per) (n := min (m * per + per) n - m * per)
      (step := 1)
    rw [Nat.zero_add, Nat.one_mul, show m * per + (min (m * per + per) n - m * per) =
      min (m * per + per) n by omega] at this
    rw [show min (m * per) n = m * per by omega, this]
  · rw [show min (m * per) n = n by omega, show min (m * per + per) n = n by omega,
      show n - m * per = 0 by omega, List.range'_zero, List.append_nil]

/-- **A partition into ranges does not change a sum**: the folds of the ranges
`[k · per, min ((k + 1) · per) n)`, `⌈n / per⌉` of them for `per > 0`, fold in order to the fold
over `[0, n)`. For `Terms::project`, a lane's row is the sum of its ranges' parts, each the sum of
its blocks' contributions, so the row does not depend on `per`, and so not on the pool's size. -/
theorem rangeFolds_eq (h : CommOp op e) (q : Nat → β) {per n : Nat} (hp : 0 < per) :
    fold op e ((List.range ((n + per - 1) / per)).map fun k ↦
        fold op e ((List.range' (k * per) (min ((k + 1) * per) n - k * per)).map q)) =
      fold op e ((List.range n).map q) := by
  have step : ∀ m, fold op e ((List.range m).map fun k ↦
      fold op e ((List.range' (k * per) (min ((k + 1) * per) n - k * per)).map q)) =
        fold op e ((List.range' 0 (min (m * per) n)).map q) := by
    intro m
    induction m with
    | zero => simp [fold]
    | succ m ih =>
      rw [List.range_succ, List.map_append, fold_append, ih, ← range'_join per n m,
        List.map_append, fold_append]
      simp only [List.map_cons, List.map_nil]
      exact (fold_eq h _ _).symm
  have hcov : n ≤ (n + per - 1) / per * per := by
    have h1 := Nat.div_add_mod (n + per - 1) per
    have h2 := Nat.mod_lt (n + per - 1) hp
    rw [Nat.mul_comm] at h1
    omega
  rw [step, Nat.min_eq_right hcov, List.range_eq_range']

/-! ## Reductions -/

/-- **`round_msg_lsb` is deterministic**: every tiling of its `⌈n / ROUND_CHUNK⌉` chunks combines
their `(u_0, u_2)` accumulators (`dots c`) by XOR to the fold of every chunk's. -/
theorem roundMsg_deterministic (h : CommOp op e) (dots : Nat → β) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((n + 2048 - 1) / 2048) cs) (hr : Reorder cs π) :
    combine op e T (runClaims (reduceClaim op dots) π fun _ ↦ e) =
      fold op e ((List.range ((n + 2048 - 1) / 2048)).map dots) :=
  reduce_deterministic h dots ht hr

/-- **The OOD value of `recursive_prover_with_prepared_basis` is deterministic**: every tiling of
its `⌈len / ROUND_CHUNK⌉` chunks adds their dots of `p` with `eq` (`dot t`) to their sum. -/
theorem oodValue_deterministic (h : CommOp op e) (dot : Nat → β) {len T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((len + 2048 - 1) / 2048) cs) (hr : Reorder cs π) :
    combine op e T (runClaims (reduceClaim op dot) π fun _ ↦ e) =
      fold op e ((List.range ((len + 2048 - 1) / 2048)).map dot) :=
  reduce_deterministic h dot ht hr

/-- A word's bit row against `w`: slot `k` holds `w` when bit `k` of the word is set, `zero`
otherwise. `fold_1b_rows` adds it to its worker's accumulator, `acc[bit] += w` per set bit. -/
def bitRow (zero : F) (word : BitVec 64) (w : F) : Fin 64 → F :=
  fun k ↦ if word.getLsbD k then w else zero

/-- **`fold_1b_rows` is deterministic**: every tiling of its `n` words combines the workers'
64-slot accumulators by `xor_accs` to the fold of every word's bit row against its suffix weight,
`s_hat_v`. -/
theorem fold1bRows_deterministic {add : F → F → F} {zero : F} (h : CommOp add zero)
    (word : Nat → BitVec 64) (weight : Nat → F) {n T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 n cs) (hr : Reorder cs π) :
    combine (fun a b k ↦ add (a k) (b k)) (fun _ ↦ zero) T
        (runClaims (reduceClaim (fun a b k ↦ add (a k) (b k))
          (fun i ↦ bitRow zero (word i) (weight i))) π fun _ _ ↦ zero) =
      fold (fun a b k ↦ add (a k) (b k)) (fun _ ↦ zero)
        ((List.range n).map fun i ↦ bitRow zero (word i) (weight i)) :=
  reduce_deterministic h.pi _ ht hr

/-- **`fold_and_msg_lsb`'s `accumulate_msg_chunks` is deterministic**: every tiling of its
`⌈half / ROUND_CHUNK⌉` chunks writes output `j < half` of both tables as `folded j` (the folds of
`f`'s and `b`'s pair `2j, 2j + 1` at `r`) and combines the chunks' `(u_0, u_2)` accumulators
(`msg c`) by XOR to the fold of every chunk's. -/
theorem foldAndMsg_deterministic {R : Type} (h : CommOp op e) (folded : Nat → R × R)
    (msg : Nat → β) {half T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((half + 2048 - 1) / 2048) cs) (hr : Reorder cs π) (v : Nat → R × R) :
    let out := runClaims (pairEff (loopEff (mapRange (chunkLo 2048) (chunkHi 2048 half)
      (fun j _ ↦ folded j))) (reduceStateClaim op msg (fun _ (s : Unit) ↦ s))) π
      (v, fun _ ↦ ((), e))
    out.1 = (fun j ↦ if j < half then folded j else v j) ∧
      combine op e T (fun w ↦ (out.2 w).2) =
        fold op e ((List.range ((half + 2048 - 1) / 2048)).map msg) :=
  chunksReduce_deterministic h (by decide) folded msg _ ht hr v fun _ ↦ ()

end

end ProverAsm.Runtime
