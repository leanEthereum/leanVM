module

public import Bridge.ProverAsm.Statement.Stages
public import ProverAsm.Model.Orch.Model

/-!
# The orchestration's values in memory

`Bridge.ProverAsm.Statement.Stages` states, for each value `cpu::prove_execution` hands from one
stage to the next, which bytes hold which fields. This module links those layouts to the
orchestration's model (`ProverAsm.Model.Orch.Model`): for each of its structures `X`, `X.At R d a x`
says that the bytes from `a` hold `x` (the statement's predicate on `x`'s fields, `X.at_iff`), and
`X.At.unique` that they hold at most one: two values the same bytes hold are equal, so a machine
proof that ends with `X.At` on its output determines the model's value.

The model's types that the statement lays out other than the Rust does:

- `Witness.q` and the virtual columns are `Array`s, laid out as their lists.
- `Reduction.shape` holds the step count where `keccak_gkr::Shape` holds `n_log`, the log-size of
  the instances (`nLogOf`): the bytes determine a reduction only up to its shape's step count,
  which `Blocks.place` sets to `steps` (`Witness.At.unique` assumes it).
- `BusProof.forms` is a list of trees, of which the Rust has three (`busTrees`).
- `ProverState.fs` is the statement's `Sponge`, whose Keccak state is the last permutation's
  output; `FiatShamirState` holds the next permutation's input, `duplexInput`, and the count of
  scalars waiting. The bytes determine the sponge up to what `duplexInput` forgets (the rate the
  last permutation left).
- The bus blocks (`T.Block`), the memory (`T.Memory`) and the trace (`T.Trace`) are abstract in the
  model: a block's fields (`blockFields`), a memory's image (`image`) and a trace's bytes (`traceAt`)
  are parameters.

Not laid out: `pcs::Committed`, `isa::Stats`, `cpu::ProveError`, `keccak::Blocks`.
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The statement's predicates hold of at most one value -/

variable {R : BitVec 64 → Prop} {d : DataMem}

/-- `List.map` by an injective function is injective. -/
theorem map_injective {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp only [List.map_nil, List.map_cons, reduceCtorEq] at h
  | _ :: _, [], h => by simp only [List.map_nil, List.map_cons, reduceCtorEq] at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf h.1, map_injective hf h.2]

theorem bytesAt_unique {a : BitVec 64} {bs bs' : List UInt8} (h : BytesAt d a bs)
    (h' : BytesAt d a bs') (hl : bs.length = bs'.length) : bs = bs' :=
  List.ext_getElem hl fun i h1 h2 ↦ Option.some.inj ((h i h1).symm.trans (h' i h2))

theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  simp only [leBytes, List.length_map, List.length_range]

theorem leBytes_succ (n v : Nat) :
    leBytes (n + 1) v = UInt8.ofNat (v % 256) :: leBytes n (v / 256) := by
  simp only [leBytes, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero,
    Nat.div_one]
  congr 1
  refine List.map_congr_left fun i _ ↦ ?_
  show UInt8.ofNat (v / 256 ^ (i + 1) % 256) = UInt8.ofNat (v / 256 / 256 ^ i % 256)
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem leBytes_inj : ∀ (n : Nat) {v w : Nat}, v < 256 ^ n → w < 256 ^ n →
    leBytes n v = leBytes n w → v = w
  | 0, v, w, hv, hw, _ => by simp only [Nat.pow_zero] at hv hw; omega
  | n + 1, v, w, hv, hw, h => by
    rw [leBytes_succ, leBytes_succ, List.cons.injEq] at h
    have h1 : v % 256 = w % 256 := by
      have := congrArg UInt8.toNat h.1
      simp only [UInt8.toNat_ofNat'] at this
      omega
    have hv' : v / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact hv
    have hw' : w / 256 < 256 ^ n := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_succ]; exact hw
    have h2 := leBytes_inj n hv' hw' h.2
    omega

theorem NatAt.unique {a : BitVec 64} {n v w : Nat} (h : NatAt R d a n v) (h' : NatAt R d a n w) :
    v = w :=
  leBytes_inj n h.1 h'.1
    (bytesAt_unique h.2.1 h'.2.1 (by rw [leBytes_length, leBytes_length]))

theorem KAt.unique {a : BitVec 64} {x y : K} (h : KAt R d a x) (h' : KAt R d a y) : x = y := by
  cases x; cases y
  congr
  exact UInt64.toNat_inj.mp (NatAt.unique h h')

theorem F192At.unique {a : BitVec 64} {x y : E} (h : F192At R d a x) (h' : F192At R d a y) :
    x = y := by
  cases x; cases y
  dsimp only [F192At] at h h'
  rw [KAt.unique h.1 h'.1, KAt.unique h.2.1 h'.2.1, KAt.unique h.2.2 h'.2.2]

theorem ElemsAt.unique {α : Type} {size : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {ptr : Nat} {xs ys : List α} (helem : ∀ p x y, elem d p x → elem d p y → x = y)
    (h : ElemsAt size elem d ptr xs) (h' : ElemsAt size elem d ptr ys)
    (hl : xs.length = ys.length) : xs = ys :=
  List.ext_getElem hl fun i h1 h2 ↦ helem _ _ _ (h.2 i h1) (h'.2 i h2)

theorem VecAt.unique {α : Type} {size align : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {a : BitVec 64} {xs ys : List α} (helem : ∀ p x y, elem d p x → elem d p y → x = y)
    (h : VecAt R size align elem d a xs) (h' : VecAt R size align elem d a ys) : xs = ys := by
  obtain ⟨_, p, _, hp, hl, _, _, hs⟩ := h
  obtain ⟨_, p', _, hp', hl', _, _, hs'⟩ := h'
  obtain rfl := NatAt.unique hp hp'
  exact ElemsAt.unique helem hs.2.2 hs'.2.2 (NatAt.unique hl hl')

/-- A `Vec`'s capacity is below `2^63`, so its first word is never `vecNoneTag`. -/
theorem VecAt.ne_none {α : Type} {size align : Nat} {elem : DataMem → BitVec 64 → α → Prop}
    {a : BitVec 64} {xs : List α} (h : VecAt R size align elem d a xs)
    (h' : UsizeAt R d a vecNoneTag) : False := by
  obtain ⟨cap, _, hc, _, _, _, hcap, _⟩ := h
  have := NatAt.unique hc h'
  simp only [vecNoneTag] at this
  omega

theorem VecEAt.unique {a : BitVec 64} {xs ys : List E} (h : VecEAt R d a xs)
    (h' : VecEAt R d a ys) : xs = ys := by
  unfold VecEAt at h h'
  exact VecAt.unique (fun _ _ _ ↦ F192At.unique) h h'

theorem VecKAt.unique {a : BitVec 64} {xs ys : List K} (h : VecKAt R d a xs)
    (h' : VecKAt R d a ys) : xs = ys := by
  unfold VecKAt at h h'
  exact VecAt.unique (fun _ _ _ ↦ KAt.unique) h h'

theorem UsizesAt.unique {a : BitVec 64} {xs ys : List Nat} (h : UsizesAt R d a xs)
    (h' : UsizesAt R d a ys) (hl : xs.length = ys.length) : xs = ys :=
  ElemsAt.unique (fun _ _ _ ↦ NatAt.unique) h h' hl

theorem bytesVec_unique {a : BitVec 64} {xs ys : List UInt8}
    (h : VecAt R 1 1 (fun d p b ↦ BytesIn R d p [b]) d a xs)
    (h' : VecAt R 1 1 (fun d p b ↦ BytesIn R d p [b]) d a ys) : xs = ys :=
  VecAt.unique (fun _ _ _ hx hy ↦ by
    have := bytesAt_unique hx.1 hy.1 rfl
    simpa only [List.cons.injEq, and_true] using this) h h'

/-- The tag a `Coord`'s first word holds. -/
def Coord.tag : Coord → Nat
  | .const _ => 0
  | .col _ => 1
  | .scaled .. => 2
  | .prod .. => 3
  | .index => 4
  | .publicCol _ => 5
  | .sum _ => 6

theorem CoordAt.tag_at {a : BitVec 64} (c : Coord) (h : CoordAt R d a c) :
    UsizeAt R d a c.tag := by
  cases c <;> rw [CoordAt] at h <;> first | exact h.1 | exact h

/-- Two coordinates the same bytes hold are equal, if the first is not a sum. -/
theorem CoordAt.unique_of_tag_ne {a : BitVec 64} (c c' : Coord) (hc : c.tag ≠ 6)
    (h : CoordAt R d a c) (h' : CoordAt R d a c') : c = c' := by
  have ht := NatAt.unique (CoordAt.tag_at c h) (CoordAt.tag_at c' h')
  cases c <;> cases c' <;> simp only [Coord.tag, Nat.reduceEqDiff] at ht hc <;>
    rw [CoordAt] at h h'
  case const.const => rw [KAt.unique h.2 h'.2]
  case col.col => rw [NatAt.unique h.2 h'.2]
  case scaled.scaled => rw [NatAt.unique h.2.1 h'.2.1, KAt.unique h.2.2 h'.2.2]
  case prod.prod =>
    rw [NatAt.unique h.2.1 h'.2.1, NatAt.unique h.2.2.1 h'.2.2.1, KAt.unique h.2.2.2 h'.2.2.2]
  case publicCol.publicCol => rw [NatAt.unique h.2 h'.2]
  case sum.sum => exact absurd rfl hc

theorem CoordAt.unique {a : BitVec 64} :
    (c c' : Coord) → CoordAt R d a c → CoordAt R d a c' → c = c'
  | .const v, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .col i, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .scaled i k, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .prod i j k, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .index, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .publicCol s, c', h, h' => CoordAt.unique_of_tag_ne _ c' (by simp only [Coord.tag]; omega) h h'
  | .sum cs, c', h, h' => by
    have ht := NatAt.unique (CoordAt.tag_at _ h) (CoordAt.tag_at c' h')
    cases c' <;> simp only [Coord.tag, Nat.reduceEqDiff] at ht
    rename_i cs'
    rw [CoordAt] at h h'
    obtain ⟨_, _, p, _, hp, hl, _, _, _, _, _, he⟩ := h
    obtain ⟨_, _, p', _, hp', hl', _, _, _, _, _, he'⟩ := h'
    obtain rfl := NatAt.unique hp hp'
    have hlen := NatAt.unique hl hl'
    congr 1
    exact List.ext_getElem hlen fun i h1 h2 ↦ CoordAt.unique _ _ (he i h1) (he' i h2)
termination_by c => c
decreasing_by
  all_goals
    simp_wf
    have := List.sizeOf_lt_of_mem (List.getElem_mem h1)
    omega

theorem BlockAt.unique {a : BitVec 64} {b b' : List Coord × Nat × Nat}
    (h : BlockAt R d a b.1 b.2.1 b.2.2) (h' : BlockAt R d a b'.1 b'.2.1 b'.2.2) : b = b' := by
  obtain ⟨c, k, r⟩ := b
  obtain ⟨c', k', r'⟩ := b'
  dsimp only at h h'
  rw [VecAt.unique (fun _ x y ↦ CoordAt.unique x y) h.1 h'.1, NatAt.unique h.2.1 h'.2.1,
    NatAt.unique h.2.2 h'.2.2]

theorem BlocksAt.unique {a : BitVec 64} {bs bs' : List (List Coord × Nat × Nat)}
    (h : BlocksAt R d a bs) (h' : BlocksAt R d a bs') : bs = bs' := by
  unfold BlocksAt at h h'
  exact VecAt.unique (fun _ x y hx hy ↦ BlockAt.unique (b := x) (b' := y) hx hy) h h'

theorem PlacementAt.unique {a : BitVec 64} {p p' : Option (Nat × Nat)} (h : PlacementAt R d a p)
    (h' : PlacementAt R d a p') : p = p' := by
  rcases p with _ | ⟨v, i⟩ <;> rcases p' with _ | ⟨v', i'⟩ <;> simp only [PlacementAt] at h h'
  · rfl
  · exact absurd (NatAt.unique h h'.1) (by decide)
  · exact absurd (NatAt.unique h.1 h') (by decide)
  · rw [NatAt.unique h.2.1 h'.2.1, NatAt.unique h.2.2 h'.2.2]

end

end ProverAsm.Statement

namespace ProverAsm.Model.Orch

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile ProverAsm.Statement

@[expose] public section

/-! ## The witness and its layout -/

variable {T : Types} {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64}

/-- A placement's fields: its variables and its index. -/
def placementFields (p : Option Placement) : Option (Nat × Nat) :=
  p.map fun p ↦ (p.variableCount, p.index)

theorem placementFields_injective : Function.Injective placementFields := by
  intro p p' h
  rcases p with _ | ⟨v, i⟩ <;> rcases p' with _ | ⟨v', i'⟩ <;>
    simp_all only [placementFields, Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq, Prod.mk.injEq]

/-- **`cpu::layout::Layout` in memory**: the bytes from `a` hold `l`, its bus blocks' fields as
`blockFields` gives them. -/
def Layout.At (blockFields : T.Block → List Coord × Nat × Nat) (R : BitVec 64 → Prop)
    (d : DataMem) (a : BitVec 64) (l : Layout T) : Prop :=
  LayoutAt R d a (l.push.map blockFields) (l.pull.map blockFields) (l.count.map blockFields)
    (l.placements.map placementFields) l.shape.mu l.shape.nLanes l.taus l.rows

theorem Layout.at_iff {blockFields : T.Block → List Coord × Nat × Nat} {l : Layout T} :
    l.At blockFields R d a ↔ LayoutAt R d a (l.push.map blockFields) (l.pull.map blockFields)
      (l.count.map blockFields) (l.placements.map placementFields) l.shape.mu l.shape.nLanes
      l.taus l.rows :=
  Iff.rfl

/-- The bytes determine a layout, if they determine a block. -/
theorem Layout.At.unique {blockFields : T.Block → List Coord × Nat × Nat}
    (hb : Function.Injective blockFields) {l l' : Layout T} (h : l.At blockFields R d a)
    (h' : l'.At blockFields R d a) : l = l' := by
  obtain ⟨push, pull, count, pl, ⟨mu, nl⟩, taus, rows⟩ := l
  obtain ⟨push', pull', count', pl', ⟨mu', nl'⟩, taus', rows'⟩ := l'
  obtain ⟨h1, h2, h3, h4, h5, h6, ht, h7, hr, h8⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6', ht', h7', hr', h8'⟩ := h'
  have e1 := (map_injective hb) (h1.unique h1')
  have e2 := (map_injective hb) (h2.unique h2')
  have e3 := (map_injective hb) (h3.unique h3')
  have e4 := (map_injective placementFields_injective)
    (VecAt.unique (fun _ _ _ ↦ PlacementAt.unique) h4 h4')
  have e5 := h5.unique h5'
  have e6 := h6.unique h6'
  have e7 := h7.unique h7' (ht.trans ht'.symm)
  have e8 := h8.unique h8' (hr.trans hr'.symm)
  subst e1 e2 e3 e4 e5 e6 e7 e8
  rfl

/-- `keccak_gkr::Shape::new`'s `n_log`: the log-size of the instances, `steps` padded to `BLOCK`
(`512`) and to a power of two. -/
def nLogOf (steps : Nat) : Nat := Nat.log2 (max steps 512).nextPowerOfTwo

/-- **`cpu::layout::Witness` in memory**: the bytes from `a` hold `w`. -/
def Witness.At (blockFields : T.Block → List Coord × Nat × Nat) (R : BitVec 64 → Prop)
    (d : DataMem) (a : BitVec 64) (w : Witness T) : Prop :=
  WitnessAt R d a w.q.toList (w.virt.1.map Array.toList) (w.virt.2.map Array.toList)
    (fun d p ↦ w.layout.At blockFields R d p) w.logMem (nLogOf w.keccakReduction.steps)
    w.keccakReduction.shape.depth w.keccakReduction.steps

theorem Witness.at_iff {blockFields : T.Block → List Coord × Nat × Nat} {w : Witness T} :
    w.At blockFields R d a ↔ WitnessAt R d a w.q.toList (w.virt.1.map Array.toList)
      (w.virt.2.map Array.toList) (fun d p ↦ w.layout.At blockFields R d p) w.logMem
      (nLogOf w.keccakReduction.steps) w.keccakReduction.shape.depth
      w.keccakReduction.steps :=
  Iff.rfl

/-- The bytes determine a witness whose reduction's shape has the steps' `nLogOf`, as `Blocks.place`
builds it, if they determine a block. -/
theorem Witness.At.unique {blockFields : T.Block → List Coord × Nat × Nat}
    (hb : Function.Injective blockFields) {w w' : Witness T} (h : w.At blockFields R d a)
    (h' : w'.At blockFields R d a)
    (hs : w.keccakReduction.shape.nLog = nLogOf w.keccakReduction.steps)
    (hs' : w'.keccakReduction.shape.nLog = nLogOf w'.keccakReduction.steps) : w = w' := by
  obtain ⟨q, ⟨vo, vi⟩, l, lm, ⟨⟨ss, dp⟩, st⟩⟩ := w
  obtain ⟨q', ⟨vo', vi'⟩, l', lm', ⟨⟨ss', dp'⟩, st'⟩⟩ := w'
  simp only at hs hs'
  subst hs hs'
  obtain ⟨h1, h2, h3, h4, h5, -, h7, h8⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', -, h7', h8'⟩ := h'
  have arr : Function.Injective (Array.toList (α := K)) := fun x y e ↦ Array.ext' e
  have e1 := arr (h1.unique h1')
  have e2 := (map_injective arr)
    (VecAt.unique (fun _ _ _ ↦ VecKAt.unique) h2 h2')
  have e3 := (map_injective arr)
    (VecAt.unique (fun _ _ _ ↦ VecKAt.unique) h3 h3')
  have e4 := Layout.At.unique hb h4 h4'
  have e5 := h5.unique h5'
  have e7 := h7.unique h7'
  have e8 := h8.unique h8'
  subst e1 e2 e3 e4 e5 e7 e8
  rfl

/-! ## The execution -/

/-- **`cpu::Execution` in memory**: the bytes from `a` hold `e`, its memory's image as `image`
gives it and its trace's bytes as `traceAt` says. -/
def Execution.At (image : T.Memory → (κ : Nat) × MemoryImage κ)
    (traceAt : T.Trace → DataMem → BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (e : Execution T) : Prop :=
  ExecutionAt (traceAt e.trace) d a (image e.mem).1 (image e.mem).2 e.unconstrainedReads e.cycles
    e.memUsed

theorem Execution.at_iff {image : T.Memory → (κ : Nat) × MemoryImage κ}
    {traceAt : T.Trace → DataMem → BitVec 64 → Prop} {e : Execution T} :
    e.At image traceAt d a ↔ ExecutionAt (traceAt e.trace) d a (image e.mem).1 (image e.mem).2
      e.unconstrainedReads e.cycles e.memUsed :=
  Iff.rfl

/-- The bytes determine a memory image. -/
theorem MemoryAt.unique {κ κ' : Nat} {img : MemoryImage κ} {img' : MemoryImage κ'}
    (h : MemoryAt d a κ img) (h' : MemoryAt d a κ' img') :
    (⟨κ, img⟩ : (κ : Nat) × MemoryImage κ) = ⟨κ', img'⟩ := by
  obtain ⟨hl, pages, hp, hi⟩ := h
  obtain ⟨hl', pages', hp', hi'⟩ := h'
  obtain rfl : κ = κ' := by
    have := congrArg Nat.log2 (hl.unique hl')
    simpa only [Nat.log2_two_pow] using this
  obtain rfl := VecAt.unique (fun _ _ _ ↦ NatAt.unique) hp hp'
  refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
  have hx := hi i
  have hy := hi' i
  split at hx
  · rename_i heq
    rw [heq] at hy
    exact hx.unique hy
  · rename_i heq
    rw [heq] at hy
    exact hx.trans hy.symm

/-- The bytes determine an execution's memory image, unconstrained reads, steps and cells used:
all of it but its trace, which `traceAt` lays out. -/
theorem Execution.At.unique {image : T.Memory → (κ : Nat) × MemoryImage κ}
    {traceAt : T.Trace → DataMem → BitVec 64 → Prop} {e e' : Execution T}
    (h : e.At image traceAt d a) (h' : e'.At image traceAt d a) :
    image e.mem = image e'.mem ∧ e.unconstrainedReads = e'.unconstrainedReads ∧
      e.cycles = e'.cycles ∧ e.memUsed = e'.memUsed :=
  ⟨MemoryAt.unique h.1 h'.1, VecAt.unique (fun _ _ _ ↦ NatAt.unique) h.2.1 h'.2.1,
    h.2.2.2.1.unique h'.2.2.2.1, h.2.2.2.2.unique h'.2.2.2.2⟩

/-! ## The bus and the table sumcheck -/

/-- A column claim's fields. -/
def columnClaimFields (c : ColumnClaim) : Nat × List E × E := (c.col, c.point, c.value)

theorem columnClaimFields_injective : Function.Injective columnClaimFields := by
  intro c c' h
  obtain ⟨col, point, value⟩ := c
  obtain ⟨col', point', value'⟩ := c'
  simp_all only [columnClaimFields, Prod.mk.injEq]

theorem columnClaimAt_unique {c c' : Nat × List E × E}
    (h : ColumnClaimAt R d a c.1 c.2.1 c.2.2) (h' : ColumnClaimAt R d a c'.1 c'.2.1 c'.2.2) :
    c = c' := by
  obtain ⟨col, point, value⟩ := c
  obtain ⟨col', point', value'⟩ := c'

  dsimp only [ProdTermAt] at h h'
  rw [h.1.unique h'.1, h.2.1.unique h'.2.1, h.2.2.unique h'.2.2]

/-- **`leaf::ColumnClaim` in memory.** -/
def ColumnClaim.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (c : ColumnClaim) :
    Prop :=
  ColumnClaimAt R d a c.col c.point c.value

theorem ColumnClaim.at_iff {c : ColumnClaim} :
    c.At R d a ↔ ColumnClaimAt R d a c.col c.point c.value :=
  Iff.rfl

theorem ColumnClaim.At.unique {c c' : ColumnClaim} (h : c.At R d a) (h' : c'.At R d a) :
    c = c' :=
  columnClaimFields_injective
    (columnClaimAt_unique (c := columnClaimFields c) (c' := columnClaimFields c') h h')

theorem prodTermAt_unique {t t' : Nat × Nat × E} (h : ProdTermAt R d a t)
    (h' : ProdTermAt R d a t') : t = t' := by
  obtain ⟨i, j, c⟩ := t
  obtain ⟨i', j', c'⟩ := t'

  dsimp only [ProdTermAt] at h h'
  rw [h.1.unique h'.1, h.2.1.unique h'.2.1, h.2.2.unique h'.2.2]

/-- A form's fields. -/
def busFormFields (f : BusForm) : List E × List (Nat × Nat × E) × E :=
  (f.coeffs, f.prods, f.constant)

theorem busFormFields_injective : Function.Injective busFormFields := by
  intro f f' h
  obtain ⟨c, p, k⟩ := f
  obtain ⟨c', p', k'⟩ := f'
  simp_all only [busFormFields, Prod.mk.injEq]

theorem busFormAt_unique {f f' : List E × List (Nat × Nat × E) × E}
    (h : BusFormAt R d a f.1 f.2.1 f.2.2) (h' : BusFormAt R d a f'.1 f'.2.1 f'.2.2) : f = f' := by
  obtain ⟨c, p, k⟩ := f
  obtain ⟨c', p', k'⟩ := f'

  dsimp only [ProdTermAt] at h h'
  rw [h.1.unique h'.1, VecAt.unique (fun _ _ _ ↦ prodTermAt_unique) h.2.1 h'.2.1,
    h.2.2.unique h'.2.2]

/-- **`leaf::BusForm` in memory.** -/
def BusForm.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (f : BusForm) : Prop :=
  BusFormAt R d a f.coeffs f.prods f.constant

theorem BusForm.at_iff {f : BusForm} : f.At R d a ↔ BusFormAt R d a f.coeffs f.prods f.constant :=
  Iff.rfl

theorem BusForm.At.unique {f f' : BusForm} (h : f.At R d a) (h' : f'.At R d a) : f = f' :=
  busFormFields_injective (busFormAt_unique (f := busFormFields f) (f' := busFormFields f') h h')

/-- **`leaf::BusProof` in memory**: the bytes from `a` hold `b`, whose trees are the first
`busTrees` of `b.forms`. -/
def BusProof.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (b : BusProof) : Prop :=
  BusProofAt R d a (b.claims.map columnClaimFields) b.point
    fun t ↦ (b.forms.getD t.val []).map busFormFields

theorem BusProof.at_iff {b : BusProof} :
    b.At R d a ↔ BusProofAt R d a (b.claims.map columnClaimFields) b.point
      (fun t ↦ (b.forms.getD t.val []).map busFormFields) :=
  Iff.rfl

/-- The bytes determine a bus proof of `busTrees` trees. -/
theorem BusProof.At.unique {b b' : BusProof} (h : b.At R d a) (h' : b'.At R d a)
    (hl : b.forms.length = busTrees) (hl' : b'.forms.length = busTrees) : b = b' := by
  obtain ⟨claims, point, forms⟩ := b
  obtain ⟨claims', point', forms'⟩ := b'
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  simp only at hl hl'
  have e1 := (map_injective columnClaimFields_injective)
    (VecAt.unique (fun _ _ _ ↦ columnClaimAt_unique) h1 h1')
  have e2 := h2.unique h2'
  have e3 : forms = forms' := by
    refine List.ext_getElem (hl.trans hl'.symm) fun i h1 h2 ↦ ?_
    have := (map_injective busFormFields_injective)
      (VecAt.unique (fun _ _ _ ↦ busFormAt_unique) (h3 ⟨i, hl ▸ h1⟩) (h3' ⟨i, hl ▸ h1⟩))
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem h2, Option.getD_some] using this
  subst e1 e2 e3
  rfl

/-- **`table_sumcheck::Claims` in memory.** -/
def TableClaims.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (c : TableClaims) :
    Prop :=
  TableClaimsAt R d a c.chi c.evals

theorem TableClaims.at_iff {c : TableClaims} : c.At R d a ↔ TableClaimsAt R d a c.chi c.evals :=
  Iff.rfl

theorem TableClaims.At.unique {c c' : TableClaims} (h : c.At R d a) (h' : c'.At R d a) :
    c = c' := by
  obtain ⟨chi, evals⟩ := c
  obtain ⟨chi', evals'⟩ := c'
  dsimp only [TableClaims.At, TableClaimsAt] at h h'
  rw [h.1.unique h'.1, h.2.unique h'.2]

/-! ## The Keccak reduction -/

/-- **`keccak_gkr::OutputClaim` in memory.** -/
def OutputClaim.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (c : OutputClaim) :
    Prop :=
  OutputClaimAt R d a c.inst c.weights c.blockWeights.toList c.value

theorem OutputClaim.at_iff {c : OutputClaim} :
    c.At R d a ↔ OutputClaimAt R d a c.inst c.weights c.blockWeights.toList c.value :=
  Iff.rfl

theorem OutputClaim.At.unique {c c' : OutputClaim} (h : c.At R d a) (h' : c'.At R d a) :
    c = c' := by
  obtain ⟨i, w, v, b⟩ := c
  obtain ⟨i', w', v', b'⟩ := c'
  dsimp only [OutputClaim.At, OutputClaimAt] at h h'
  rw [h.1.unique h'.1, h.2.1.unique h'.2.1, Array.ext' (h.2.2.1.unique h'.2.2.1), h.2.2.2.unique h'.2.2.2]

/-- **`keccak_gkr::Opening` in memory.** -/
def Opening.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (o : Opening) : Prop :=
  KeccakOpeningAt R d a o.point o.slices

theorem Opening.at_iff {o : Opening} : o.At R d a ↔ KeccakOpeningAt R d a o.point o.slices :=
  Iff.rfl

theorem Opening.At.unique {o o' : Opening} (h : o.At R d a) (h' : o'.At R d a) : o = o' := by
  obtain ⟨p, s⟩ := o
  obtain ⟨p', s'⟩ := o'
  dsimp only [Opening.At, KeccakOpeningAt] at h h'
  rw [h.1.unique h'.1, h.2.unique h'.2]

/-! ## The PCS's claims -/

/-- **`pcs::StackClaim` in memory.** -/
def StackClaim.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (c : StackClaim) : Prop :=
  StackClaimAt R d a c.lowPoint c.offset c.value

theorem StackClaim.at_iff {c : StackClaim} :
    c.At R d a ↔ StackClaimAt R d a c.lowPoint c.offset c.value :=
  Iff.rfl

theorem StackClaim.At.unique {c c' : StackClaim} (h : c.At R d a) (h' : c'.At R d a) :
    c = c' := by
  obtain ⟨o, p, v⟩ := c
  obtain ⟨o', p', v'⟩ := c'
  dsimp only [StackClaim.At, StackClaimAt] at h h'
  rw [h.1.unique h'.1, h.2.1.unique h'.2.1, h.2.2.unique h'.2.2]

/-- A ring-switched claim's fields. -/
def ringSwitchClaimFields (c : RingSwitchClaim) : List E × Option (List E) :=
  (c.suffixPoint, c.sHatV)

theorem ringSwitchClaimFields_injective : Function.Injective ringSwitchClaimFields := by
  intro c c' h
  obtain ⟨p, s⟩ := c
  obtain ⟨p', s'⟩ := c'
  simp_all only [ringSwitchClaimFields, Prod.mk.injEq]

/-- The bytes determine a ring-switched claim: a `None` (`vecNoneTag` in the first word of
`s_hat_v`) is never a `Vec`. -/
theorem ringSwitchClaimAt_unique {c c' : List E × Option (List E)}
    (h : RingSwitchClaimAt R d a c.1 c.2) (h' : RingSwitchClaimAt R d a c'.1 c'.2) : c = c' := by
  obtain ⟨p, s⟩ := c
  obtain ⟨p', s'⟩ := c'
  dsimp only at h h'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  rw [VecEAt.unique h1 h1']
  rcases s with _ | vs <;> rcases s' with _ | vs' <;> simp only at h2 h2'
  all_goals first
    | rfl
    | exact (VecAt.ne_none (by unfold VecEAt at h2'; exact h2') h2).elim
    | exact (VecAt.ne_none (by unfold VecEAt at h2; exact h2) h2').elim
    | rw [VecEAt.unique h2 h2']

/-- **`pcs::RingSwitchClaim` in memory.** -/
def RingSwitchClaim.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64)
    (c : RingSwitchClaim) : Prop :=
  RingSwitchClaimAt R d a c.suffixPoint c.sHatV

theorem RingSwitchClaim.at_iff {c : RingSwitchClaim} :
    c.At R d a ↔ RingSwitchClaimAt R d a c.suffixPoint c.sHatV :=
  Iff.rfl

theorem RingSwitchClaim.At.unique {c c' : RingSwitchClaim} (h : c.At R d a) (h' : c'.At R d a) :
    c = c' :=
  ringSwitchClaimFields_injective (ringSwitchClaimAt_unique (c := ringSwitchClaimFields c)
    (c' := ringSwitchClaimFields c') h h')

/-- **`pcs::RingSwitchOpen` in memory.** -/
def RingSwitchOpen.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (o : RingSwitchOpen) :
    Prop :=
  RingSwitchOpenAt R d a (o.claims.map ringSwitchClaimFields) o.offset

theorem RingSwitchOpen.at_iff {o : RingSwitchOpen} :
    o.At R d a ↔ RingSwitchOpenAt R d a (o.claims.map ringSwitchClaimFields) o.offset :=
  Iff.rfl

theorem RingSwitchOpen.At.unique {o o' : RingSwitchOpen} (h : o.At R d a) (h' : o'.At R d a) :
    o = o' := by
  obtain ⟨off, cs⟩ := o
  obtain ⟨off', cs'⟩ := o'
  have e1 := (map_injective ringSwitchClaimFields_injective)
    (VecAt.unique (fun _ _ _ ↦ ringSwitchClaimAt_unique) h.1 h'.1)
  have e2 := h.2.unique h'.2
  subst e1 e2
  rfl

/-! ## The transcript -/

/-- The lanes `FiatShamirState` holds for the sponge `s`: the next permutation's input. -/
def spongeLanes (s : Sponge) : List Nat := (duplexInput s).toList.map UInt64.toNat

/-- **`fiat_shamir_prover::ProverState` in memory**: the bytes from `a` hold `p`, its sponge as
the next permutation's input (`duplexInput`), the scalars waiting and the grind's challenge. -/
def ProverState.At (R : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (p : ProverState) :
    Prop :=
  ProverStateAt R d a
    (fun d a ↦ FiatShamirStateAt R d a p.fs.ground (spongeLanes p.fs) p.fs.pending.length)
    p.proof p.openings

theorem ProverState.at_iff {p : ProverState} :
    p.At R d a ↔ ProverStateAt R d a
      (fun d a ↦ FiatShamirStateAt R d a p.fs.ground (spongeLanes p.fs) p.fs.pending.length)
      p.proof p.openings :=
  Iff.rfl

/-- The bytes determine a transcript's proof bytes, openings and grind challenge, the next
permutation's input and the count of scalars waiting. -/
theorem ProverState.At.unique {p p' : ProverState} (h : p.At R d a) (h' : p'.At R d a) :
    p.proof = p'.proof ∧ p.openings = p'.openings ∧ p.fs.ground = p'.fs.ground ∧
      duplexInput p.fs = duplexInput p'.fs ∧ p.fs.pending.length = p'.fs.pending.length := by
  obtain ⟨⟨hg, hl, hs, hn⟩, hp, ho⟩ := h
  obtain ⟨⟨hg', hl', hs', hn'⟩, hp', ho'⟩ := h'
  refine ⟨bytesVec_unique hp hp', VecAt.unique (fun _ _ _ ↦ bytesVec_unique) ho ho', ?_, ?_,
    hn.unique hn'⟩
  · rcases hgr : p.fs.ground with _ | x <;> rcases hgr' : p'.fs.ground with _ | x' <;>
      rw [hgr] at hg <;> rw [hgr'] at hg' <;> simp only at hg hg'
    all_goals first
      | rfl
      | exact absurd (NatAt.unique hg hg'.1) (by decide)
      | exact absurd (NatAt.unique hg.1 hg') (by decide)
      | rw [F192At.unique hg.2 hg'.2]
  · have e := ElemsAt.unique (fun _ _ _ ↦ NatAt.unique) hs hs' (hl.trans hl'.symm)
    apply Vector.toList_inj.mp
    exact map_injective (fun x y e ↦ UInt64.toNat_inj.mp e) e

end

end ProverAsm.Model.Orch
