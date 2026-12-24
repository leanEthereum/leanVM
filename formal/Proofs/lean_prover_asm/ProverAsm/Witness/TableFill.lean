module

public import ProverAsm.Contract.Layout.BuildCallees
public import ProverAsm.Witness.LayoutBuild
public meta import ProverAsm.Witness.LayoutBuild
public meta import ProverAsm.Contract.Layout.BuildCallees

/-!
# The fills' jobs' environments and a built `TABLES` hold

One memory `dmF` on which the hypotheses of the fills' jobs (`Contract.Layout.FillJobSpec`) about the environment the
fill writes before its dispatch, and of `g_pow`'s `TABLES` once built, hold, so neither is vacuous:

- `fillEnv_set`, `fillEnv_jump`, `fillEnv_keccak`: `FillEnvAt` (with `FillClosureAt`) for each of the closures'
  three shapes (`SET`'s stands for `XOR`, `MUL` and `DEREF`, which share it), one window of the height `32`, no
  trace row; the context at `0x10000`, its trace at `0x11000`, the environments from `0x100000`, `0x200000` and
  `0x300000`;
- `gPowTables_built`: `GPowTablesAt` with `TABLES` built (the `Once` word `0`), its two buffers at `0x1000000` and
  `0x2000000`, live, holding `g^i` and `g^(2^16·i)`. The labels are `Witness.LayoutBuild`'s (`TABLES` at `0x7000`);
- `fillRel_built`: `FillRel` of `SET`'s environment there, from the same memory: `TABLES`' buffers apart from the job's
  bytes and the window, so the fills' jobs' `Same` and invariant hold of a memory with `TABLES` built.

The memory is the bytes of a list of apart regions (`storeAll`); the padding blocks and the powers are lists of
words, read back by `holdsAt_flatMap`, so no check decides over their bytes; `layOkF` decides over the literal `layF`.
-/

@[expose] public section

namespace ProverAsm.Witness.TableFill

open NativeRustcX64 LeanVM.Parameters XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.Commit (Ent storeAll holdsAt_storeAll mapped_of mapped_at noWrap_of wordOf_at w)
open ProverAsm.Witness.LayoutBuild (usz_ws wordAt_ws toNat_off trace0 addr_gpt)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)

set_option maxRecDepth 100000

/-! ## Blocks of a fixed length -/

theorem length_flatMap_const {α : Type} {f : α → List UInt8} {n : Nat} (hf : ∀ x, (f x).length = n) :
    ∀ l : List α, (l.flatMap f).length = n * l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_const hf l, List.length_cons, Nat.mul_succ,
      Nat.add_comm]

theorem getElem?_flatMap_const {α : Type} {f : α → List UInt8} {n : Nat} (hf : ∀ x, (f x).length = n) :
    ∀ (l : List α) (k i : Nat) (hk : k < l.length), i < n → (l.flatMap f)[n * k + i]? = (f l[k])[i]?
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | x :: l, 0, i, _, hi => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
    rfl
  | x :: l, k + 1, i, hk, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
      show n * (k + 1) + i - n = n * k + i by rw [Nat.mul_succ]; omega]
    exact getElem?_flatMap_const hf l k i (Nat.lt_of_succ_lt_succ hk) hi

/-- Block `k` of a region of blocks of `n` bytes each. -/
theorem holdsAt_flatMap {α : Type} {f : α → List UInt8} {n : Nat} (hf : ∀ x, (f x).length = n) {d : DataMem}
    {a : BitVec 64} {l : List α} (h : HoldsAt d a (l.flatMap f)) (k : Nat) (hk : k < l.length) :
    HoldsAt d (a + BitVec.ofNat 64 (n * k)) (f l[k]) := fun i hi ↦ by
  have hi' : i < n := hf l[k] ▸ hi
  have hlen : n * k + i < (l.flatMap f).length := by
    rw [length_flatMap_const hf]
    have : n * k + n ≤ n * l.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hk
    omega
  have := getElem?_flatMap_const hf l k i hk hi'
  rw [List.getElem?_eq_getElem hlen, List.getElem?_eq_getElem hi, Option.some.injEq] at this
  rw [ProverAsm.Runtime.add_ofNat_add, h _ hlen, this]

/-! ## The memory -/

/-- Column `c` of a table's padding block: `RUN` copies of the padding row's `c`. -/
def padCol (kind : TableKind) (c : Nat) : List UInt8 :=
  (List.replicate runRows (kind.padding.getD c 0)).flatMap K.toBytes

theorem length_padCol (kind : TableKind) (c : Nat) : (padCol kind c).length = 8 * runRows := by
  rw [padCol, length_flatMap_toBytes, List.length_replicate]

/-- A table's padding block, its columns in order. -/
def padBytes (kind : TableKind) : List UInt8 := (List.range kind.nCommittedColumns).flatMap (padCol kind)

theorem length_padBytes (kind : TableKind) : (padBytes kind).length = 8 * runRows * kind.nCommittedColumns := by
  rw [padBytes, length_flatMap_const (length_padCol kind), List.length_range]

/-- The context's address, its trace's, the window's. -/
abbrev ctxA : Nat := 0x10000
abbrev traceA : Nat := 0x11000
abbrev winA : Nat := 0x9000000

/-- The `j`-th environment's base. -/
abbrev baseA (j : Nat) : Nat := 0x100000 * (j + 1)

/-- The closure's words: `SET`'s `[cs, rows]`, `JUMP`'s `[rows, cs, ms, ctx]`, `KECCAK`'s `[ctx, cs]`. -/
def cloWs (kind : TableKind) (j : Nat) : List Nat :=
  match kind with
  | .jump => [traceA + 128, baseA j + 0x300, baseA j + 0x310, ctxA]
  | .keccak => [ctxA, baseA j + 0x300, 0, 0]
  | _ => [baseA j + 0x300, traceA + 64, 0, 0]

/-- The words at `cs` (and `ms` after it): `SET`'s `cs` holds the context, `KECCAK`'s the height. -/
def csWs (kind : TableKind) : List Nat :=
  match kind with
  | .jump => [0, 0, 0]
  | .keccak => [32, 0, 0]
  | _ => [ctxA, 0, 0]

/-- The `j`-th environment's regions, for a table `kind`: the five words, the height and the rows' count, the
closure, `cs` and `ms`, the windows' array (one window of the height at `winA`), the padding block. -/
def kindEnts (kind : TableKind) (j : Nat) : List Ent :=
  let b := baseA j
  [(BitVec.ofNat 64 b, 40, ([b + 0x100, b + 0x1000, b + 0x108, b + 0x200, b + 0x400]).flatMap w),
    (BitVec.ofNat 64 (b + 0x100), 16, ([32, 0]).flatMap w),
    (BitVec.ofNat 64 (b + 0x200), 32, (cloWs kind j).flatMap w),
    (BitVec.ofNat 64 (b + 0x300), 24, (csWs kind).flatMap w),
    (BitVec.ofNat 64 (b + 0x400), 16, ([1, winA]).flatMap w),
    (BitVec.ofNat 64 (b + 0x1000), 8 * runRows * kind.nCommittedColumns, padBytes kind)]

/-- `TABLES`' powers. -/
def gpowList (k : Nat) : List K := (List.range (2 ^ 16)).map fun i ↦ g ^ (2 ^ (16 * k) * i)

/-- `TABLES` built: the two `Vec`s (capacity, buffer, length) and the `Once` word `0`. -/
def gptWs : List Nat := [2 ^ 16, 0x1000000, 2 ^ 16, 2 ^ 16, 0x2000000, 2 ^ 16, 0]

def entsF : List Ent :=
  [(BitVec.ofNat 64 ctxA, 104, ([0, 0, 0, traceA] ++ List.replicate 9 0).flatMap w),
    (0x7000, 56, gptWs.flatMap w),
    (0x1000000, 8 * 2 ^ 16, (gpowList 0).flatMap K.toBytes),
    (0x2000000, 8 * 2 ^ 16, (gpowList 1).flatMap K.toBytes)] ++
    kindEnts .set 0 ++ kindEnts .jump 1 ++ kindEnts .keccak 2

/-- `entsF`'s addresses and lengths, literal, so the kernel decides `LayOk` without evaluating the regions. -/
def layF : List (BitVec 64 × Nat) :=
  [(0x10000, 104), (0x7000, 56), (0x1000000, 0x80000), (0x2000000, 0x80000),
    (0x100000, 40), (0x100100, 16), (0x100200, 32), (0x100300, 24), (0x100400, 16), (0x101000, 2048),
    (0x200000, 40), (0x200100, 16), (0x200200, 32), (0x200300, 24), (0x200400, 16), (0x201000, 3584),
    (0x300000, 40), (0x300100, 16), (0x300200, 32), (0x300300, 24), (0x300400, 16),
    (0x301000, 8 * runRows * TableKind.keccak.nCommittedColumns)]

theorem layF_eq : entsF.map (fun e ↦ (e.1, e.2.1)) = layF := rfl

theorem layOkF : ProverAsm.Witness.Commit.LayOk (entsF.map fun e ↦ (e.1, e.2.1)) := by
  rw [layF_eq]
  decide +kernel

theorem kindEnts_len (kind : TableKind) (j : Nat) : ∀ e ∈ kindEnts kind j, e.2.2.length = e.2.1 := by
  intro e he
  simp only [kindEnts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · cases kind <;> rfl
  · cases kind <;> rfl
  · rfl
  · exact length_padBytes kind

theorem entsF_len : ∀ e ∈ entsF, e.2.2.length = e.2.1 := by
  intro e he
  rw [entsF] at he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl
        · rfl
        · rfl
        · rw [length_flatMap_toBytes, gpowList, List.length_map, List.length_range]
        · rw [length_flatMap_toBytes, gpowList, List.length_map, List.length_range]
      · exact kindEnts_len _ _ e he
    · exact kindEnts_len _ _ e he
  · exact kindEnts_len _ _ e he

def dmF : DataMem := storeAll {} entsF

theorem holdF {e : Ent} (he : e ∈ entsF) : HoldsAt dmF e.1 e.2.2 := holdsAt_storeAll entsF {} entsF_len layOkF e he

theorem holdK (kind : TableKind) (j : Nat) (hk : kindEnts kind j ⊆ entsF) (i : Nat)
    (hi : i < (kindEnts kind j).length) : HoldsAt dmF (kindEnts kind j)[i].1 (kindEnts kind j)[i].2.2 :=
  holdF (hk (List.getElem_mem hi))

theorem sub_set : kindEnts .set 0 ⊆ entsF := fun _ h ↦ by
  simp only [entsF, List.mem_append]; exact .inl (.inl (.inr h))
theorem sub_jump : kindEnts .jump 1 ⊆ entsF := fun _ h ↦ by
  simp only [entsF, List.mem_append]; exact .inl (.inr h)
theorem sub_keccak : kindEnts .keccak 2 ⊆ entsF := fun _ h ↦ by
  simp only [entsF, List.mem_append]; exact .inr h

theorem h_ctx : HoldsAt dmF (BitVec.ofNat 64 ctxA) (([0, 0, 0, traceA] ++ List.replicate 9 0).flatMap w) :=
  holdF (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))

/-! ## The environments -/

/-- The arguments: no trace row, one window of the height `32` at `winA`. -/
def argsF : FillArgs where
  trace := trace0
  bytecodeCount := #[]
  counts := 0
  mem := ⟨#[], 1⟩
  pages _ := 0
  pagesBuf := 8
  gpow := #[]
  prog := #[]
  inputs := #[]
  height := 32
  windows := [(BitVec.ofNat 64 winA, 32)]
  reads _ := False

/-- The `j`-th environment. -/
def envF (j : Nat) : FillEnv :=
  let b := baseA j
  ⟨BitVec.ofNat 64 b, BitVec.ofNat 64 (b + 0x100), BitVec.ofNat 64 (b + 0x1000), BitVec.ofNat 64 (b + 0x108),
    BitVec.ofNat 64 (b + 0x200), BitVec.ofNat 64 (b + 0x400), BitVec.ofNat 64 ctxA, BitVec.ofNat 64 traceA,
    BitVec.ofNat 64 (b + 0x300), BitVec.ofNat 64 (b + 0x310)⟩

/-- The padding block's columns. -/
theorem padAt (kind : TableKind) (j : Nat) (hk : kindEnts kind j ⊆ entsF) (hb : 0x100000 * (j + 1) + 0x1000 +
    8 * runRows * kind.nCommittedColumns ≤ 2 ^ 64) :
    ∀ c < kind.nCommittedColumns, KsAt dmF (off (envF j).pad (8 * runRows * c))
      (List.replicate runRows (kind.padding.getD c 0)) := by
  intro c hc
  have h := holdK kind j hk 5 (by simp [kindEnts])
  simp only [kindEnts, List.getElem_cons_succ, List.getElem_cons_zero] at h
  unfold padBytes at h
  have := holdsAt_flatMap (length_padCol kind) (l := List.range kind.nCommittedColumns) h c
    (by rw [List.length_range]; exact hc)
  rw [List.getElem_range] at this
  have hp : (BitVec.ofNat 64 (0x100000 * (j + 1) + 0x1000)).toNat = 0x100000 * (j + 1) + 0x1000 :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrr : runRows = 32 := rfl
  refine ⟨?_, this⟩
  unfold NoWrap
  rw [List.length_replicate]
  show (BitVec.ofNat 64 (0x100000 * (j + 1) + 0x1000) + BitVec.ofNat 64 (8 * runRows * c)).toNat + 8 * runRows ≤ 2 ^ 64
  have : 8 * runRows * c + 8 * runRows ≤ 8 * runRows * kind.nCommittedColumns := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
  rw [toNat_off hp _ (by omega)]
  omega

/-- The windows' array: the one window's tag `1` and address. -/
theorem winAt {wo : BitVec 64} (h : HoldsAt dmF wo (([1, winA]).flatMap w)) :
    ∀ i (h : i < argsF.windows.length),
      ProverAsm.Runtime.WordAt dmF (off wo (16 * i)) 1 (if argsF.windows[i].2 = 0 then 0 else 1) ∧
        (argsF.windows[i].2 ≠ 0 → UsizeAt dmF (off wo (16 * i + 8)) argsF.windows[i].1.toNat) := by
  intro i hi
  match i, hi with
  | 0, _ =>
    exact ⟨⟨mapped_at h 0 1 (by decide), (wordOf_at h 0 1 (by decide)).trans
      (by simp only [argsF, List.getElem_cons_zero]; rfl)⟩,
      fun _ ↦ usz_ws h 1 _ (by decide) rfl (by simp only [argsF, List.getElem_cons_zero]; decide)
        (by simp only [argsF, List.getElem_cons_zero]; decide)⟩
  | i + 1, h => exact absurd h (by simp [argsF])

/-- **`SET`'s environment** (the closure of `cols`, as `XOR`'s, `MUL`'s and `DEREF`'s). -/
theorem fillEnv_set : FillEnvAt dmF .set (envF 0) argsF := by
  have h0 := holdK .set 0 sub_set 0 (by decide)
  have h1 := holdK .set 0 sub_set 1 (by decide)
  have h2 := holdK .set 0 sub_set 2 (by decide)
  have h3 := holdK .set 0 sub_set 3 (by decide)
  have h4 := holdK .set 0 sub_set 4 (by decide)
  simp only [kindEnts, cloWs, csWs, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3 h4
  exact ⟨wordAt_ws h0 0 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 1 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 2 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 3 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h1 0 _ (by decide) (by decide) (by decide) (by decide), usz_ws h1 1 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h_ctx 3 _ (by decide) (by decide) (by decide) (by decide),
    ⟨wordAt_ws h2 0 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h3 0 _ (by decide) (by decide) (by decide) (by decide),
      wordAt_ws h2 1 _ (by decide) (by decide) (by decide) (by decide)⟩,
    padAt .set 0 sub_set (by decide), winAt h4⟩

theorem csZero : ∀ i (h : i < (([0, 0, 0] : List Nat).flatMap w).length), (([0, 0, 0] : List Nat).flatMap w)[i] = 0 := by
  decide

theorem ctxZero : ∀ i (h : i < (([0, 0, 0, traceA] ++ List.replicate 9 0).flatMap w).length),
    (i < 24 ∨ 32 ≤ i) → (([0, 0, 0, traceA] ++ List.replicate 9 0).flatMap w)[i] = 0 := by decide

/-- **`JUMP`'s environment**: its closure's four words, `cs` and `ms` copies of the context's instructions and
memory. -/
theorem fillEnv_jump : FillEnvAt dmF .jump (envF 1) argsF := by
  have h0 := holdK .jump 1 sub_jump 0 (by decide)
  have h1 := holdK .jump 1 sub_jump 1 (by decide)
  have h2 := holdK .jump 1 sub_jump 2 (by decide)
  have h3 := holdK .jump 1 sub_jump 3 (by decide)
  have h4 := holdK .jump 1 sub_jump 4 (by decide)
  simp only [kindEnts, cloWs, csWs, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3 h4
  refine ⟨wordAt_ws h0 0 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 1 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 2 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 3 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h1 0 _ (by decide) (by decide) (by decide) (by decide), usz_ws h1 1 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h_ctx 3 _ (by decide) (by decide) (by decide) (by decide),
    ⟨wordAt_ws h2 0 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h2 1 _ (by decide) (by decide) (by decide) (by decide),
      wordAt_ws h2 2 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h2 3 _ (by decide) (by decide) (by decide) (by decide),
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    padAt .jump 1 sub_jump (by decide), winAt h4⟩
  · rw [show off (envF 1).cs i = BitVec.ofNat 64 (baseA 1 + 0x300) + BitVec.ofNat 64 i from rfl,
      show off (envF 1).ctx (56 + i) = BitVec.ofNat 64 ctxA + BitVec.ofNat 64 (56 + i) from rfl,
      h3 i (by simp [w, NativeRustc.length_wordBytes]; omega),
      h_ctx (56 + i) (by simp [w, NativeRustc.length_wordBytes]; omega), csZero i, ctxZero (56 + i) _ (by omega)]
  · rw [show off (envF 1).ms i = BitVec.ofNat 64 (baseA 1 + 0x300) + BitVec.ofNat 64 (16 + i) by
        show BitVec.ofNat 64 (baseA 1 + 0x310) + BitVec.ofNat 64 i = _
        rw [← ProverAsm.Runtime.add_ofNat_add (BitVec.ofNat 64 (baseA 1 + 0x300)) 16 i]; congr 1,
      show off (envF 1).ctx (32 + i) = BitVec.ofNat 64 ctxA + BitVec.ofNat 64 (32 + i) from rfl,
      h3 (16 + i) (by simp [w, NativeRustc.length_wordBytes]; omega),
      h_ctx (32 + i) (by simp [w, NativeRustc.length_wordBytes]; omega), csZero (16 + i),
      ctxZero (32 + i) _ (by omega)]

/-- **`KECCAK`'s environment**: its closure the context's address and `cs`, a copy of the height's word. -/
theorem fillEnv_keccak : FillEnvAt dmF .keccak (envF 2) argsF := by
  have h0 := holdK .keccak 2 sub_keccak 0 (by decide)
  have h1 := holdK .keccak 2 sub_keccak 1 (by decide)
  have h2 := holdK .keccak 2 sub_keccak 2 (by decide)
  have h3 := holdK .keccak 2 sub_keccak 3 (by decide)
  have h4 := holdK .keccak 2 sub_keccak 4 (by decide)
  simp only [kindEnts, cloWs, csWs, List.getElem_cons_succ, List.getElem_cons_zero] at h0 h1 h2 h3 h4
  refine ⟨wordAt_ws h0 0 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 1 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 2 _ (by decide) (by decide) (by decide) (by decide),
    wordAt_ws h0 3 _ (by decide) (by decide) (by decide) (by decide), wordAt_ws h0 4 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h1 0 _ (by decide) (by decide) (by decide) (by decide), usz_ws h1 1 _ (by decide) (by decide) (by decide) (by decide),
    usz_ws h_ctx 3 _ (by decide) (by decide) (by decide) (by decide),
    ⟨wordAt_ws h2 0 _ (by decide) (by decide) (by decide) (by decide),
      wordAt_ws h2 1 _ (by decide) (by decide) (by decide) (by decide), fun i hi ↦ ?_⟩,
    padAt .keccak 2 sub_keccak (by decide), winAt h4⟩
  rw [show off (envF 2).cs i = BitVec.ofNat 64 (baseA 2 + 0x300) + BitVec.ofNat 64 i from rfl,
    show off (envF 2).hp i = BitVec.ofNat 64 (baseA 2 + 0x100) + BitVec.ofNat 64 i from rfl,
    h3 i (by simp [w, NativeRustc.length_wordBytes]; omega), h1 i (by simp [w, NativeRustc.length_wordBytes]; omega)]
  revert i; decide

/-! ## `TABLES` built -/

/-- The runtime: owning nothing, `TABLES`' two buffers live. -/
def σG : RtState := ⟨fun _ ↦ False, [(0x1000000, 8 * 2 ^ 16), (0x2000000, 8 * 2 ^ 16)]⟩

theorem h_gpt : HoldsAt dmF 0x7000 (gptWs.flatMap w) :=
  holdF (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self))))

theorem h_buf (k : Nat) (hk : k < 2) :
    HoldsAt dmF (BitVec.ofNat 64 (0x1000000 * (k + 1))) ((gpowList k).flatMap K.toBytes) := by
  match k, hk with
  | 0, _ => exact holdF (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  | 1, _ => exact holdF (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
  | k + 2, h => exact absurd h (by omega)

/-- **`TABLES` built** (the `Once` word `0`), its buffers live and holding the powers. -/
theorem gPowTables_built : GPowTablesAt σG dmF := by
  unfold GPowTablesAt GPowTablesMem
  rw [addr_gpt]
  refine ⟨fun _ _ h ↦ h, mapped_of h_gpt 56 (by decide), noWrap_of (by decide), by decide,
    Or.inr ⟨⟨mapped_at h_gpt 48 4 (by decide), (wordOf_at h_gpt 48 4 (by decide)).trans (by decide)⟩, ?_⟩⟩
  intro k hk
  have hl : ((List.range (2 ^ 16)).map fun i ↦ g ^ (2 ^ (16 * k) * i)).length = 2 ^ 16 := by simp
  match k, hk with
  | 0, _ =>
    exact ⟨0x1000000, 2 ^ 16, usz_ws h_gpt 0 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws h_gpt 1 _ (by decide) (by decide) (by decide) (by decide), usz_ws h_gpt 2 _ (by decide) (by decide) (by decide) (by decide),
      le_refl _, by decide, ⟨by unfold NoWrap; rw [hl]; decide, h_buf 0 (by decide)⟩⟩
  | 1, _ =>
    exact ⟨0x2000000, 2 ^ 16, usz_ws h_gpt 3 _ (by decide) (by decide) (by decide) (by decide),
      usz_ws h_gpt 4 _ (by decide) (by decide) (by decide) (by decide), usz_ws h_gpt 5 _ (by decide) (by decide) (by decide) (by decide),
      le_refl _, by decide, ⟨by unfold NoWrap; rw [hl]; decide, h_buf 1 (by decide)⟩⟩
  | k + 2, h => exact absurd h (by omega)

/-! ## A memory of a fill's dispatch -/

/-- `GPowTablesMem` is monotone in what it asks of the buffers. -/
theorem gPowTablesMem_mono {L L' : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem L d)
    (hl : ∀ b, L b → L' b) : GPowTablesMem L' d := by
  unfold GPowTablesMem at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.imp_right fun ⟨hw, hk⟩ ↦ ⟨hw, fun k hk' ↦ ?_⟩⟩
  obtain ⟨buf, cap, a1, a2, a3, a4, a5, a6⟩ := hk k hk'
  exact ⟨buf, cap, a1, a2, a3, a4, hl _ a5, a6⟩

/-- A region below `0x1000000`, or from `0x3000000` on without wrapping, holds no byte of `[0x1000000, 0x3000000)`. -/
theorem not_inRange_mid {r : BitVec 64 × Nat} {p : BitVec 64}
    (hr : r.1.toNat + r.2 ≤ 0x1000000 ∨ 0x3000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)
    (hp1 : 0x1000000 ≤ p.toNat) (hp2 : p.toNat < 0x3000000) : ¬ InRange r.1 r.2 p := by
  unfold InRange
  rw [BitVec.toNat_sub]
  have := r.1.isLt
  omega

theorem not_inRegions_mid {rs : List (BitVec 64 × Nat)} {p : BitVec 64}
    (hr : ∀ r ∈ rs, r.1.toNat + r.2 ≤ 0x1000000 ∨ 0x3000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64)
    (hp1 : 0x1000000 ≤ p.toNat) (hp2 : p.toNat < 0x3000000) : ¬ InRegions rs p :=
  fun ⟨r, hm, hin⟩ ↦ not_inRange_mid (hr r hm) hp1 hp2 hin

/-- The windows of the height are windows. -/
theorem mem_fillColRegions {kind : TableKind} {a : FillArgs} {r : BitVec 64 × Nat}
    (h : r ∈ fillColRegions kind a) : ∃ w ∈ a.windows, r = (w.1, 8 * a.height) := by
  simp only [fillColRegions, fillCols, List.map_map, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨hx, -⟩, rfl⟩ := h
  exact ⟨x.1, List.of_mem_zip hx |>.1, rfl⟩

/-- The read-only data the fills' claims read is below `0x1000000`. -/
theorem fillRodata_low : ∀ r ∈ (fillRodata : List (BitVec 64 × Nat)), r.1.toNat + r.2 ≤ 0x1000000 := by
  decide +kernel

/-- **`SET`'s fill's first environment is a memory of the dispatch from `dmF`** (`FillRel`), with `TABLES` built:
its buffers, at `0x1000000` and `0x2000000`, are apart from the job's bytes and the window. -/
theorem fillRel_built {Fresh : BitVec 64 → Prop} : FillRel .set (envF 0) argsF Fresh dmF dmF := by
  refine ⟨gPowTablesMem_mono gPowTables_built.2 fun b hb i hi ↦ ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun hnb b hb' ↦ by simp [gPowBlocks, hnb] at hb'⟩
  have hp : 0x1000000 ≤ (b.1 + BitVec.ofNat 64 i).toNat ∧ (b.1 + BitVec.ofNat 64 i).toNat < 0x3000000 := by
    have e1 : (0x1000000 : BitVec 64).toNat = 0x1000000 := rfl
    have e2 : (0x2000000 : BitVec 64).toNat = 0x2000000 := rfl
    simp only [σG, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp only at hi ⊢ <;> rw [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hw : ∀ r ∈ argsF.regions, r.1.toNat + r.2 ≤ 0x1000000 ∨ 0x3000000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64 := by
    decide
  refine ⟨?_, not_inRegions_mid (fun r hr ↦ ?_) hp.1 hp.2⟩
  · rintro (h | h | h | h)
    · exact not_inRegions_mid hw hp.1 hp.2 h
    · obtain ⟨r, hr, hin⟩ := h
      rcases List.mem_append.mp hr with hr | hr
      · have : ∀ r ∈ fillEnvRegions .set (envF 0), r.1.toNat + r.2 ≤ 0x1000000 := by decide
        exact not_inRange_mid (.inl (this r hr)) hp.1 hp.2 hin
      · exact not_inRange_mid (.inl (fillRodata_low r hr)) hp.1 hp.2 hin
    · exact h
    · rw [addr_gpt] at h
      exact not_inRange_mid (r := ((0x7000 : BitVec 64), 56)) (.inl (by decide)) hp.1 hp.2 h
  · obtain ⟨w, hw', rfl⟩ := mem_fillColRegions hr
    simp only [argsF, List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    decide

/-! ## `TABLES`' buffers in `Table::fill`'s entry state -/

/-- `TABLES`' buffers in `dmF`: the two built `Vec`s' at `0x1000000` and `0x2000000`, `2^16` words each. -/
theorem gPowBlocks_dmF : gPowBlocks dmF = [(0x1000000, 8 * 2 ^ 16), (0x2000000, 8 * 2 ^ 16)] := by
  have h48 : wordOf dmF (0x7000 + 48#64) 4 = 0 := (wordOf_at h_gpt 48 4 (by decide)).trans (by decide)
  have c0 : wordOf dmF (off 0x7000 0) 8 = 2 ^ 16 :=
    ProverAsm.Witness.LayoutBuild.wordOf_ws h_gpt 0 _ (by decide) rfl (by decide) (by decide)
  have c8 : wordOf dmF (off 0x7000 8) 8 = 0x1000000 :=
    ProverAsm.Witness.LayoutBuild.wordOf_ws h_gpt 1 _ (by decide) rfl (by decide) (by decide)
  have c24 : wordOf dmF (off 0x7000 24) 8 = 2 ^ 16 :=
    ProverAsm.Witness.LayoutBuild.wordOf_ws h_gpt 3 _ (by decide) rfl (by decide) (by decide)
  have c32 : wordOf dmF (off 0x7000 32) 8 = 0x2000000 :=
    ProverAsm.Witness.LayoutBuild.wordOf_ws h_gpt 4 _ (by decide) rfl (by decide) (by decide)
  have hb : TablesBuilt dmF := by
    unfold TablesBuilt
    rw [addr_gpt]
    exact h48
  simp only [gPowBlocks, hb, ↓reduceIte, addr_gpt, show List.range 2 = [0, 1] from rfl, List.map_cons,
    List.map_nil, Nat.mul_zero, Nat.zero_add, Nat.mul_one, c0, c8, c24, c32]
  rfl

/-- **`Table::fill`'s entry state's conditions on `TABLES`' buffers hold of a built `TABLES`**: with `dmF`'s memory
and RSP at `0x800000`, both buffers are off the stack's `8` bytes and the return address, and no byte the context
determines (`argsF.reads`, none) is in them. -/
theorem tableFillPre_blocks (m : MachineData) (hd : m.dmem = dmF) (hr : rspOf m = 0x800000) :
    (∀ b ∈ gPowBlocks m.dmem, OffStack m 8 b.1 b.2) ∧ ∀ p, argsF.reads p → ¬ InRegions (gPowBlocks m.dmem) p := by
  refine ⟨fun b hb ↦ ?_, fun _ h ↦ h.elim⟩
  rw [hd, gPowBlocks_dmF] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  unfold OffStack NoWrap Apart
  rw [hr]
  rcases hb with rfl | rfl <;> decide

end ProverAsm.Witness.TableFill

end
