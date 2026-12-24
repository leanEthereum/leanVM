module

public import ProverAsm.Layout.FillJob.Kit
public import Elf.X64.Sym
public import NativeRustcX64.Hasher.Bytes

/-!
# The fills' block closures: the buffer by bytes, and a row's stores

- `load8_of_bytes`: a symbolic load of a word's 8 bytes is the word.
- `ksAt_iff`, `bufB_iff`: `F64` words (`KsAt`) and a block's buffer (`BufAt`) byte by byte (`BufB`, column `c`'s
  word `k` at `256 c + 8 k`, `cellOf`); `cellOf_setRow`: a row set in a buffer.
- `slotOk`, `slotStore_byte`: a store through a scaled index `o + 8 x`, one slot's bytes; `storesOk`, `store_byte`: a row's stores through a scaled index `o + 256 c + 8 x` (`x < 32`), as the executor
  writes them (one write a slot, the stored value where `x` is the slot's index, the word there elsewhere), and the
  bytes they leave.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Tables
open LeanVM.Parameters (K)

@[expose] public section

/-! ## A word's load -/

/-- **A load of the 8 bytes of a word** is the word. -/
theorem load8_of_bytes [Kraken.Labels] {env : Env} {r o : Nat} {w : BitVec 64}
    (h : ∀ u < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (o + u)) = some (Sym.byteOf w u)) :
    env.load r o 8 = w := by
  unfold Env.load
  have e : (List.range 8).map (fun i => (env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) =
      (List.range 8).map fun i => Sym.byteOf w (0 + i) :=
    List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi), Option.getD_some, Nat.zero_add]
  rw [e, ofBytes_byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt w.isLt]
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The stores of a row -/

/-- Slot `k` of a store of `v` at `o + 8 x` in region `r`: each of its 8 bytes `x = k ? v : the word there`. -/
def slotOk (ws : List Write) (r o : Nat) (x v : Sym) (k : Nat) : Bool :=
  (List.range 8).all fun u =>
    findWrite r (o + 8 * k + u) ws == some (Sym.ite (.cmp .eq .W64 x (.lit k)) v (.load r (o + 8 * k) 8), u)

/-- The stores of a row `x` of the values `vs`, column `c`'s at `o + 256 c + 8 x`, `x < 32`. -/
def storesOk (ws : List Write) (r o : Nat) (x : Sym) (vs : List Sym) : Bool :=
  (List.range vs.length).all fun c => (List.range 32).all fun k => slotOk ws r (o + 256 * c) x (vs.getD c (.lit 0)) k

/-- **A row's stores, column by column**, each column's 32 slots checked apart (one kernel check per column). -/
theorem storesOk_of_cols {ws : List Write} {r o : Nat} {x : Sym} {vs : List Sym}
    (h : ∀ c < vs.length, ((List.range 32).all fun k => slotOk ws r (o + 256 * c) x (vs.getD c (.lit 0)) k) = true) :
    storesOk ws r o x vs = true :=
  List.all_eq_true.mpr fun c hc => h c (List.mem_range.mp hc)

/-- **A byte of a slot store**: slot `k`'s byte `u`, the stored value when `x = k`, else the word there. -/
theorem slotStore_byte [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {o k : Nat} {x v : Sym}
    (hs : slotOk Sy.mem r o x v k = true) {u : Nat} (hu : u < 8) (hn : o + 8 * k + 8 ≤ n) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + 8 * k + u)) =
      some (Sym.byteOf (if x.eval env = BitVec.ofNat 64 k then v.eval env else env.load r (o + 8 * k) 8) u) := by
  have hf := beq_iff_eq.mp (List.all_eq_true.mp hs u (List.mem_range.mpr hu))
  rw [hm.mem r b n hb _ (by omega)]
  unfold memByte
  rw [hf]
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low, BitVec.setWidth_eq, beq_iff_eq]

/-- **A byte of the stores of a row**: column `c`'s slot `k`, the stored value when `x = k`, else the word there. -/
theorem store_byte [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {o : Nat} {x : Sym} {vs : List Sym}
    (hok : storesOk Sy.mem r o x vs = true) {c k u : Nat} (hc : c < vs.length) (hk : k < 32) (hu : u < 8)
    (hn : o + 256 * c + 8 * k + 8 ≤ n) :
    d.dmem.get? (b + BitVec.ofNat 64 (o + 256 * c + 8 * k + u)) =
      some (Sym.byteOf (if x.eval env = BitVec.ofNat 64 k then (vs.getD c (.lit 0)).eval env
        else env.load r (o + 256 * c + 8 * k) 8) u) :=
  slotStore_byte hm hb (List.all_eq_true.mp (List.all_eq_true.mp hok c (List.mem_range.mpr hc)) k
    (List.mem_range.mpr hk)) hu hn

/-! ## The buffer by bytes -/

/-- Column `c`'s word `k` of a buffer. -/
def cellOf {N : Nat} (buf : Buf N) (c k : Nat) : K :=
  if h : c < N then (if hk : k < runRows then buf[c][k] else 0) else 0

/-- **The buffer at `b`, byte by byte**: column `c`'s word `k` at `b + 256 c + 8 k`. -/
def BufB {N : Nat} (d : DataMem) (b : BitVec 64) (buf : Buf N) : Prop :=
  ∀ c < N, ∀ k < runRows, ∀ u < 8,
    d.get? (b + BitVec.ofNat 64 (256 * c + 8 * k + u)) = some (Sym.byteOf (kWord (cellOf buf c k)) u)

/-- The `F64` words `xs` from `a`, byte by byte. -/
theorem toBytes_getElem (x : K) {u : Nat} (hu : u < x.toBytes.length) :
    x.toBytes[u] = Sym.byteOf (kWord x) u := by
  have e : x.toBytes = (List.range 8).map (Sym.byteOf (kWord x)) := by
    rw [kWord, ← NativeRustcX64.Hasher.wordBytes_ofBitVec, UInt64.ofBitVec_toBitVec]; rfl
  simp only [e, List.getElem_map, List.getElem_range]

theorem length_toBytes (x : K) : x.toBytes.length = 8 := NativeRustc.length_wordBytes _

/-- **A load of an `F64` word's 8 bytes** is the word. -/
theorem load_word [Kraken.Labels] {env : Env} {r o : Nat} {x : K}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) x.toBytes) : env.load r o 8 = kWord x :=
  load8_of_bytes fun u hu => by
    have hl : u < x.toBytes.length := by rw [length_toBytes]; exact hu
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, h u hl, toBytes_getElem]

theorem flatMap_toBytes_getElem : ∀ (xs : List K) {k u : Nat} (hk : k < xs.length) (_hu : u < 8)
    (h : 8 * k + u < (xs.flatMap K.toBytes).length),
    (xs.flatMap K.toBytes)[8 * k + u] = Sym.byteOf (kWord xs[k]) u
  | [], _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | x :: xs, 0, u, _, hu, h => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [length_toBytes]; exact hu), toBytes_getElem]
  | x :: xs, k + 1, u, hk, hu, h => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [List.getElem_append_right (by rw [length_toBytes]; omega)]
    have e : 8 * (k + 1) + u - x.toBytes.length = 8 * k + u := by rw [length_toBytes]; omega
    simp only [e]
    exact flatMap_toBytes_getElem xs (by simpa using hk) hu _

theorem length_flatMap_toBytes (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, length_toBytes, ih, List.length_cons]; omega

/-- **The `F64` words `xs` from `a`, byte by byte.** -/
theorem ksAt_iff {d : DataMem} {a : BitVec 64} {xs : List K} (hnw : NoWrap a (8 * xs.length)) :
    KsAt d a xs ↔ ∀ k (hk : k < xs.length), ∀ u < 8,
      d.get? (a + BitVec.ofNat 64 (8 * k + u)) = some (Sym.byteOf (kWord xs[k]) u) := by
  refine ⟨fun h k hk u hu => ?_, fun h => ⟨hnw, fun i hi => ?_⟩⟩
  · have hl : 8 * k + u < (xs.flatMap K.toBytes).length := by rw [length_flatMap_toBytes]; omega
    rw [h.2 _ hl, flatMap_toBytes_getElem xs hk hu hl]
  · have hl := hi
    rw [length_flatMap_toBytes] at hl
    have e : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
    have := h (i / 8) (by omega) (i % 8) (Nat.mod_lt _ (by decide))
    rw [← e] at this
    rw [this]
    congr 1
    have := flatMap_toBytes_getElem xs (k := i / 8) (u := i % 8) (by omega) (Nat.mod_lt _ (by decide)) (by omega)
    simp only [← e] at this
    exact this.symm

/-- **The buffer at `b`** (not wrapping), byte by byte. -/
theorem bufB_iff {N : Nat} {d : DataMem} {b : BitVec 64} {buf : Buf N} (hnw : NoWrap b (256 * N)) :
    BufAt d b buf ↔ BufB d b buf := by
  have hb : ∀ c < N, (b + BitVec.ofNat 64 (8 * runRows * c)).toNat = b.toNat + 256 * c := fun c hc => by
    unfold NoWrap at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * runRows * c) (by
      show 8 * 32 * c < 2 ^ 64; omega), Nat.mod_eq_of_lt (by show b.toNat + 8 * 32 * c < 2 ^ 64; omega)]
    rfl
  have ha : ∀ c k u : Nat, b + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 (8 * k + u) =
      b + BitVec.ofNat 64 (256 * c + 8 * k + u) := fun c k u => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * runRows * c + (8 * k + u) = 256 * c + 8 * k + u by
      show 8 * 32 * c + (8 * k + u) = _; omega]
  have hnc : ∀ c (hc : c < N), NoWrap (b + BitVec.ofNat 64 (8 * runRows * c)) (8 * buf[c].toList.length) :=
    fun c hc => by
      unfold NoWrap at hnw ⊢
      rw [hb c hc, Vector.length_toList]
      show b.toNat + 256 * c + 8 * 32 ≤ 2 ^ 64
      have : c + 1 ≤ N := hc
      omega
  constructor
  · intro h c hc k hk u hu
    have := (ksAt_iff (hnc c hc)).mp (h c hc) k (by simpa using hk) u hu
    rw [ha] at this
    rw [this]
    simp [cellOf, hc, hk]
  · intro h c hc
    refine (ksAt_iff (hnc c hc)).mpr fun k hk u hu => ?_
    have hk' : k < runRows := by simpa using hk
    rw [ha, h c hc k hk' u hu]
    simp [cellOf, hc, hk']

/-- Row `j` of a buffer set: the row's cell at `j`, the buffer's elsewhere. -/
theorem cellOf_setRow {N : Nat} (buf : Buf N) {j : Nat} (row : Array K) {c k : Nat} (hc : c < N)
    (hk : k < runRows) : cellOf (setRow buf j row) c k = if k = j then row.getD c 0 else cellOf buf c k := by
  by_cases h : k = j
  · subst h
    simp [cellOf, hc, hk, setRow]
  · simp [cellOf, hc, hk, setRow, h, Ne.symm h]

end

end ProverAsm.Layout.FillJob.Block
