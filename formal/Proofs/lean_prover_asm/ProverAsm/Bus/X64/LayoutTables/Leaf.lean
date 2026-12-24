module

public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# What a leaf wrote

A walk's leaf describes memory by its writes (`SState.mem`): a byte a write covers holds the write's value, any
other byte is the cut's. The checks a module decides on its own walks' states (`decide +kernel`, in the walk's
module), and what each gives:

- `copied S rd od rs os w`: the `w` words from offset `od` of region `rd` are the words loaded from offset `os` of
  region `rs` (a record moved word by word): those bytes are the cut's bytes there (`copy_same`);
- `untouched S r o n`: no write covers the `n` bytes from offset `o` of region `r`: they are the cut's
  (`untouched_same`);
- `wrote S r o v`: the word at offset `o` of region `r` is `v`: its bytes (`bytes_at`) and the `usize` they hold
  (`usize_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit

@[expose] public section

/-- The leaf's `w` words from offset `od` of region `rd` are those it loaded from offset `os` of region `rs`. -/
def copied (S : SState) (rd od rs os w : Nat) : Bool :=
  (List.range w).all fun j => (List.range 8).all fun t =>
    findWrite rd (od + 8 * j + t) S.mem == some (.load rs (os + 8 * j) 8, t)

/-- The leaf leaves the `n` bytes from offset `o` of region `r` alone. -/
def untouched (S : SState) (r o n : Nat) : Bool :=
  (List.range n).all fun t => findWrite r (o + t) S.mem == none

/-- The leaf leaves the frame's `8 · w` bytes at `os` alone (`os = od`) or copies them to `od`. -/
def movedW (S : SState) (os od w : Nat) : Bool := (os == od && untouched S 0 os (8 * w)) || copied S 0 od 0 os w

/-- The leaf's word at offset `o` of region `r` is `v`. -/
def wrote (S : SState) (r o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t => findWrite r (o + t) S.mem == some (v, t)

theorem wrote_spec {S : SState} {r o : Nat} {v : Sym} (h : wrote S r o v = true) :
    ∀ t < 8, findWrite r (o + t) S.mem = some (v, t) := by
  simp only [wrote, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

theorem copied_spec {S : SState} {rd od rs os w : Nat} (h : copied S rd od rs os w = true) :
    ∀ j < w, ∀ t < 8, findWrite rd (od + 8 * j + t) S.mem = some (.load rs (os + 8 * j) 8, t) := by
  simp only [copied, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

theorem untouched_spec {S : SState} {r o n : Nat} (h : untouched S r o n = true) :
    ∀ t < n, findWrite r (o + t) S.mem = none := by
  simp only [untouched, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h

section
variable [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData}

/-! ## Words and tests -/

omit [Kraken.Labels] in
theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

omit [Kraken.Labels] in
theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- `testq %r, %r` with `je`: the branch is taken when the value is zero. -/
theorem zero_test (x : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = b) : b = true ↔ x.eval env = 0 := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, and64, beq_iff_eq]
  rfl

/-- `cmpq $v, x` with `je`: the branch is taken when the value is `v`. -/
theorem eq_test (x : Sym) (v : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W64 x (.lit v)).eval env = b) : b = true ↔ x.eval env = BitVec.ofNat 64 v := by
  rw [← h]
  show CmpOp.apply .eq .W64 (x.eval env) (BitVec.ofNat 64 v) = true ↔ _
  rw [eq64, beq_iff_eq]

/-- `cmpq $v, x` with `jbe`: the branch is taken when the value is at most `v`. -/
theorem ule_test (x : Sym) (v : Nat) {b : Bool}
    (h : (SBool.or (.cmp .ult .W64 x (.lit v)) (.cmp .eq .W64 x (.lit v))).eval env = b) :
    b = true ↔ (x.eval env).toNat ≤ (BitVec.ofNat 64 v).toNat := by
  rw [← h]
  show (CmpOp.apply .ult .W64 (x.eval env) (BitVec.ofNat 64 v) ||
    CmpOp.apply .eq .W64 (x.eval env) (BitVec.ofNat 64 v)) = true ↔ _
  rw [eq64]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  constructor
  · rintro (h | h)
    · omega
    · rw [h]
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact .inl h
    · exact .inr (BitVec.eq_of_toNat_eq h)

omit [Kraken.Labels] in
/-- A load of 8 mapped bytes is the machine's word there. -/
theorem load_word {r off : Nat} (hmap : Mapped env.mem0 (env.base r + BitVec.ofNat 64 off) 8) :
    env.load r off 8 = word env.mem0 (env.base r + BitVec.ofNat 64 off) :=
  (word_of_bytes fun i hi => by
    rw [byteOf_load hi le_rfl, ← addr_add]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl).symm

/-! ## Writes -/

omit [Kraken.Labels] in
/-- An edge's leaf writes within its ranges. -/
theorem edgeOk2_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [Kraken.Labels] in
/-- A `ret` leaf writes within its ranges. -/
theorem exitOk_within {fsz : Nat} {A : Cut} {S : SState} {a : Sym} {lim : List (Nat × Nat × Nat)}
    (h : exitOk fsz A S a lim = true) : writesWithin S lim = true := by
  simp only [exitOk, Bool.and_eq_true] at h
  exact h.2

omit [Kraken.Labels] in
/-- A call leaf writes within its ranges. -/
theorem callOk2_within {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {A B : Cut2} {p : Nat} {S : SState} {lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ res resM A B p S lim clim cp = true) : writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

/-- A leaf's bytes of a write of `w` bytes. -/
theorem bytes_at (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {n off w : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + w ≤ n)
    (hw : ∀ t < w, findWrite r (off + t) Sy.mem = some (v, t)) :
    ∀ t < w, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) = some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- A `usize` a leaf wrote: the word at `off` of region `r`. -/
theorem usize_leaf (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym}
    (hb : env.regions[r]? = some (b, n)) (hoff : off + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (off + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes (bytes_at hm hb hoff hw)

/-- **A leaf's copy**: the bytes it copied word by word from region `rs` (data memory) are the cut's there. -/
theorem copy_same (hm : Match env Sy m) {rd rs : Nat} {bd : BitVec 64} {nd : Nat}
    (hb : env.regions[rd]? = some (bd, nd)) {od os w : Nat} (hod : od + 8 * w ≤ nd)
    (hc : copied Sy rd od rs os w = true) (hmap : Mapped env.mem0 (env.base rs + BitVec.ofNat 64 os) (8 * w)) :
    Same env.mem0 m.dmem (env.base rs + BitVec.ofNat 64 os) (bd + BitVec.ofNat 64 od) (8 * w) := by
  intro i hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t := ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), by omega⟩
  rw [addr_add, hm.mem rd bd nd hb (od + (8 * j + t)) (by omega)]
  unfold memByte
  rw [show od + (8 * j + t) = od + 8 * j + t by omega, copied_spec hc j (by omega) t ht]
  simp only [Sym.eval]
  rw [byteOf_load ht le_rfl]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap (8 * j + t) hi)
  rw [show os + 8 * j + t = os + (8 * j + t) by omega, ← addr_add, hy]
  rfl

/-- **Bytes a leaf left alone** are the cut's. -/
theorem untouched_same (hm : Match env Sy m) {r : Nat} {b : BitVec 64} {sz o n : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hon : o + n ≤ sz) (hu : untouched Sy r o n = true) :
    Same env.mem0 m.dmem (b + BitVec.ofNat 64 o) (b + BitVec.ofNat 64 o) n := fun i hi => by
  rw [addr_add, hm.mem r b sz hb (o + i) (by omega)]
  unfold memByte
  rw [untouched_spec hu i hi]

end

end

end ProverAsm.Bus.X64.LayoutTables
