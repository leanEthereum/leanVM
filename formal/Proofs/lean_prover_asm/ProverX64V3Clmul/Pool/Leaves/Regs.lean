module

public import ProverX64V3Clmul.Pool.Leaves.Entry
public import Elf.X64.Sym.LinSound
public import ProverAsm.Witness.X64.Tramp.Stream

/-!
# `build_leaves`' trampoline: the regions of the job's objects

Each region a cut adds is bytes of `usize`s the job reads (`LeavesJob.ReadsAt`), so bytes of its
inputs (`Ok.inU`), not wrapping: the captures (`32` bytes at `c`), the tasks' `Vec`'s pointer and
length (`tv + 8`), task `t`'s entry (`tp + 24 t`), the groups' and columns' `Vec`s (`gv + 8`,
`cv + 8`), the level pointers' table (`pv`), group `g`'s blocks' pointer and length
(`gp + 24 g + 8`), block `j`'s side, offset, `kappa` and rows (`bps g + 88 j + 24`).

`newRegion`: such a region is fresh at an edge (`fresh_in`'s premise).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Statement.Bus

public section

/-! ## Addresses -/

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

theorem toNat_off {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) : (off a i).toNat = a.toNat + i :=
  ProverAsm.Witness.X64.Tramp.toNat_add_ofNat_of h

/-- `n` bytes made of `usize`s at `a + 8 k`, `k < n / 8`: byte `i` is byte `i % 8` of `usize`
`i / 8`. -/
theorem off_split (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i = off a (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

section
variable [Kraken.Labels] {x : Ctx}

/-- **The bytes of a `usize` the job reads are inputs.** -/
theorem Ok.inU (hx : Ok x) {a : BitVec 64} {n : Nat} (f : ∀ d, x.y.ReadsAt d → UsizeAt d a n)
    {i : Nat} (hi : i < 8) : x.y.inputs (a + BitVec.ofNat 64 i) :=
  input_of_usize (fun d' h' ↦ f d' (hx.reads h')) hi

/-- **Bytes of `usize`s the job reads are inputs**: the `8 n` bytes from `a`, `usize` `k` at
`a + 8 k`. -/
theorem Ok.inUs (hx : Ok x) {a : BitVec 64} {n : Nat}
    (f : ∀ k < n, ∃ v, ∀ d, x.y.ReadsAt d → UsizeAt d (off a (8 * k)) v) {i : Nat} (hi : i < 8 * n) :
    x.y.inputs (a + BitVec.ofNat 64 i) := by
  obtain ⟨v, hv⟩ := f (i / 8) (by omega)
  rw [off_split]
  exact hx.inU hv (Nat.mod_lt _ (by decide))

end

/-! ## What the job reads, by part -/

section
variable [Kraken.Labels] {y : LeavesJob} {d : DataMem}

theorem R.data (h : y.ReadsAt d) : UsizeAt d y.data y.c.toNat := h.1
theorem R.tv (h : y.ReadsAt d) : UsizeAt d y.c y.tv.toNat := h.2.1
theorem R.gv (h : y.ReadsAt d) : UsizeAt d (off y.c 8) y.gv.toNat := h.2.2.1
theorem R.cv (h : y.ReadsAt d) : UsizeAt d (off y.c 16) y.cv.toNat := h.2.2.2.1
theorem R.pv (h : y.ReadsAt d) : UsizeAt d (off y.c 24) y.pv.toNat := h.2.2.2.2.1
theorem R.nwData (h : y.ReadsAt d) : NoWrap y.data 8 := h.2.2.2.2.2.1
theorem R.nwC (h : y.ReadsAt d) : NoWrap y.c 32 := h.2.2.2.2.2.2.1
theorem R.nwTv (h : y.ReadsAt d) : NoWrap y.tv 24 := h.2.2.2.2.2.2.2.1
theorem R.nwGv (h : y.ReadsAt d) : NoWrap y.gv 24 := h.2.2.2.2.2.2.2.2.1
theorem R.nwCv (h : y.ReadsAt d) : NoWrap y.cv 24 := h.2.2.2.2.2.2.2.2.2.1
theorem R.nwPv (h : y.ReadsAt d) : NoWrap y.pv 72 := h.2.2.2.2.2.2.2.2.2.2.1
theorem R.tp (h : y.ReadsAt d) : UsizeAt d (off y.tv 8) y.tp.toNat := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.tlen (h : y.ReadsAt d) : UsizeAt d (off y.tv 16) y.tasks.length :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.nwTp (h : y.ReadsAt d) : NoWrap y.tp (24 * y.tasks.length) := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.task (h : y.ReadsAt d) {i : Nat} (hi : i < y.tasks.length) :
    UsizeAt d (off y.tp (24 * i)) y.tasks[i].1 ∧ UsizeAt d (off y.tp (24 * i + 8)) y.tasks[i].2.1 ∧
      UsizeAt d (off y.tp (24 * i + 16)) y.tasks[i].2.2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
theorem R.gp (h : y.ReadsAt d) : UsizeAt d (off y.gv 8) y.gp.toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.glen (h : y.ReadsAt d) : UsizeAt d (off y.gv 16) y.groups.length :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.nwGp (h : y.ReadsAt d) : NoWrap y.gp (24 * y.groups.length) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.group (h : y.ReadsAt d) {g : Nat} (hg : g < y.groups.length) :
    UsizeAt d (off y.gp (24 * g + 8)) (y.bps g).toNat ∧ UsizeAt d (off y.gp (24 * g + 16)) y.groups[g].length ∧
      NoWrap (y.bps g) (88 * y.groups[g].length) ∧
      ∀ j (h' : j < y.groups[g].length), LeafBlockAt d (off (y.bps g) (88 * j)) (y.tps g j) y.groups[g][j] :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg
theorem R.cp (h : y.ReadsAt d) : UsizeAt d (off y.cv 8) y.cp.toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.clen (h : y.ReadsAt d) : UsizeAt d (off y.cv 16) y.cols.length :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.cols (h : y.ReadsAt d) : ColsAt d y.cp y.cs y.cols := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.bases (h : y.ReadsAt d) {l s : Nat} (hl : l < 3) (hs : s < 3) :
    UsizeAt d (off y.pv (24 * l + 8 * s)) (y.bases l s).toNat :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl s hs
theorem R.one (h : y.ReadsAt d) : BytesAt d (addrOf ProverAsm.Contract.Bus.BalanceCallees.oneLabel) (1 : LeanVM.Parameters.E).toBytes :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem R.rodata (h : y.ReadsAt d) : ∀ t ∈ productsIntoRodata, BytesAt d (addrOf t.1) t.2 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end

/-! ## The objects' regions are inputs -/

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
theorem off_m8 (a : BitVec 64) (i : Nat) : off a (i + 8) + BitVec.ofInt 64 (-8) = off a i := by
  rw [← off_off]
  show a + BitVec.ofNat 64 i + BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = a + BitVec.ofNat 64 i
  rw [BitVec.add_assoc, show BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]

omit [Kraken.Labels] in
theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- A region of usizes at `a + 8 k`, `k < n`, each read at every memory `ReadsAt` holds of. -/
theorem Ok.inRegion (hx : Ok x) {a : BitVec 64} {n : Nat}
    (f : ∀ k < n, ∃ v, ∀ d, x.y.ReadsAt d → UsizeAt d (off a (8 * k)) v) :
    ∀ i < 8 * n, x.y.inputs (a + BitVec.ofNat 64 i) := fun _ hi ↦ hx.inUs f hi

/-- The captures. -/
theorem Ok.rgC (hx : Ok x) : ∀ i < 32, x.y.inputs (x.y.c + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 4) fun k hk ↦ by
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact R.tv h⟩
    · exact ⟨_, fun d h ↦ R.gv h⟩
    · exact ⟨_, fun d h ↦ R.cv h⟩
    · exact ⟨_, fun d h ↦ R.pv h⟩

/-- The tasks' `Vec`'s pointer and length. -/
theorem Ok.rgTv (hx : Ok x) : ∀ i < 16, x.y.inputs (off x.y.tv 8 + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 2) fun k hk ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact R.tp h⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact R.tlen h⟩

/-- The groups' `Vec`'s pointer and length. -/
theorem Ok.rgGv (hx : Ok x) : ∀ i < 16, x.y.inputs (off x.y.gv 8 + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 2) fun k hk ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact R.gp h⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact R.glen h⟩

/-- The columns' `Vec`'s pointer and length. -/
theorem Ok.rgCv (hx : Ok x) : ∀ i < 16, x.y.inputs (off x.y.cv 8 + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 2) fun k hk ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact R.cp h⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact R.clen h⟩

/-- The level pointers' table. -/
theorem Ok.rgPv (hx : Ok x) : ∀ i < 72, x.y.inputs (x.y.pv + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 9) fun k hk ↦
    ⟨_, fun d h ↦ by
      have := R.bases h (l := k / 3) (s := k % 3) (by omega) (Nat.mod_lt _ (by decide))
      rwa [show 24 * (k / 3) + 8 * (k % 3) = 8 * k by omega] at this⟩

/-- Task `t`'s entry. -/
theorem Ok.rgTask (hx : Ok x) {t : Nat} (ht : t < x.y.tasks.length) :
    ∀ i < 24, x.y.inputs (off x.y.tp (24 * t) + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 3) fun k hk ↦ by
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact (R.task h ht).1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact (R.task h ht).2.1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact (R.task h ht).2.2⟩

/-- Group `g`'s blocks' pointer and length. -/
theorem Ok.rgGrp (hx : Ok x) {g : Nat} (hg : g < x.y.groups.length) :
    ∀ i < 16, x.y.inputs (off x.y.gp (24 * g + 8) + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 2) fun k hk ↦ by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero]; exact (R.group h hg).1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off]; exact (R.group h hg).2.1⟩

/-- Block `j`'s side, offset, `kappa` and rows. -/
theorem Ok.rgBlk (hx : Ok x) {g j : Nat} (hg : g < x.y.groups.length) (hj : j < x.y.groups[g].length) :
    ∀ i < 32, x.y.inputs (off (x.y.bps g) (88 * j + 24) + BitVec.ofNat 64 i) :=
  hx.inRegion (n := 4) fun k hk ↦ by
    have hb := fun d (h : x.y.ReadsAt d) ↦ ((R.group h hg).2.2.2 j hj)
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact ⟨_, fun d h ↦ by rw [show 8 * 0 = 0 from rfl, off_zero, ← off_off]; exact (hb d h).2.1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off, show 88 * j + 24 + 8 * 1 = 88 * j + 32 by omega, ← off_off]; exact (hb d h).2.2.1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off, show 88 * j + 24 + 8 * 2 = 88 * j + 40 by omega, ← off_off]; exact (hb d h).2.2.2.1⟩
    · exact ⟨_, fun d h ↦ by rw [off_off, show 88 * j + 24 + 8 * 3 = 88 * j + 48 by omega, ← off_off]; exact (hb d h).2.2.2.2.1⟩

end

end

end ProverX64V3Clmul.Pool.Leaves
