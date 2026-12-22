module

public import ProverAsm.Bus.X64.Balance.Forms.Facts

/-!
# `prove_balance`'s forms: the blocks' facts across a step

A memory that agrees with `d` on the blocks `L` (`InBlk L`), each of which does not wrap, has the same coefficients'
blocks (`CoefOk.keep`), finished tables (`FormOk.keep`, `TablesOk.keep`) and finished sides (`SidesOk.keep`), with
ghosts that agree on the blocks' addresses.
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

section
variable {L : List (BitVec 64 × Nat)} {d d' : DataMem}

/-- A byte of the blocks of a suffix is one of the blocks'. -/
theorem InBlk.of_append_right {L1 L2 : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InBlk L2 p) :
    InBlk (L1 ++ L2) p :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, List.mem_append_right _ hx, h1, h2⟩

/-- A byte of the blocks of a prefix is one of the blocks'. -/
theorem InBlk.of_append_left {L1 L2 : List (BitVec 64 × Nat)} {p : BitVec 64} (h : InBlk L1 p) :
    InBlk (L1 ++ L2) p :=
  let ⟨x, hx, h1, h2⟩ := h
  ⟨x, List.mem_append_left _ hx, h1, h2⟩

/-- **Bytes within a block**, `o` into the block `(b, n)` of `L`, in a memory that agrees on the blocks. -/
theorem bytes_keep (hag : ∀ q, InBlk L q → d'.get? q = d.get? q) {b : BitVec 64} {n : Nat} (hx : (b, n) ∈ L)
    (hnw : NoWrap b n) {a : BitVec 64} {o : Nat} (ha : a = b + BitVec.ofNat 64 o) {l : List UInt8}
    (hl : o + l.length ≤ n) (h : BytesAt d a l) : BytesAt d' a l := by
  intro i hi
  unfold NoWrap at hnw
  have he : a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
    rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq : (b + BitVec.ofNat 64 (o + i)).toNat = b.toNat + (o + i) := toNat_add_ofNat _ _ (by omega)
  rw [hag _ (by rw [he]; exact ⟨(b, n), hx, show b.toNat ≤ _ by omega, show _ < b.toNat + n by omega⟩)]
  exact h i hi

/-- **A `usize` within a block**, in a memory that agrees on the blocks. -/
theorem usize_keep (hag : ∀ q, InBlk L q → d'.get? q = d.get? q) {b : BitVec 64} {n : Nat} (hx : (b, n) ∈ L)
    (hnw : NoWrap b n) {o : Nat} (hl : o + 8 ≤ n) {v : Nat} (h : UsizeAt d (off b o) v) : UsizeAt d' (off b o) v :=
  ⟨h.1, bytes_keep hag hx hnw rfl (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega) h.2⟩

variable (hnw : ∀ x ∈ L, NoWrap x.1 x.2) (hag : ∀ q, InBlk L q → d'.get? q = d.get? q)
include hnw hag

/-- **A coefficients' block**, in a memory that agrees on the blocks. -/
theorem CoefOk.keep {p : BitVec 64} {n : Nat} (h : CoefOk d L p n) : CoefOk d' L p n :=
  ⟨h.1, h.2.1, h.2.2.1, bytes_keep hag h.1 (hnw _ h.1) (o := 0) (by simp) (by simp) h.2.2.2⟩

/-- **A finished table**, its form in the block `(b, 432)` of `L`, in a memory that agrees on the blocks. -/
theorem FormOk.keep {b p : BitVec 64} {t : Nat} (ht : t < 6) (hb : (b, 432) ∈ L) (h : FormOk d b t p) :
    FormOk d' b t p := by
  have hb' := hnw _ hb
  obtain ⟨h0, h8, h16, h24, h32, h40⟩ := h
  exact ⟨usize_keep hag hb hb' (by omega) h0, usize_keep hag hb hb' (by omega) h8,
    usize_keep hag hb hb' (by omega) h16, usize_keep hag hb hb' (by omega) h24,
    usize_keep hag hb hb' (by omega) h32, fun j hj => usize_keep hag hb hb' (by omega) (h40 j hj)⟩

/-- **The tables before `t` finished**, in a memory that agrees on the blocks. -/
theorem TablesOk.keep {b : BitVec 64} {t : Nat} (ht : t ≤ 6) (hb : (b, 432) ∈ L) (h : TablesOk d L b t) :
    TablesOk d' L b t := fun t' h' =>
  let ⟨p, hc, hf⟩ := h t' h'
  ⟨p, hc.keep hnw hag, hf.keep hnw hag (by omega) hb⟩

/-- **The finished sides**, in a memory that agrees on the blocks, with ghosts that agree on their blocks. -/
theorem SidesOk.keep {g g' : Nat → BitVec 64} {s : Nat} (h : SidesOk d L g s)
    (hg : ∀ s' < s, g' (78 + s') = g (78 + s')) : SidesOk d' L g' s := fun s' hs => by
  rw [hg s' hs]
  obtain ⟨hb, hal, ht⟩ := h s' hs
  exact ⟨hb, hal, ht.keep hnw hag le_rfl hb⟩

/-- **The current side's finished tables**, in a memory that agrees on the blocks, with ghosts that agree on their
coefficients' blocks. -/
theorem CurOk.keep {g g' : Nat → BitVec 64} {t : Nat} (h : CurOk d L g t)
    (hg : ∀ t' < t, g' (210 + t') = g (210 + t')) : CurOk d' L g' t := fun t' ht => by
  rw [hg t' ht]
  exact (h t' ht).keep hnw hag

end

end

end ProverAsm.Bus.X64.Balance.Forms
