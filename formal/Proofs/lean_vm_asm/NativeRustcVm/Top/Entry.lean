module

public import NativeRustcVm.Mem
public import NativeVm.Literal
public import NativeVm.Entry.Checked

/-!
# `leanvm_verify`'s caller, arch-independent

What `leanvm_verify(ctx)` needs of its caller beyond `NativeVm.Entry.CheckedEntryPre`, on the byte
memory: the checks it makes before the walk (`Checks`: the counts, `CountsOk`, and the areas'
addresses, `AreasOk`), and the caller's areas (`usedRegions`: the context, the proof's bytes, the
prepared program's words and the working area, in bytes) apart from the verifier's stack and
read-only data (`ApartFrom`).

The working area holds `WORK_WORDS` words (`workWords`), `verify.rs`'s `Work`.
-/

namespace NativeRustcVm.Top

open NativeVm NativeVm.Entry

@[expose] public section

/-- The working area's ABI size in bytes. -/
def workAreaBytes : Nat := 8 * workWords

theorem workAreaBytes_eq : workAreaBytes = lit% workAreaBytes := rfl

/-- The exact regions used after the entry checks succeed: the context, the proof's `L` bytes, the
program's `n` words, the working area's `workWords`. -/
def usedRegions (ctx : UInt64) (a : Areas) (L n : Nat) : List Region :=
  [⟨ctx.toBitVec, 8 * ctxWords⟩, ⟨a.proof.toBitVec, L⟩, ⟨a.program.toBitVec, 8 * n⟩,
    ⟨a.work.toBitVec, workAreaBytes⟩]

/-- The caller's declared regions: the used ones, the working area over its count. -/
def entryRegions (ctx : UInt64) (a : Areas) (L n : Nat) : List Region :=
  [⟨ctx.toBitVec, 8 * ctxWords⟩, ⟨a.proof.toBitVec, L⟩, ⟨a.program.toBitVec, 8 * n⟩,
    ⟨a.work.toBitVec, 8 * a.workCount.toNat⟩]

theorem usedRegions_cover {ctx : UInt64} {a : Areas} {L n : Nat} (hc : CountsOk a L n) {r : Region}
    (hr : r ∈ usedRegions ctx a L n) :
    ∃ s ∈ entryRegions ctx a L n, s.addr = r.addr ∧ r.size ≤ s.size := by
  simp only [usedRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [entryRegions], rfl, Nat.le_refl _⟩
  · exact ⟨_, by simp [entryRegions], rfl, Nat.le_refl _⟩
  · exact ⟨_, by simp [entryRegions], rfl, Nat.le_refl _⟩
  · exact ⟨⟨a.work.toBitVec, 8 * a.workCount.toNat⟩, by simp [entryRegions], rfl,
      Nat.mul_le_mul_left 8 hc.2.2⟩

/-- Every region of positive size is apart from the `n` bytes from `b`. -/
def ApartFrom (rs : List Region) (b : BitVec 64) (n : Nat) : Prop :=
  ∀ r ∈ rs, 0 < r.size → Apart r.addr r.size b n

theorem ApartFrom.used {ctx : UInt64} {a : Areas} {L n k : Nat} {b : BitVec 64}
    (h : ApartFrom (entryRegions ctx a L n) b k)
    (hc : CountsOk a L n) : ApartFrom (usedRegions ctx a L n) b k := by
  intro r hr hp
  obtain ⟨s, hs, ha, hn⟩ := usedRegions_cover hc hr
  have h := h s hs (by omega)
  unfold Apart at h ⊢
  rw [ha] at h
  omega

/-- Every rejection check in `leanvm_verify` before the walk, in source order: the counts, then
the areas' addresses. -/
def Checks (a : Areas) (L n : Nat) : Prop := CountsOk a L n ∧ AreasOk a L

noncomputable instance (a : Areas) (L n : Nat) : Decidable (Checks a L n) :=
  Classical.propDecidable _

end

end NativeRustcVm.Top
