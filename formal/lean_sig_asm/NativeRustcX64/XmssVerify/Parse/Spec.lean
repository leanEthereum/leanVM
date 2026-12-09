module

public import NativeRustcX64.XmssVerify.Parse.Copy

/-!
# The parse (x86-64): `parse_spec : ParseSpec`

From the entry: the prologue (`prologue_spec`), the chain values' copy loop (`copy_loop`), the
path, the leaf index and the randomizer stored and the chain values copied to `3824`
(`assemble_chains`), the path copied to `3248` (`assemble_path`); at `b4` the frame holds the
parsed signature in rustc's layout (`sigMem_at`) and the state is `AtDigest`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Parse

public section

/-- **The parsed signature at `3248`**: the path, the chain values, the leaf index and the
randomizer side by side are `sigMem r.sig`. -/
theorem sigMem_at (r : Run) {d : DataMem} (hpath : BytesAt d (r.off 3248) (slice r.sigB 1318 576))
    (hch : BytesAt d (r.off 3824) (slice r.sigB 22 1296))
    (he : BytesAt d (r.off 5120) (u32Bytes r.e))
    (hrand : BytesAt d (r.off 5124) (slice r.sigB 4 18)) :
    BytesAt d (r.off 3248) (sigMem r.sig) := by
  have hl : ∀ {o n : Nat}, o + n ≤ 1894 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hp : r.sig.path.flatten = slice r.sigB 1318 576 := flatten_slices r.sigB 1318 32
  have hcv : r.sig.chainValues.flatten = slice r.sigB 22 1296 := flatten_slices r.sigB 22 72
  have hr : r.sig.randomizer = slice r.sigB 4 18 := rfl
  rw [sigMem, hp, hcv, hr]
  refine BytesAt.cat hpath (BytesAt.cat hch (BytesAt.cat he hrand ?_) ?_) ?_
  · rw [length_u32Bytes]
  · rw [hl (by omega)]
  · rw [hl (by omega)]

/-- **The parse's facts at `b4`** are `AtDigest`'s. -/
theorem atDigest_of (r : Run) [Labels] {m : MachineData} (h : LS4 r m) : r.AtDigest m := by
  obtain ⟨hF, ⟨⟨h8, h56⟩, he, hrand⟩, hch, hpath, ⟨h13, h12, h14, h15, hbp⟩, hbx⟩ := h
  exact ⟨hF, ⟨h56, sigMem_at r hpath hch he hrand⟩, h13, h12, hbx, h14, h15, hbp, h8⟩

/-- **The parse** (`b0` to `b3`): from the entry, `AtDigest` at `b4`. -/
theorem parse_spec [Host] : ParseSpec := by
  intro r hp hc hpre m hm
  subst hm
  refine Eventually.bind (prologue_spec r hp hpre) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (copy_loop r hp hpre h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  refine Eventually.bind (assemble_chains r hp hpre hc h) fun ⟨m, pc⟩ ⟨hpc, h⟩ ↦ ?_
  simp only at hpc
  subst hpc
  exact Eventually.mono (assemble_path r hp hpre hc h) fun st ⟨hpc, h⟩ ↦ ⟨hpc, atDigest_of r h⟩

end

end NativeRustcX64.XmssVerifyProof
