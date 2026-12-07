module

public import NativeRustcX64.XmssVerify.Parse.Copy

/-!
# The parse (x86-64): `parse_spec : ParseSpec`

From the entry: the prologue (`prologue_spec`), the chain values' copy loop (`copy_loop`), the
path, the randomizer and the leaf index stored and the chain values copied to `2812`
(`assemble_chains`), the path copied to `3836` (`assemble_path`); at `b4` the frame holds the
parsed signature in rustc's layout (`sigMem_at`) and the state is `AtDigest`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Parse

public section

/-- **The parsed signature at `2812`**: the chain values, the path, the randomizer and the leaf
index side by side are `sigMem r.sig`. -/
theorem sigMem_at (r : Run) {d : DataMem} (hch : BytesAt d (r.off 2812) (slice r.sigB 20 1024))
    (hpath : BytesAt d (r.off 3836) (slice r.sigB 1044 512))
    (hrand : BytesAt d (r.off 4348) (slice r.sigB 4 16))
    (he : BytesAt d (r.off 4364) (u32Bytes r.e)) :
    BytesAt d (r.off 2812) (sigMem r.sig) := by
  have hl : ∀ {o n : Nat}, o + n ≤ 1556 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hcv : r.sig.chainValues.flatten = slice r.sigB 20 1024 := flatten_slices r.sigB 20 64
  have hp : r.sig.path.flatten = slice r.sigB 1044 512 := flatten_slices r.sigB 1044 32
  have hr : r.sig.randomizer = slice r.sigB 4 16 := rfl
  rw [sigMem, hcv, hp, hr]
  refine BytesAt.cat hch (BytesAt.cat hpath (BytesAt.cat hrand he ?_) ?_) ?_ <;>
    rw [hl (by omega)]

/-- **The parse's facts at `b4`** are `AtDigest`'s. -/
theorem atDigest_of (r : Run) [Labels] {m : MachineData} (h : LS4 r m) : r.AtDigest m := by
  obtain ⟨hF, ⟨⟨h8, h80⟩, hrand, he⟩, hch, hpath, h13, hbp, hbx, h15⟩ := h
  exact ⟨hF, ⟨h80, sigMem_at r hch hpath hrand he⟩, h13, hbp, hbx, h15, h8⟩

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
