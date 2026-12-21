module

public import NativeRustcX64.XmssVerify.Parse.Copy

/-!
# The parse (x86-64): `parse_spec : ParseSpec`

From the entry: the prologue (`prologue_spec`), the chain values' copy loop (`copy_loop`), the
path, the leaf index and the randomizer stored and the chain values copied to `4976`
(`assemble_chains`), the path copied to `4336` (`assemble_path`); at `b4` the frame holds the
parsed signature in rustc's layout (`sigMem_at`) and the state is `AtDigest`.
-/

namespace NativeRustcX64.XmssVerifyProof

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash Parse

public section

/-- **The parsed signature at `4336`**: the path, the chain values, the leaf index and the
randomizer side by side are `sigMem r.sig`. -/
theorem sigMem_at (r : Run) {d : DataMem} (hpath : BytesAt d (r.off 4336) (slice r.sigB 1624 640))
    (hch : BytesAt d (r.off 4976) (slice r.sigB 24 1600))
    (he : BytesAt d (r.off 6576) (u32Bytes r.e))
    (hrand : BytesAt d (r.off 6580) (slice r.sigB 4 20)) :
    BytesAt d (r.off 4336) (sigMem r.sig) := by
  have hl : ∀ {o n : Nat}, o + n ≤ 2264 → (slice r.sigB o n).length = n :=
    fun h ↦ length_slice (by rw [r.hsig]; exact h)
  have hp : r.sig.path.flatten = slice r.sigB 1624 640 := flatten_slices r.sigB 1624 32
  have hcv : r.sig.chainValues.flatten = slice r.sigB 24 1600 := flatten_slices r.sigB 24 80
  have hr : r.sig.randomizer = slice r.sigB 4 20 := rfl
  rw [sigMem, hp, hcv, hr]
  refine BytesAt.cat hpath (BytesAt.cat hch (BytesAt.cat he hrand ?_) ?_) ?_
  · rw [length_u32Bytes]
  · rw [hl (by omega)]
  · rw [hl (by omega)]

/-- **The parse's facts at `b4`** are `AtDigest`'s. -/
theorem atDigest_of (r : Run) [Kraken.Labels] {m : MachineData} (h : LS4 r m) : r.AtDigest m := by
  obtain ⟨hF, ⟨⟨h160, h12e, h16⟩, he, hrand, h276⟩, hch, hpath, ⟨h13, h12, hbx, h15⟩, hbp, h14⟩ := h
  exact ⟨hF, ⟨h160, sigMem_at r hpath hch he hrand⟩, h13, h12, hbx, h14, hbp, h15, h16, h12e, h276⟩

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
