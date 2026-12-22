module

public import ProverAsm.Witness.X64.Tramp.Slice.Loop

/-!
# `block`'s first loop: `SliceSpec`

`slice_spec`: `run`'s trampoline placed at `k` meets `SliceSpec k` (item 2). From directive `98`
with `SlicePre`, the loops (`loops_spec`) reach `507` with every word of the state the model's
word; the state is then `sliceIn` of the block's inputs (`sliceIn_at`), and memory changed only in
the state and the frame's bytes from `160`.
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Witness.X64.Transpose (FrameRange)
open ProverAsm.Model.KeccakGkr.Witness (sliceIn)

public section

variable [Kraken.Labels] {m0 : MachineData}

/-- **The state at the end** is `sliceIn` of the block's inputs. -/
theorem bufIs_of_done (hp : Pre m0) {d : MachineData} (hB : Base m0 d) (hD : Done m0 200 d) :
    BufIs d.dmem (reg m0 .r13) 12800 (sliceIn (inputsOf m0)) := by
  intro i hi
  have hst := hp.stateNoWrap
  simp only [NoWrap, stateBytes] at hst
  have hl : i / 512 < 25 := by omega
  have hz : i / 8 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hw : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : i = 8 * (64 * (i / 512) + i / 8 % 64) + i % 8 := by omega
  have hmap : Mapped d.dmem (reg m0 .r13 + BitVec.ofNat 64 (8 * i)) 8 := fun j hj ↦ by
    rw [add_ofNat_add]
    exact hB.mem _ (hp.state _ (by simp only [stateBytes]; omega))
  refine wordAt_of_word hmap ?_
  have := hD (i / 512) (i % 8) (i / 8 % 64) (by omega) hw hz
  rw [slot, ← he] at this
  rw [this, sliceWord, he, sliceIn_at _ hl hw hz, ← he]

/-- The bytes the loops write are the state's and the frame's from `160`. -/
theorem written_sub (hp : Pre m0) {p : BitVec 64} (h : Written m0 p) :
    InRange (reg m0 .r13) stateBytes p ∨ InRange (rspOf m0 + 160#64) (frameBytes - 160) p := by
  rcases h with h | h
  · exact .inl h
  · have hF := hp.frameNoWrap
    simp only [NoWrap, FrameRange, frameBytes] at hF h
    have e : (rspOf m0 + 160#64).toNat = (rspOf m0).toNat + 160 :=
      toNat_add_ofNat' (x := 160) (by omega)
    exact .inr (inRange_of_toNat (by omega) (by rw [e]; simp only [frameBytes]; omega))

end

/-- **`block`'s first loop** (item 2): `SliceSpec` for `run`'s trampoline placed at `k`. -/
public theorem slice_spec [Host] {k : Nat} (hp : Placed runCode k) : SliceSpec k := by
  intro m hm
  have hpre := pre_of hm
  refine (loops_spec hp hpre).mono fun st ⟨hpc, hB, hD⟩ ↦ .inl ⟨hpc, ?_⟩
  exact ⟨hB.rsp, hB.rbp, hB.r13, hB.df, bufIs_of_done hpre hB hD,
    hB.same.mono fun p h ↦ written_sub hpre h, hB.mem⟩

end ProverAsm.Witness.X64.Tramp.Slice
