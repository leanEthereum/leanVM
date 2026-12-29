module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.LoopHead
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Call
public import ProverX64V3Clmul.Runtime.Common

/-!
# `quicksort`'s calls of `memcpy`

The partitions copy a part of the scratch back into `v` by `memcpy` through its GOT slot
(`MemcpySpec`, with the stack below the frame). `memcpy_at` takes a call leaf that copies the scratch's
first `w` words to `v`'s word `o` to the cut after the call (`ScratchSort.memcpy_at`), where those
words of `v` are the scratch's and every other byte of `v` and the scratch is as before.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

export ScratchSort (rtPost_memcpy usizes_copy)

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **A call of `memcpy`** from a cut, copying the scratch's first `w` words `ys` to
`v`'s word `o`, to the cut after the call. The call may write all of the cut's born regions (`clim`,
in `v` and the scratch). After it, `v`'s words `o` to `o + w` are `ys`, and every other byte of `v`
and the scratch is as at the call. -/
theorem memcpy_at (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    (hcpy : MemcpySpec (S - 128)) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hcB : FrameCut B) (hdB : (0, 0, 128) ∈ B.dirty) (hbd : B.bounds = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable A) clim [] = true)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    {o w : Nat} {ys : List Nat} (hw : ys.length = w) (ho : o + w ≤ xs.length)
    (ho' : w ≤ (reg m0 .rcx).toNat)
    (hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * o))
    (hrsi : reg st1.data .rsi = reg m0 .rdx)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 (8 * w))
    (hys : UsizesAt st1.data.dmem (reg m0 .rdx) ys)
    (hreg : RegsOk σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2 : MachineData, UsizesAt d2.dmem (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) ys →
      (∀ a, VS m0 a → ¬InRange (reg m0 .rdi + BitVec.ofNat 64 (8 * o)) (8 * w) a →
        d2.dmem.get? a = st1.data.dmem.get? a) →
      Keeps σ S m0 d2.dmem → Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  subst hw
  have hend := v_end hpre
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  refine ScratchSort.memcpy_at (pre_base hpre) hS hcpy hA hcA hcB hdB hbd hm hrsp hpc hi hok hcl hclv
    (s := reg m0 .rdx) (.inr (.inr ⟨le_rfl, by simp only; omega⟩))
    (.inl ⟨by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by simp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩) ?_ hrdi hrsi hrdx hys hreg hba hal
    fun d2 h1 h2 _ h3 => hQ' d2 h1 h2 h3
  by_cases h0 : ys.length = 0
  · unfold Apart; omega
  · have := vs_apart hpre (j' := 0) (m' := ys.length) ho (by omega) (by omega) (by omega)
    rwa [Nat.mul_zero, BitVec.add_zero] at this
end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
