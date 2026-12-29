module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Entry

/-!
# `quicksort`: the return

At `x` the slice holds `keySort sizes xs` (`PX`); the walk to the `ret` gives `QuicksortPost`
(`x_step`). The small sort's head returns there at once for fewer than two words (`ss_x`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at the return: the slice sorted. -/
def PX (m0 : MachineData) (sizes xs : List Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  UsizesAt d.dmem (reg m0 .rdi) (keySort sizes xs)

/-- Where a run of `quicksort` ends: its return with `QuicksortPost`, or `Stp`. -/
def Done [Kraken.Labels] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (sizes xs : List Nat)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ QuicksortPost rt S σ sizes xs m0 st.data) ∨
    Stp st

theorem frameCut_x : FrameCut x := ⟨rfl, fun q hq => by simpa [x] using hq⟩

/-- A list of at most one word is sorted. -/
theorem keySort_short (sizes : List Nat) {xs : List Nat} (h : xs.length ≤ 1) :
    keySort sizes xs = xs :=
  (eq_keySort sizes (List.Perm.refl xs) (match xs, h with
    | [], _ => .nil
    | [_], _ => List.pairwise_singleton _ _)).symm

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat} {e c sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

/-- **From `x` to the return**: `QuicksortPost`. -/
theorem x_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done Stp rt S σ sizes xs m0) st := by
  obtain ⟨hdf, hinv, hreg, -, hv⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) okXR
  have hw : writesWithin wX.S0 [] = true := by
    have := okXR; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hso := hm.sameOutside_within hA.wf hw
  have hnone : ∀ a, ¬InLim (x.envAt k g st.data) [] a := fun a ⟨q, hq, _⟩ => by cases hq
  have hsc : ∀ {a : BitVec 64}, FrameByte m0 a → scratch m0 S a := fun {a} ha => by
    unfold scratch
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    have := ha.1; have := ha.2; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨hR, -⟩, -⟩ := pre_parts hpre
  refine ⟨e1, e2, ⟨LibcWitness.rtPost_frame_rt hpre.1 e3.regs (hA.kept.trans (hm.kept_ro hA.wf))
    (rt.inv_frame σ _ _ hinv fun a _ => hso a (hnone a)) (e4.mono fun a h => ?_) fun l hl i hi h =>
      h.elim (fun h => (hR _ (List.mem_cons_self ..)).2.2 l hl i hi h)
        fun h => (hR _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2 l hl i hi h,
    StackOffsets.UsizesAt.of_eq hv fun i _ => hso _ (hnone _), (Coarsen.df_leaf hm).trans hdf⟩⟩
  have hG : ∀ {a}, VS m0 a → InRange (reg m0 .rdi) (8 * xs.length) a ∨
      InRange (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) a := fun {a} h => by rwa [VS, ScratchSort.VS, hn] at h
  rcases h with h | h | h | h
  · rw [List.append_nil] at h
    obtain ⟨q, hq, rest⟩ := h
    obtain rfl := frameCut_x.2 q hq
    exact .inr (.inl (hsc (dirty_frame hA frameCut_x ⟨_, List.mem_singleton_self _, rest⟩)))
  · exact .inr (.inr (.inl (hG h)))
  · rcases h with h | h | h
    · exact .inl h
    · refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega)] at h ⊢
      omega
    · exact .inr (.inr (.inl (hG h)))
  · exact .inr (.inr (.inr h))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
