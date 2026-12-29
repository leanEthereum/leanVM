module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Main
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Spec
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftMain.Code
import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Fence
import ProverAsm.Runtime.Mono

/-!
# `stack_offsets`, as `layout_of` needs it

`stackTo_of`: a run of `stack_offsets` ends at its return or at a stop in `Stp`. It writes only the result, keeps the
hole, and its one new block is the offsets' buffer. `stackOffsets_to` says all but the hole. It holds for every runtime,
so also for the one that keeps the hole (`Runtime.fence`). `stackTo_code` is the same with the contract of
`driftsort_main` from its code and from the code of its callees.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (frame_split inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.StackOffsets

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sr Sm k ki : Nat}

/-- **`stack_offsets` meets `StackTo`**, from its code and from the contract of `driftsort_main` for every runtime. -/
theorem stackTo_of (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki) (hmal : MallocSpec rt Sm)
    (hcal : CallocSpec rt Sm) (hfree : FreeSpec rt Sm) (hSm : Sm ≤ Sr)
    (hdrift : ∀ rt', MallocSpec rt' Sm → FreeSpec rt' Sm → DriftsortS Stp rt' Sr) (hSr48 : 48 ≤ Sr)
    (hSr : Sr + 80 ≤ S) : StackTo Stp rt S := by
  intro σ sizes m ⟨hpre, hpos⟩
  let H : BitVec 64 → Prop := fun p ↦ InHole p ∧ (m.dmem.get? p).isNone
  have hH : ∀ p, H p → InHole p := fun _ h ↦ h.1
  have hn : ∀ p, H p → (m.dmem.get? p).isNone := fun _ h ↦ h.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := id hpre
  have hmap : ∀ r ∈ [(reg m .rdi, 32), (reg m .rsi, 8 * sizes.length)], Mapped m.dmem r.1 r.2 := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h2
    · exact usizes_mapped h3
  have hpre' : StackOffsetsPre (rt.fence H) S (σ.guard H) sizes m :=
    ⟨h1.fence hn, h2, h3, h4, h5, h6, h7, h8.guard hn hmap, ⟨fun p hp ↦ by
      obtain ⟨q1, q2, q3, q4, q5⟩ := h9.1 p hp
      exact ⟨q1, q2, q3, q4, fun i hi ↦ RtState.not_guard hn (usizes_mapped q1 i hi) (q5 i hi)⟩, h9.2⟩, h10⟩
  refine (stackOffsets_to hst hp ((hmal.fence hH).up hSm) ((hcal.fence hH).up hSm)
    ((hfree.fence hH).up hSm) (Ins.insertion_to hpi hSr48)
    (hdrift _ (hmal.fence hH) (hfree.fence hH)) hSr _ sizes m hpre').mono fun st h ↦ h.imp_left fun ⟨e1, e2, h⟩ ↦
      ⟨e1, e2, ?_⟩
  obtain ⟨τ, p, r1, r2, r3, r4, r5, r6, r7⟩ := h
  obtain ⟨σ', rfl, r1, hn'⟩ := r1.of_fence hn
  obtain ⟨-, ⟨-, -, r6⟩, r8⟩ := r6.resolve_left fun h ↦ by omega
  have hng : NoGift σ σ' m := fun a ha ↦ (r2 a (.inl ha)).elim
    (fun h ↦ h.imp_right (hn a)) .inr
  refine ⟨σ', p, ⟨frame_split r1 (fun _ h ↦ .inl h) (fun _ h ↦ h.elim) fun a _ h ↦ hng a h, r1.1.1, r7,
    fun a h1 h2 ↦ hn' a ⟨h1, h2⟩, ⟨σ.live, .rfl, by rw [show σ'.live = _ from r8]; exact .rfl⟩,
    fun b hb a ha ↦ ?_⟩, r3, r4, r5⟩
  obtain rfl := List.mem_singleton.mp hb
  obtain ⟨i, hi, rfl⟩ := range_offset ha
  rcases (r6 i hi).1 with (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl (hn _ h))
  · exact .inr (.inl h)
  · exact h.elim

/-- **`stack_offsets` meets `StackTo`, from the code**: its own, and that of the seven functions of its sort. The
premises are the contracts of `malloc`, `calloc` and `free` with `Sm` bytes of stack and that of `memcpy` with `Sc`. The
only stop is that of a failed allocation. -/
theorem stackTo_code {kv kq kd k3 k4 km Sc : Nat} (hst : ∀ st, AllocStop st → Stp st)
    (hp : Placed ProverX64V3Clmul.Verifier.MultilinearStackOffsets.code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure04.code ki)
    (hpv : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Vec.code kv)
    (hq : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06.code kq)
    (hd : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05.code kd)
    (h3 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure0.code k3)
    (h4 : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure02.code k4)
    (hm : Placed ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03.code km) (hmal : MallocSpec rt Sm)
    (hcal : CallocSpec rt Sm) (hfree : FreeSpec rt Sm) (hcpy : MemcpySpec Sc) (hSc : 1280 ≤ Sc)
    (hSm : Sm + 4240 ≤ S) (hS : Sc + 22128 ≤ S) : StackTo Stp rt S :=
  stackTo_of (Sr := S - 80) hst hp hpi hmal hcal hfree (by omega)
    (fun _ hmal' hfree' ↦ DriftMain.driftsort_code_to hst hpv hq hd h3 h4 hm hcpy hSc hmal' hfree' (by omega)
      (by omega)) (by omega) (by omega)

end

#guard_axioms stackTo_code
#guard_axioms stackTo_of

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
