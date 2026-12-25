module

public import ProverX64V3Clmul.Ntt.Transform.ValDpDefs
public import ProverX64V3Clmul.Ntt.Transform.SegDp

/-!
# The deep pass's segment, its parts named

- `dp_segD`: `dp_seg` with the output's bytes `Bf d` a function of the head's data `d` (they name the job's heap
  and the runtime chosen there, as `ho_seg`'s) and the caller's facts `Hd g` at the cut's ghosts `g`.
- `Call.seg_dp`: the deep segment (`c1022` to `c1158`) for `Call.dpBfD`, `Call.dpValK` and `Call.DpHd`, from the
  kit's facts at the head (`hin`, slice (ii): `KitIn` with `drain`'s and the trampoline's preconditions `PreD`,
  `PreI`, from `kit_drain_lin`, `kit_tramp_lin` and the job's contract `Call.dp_jobSpec`, slice (i)) and at the end
  (`hout`, slice (iii): the window after the deep pass, the runtime and the heap). Both stay hypotheses here.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

variable [Host]

/-- **The deep pass's dispatch** as a segment of `transform`, `dp_seg` with the output's bytes `Bf d` a function of
the head's data `d` and the caller's facts `Hd g` at the cut's ghosts `g`. -/
theorem dp_segD {k : Nat} {rt : Runtime} {X : DispPool}
    {Hd : (Nat → BitVec 64) → DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop} {Bf : MachineData → BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitIn dpK k Out (Bf st.data) Val PreD PreI g (g 8) rt X (Hd g) st.data)
    (hout : ∀ g st d, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitDone dpK k Out (Bf st.data) Val PreD g (g 8) rt X (fun kc σ l d1 ↦ Hd g kc σ l d1 ∧ d1 = st.data) d →
      fact 1158 g d)
    (hheap : ∀ g a, heap 1022 g a → heap 1158 g a) (hQ : ∀ st, AtStop st → Q st) :
    SegSpec k m0 Out heap fact Q c1022 c1158 := by
  intro g st hA
  obtain ⟨c, σc, lines, n, Sd, Si, Sw, hK, hT, hHd⟩ := hin g st hA
  have hrsp : st.data.regs.get64 .rsp = g 17 + 8#64 := (hA.m.regs .rsp _ rfl).trans rfl
  have hrbp : st.data.regs.get64 .rbp = g 40 := hA.m.regs .rbp _ rfl
  have hr13 : st.data.regs.get64 .r13 = g 41 := hA.m.regs .r13 _ rfl
  have hh : AtHeadK dpK k c σc lines n st :=
    ⟨hA.pc, by rw [show rspOf st.data = _ from hrsp, hK.base, kbase_16], hK.it, hK.cnt, hK.nLt,
      hK.inv, hK.df, fun r hr ↦ absurd hr List.not_mem_nil, .inr (.inl (by decide)), .inl rfl, fun _ h ↦ by cases h⟩
  refine (disp_specK dpD dpI k c n Sd Si Sw (Bf st.data) Val PreD PreI hp hK.sd hT.si hK.sw hK.wake lines σc
    st hK.bf hK.drain hK.preD hT.tramp hT.preI hT.empty hh).mono ?_
  rintro ⟨d', pc'⟩ (hs | ⟨σ', lines', hd⟩)
  · exact .inl (hQ _ hs)
  · have hpc : pc' = Host.addrOf (k + dpK.done) := hd.pc
    subst hpc
    refine .inr ⟨g, kit_hop hA hK hd rfl (fun _ h ↦ List.mem_append_left _ h) (by decide) (fun p hp ↦ ?_) (hheap g)
      (hout g st d' hA ⟨c, σc, lines, n, Sd, Sw, st.data, σ', lines', hK, ⟨hHd, rfl⟩, hd⟩)⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (hd.regs (.rbp, .kept .rbp) (List.mem_cons_self ..)).trans hrbp
    · rw [List.mem_singleton.mp hp]
      exact (hd.regs (.r13, .kept .r13) (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans hr13

section
variable {c : Call}

/-- **The deep pass's segment** (`c1022` to `c1158`) for the output's bytes `Call.dpBfD`, the site's facts
`Call.dpValK` and the caller's facts `Call.DpHd`, from the kit's facts at the head (`hin`) and at the end (`hout`),
for any `drain`'s and trampoline's preconditions `PreD`, `PreI` the head gives. -/
theorem Call.seg_dp {k : Nat} (hk : Placed code k)
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      KitIn dpK k c.Out (c.dpBfD st.data) c.dpValK PreD PreI g (g 8) c.rt c.tpX (c.DpHd g) st.data)
    (hout : ∀ g st d, At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
      KitDone dpK k c.Out (c.dpBfD st.data) c.dpValK PreD g (g 8) c.rt c.tpX
        (fun kc σ l d1 ↦ c.DpHd g kc σ l d1 ∧ d1 = st.data) d → fact c c.pm 1158 g d) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 := by
  refine dp_segD (Bf := c.dpBfD) (Hd := c.DpHd) hk hin hout (fun _ _ h ↦ ?_) fun _ h ↦ h
  unfold Call.heap at h ⊢
  rw [ite_eq_right (by decide)] at h
  rw [ite_eq_right (by decide)]
  exact h

end

end

end ProverX64V3Clmul.Ntt.Transform
