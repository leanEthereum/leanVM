module

public import ProverX64V3Clmul.Ntt.Transform.KitDp
public import ProverX64V3Clmul.Ntt.Transform.SegKit

/-!
# `transform`'s deep pass's dispatch: the segment `c1022` to `c1158`

The kit's `disp_specK` on the deep pass's site (`dpK`, its walks `dpD` and `dpI`), between the cuts
`c1022` and `c1158` (`Segments.deep`): from the head's facts (`KitIn`) to a stop entry or the
dispatch's end (`KitDone`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

variable [Host]

/-- **The deep pass's dispatch** as a segment of `transform`, for facts at `c1022` that give the
kit's (`KitIn`) and facts at `c1158` that follow from the kit's end (`KitDone`), the heap part
kept. -/
theorem dp_seg {k : Nat} {rt : Runtime} {X : DispPool}
    {Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out Bf : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitIn dpK k Out Bf Val PreD PreI g (g 8) rt X Hd st.data)
    (hout : ∀ g st d, At2 k m0 fsz Out (heap 1022) c1022 (fact 1022) g st →
      KitDone dpK k Out Bf Val PreD g (g 8) rt X (fun kc σ l d1 ↦ Hd kc σ l d1 ∧ d1 = st.data) d →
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
  refine (disp_specK dpD dpI k c n Sd Si Sw Bf Val PreD PreI hp hK.sd hT.si hK.sw hK.wake lines σc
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

end

end ProverX64V3Clmul.Ntt.Transform
