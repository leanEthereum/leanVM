module

public import ProverX64V3Clmul.Ntt.Transform.KitTp
public import ProverX64V3Clmul.Ntt.Transform.SegKit

/-!
# `transform`'s transpose's dispatch: the segment `c291` to `c427`

The kit's `disp_specK` on the transpose's site (`tpK`, its walks `tpD` and `tpI`), between the cuts
`c291` and `c427` (`Segments.transpose`): from the head's facts (`KitIn`) to a stop entry or the
dispatch's end (`KitDone`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

variable [Host]

/-- **The transpose's dispatch** as a segment of `transform`, for facts at `c291` that give the kit's
(`KitIn`) and facts at `c427` that follow from the kit's end (`KitDone`), the heap part kept. -/
theorem tp_seg {k : Nat} {rt : Runtime} {X : DispPool}
    {Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out Bf : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k m0 fsz Out (heap 291) c291 (fact 291) g st →
      KitIn tpK k Out Bf Val PreD PreI g (g 8) rt X Hd st.data)
    (hout : ∀ g st d, At2 k m0 fsz Out (heap 291) c291 (fact 291) g st →
      KitDone tpK k Out Bf Val PreD g (g 8) rt X (fun kc σ l d1 ↦ Hd kc σ l d1 ∧ d1 = st.data) d →
      fact 427 g d)
    (hheap : ∀ g a, heap 291 g a → heap 427 g a) (hQ : ∀ st, AtStop st → Q st) :
    SegSpec k m0 Out heap fact Q c291 c427 := by
  intro g st hA
  obtain ⟨c, σc, lines, n, Sd, Si, Sw, hK, hT, hHd⟩ := hin g st hA
  have hrsp : st.data.regs.get64 .rsp = g 17 + 8#64 := (hA.m.regs .rsp _ rfl).trans rfl
  have hrbp : st.data.regs.get64 .rbp = g 25 := hA.m.regs .rbp _ rfl
  have hr12 : st.data.regs.get64 .r12 = g 2 := hA.m.regs .r12 _ rfl
  -- `start` at `128(%rsp)`, the kit's `144`
  have hw2 : BitVec.ofNat 64 (wordOf st.data.dmem (c.base + BitVec.ofNat 64 144) 8) = g 2 := by
    rw [(ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ ?_).2,
      ProverX64V3Clmul.Trace.ofNat_toNat']
    simp only [List.length_map, List.length_range] at hi
    rw [hK.base, show (144 : Nat) = 136 + 8 from rfl, kbase_off, List.getElem_map,
      List.getElem_range, add_add_ofNat]
    exact hA.m.known ⟨0, 136, 8, .var 2⟩ (by decide) i hi
  have hh : AtHeadK tpK k c σc lines n st :=
    ⟨hA.pc, by rw [show rspOf st.data = _ from hrsp, hK.base, kbase_16], hK.it, hK.cnt, hK.nLt,
      hK.inv, hK.df, fun r hr ↦ by
        rw [show r = (.r12, .word 144) from List.mem_singleton.mp hr]
        exact hr12.trans hw2.symm,
      .inr (.inl (by decide)), .inl rfl, fun _ h ↦ by cases h⟩
  refine (disp_specK tpD tpI k c n Sd Si Sw Bf Val PreD PreI hp hK.sd hT.si hK.sw hK.wake lines σc
    st hK.bf hK.drain hK.preD hT.tramp hT.preI hT.empty hh).mono ?_
  rintro ⟨d', pc'⟩ (hs | ⟨σ', lines', hd⟩)
  · exact .inl (hQ _ hs)
  · have hpc : pc' = Host.addrOf (k + tpK.done) := hd.pc
    subst hpc
    refine .inr ⟨g, kit_hop hA hK hd rfl (fun _ h ↦ List.mem_append_left _ h) (by decide) (fun p hp ↦ ?_) (hheap g)
      (hout g st d' hA ⟨c, σc, lines, n, Sd, Sw, st.data, σ', lines', hK, ⟨hHd, rfl⟩, hd⟩)⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (hd.regs (.rbp, .kept .rbp) (List.mem_cons_self ..)).trans hrbp
    · rw [List.mem_singleton.mp hp]
      exact (hd.regs (.r12, .word 144) (List.mem_cons_of_mem _ (List.mem_singleton_self _))).trans hw2

end

end ProverX64V3Clmul.Ntt.Transform
