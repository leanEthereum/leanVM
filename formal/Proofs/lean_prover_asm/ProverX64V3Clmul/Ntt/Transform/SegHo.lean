module

public import ProverX64V3Clmul.Ntt.Transform.KitHo
public import ProverX64V3Clmul.Ntt.Transform.SegKit

/-!
# `transform`'s hand-over's dispatch: the segment `c1231` to `c1417`

The kit's `disp_spec_poolK` on the hand-over's site (`hoK`, its walks `hoD`), between the cuts `c1231`
and `c1417` (`Segments.handOver`): from the head's facts (`KitInP`) to a stop entry, the dispatch's end
(`KitDone`) or the inline path's head (`AtInl`, directive 1356), where the site calls the sink itself
on each task (1356 to 1413) and clears `IN_TASK` (1414). `HoInlSpec` states that path from its head
to a stop entry or the dispatch's end, as the kit's `inl_done` does for a trampoline's call.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform (code)

@[expose] public section

variable [Host]

/-- **The hand-over's inline path**: from its head (`AtInl`), after a head with the kit's facts, the
machine reaches a stop entry or the dispatch's end with the site's facts `Val`. -/
def HoInlSpec (k : Nat) (rt : Runtime) (X : DispPool) (Out Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  ∀ g c σc lines n Sd Sw (sh st : MachineState),
    KitAt hoK k Out Bf Val PreD g (g 8) rt X c σc lines n Sd Sw sh.data → AtHeadK hoK k c σc lines n sh →
    AtInl hoK k c hoRs sh.data st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDoneK hoK k c σc lines Bf Val sh.data σ' lines' st') st

/-- **The hand-over's dispatch** as a segment of `transform`, for facts at `c1231` that give the
kit's (`KitInP`), facts at `c1417` that follow from the kit's end (`KitDone`), the heap part kept,
and the inline path (`HoInlSpec`). -/
theorem ho_seg {k : Nat} {rt : Runtime} {X : DispPool}
    {Hd : DispCtx → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hp : Placed code k) {m0 : MachineData} {Out Bf : BitVec 64 → Prop}
    {heap : Nat → (Nat → BitVec 64) → BitVec 64 → Prop}
    {fact : Nat → (Nat → BitVec 64) → MachineData → Prop} {Q : MachineState → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop}
    {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (hin : ∀ g st, At2 k m0 fsz Out (heap 1231) c1231 (fact 1231) g st →
      KitInP hoK k Out Bf Val PreD g (g 8) rt X Hd st.data)
    (hout : ∀ g st d, At2 k m0 fsz Out (heap 1231) c1231 (fact 1231) g st →
      KitDone hoK k Out Bf Val PreD g (g 8) rt X (fun kc σ l d1 ↦ Hd kc σ l d1 ∧ d1 = st.data) d →
      fact 1417 g d)
    (hheap : ∀ g a, heap 1231 g a → heap 1417 g a) (hQ : ∀ st, AtStop st → Q st)
    (hinl : HoInlSpec k rt X Out Bf Val PreD) :
    SegSpec k m0 Out heap fact Q c1231 c1417 := by
  intro g st hA
  obtain ⟨c, σc, lines, n, Sd, Sw, hK, hHd⟩ := hin g st hA
  have hrsp : st.data.regs.get64 .rsp = g 17 + 8#64 := (hA.m.regs .rsp _ rfl).trans rfl
  have hrbp : st.data.regs.get64 .rbp = g 40 := hA.m.regs .rbp _ rfl
  have hh : AtHeadK hoK k c σc lines n st :=
    ⟨hA.pc, by rw [show rspOf st.data = _ from hrsp, hK.base, kbase_16], hK.it, hK.cnt, hK.nLt,
      hK.inv, hK.df, fun r hr ↦ absurd hr List.not_mem_nil, .inl (List.mem_singleton_self _), .inl rfl, fun _ h ↦ by cases h⟩
  have hend : ∀ st', (∃ σ' lines', AtDoneK hoK k c σc lines Bf Val st.data σ' lines' st') →
      Q st' ∨ ∃ g', At2 k m0 fsz Out (heap c1417.i) c1417 (fact c1417.i) g' st' := by
    rintro ⟨d', pc'⟩ ⟨σ', lines', hd⟩
    have hpc : pc' = Host.addrOf (k + hoK.done) := hd.pc
    subst hpc
    refine .inr ⟨g, kit_hop hA hK hd rfl (fun _ h ↦ List.mem_append_left _ (List.mem_of_mem_filter h)) (by decide) (fun p hp ↦ ?_) (hheap g)
      (hout g st d' hA ⟨c, σc, lines, n, Sd, Sw, st.data, σ', lines', hK, ⟨hHd, rfl⟩, hd⟩)⟩
    rw [List.mem_singleton.mp hp]
    exact (hd.regs (.rbp, .kept .rbp) (List.mem_singleton_self _)).trans hrbp
  refine Eventually.bind (disp_spec_poolK hoD k c n Sd Sw Bf Val PreD hp hK.sd hK.sw hK.wake lines
    σc st hK.bf hK.drain hK.preD hh) fun st1 h1 ↦ ?_
  rcases h1 with hs | hd | hi
  · exact .done _ (.inl (hQ _ hs))
  · exact .done _ (hend _ hd)
  · exact (hinl g c σc lines n Sd Sw st st1 hK hh hi).mono fun st' h ↦
      h.elim (fun hs ↦ .inl (hQ _ hs)) (hend st')

end

end ProverX64V3Clmul.Ntt.Transform
