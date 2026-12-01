module

public import X86.Pilot.GrowNNProgram
public import X86.Pilot.WsqG

/-!
# `verifier::whir::sample_queries` in the program, the sponge's ground word after sampling
-/

namespace X86.Pilot

open X86.Sym

@[expose] public section

/-- `verifier::whir::sample_queries` (`whirSampleQueries`), also: for `block_length` a power of two and `count`
nonzero, the word at the sponge's base is 0 at the return (`Sponge::sample` clears it). -/
theorem whirSampleQueriesG [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Whir_sample_queries_4a2092a6.offset) WsqModel.Pre (fun m m' => WsqModel.Post m m' ∧
      (WsqModel.cntOf m ≠ 0 → (∃ d, WsqModel.blOf m = 2 ^ d) → word m'.dmem (WsqModel.selfOf m) = 0)) :=
  WsqG.specG (X86.Code.F.Whir_sample_queries_4a2092a6.placed h)
    (Spec.at_entry (X86.Code.F.Rustc_rust_alloc_f38707ec.placed h) X86.Code.F.Rustc_rust_alloc_f38707ec.entry_at
      (GrowNN.rustAlloc h hlibc))
    (Spec.at_entry (X86.Code.F.Sample_527dd245.placed h) X86.Code.F.Sample_527dd245.entry_at (spongeSample h))

end

end X86.Pilot
