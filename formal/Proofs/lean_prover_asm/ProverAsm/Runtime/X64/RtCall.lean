module

public import Elf.X64.Sym.Cfg.RtKeep

/-!
# What a call may release, as `CallEff` takes it

`KeptRel.call`: a callee's `RtPost.keep`, or what a callee that calls nothing keeps (`Kept.toRel`), as `CallEff`'s
clause `kept`: what it may release is in its footprint, and the caller may release it or it was not data memory at the
caller's entry.
-/

namespace NativeRustcX64

open NativeRustcX64.Sym.Cfg

public section

theorem KeptRel.call {R Rel Rc : BitVec 64 → Prop} {m0 : MachineData} {d d' : DataMem}
    (h : KeptRel (rtRel R) d d') (hR : ∀ a, R a → Rc a ∧ (Rel a ∨ Unm m0 a)) :
    KeptRel ((rtRel Rel).map fun R a ↦ Rc a ∧ (R a ∨ Unm m0 a)) d d' :=
  h.map_rt (f := fun R a ↦ Rc a ∧ (R a ∨ Unm m0 a)) hR

/-- What is not data memory now was not at the entry, or lies in the outer memory that the caller may release. -/
theorem KeptRel.out {R Out : BitVec 64 → Prop} {m0 : MachineData} {d : DataMem} (h : KeptRel (rtRel R) m0.dmem d)
    (hR : ∀ a, R a → Out a) {a : BitVec 64} (hn : (d.get? a).isNone) : Out a ∨ Unm m0 a :=
  (h.isNoneRt hn).imp (hR a) id

/-- A call that may release only bytes there are none of (`RtPostRel` with no block given) releases nothing it is given. -/
theorem _root_.ProverAsm.Runtime.RtPostRel.toPost [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S : Nat}
    {σ σ' : ProverAsm.Runtime.RtState} {G Gr : BitVec 64 → Prop} {m m' : MachineData}
    (h : ProverAsm.Runtime.RtPostRel rt S σ σ' G Gr m m') (hGr : ∀ a, ¬Gr a) :
    ProverAsm.Runtime.RtPost rt S σ σ' G m m' :=
  ⟨⟨h.1.1, fun p hp ↦ h.1.2 p fun h' ↦ h'.elim (fun h ↦ hp (.inl h)) (hGr p)⟩, h.2⟩

end

end NativeRustcX64
