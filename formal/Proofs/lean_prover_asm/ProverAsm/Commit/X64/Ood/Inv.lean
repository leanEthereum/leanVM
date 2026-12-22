module

public import ProverAsm.Commit.X64.Ood.Start
public import ProverAsm.Runtime.FragmentCall

/-!
# What `ood_sample`'s cut proofs carry

The fragment runs from `m0` (`OodPre`) as a function entered with `fsz = 8` (`Ood.Start`); its cuts' one region up
to the append is the frame (`oodRegions`). Its outer memory (`OutO`) is what `OodPost` lets it write outside the
frame: what code that dispatches may write from `m0` (`DispatchMem`), and the proof's old block `(buf, cap0)`, which
`do_reserve_and_handle` may move and free; never the frame. The runtime along the fragment is `Fragment.RtF`, a
block handed out `Fragment.FreshF` (`Runtime.FragmentCall`).

- `regionsOff_start`: the frame is off the callees' footprint at the start (`Fragment.RegionsOff`);
- `outO_not`: the outer memory holds no byte of the cuts' region;
- `CallEff.outO`: a call into the runtime from the fragment, its gift in the callee's ranges, is a `CallEff` with
  the outer memory `OutO` (`Fragment.call_eff`, whose outer memory `OutF` is in `OutO`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- **The fragment's outer memory**: what code that dispatches may write from `m0`, or the proof's old block, but
the frame. -/
def OutO (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (buf : BitVec 64) (cap0 : Nat)
    (m0 : MachineData) (a : BitVec 64) : Prop :=
  (DispatchMem S σ0 pool wp T sc m0 a ∨ InRange buf cap0 a) ∧ ¬ InRegions (oodRegions m0) a

omit [Kraken.Labels] in
theorem outO_of_outF {S : Nat} {σ0 : RtState} {pool wp : BitVec 64} {T : Nat} {sc : Scratches} {buf : BitVec 64}
    {cap0 : Nat} {m0 : MachineData} {a : BitVec 64} (h : Fragment.OutF S σ0 pool wp T sc m0 (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a :=
  ⟨.inl h.1, h.2⟩

omit [Kraken.Labels] in
/-- **The outer memory of a call effect grows**: a `CallEff` with an outer memory `Out` is one with any larger. -/
theorem _root_.NativeRustcX64.Sym.Cfg.CallEff.out_mono {E : Env} {Out Out' : BitVec 64 → Prop}
    {m0 : MachineData} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} {d1 d2 : MachineData} (h : CallEff E Out m0 B g' p clim Rc d1 d2)
    (hO : ∀ a, Out a → Out' a) : CallEff E Out' m0 B g' p clim Rc d1 d2 :=
  ⟨h.frame, fun a ha => (h.rc a ha).imp_left (hO a), h.apart, h.kept, h.saved⟩

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **The frame is off the callees' footprint at the start.** -/
theorem regionsOff_start (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS : 8 ≤ S) : Fragment.RegionsOff σ0 S m0 (oodRegions m0) :=
  Fragment.regionsOff_frame h.2.2.1 h.2.2.2.1.1 hS

omit [Kraken.Labels] in
/-- The outer memory holds no byte of the frame. -/
theorem outO_not {a : BitVec 64} (h : OutO S σ0 pool wp T sc buf cap0 m0 a) : ¬ InRegions (oodRegions m0) a := h.2

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {buf : BitVec 64} {cap0 : Nat} {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, the runtime
at `σ` owning only what the start's owned or what was not data memory then, the cut's regions in the frame, its gift
`G` in the callee's ranges `clim`: its `RtPost` is a `CallEff` with the outer memory `OutO`. -/
theorem CallEff.outO (hoff : Fragment.RegionsOff σ0 S m0 (oodRegions m0)) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) H A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (oodRegions m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutO S σ0 pool wp T sc buf cap0 m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) st1.data d2 :=
  (CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun a ha => (hσ a ha).imp_left (Fragment.outF_own hoff))
    (fun a ha => .inl (Fragment.outF_below hoff (Fragment.callee_scratch hstk hSr hrsp ha).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := Fragment.callee_off hoff hstk hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2).out_mono fun _ => outO_of_outF

end

end

end ProverAsm.Commit.X64.Ood
