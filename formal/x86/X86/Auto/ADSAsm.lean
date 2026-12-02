module

public import X86.Auto.ADSCalls
public import X86.Auto.Split
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Auto.ADSOE
public import X86.Auto.ADSOc77
public import X86.Auto.ADSOc158
public import X86.Auto.ADSOc239
public import X86.Auto.ADSOc279
public import X86.Auto.ADSOc295
public import X86.Auto.ADSOc304
public import X86.Auto.ADSOc418
public import X86.Auto.ADSOc447
public import X86.Auto.ADSOc458
public import X86.Auto.ADSOc468
public import X86.Auto.ADSInvc77
public import X86.Auto.ADSInvc158
public import X86.Auto.ADSInvc239
public import X86.Auto.ADSInvc279
public import X86.Auto.ADSInvc295
public import X86.Auto.ADSInvc304
public import X86.Auto.ADSInvc418
public import X86.Auto.ADSInvc447
public import X86.Auto.ADSInvc458
public import X86.Auto.ADSInvc468

/-!
`Deferred_aggregate_deferred_claims_4926358f`: the contract from its steps (`ADSO*`).
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Auto.Split X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The interface cuts. -/
inductive Ix where
  | c77
  | c158
  | c239
  | c279
  | c295
  | c304
  | c418
  | c447
  | c458
  | c468

/-- The table. -/
def cs (k : Nat) (K Kc : Nat) (m : MachineData) : Ix → CutP MachineState
  | .c77 => cutc77 k K Kc m
  | .c158 => cutc158 k K Kc m
  | .c239 => cutc239 k K Kc m
  | .c279 => cutc279 k K Kc m
  | .c295 => cutc295 k K Kc m
  | .c304 => cutc304 k K Kc m
  | .c418 => cutc418 k K Kc m
  | .c447 => cutc447 k K Kc m
  | .c458 => cutc458 k K Kc m
  | .c468 => cutc468 k K Kc m

/-- Each cut's targets. -/
def succ : Ix → List Ix
  | .c77 => [.c77, .c158]
  | .c158 => [.c279, .c239]
  | .c239 => [.c279, .c239]
  | .c279 => [.c295]
  | .c295 => [.c295, .c304]
  | .c304 => [.c447, .c418]
  | .c418 => [.c418, .c447]
  | .c447 => [.c468, .c458]
  | .c458 => [.c458, .c468]
  | .c468 => []

/-- The entry's targets. -/
def ent : List Ix := [.c158, .c77]

/-- **The contract from the steps.** -/
theorem spec_of_steps {k : Nat} (K Kc : Nat) (hE : SE k K Kc) (hc77 : Sc77 k K Kc) (hc158 : Sc158 k K Kc)
    (hc239 : Sc239 k K Kc) (hc279 : Sc279 k K Kc) (hc295 : Sc295 k K Kc) (hc304 : Sc304 k K Kc) (hc418 : Sc418 k K Kc)
    (hc447 : Sc447 k K Kc) (hc458 : Sc458 k K Kc) (hc468 : Sc468 k K Kc) (hp : Placed code k) (hhfs : Hhfs)
    (hkf : Hkf) (hmc : Hmc) (hgp : Hgp) (hab : Hab) (hgf : Hgf) (hrs : Hrs) (hfe : Hfe) (hpw : Hpw) (heq : Heq)
    (hax : Hax) (hfr : Hfr) (hrd : Hrd Kc) (hfi : Hfi) (hdr : Hdr) (hhp : Hhp Kc) (hmal : Hmal) :
    Spec (Host.addrOf k) (X86.Pilot.ADDefs.Pre K Kc) (Post K) :=
  spec_of_cuts (cs k K Kc) succ ent (fun m hm => hE hp hhfs hkf hmc hgp hab m hm)
    fun m hm i => match i with
    | .c77 => hc77 hp hab m hm
    | .c158 => hc158 hp hgf hkf hrs hfe hpw m hm
    | .c239 => hc239 hp heq hax hfr m hm
    | .c279 => hc279 hp hfr m hm
    | .c295 => hc295 hp hrd m hm
    | .c304 => hc304 hp hfe heq hfi hfr hdr m hm
    | .c418 => hc418 hp heq hax hfr m hm
    | .c447 => hc447 hp m hm
    | .c458 => hc458 hp hrd m hm
    | .c468 => hc468 hp hhp hmal hfr m hm

end

end

end X86.Auto.ADS
