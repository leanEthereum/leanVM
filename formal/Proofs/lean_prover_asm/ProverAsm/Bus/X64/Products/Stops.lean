module

public import ProverAsm.Bus.X64.Products.Step
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`'s calls of stop entries

The panics' calls of stop entries (`panicSites`) are stops of the walks of `E`, `R`, `BIN`, `CH`,
`BL` and `RL`, since their return addresses are not the cuts' `ret`: `slice_index_fail` (8792,
8740, 8823, 8925; `BL`'s 8676, 8712; `RL`'s 9251), `assert_failed` (8809), `panic_fmt` (8816, 8749,
8771; 8684, 8778; 9239; `E`'s 9044), `panic_bounds_check` (9061, 8938; 8857, 8869),
`handle_alloc_error` (8785, 8930), `result::unwrap_failed` (8704, 8722; 9264, 9274), `handle_error`
(8862, 8916, 8943; 8951; `E`'s 9106) and `resume_unwind` (8911; 9327); and `RL`'s part b's (8829,
8879, 8889, 8896, 9118, 9151, 9153, 9169, 9282, 9292, 9309, 9312). From a state at one of them
whose 8 bytes below RSP are data memory, the call's own walk from `stopS` reaches the stop entry
(`panic_site`); so does a walk's leaf there, RSP the local area's base (`stop_leaf`, `panic_leaf`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- The panics' calls of stop entries in `E`, `R`, `BIN`, `CH`, `BL` and `RL`. -/
def panicSites : List Nat :=
  [8792, 8809, 8816, 9061, 8740, 8749, 8771, 8785, 8938, 8823, 8925, 8930, 8676, 8684, 8704, 8712,
    8722, 8778, 8857, 8862, 8869, 8911, 8916, 8943, 8951, 9239, 9251, 9264, 9274, 9327, 9044, 9106,
    8829, 8879, 8889, 8896, 9118, 9151, 9153, 9169, 9282, 9292, 9309, 9312]

sym_walk wStop8792 := run code jumpTargets [] 8792 stopS
sym_walk wStop8809 := run code jumpTargets [] 8809 stopS
sym_walk wStop8816 := run code jumpTargets [] 8816 stopS
sym_walk wStop9061 := run code jumpTargets [] 9061 stopS
sym_walk wStop8740 := run code jumpTargets [] 8740 stopS
sym_walk wStop8749 := run code jumpTargets [] 8749 stopS
sym_walk wStop8771 := run code jumpTargets [] 8771 stopS
sym_walk wStop8785 := run code jumpTargets [] 8785 stopS
sym_walk wStop8938 := run code jumpTargets [] 8938 stopS
sym_walk wStop8823 := run code jumpTargets [] 8823 stopS
sym_walk wStop8925 := run code jumpTargets [] 8925 stopS
sym_walk wStop8930 := run code jumpTargets [] 8930 stopS
sym_walk wStop8676 := run code jumpTargets [] 8676 stopS
sym_walk wStop8684 := run code jumpTargets [] 8684 stopS
sym_walk wStop8704 := run code jumpTargets [] 8704 stopS
sym_walk wStop8712 := run code jumpTargets [] 8712 stopS
sym_walk wStop8722 := run code jumpTargets [] 8722 stopS
sym_walk wStop8778 := run code jumpTargets [] 8778 stopS
sym_walk wStop8857 := run code jumpTargets [] 8857 stopS
sym_walk wStop8862 := run code jumpTargets [] 8862 stopS
sym_walk wStop8869 := run code jumpTargets [] 8869 stopS
sym_walk wStop8911 := run code jumpTargets [] 8911 stopS
sym_walk wStop8916 := run code jumpTargets [] 8916 stopS
sym_walk wStop8943 := run code jumpTargets [] 8943 stopS
sym_walk wStop8951 := run code jumpTargets [] 8951 stopS
sym_walk wStop9239 := run code jumpTargets [] 9239 stopS
sym_walk wStop9251 := run code jumpTargets [] 9251 stopS
sym_walk wStop9264 := run code jumpTargets [] 9264 stopS
sym_walk wStop9274 := run code jumpTargets [] 9274 stopS
sym_walk wStop9327 := run code jumpTargets [] 9327 stopS
sym_walk wStop9044 := run code jumpTargets [] 9044 stopS
sym_walk wStop9106 := run code jumpTargets [] 9106 stopS
sym_walk wStop8829 := run code jumpTargets [] 8829 stopS
sym_walk wStop8879 := run code jumpTargets [] 8879 stopS
sym_walk wStop8889 := run code jumpTargets [] 8889 stopS
sym_walk wStop8896 := run code jumpTargets [] 8896 stopS
sym_walk wStop9118 := run code jumpTargets [] 9118 stopS
sym_walk wStop9151 := run code jumpTargets [] 9151 stopS
sym_walk wStop9153 := run code jumpTargets [] 9153 stopS
sym_walk wStop9169 := run code jumpTargets [] 9169 stopS
sym_walk wStop9282 := run code jumpTargets [] 9282 stopS
sym_walk wStop9292 := run code jumpTargets [] 9292 stopS
sym_walk wStop9309 := run code jumpTargets [] 9309 stopS
sym_walk wStop9312 := run code jumpTargets [] 9312 stopS

end

set_option hygiene false in
/-- A site's case of `panic_site`: its walk ends at a call of a stop entry. -/
local macro "site" w:ident : tactic =>
  `(tactic| exact stop_call hp $w (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap)

public section

variable [Host] {k : Nat}

/-- **A panic's call**: from a state at one of `panicSites` whose 8 bytes below RSP are data memory,
the run is at a stop. -/
theorem panic_site (hp : Placed code k) {d : Nat} (hd : d ∈ panicSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [panicSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · site wStop8792
  · site wStop8809
  · site wStop8816
  · site wStop9061
  · site wStop8740
  · site wStop8749
  · site wStop8771
  · site wStop8785
  · site wStop8938
  · site wStop8823
  · site wStop8925
  · site wStop8930
  · site wStop8676
  · site wStop8684
  · site wStop8704
  · site wStop8712
  · site wStop8722
  · site wStop8778
  · site wStop8857
  · site wStop8862
  · site wStop8869
  · site wStop8911
  · site wStop8916
  · site wStop8943
  · site wStop8951
  · site wStop9239
  · site wStop9251
  · site wStop9264
  · site wStop9274
  · site wStop9327
  · site wStop9044
  · site wStop9106
  · site wStop8829
  · site wStop8879
  · site wStop8889
  · site wStop8896
  · site wStop9118
  · site wStop9151
  · site wStop9153
  · site wStop9169
  · site wStop9282
  · site wStop9292
  · site wStop9309
  · site wStop9312

/-- **A leaf at a stop**, RSP the local area's base: from a site whose state reaches a stop when the 8
bytes below RSP are data memory (`hs`), the run reaches it (the return slot is data memory). -/
theorem stop_leaf {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tlsIndex dtpoff : BitVec 64}
    {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ Q g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    (hs : 8 ≤ (rspOf st'.data).toNat → Mapped st'.data.dmem (rspOf st'.data - 8#64) 8 →
      Eventually (step1 Host.exe) AtStop st') :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨-, -, hl2⟩ := hA.p.1.loc
  have hr : rspOf st'.data = g 24 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [hAs.base (by omega)]
    exact BitVec.add_zero _
  have h9 : (A.envAt k g st.data).regions[9]? = some (g 25, 8) := hAs.region g (by omega)
  refine hs (by have := (pre_stack hpre).1; rw [hr]; omega) fun i hi => ?_
  rw [hr, show g 24 - 8#64 = g 25 from hA.p.1.ret.symm]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 9 _ _ h9 i hi)

/-- **A leaf at a panic's call**, RSP the local area's base: the run reaches the stop. -/
theorem panic_leaf (hp : Placed code k) {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
    {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out H A (fun g d => Base m0 g d ∧ Q g d) g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0)) {d : Nat}
    (hd : d ∈ panicSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' :=
  stop_leaf hpre hS hAs hA hm hrsp (panic_site hp hd hpc)

end

end ProverAsm.Bus.X64.Products
