module

public import ProverX64V3Clmul.BitFold.Cuts
public import ProverX64V3Clmul.Runtime.StopCall
public meta import ProverX64V3Clmul.BitFold.Cuts
public meta import ProverX64V3Clmul.Runtime.StopCall
public meta import Elf.X64.Sym.WalkCmd

/-!
# `BitFold::new`, x86v3clmul: the calls of stop entries

A walk's calls must all return to its cut's `ret` (`Stop.RetOk`), so the calls of stop entries
whose return address is another are cuts of the main walks (`cuts`): `capacity_overflow` at 31,
`panic_fmt` at `.LBB744_50` (299), `handle_error` at `.LBB744_52` (307) and `.LBB744_15` (311).
From any machine state at one of them whose stack has room for the return address, the call is
reached (`Runtime.StopCall`'s `stop_call`): the run is at a stop entry.
-/

namespace ProverX64V3Clmul.BitFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Field.BitFoldNew (code)

set_option Elab.async false

sym_walk wStop31 := run code (jumpTable code) [] 31 stopS
sym_walk wStop299 := run code (jumpTable code) [] 299 stopS
sym_walk wStop307 := run code (jumpTable code) [] 307 stopS
sym_walk wStop311 := run code (jumpTable code) [] 311 stopS

/-- The directives of the stop calls' cuts. -/
@[expose] public def stopCuts : List Nat := [31, 299, 307, 311]

public section

variable [Host] {k : Nat}

/-- **A stop call's cut**: from a state at one of `stopCuts` whose 8 bytes below RSP are data
memory, the run is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopCuts) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [stopCuts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact stop_call hp wStop31 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap
  · exact stop_call hp wStop299 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap
  · exact stop_call hp wStop307 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap
  · exact stop_call hp wStop311 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩)
      hpc h8 hmap

/-- **A leaf at a stop call's cut**, RSP 8 into the frame (region 0 of `fsz + 8` bytes): the run is
at a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz Out H A P g st)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hd : d ∈ stopCuts) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine stop_site hp hd hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

end

end ProverX64V3Clmul.BitFold
