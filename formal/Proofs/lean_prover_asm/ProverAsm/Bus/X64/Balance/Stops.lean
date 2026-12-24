module

public import ProverAsm.Bus.X64.Balance.Kit
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# `leaf::prove_balance`'s panic blocks

Each panic block (`panics`) moves its arguments, some through frame slots, and calls a stop entry. Its walk
(`wStop…`) runs from the state with RSP 8 into the frame region (`fsz + 72` bytes, the frame's slots readable and
writable) and ends at the call (`stop_frame`), so from a walk's leaf at a panic block with RSP 8 into region 0 the
run is at a stop (`stop_leaf`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

sym_walk wStop28 := run code jumpTargets [] 28 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop861 := run code jumpTargets [] 861 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1244 := run code jumpTargets [] 1244 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1265 := run code jumpTargets [] 1265 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1267 := run code jumpTargets [] 1267 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1269 := run code jumpTargets [] 1269 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1288 := run code jumpTargets [] 1288 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1301 := run code jumpTargets [] 1301 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1305 := run code jumpTargets [] 1305 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1309 := run code jumpTargets [] 1309 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1416 := run code jumpTargets [] 1416 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1418 := run code jumpTargets [] 1418 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1420 := run code jumpTargets [] 1420 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1534 := run code jumpTargets [] 1534 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1536 := run code jumpTargets [] 1536 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1538 := run code jumpTargets [] 1538 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1557 := run code jumpTargets [] 1557 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1559 := run code jumpTargets [] 1559 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1665 := run code jumpTargets [] 1665 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1669 := run code jumpTargets [] 1669 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1674 := run code jumpTargets [] 1674 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1679 := run code jumpTargets [] 1679 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1694 := run code jumpTargets [] 1694 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1697 := run code jumpTargets [] 1697 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1758 := run code jumpTargets [] 1758 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop1768 := run code jumpTargets [] 1768 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop2328 := run code jumpTargets [] 2328 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3762 := run code jumpTargets [] 3762 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3765 := run code jumpTargets [] 3765 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3767 := run code jumpTargets [] 3767 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3810 := run code jumpTargets [] 3810 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3812 := run code jumpTargets [] 3812 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3814 := run code jumpTargets [] 3814 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3816 := run code jumpTargets [] 3816 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3818 := run code jumpTargets [] 3818 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3897 := run code jumpTargets [] 3897 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3900 := run code jumpTargets [] 3900 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop3968 := run code jumpTargets [] 3968 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4091 := run code jumpTargets [] 4091 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4098 := run code jumpTargets [] 4098 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4167 := run code jumpTargets [] 4167 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4192 := run code jumpTargets [] 4192 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4205 := run code jumpTargets [] 4205 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4226 := run code jumpTargets [] 4226 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4255 := run code jumpTargets [] 4255 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4317 := run code jumpTargets [] 4317 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4482 := run code jumpTargets [] 4482 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4489 := run code jumpTargets [] 4489 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4552 := run code jumpTargets [] 4552 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4557 := run code jumpTargets [] 4557 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4672 := run code jumpTargets [] 4672 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4747 := run code jumpTargets [] 4747 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4749 := run code jumpTargets [] 4749 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop4751 := run code jumpTargets [] 4751 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5348 := run code jumpTargets [] 5348 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5355 := run code jumpTargets [] 5355 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5357 := run code jumpTargets [] 5357 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5363 := run code jumpTargets [] 5363 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5375 := run code jumpTargets [] 5375 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5380 := run code jumpTargets [] 5380 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5387 := run code jumpTargets [] 5387 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5395 := run code jumpTargets [] 5395 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5403 := run code jumpTargets [] 5403 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5409 := run code jumpTargets [] 5409 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5415 := run code jumpTargets [] 5415 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5423 := run code jumpTargets [] 5423 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5430 := run code jumpTargets [] 5430 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5981 := run code jumpTargets [] 5981 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5988 := run code jumpTargets [] 5988 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5993 := run code jumpTargets [] 5993 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop5998 := run code jumpTargets [] 5998 (init [fsz + 72] [(.rsp, .ptr 0 8)])
sym_walk wStop6003 := run code jumpTargets [] 6003 (init [fsz + 72] [(.rsp, .ptr 0 8)])

end

public section

variable [Host] {k : Nat}

/-- **A panic block's walk from the frame**: from a state at `d` whose `n` bytes from `b` are data memory, RSP
`b + 8`, a walk from RSP 8 into an `n`-byte region whose leaves all call stop entries returning to `d'` reaches a
stop. -/
theorem stop_frame {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {n d d' : Nat}
    {lv : List Leaf} (hw : run code jt [] d (init [n] [(.rsp, .ptr 0 8)]) = some lv)
    (key : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d')
    {st : MachineState} {b : BitVec 64} (hpc : st.pc = Host.addrOf (k + d)) (hnw : NoWrap b n)
    (hmap : Mapped st.data.dmem b n) (hr : rspOf st.data = b + 8#64) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(b, n)] (fun _ => 0) (Host.addrOf (k + d')).toBitVec
  have hwf : env.WFRo := by
    refine ⟨fun r b' n' hr' => ?_, fun r b' n' hr' i hi => ?_, fun r r' b1 b2 n1 n2 _ hne h1 h2 => ?_⟩
    · match r, hr' with
      | 0, hr' =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hnw
    · match r, hr' with
      | 0, hr' =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact hmap i hi
    · match r, r', h1, h2 with
      | 0, 0, _, _ => exact absurd rfl hne
  refine walk_cases hp hw hwf (fun lf hlf => ?_) hpc ?_ fun lf hlf st' hh => ?_
  · obtain ⟨l, -, hs⟩ := key lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = b + BitVec.ofInt 64 8
    rw [hr]
    rfl
  · obtain ⟨l, hle, hs⟩ := key lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ ⟨l, hle, hok.1⟩

omit [Host] in
/-- A walk's one leaf calls a stop entry. -/
theorem stop_one {lf : Leaf} {l : Label} {d' : Nat} (hs : lf.stop = .call l d') (hl : l ∈ stopEntries) :
    ∀ x ∈ [lf], ∃ l ∈ stopEntries, x.stop = .call l d' := fun x hx => by
  rw [List.mem_singleton] at hx
  exact ⟨l, hl, hx ▸ hs⟩

/-- **A panic block**: from a state at one of `panics` with RSP 8 into `fsz + 72` bytes of data memory from `b`
that do not wrap, the run is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ panics) {st : MachineState} {b : BitVec 64}
    (hpc : st.pc = Host.addrOf (k + d)) (hnw : NoWrap b (fsz + 72)) (hmap : Mapped st.data.dmem b (fsz + 72))
    (hr : rspOf st.data = b + 8#64) :
    Eventually (step1 Host.exe) AtStop st := by
  simp only [panics, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_frame hp wStop28 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop861 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1244 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1265 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1267 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1269 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1288 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1301 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1305 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1309 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1416 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1418 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1420 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1534 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1536 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1538 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1557 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1559 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1665 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1669 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1674 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1679 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1694 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1697 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1758 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop1768 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop2328 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3762 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3765 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3767 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3810 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3812 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3814 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3816 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3818 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3897 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3900 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop3968 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4091 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4098 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4167 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4192 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4205 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4226 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4255 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4317 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4482 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4489 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4552 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4557 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4672 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4747 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4749 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop4751 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5348 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5355 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5357 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5363 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5375 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5380 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5387 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5395 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5403 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5409 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5415 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5423 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5430 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5981 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5988 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5993 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop5998 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr
  · exact stop_frame hp wStop6003 (stop_one rfl (by simp [stopEntries])) hpc hnw hmap hr

/-- **A leaf at a panic block**, RSP 8 into region 0 (the frame, `fsz + 72` bytes): the run is at a stop. -/
theorem stop_leaf (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz Out H A P g st)
    (h0 : A.rs[0]? = some (17, fsz + 72)) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hrsp : S.reg .rsp = some (.ptr 0 8)) {d : Nat} (hd : d ∈ panics) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hb : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, h0, Option.map_some]
  have hr : rspOf st'.data = g 17 + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb]
    rfl
  exact stop_site hp hd hpc (hA.wf.noWrap 0 _ _ hb)
    (fun i hi => hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ hb i hi)) hr

end

end ProverAsm.Bus.X64.Balance
