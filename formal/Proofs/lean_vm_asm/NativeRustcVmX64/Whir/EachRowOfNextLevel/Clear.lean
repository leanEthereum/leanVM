module

public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Entry

/-! Read the closure pointer before dereferencing it. The closure can overlap
its stack argument, so the dereference environment excludes argument bytes. -/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Vm.EachRowOfNextLevel
open NativeRustcVmX64.Bus.Gkr (at_pc)

set_option linter.concreteInstances false

public section

abbrev envNoArgs (m0 d : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64) :=
  EachRow.envE m0 d F 0 rest (fun _ ↦ 0) ret

variable [Host] {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {k : Nat}

theorem closure (hp : Placed code k) (c : Ctx a q rows m0) {d : MachineData}
    (fr : FR m0 8 d) (ls : Locals m0 d) (r15 : reg d .r15 = reg m0 .rdx) (hn : 0 < count m0)
    (vals : Acc m0 d (0, 1)) (cont : ∀ d', Inv rows m0 0 d' (0, 1) →
      Eventually (step1 Host.exe) (Done rows m0) ⟨d', Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows m0) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  have hArg : b2Arg.IsInfixAt code b2Offset :=
    (show b2Arg.IsInfixAt b2 0 from ⟨b2Rest, (List.take_append_drop 1 b2).symm⟩).trans b2_in_code (by native_decide)
  have hRest : b2Rest.IsInfixAt code (b2Offset + 1) :=
    (show b2Rest.IsInfixAt b2 1 from ⟨[], by simp [b2Rest]⟩).trans b2_in_code (by native_decide)
  have wf := read_frame c fr 0
  refine exec_then (infix_of hArg (by native_decide) hp) exit_b2Arg wf nofun
    (match_body fr 0) fun st hm pc ↦ ?_
  obtain ⟨_, mem, k15, ax⟩ := ok_b2Arg
  have fr' := fr.ofBlock wf hm mem (by decide : (after b2Arg bodyS).reg .rsp = some (.ptr 0 8))
  have hd : st.data.dmem = d.dmem := hm.dmem_eq wf mem
  have hax : reg st.data .rax = stackArg m0 0 := (rv hm ax).trans (argLoad c fr)
  have hr15 := (keep_reg hm k15 (by simp)).trans r15
  let clos := stackArg m0 0
  let env := envNoArgs m0 st.data [(clos, 24)] 0
  have wf' : env.WF := EachRow.envE_wf c.geo (Nat.zero_le _) fr'.kept
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst p
      exact ⟨fun i hi ↦ fr'.kept _ (c.clos.1.1 i hi), c.clos.1.2⟩)
    (List.pairwise_pair.mpr (c.geo.apart0 c.clos.2))
  have hm' : Match env closureS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨fr'.match_rsp, known_ptr rfl hax, trivial⟩ trivial trivial trivial
  refine exec_at (infix_of hRest (by native_decide) hp) exit_b2Rest wf' nofun
    (pc.trans (by rw [Nat.add_assoc]; rfl)) hm' fun st1 hm1 pc1 ↦ ?_
  obtain ⟨mid, ws, rbp, r14, r15', r13, r12, wl, wn⟩ := ok_b2
  obtain ⟨fr1, hs⟩ := stepLocal c fr' wf' hm1 mid (lo := 40) (hi := 56) (by native_decide) (by native_decide)
    (fun w hmem ↦ by obtain ⟨i, hi, hh⟩ := ws w hmem; exact ⟨i, by simp_all, hh⟩)
  have ld (i : Nat) (hi : i < 3) : (Sym.load 1 (8 * i) 8).eval env = rowEnv m0 i :=
    load_ofMachine (m := st.data) (rs := [(fb m0, F + 8), (clos, 24)]) (ret := 0)
      (r := 1) (b := clos) (o := 8 * i) rfl (ctxEnvWord c fr' (i := i) hi)
  have ld0 : (Sym.load 1 0 8).eval env = bat m0 := ld 0 (by native_decide)
  have ld1 : (Sym.load 1 8 8).eval env = pow m0 := ld 1 (by native_decide)
  have ld2 : (Sym.load 1 16 8).eval env = lam m0 := ld 2 (by native_decide)
  have hp15 : BinOp.apply .shl .W64 (reg st.data .r15) 3#64 = BitVec.ofNat 64 (8 * count m0) :=
    count_shift _ hr15
  have lam' := wordAt_write hm1 (r := 0) (o := 40) (b := fb m0) (sz := F + 8)
    (v := .load 1 16 8) rfl (by native_decide) wl
  rw [ld2] at lam'
  have n' := wordAt_write hm1 (r := 0) (o := 48) (b := fb m0) (sz := F + 8)
    (v := .bin .shl .W64 (.reg .r15) (.lit 3)) rfl (by native_decide) wn
  change NativeRustcVm.WordAt st1.data.dmem (loc m0 48) (UInt64.ofBitVec (BinOp.apply .shl .W64 (reg st.data .r15) 3#64)) at n'
  rw [hp15] at n'
  have l' : Locals m0 st1.data := keepLocals (fun ho he hb ↦
    EachRow.keep_frame c.geo (lo := 40) (hi := 56) (by native_decide) (by native_decide) hs (by omega)
      (.inr ⟨ho, by change _ ≤ 2240; omega⟩) (by rw [hd]; exact hb)) ls
  have v' : Acc m0 st.data (0, 1) := ⟨by rw [hd]; exact vals.batch, by rw [hd]; exact vals.power⟩
  have inv : Inv rows m0 0 st1.data (0, 1) :=
    ⟨fr1, ⟨l', lam', n'⟩,
      ⟨(rv hm1 r12).trans (EachRow.eval_ptr0 1664), (rv hm1 r15').trans hp15,
        (rv hm1 rbp).trans ld0, (rv hm1 r14).trans ld1, rv hm1 r13⟩,
      keep_acc c (by native_decide) (by native_decide) hs v', by rwa [qs_size], rfl⟩
  exact at_pc (pc1.trans (by rw [← Nat.add_assoc]; rfl)) (cont _ inv)

end
end NativeRustcVmX64.Whir.EachRowOfNextLevel
