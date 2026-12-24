module

public import Elf.X64.Sym.Sound.Data
public import Elf.X64.Sym.Sound.Shift
public import Elf.X64.Sym.Sound.Control
public import Elf.X64.Sym.Sound.Carry
public import Elf.X64.Sym.Sound.Bit
public import Elf.X64.Sym.Sound.Bmi
public import Elf.X64.Sym.Sound.Atomic
public import Elf.X64.Sym.Sound.VecOps

open Kraken.X64 (Operation)

/-!
# The symbolic executor is sound

`Sym.exec_sound`: where the symbolic executor runs a block `ds` placed at directive `k` of the
program from a symbolic state `S` to `S'` with exit `x`, the machine, from any state `S`
describes at the block's address, inevitably reaches a state `S'` describes, at the pc `x` says
(`PcOk`, with the address after the block for a fall-through or an untaken branch), scalar and
vector instructions alike (`stepOp_ok`, `stepAvx_ok`). A block that
ends in a call pushes the environment's return address `env.ret`, which must be the address after
the block. `Sym.exec_soundE`: each step reads only bytes of `env`'s regions and writes only bytes of
its writable regions (`step1Env`). `Sym.match_init`: the initial symbolic state of a machine state
describes it.
-/

namespace NativeRustcX64.Sym

public section

/-- Every instruction is sound. -/
theorem stepOp_ok [Kraken.Labels] {env : Env} {w : Width} (op : Operation w) : OpOk env op := by
  cases op with
  | mov dst src => exact ok_mov dst src
  | movzx dst src => exact ok_movzx dst src
  | movsx dst src => exact ok_movsx dst src
  | push src => exact ok_push src
  | pop dst => exact ok_pop dst
  | setcc cc dst => exact ok_setcc cc dst
  | cmovcc cc dst src => exact ok_cmovcc cc dst src
  | lea dst a => exact ok_lea dst a
  | add dst src => exact ok_add dst src
  | sub dst src => exact ok_sub dst src
  | and dst src => exact ok_and dst src
  | or dst src => exact ok_or dst src
  | xor dst src => exact ok_xor dst src
  | cmp a b => exact ok_cmp a b
  | test a b => exact ok_test a b
  | inc dst => exact ok_inc dst
  | dec dst => exact ok_dec dst
  | neg dst => exact ok_neg dst
  | not dst => exact ok_not dst
  | imul dst src1 src2 => exact ok_imul dst src1 src2
  | mul src => exact ok_mul src
  | adc dst src => exact ok_adc dst src
  | sbb dst src => exact ok_sbb dst src
  | shl dst c => exact ok_shl dst c
  | shr dst c => exact ok_shr dst c
  | sar dst c => exact ok_sar dst c
  | rol dst c => exact ok_rol dst c
  | ror dst c => exact ok_ror dst c
  | shld dst src c => exact ok_shld dst src c
  | shrd dst src c => exact ok_shrd dst src c
  | bswap dst => exact ok_bswap dst
  | shlx dst src cnt => exact ok_shlx dst src cnt
  | shrx dst src cnt => exact ok_shrx dst src cnt
  | sarx dst src cnt => exact ok_sarx dst src cnt
  | rorx dst src imm => exact ok_rorx dst src imm
  | andn dst src1 src2 => exact ok_andn dst src1 src2
  | bzhi dst src index => exact ok_bzhi dst src index
  | pdep dst src mask => exact ok_pdep dst src mask
  | pext dst src mask => exact ok_pext dst src mask
  | mulx hi lo src => exact ok_mulx hi lo src
  | popcnt dst src => exact ok_popcnt dst src
  | lzcnt dst src => exact ok_lzcnt dst src
  | tzcnt dst src => exact ok_tzcnt dst src
  | bsr dst src => exact ok_bsr dst src
  | blsr dst src => exact ok_blsr dst src
  | bt base offset =>
    cases base with
    | reg base => exact ok_bt base offset
    | mem _ => intro _ _ _ _ _ _ _ h; cases h
  | bts base offset =>
    cases base with
    | reg base => exact ok_bts base offset
    | mem _ => intro _ _ _ _ _ _ _ h; cases h
  | jcc cc l => exact ok_jcc cc l
  | jmp t => exact ok_jmp t
  | call t => exact ok_call t
  | ret => exact ok_ret
  | nop => exact ok_nop
  | fence k => exact ok_fence k
  | pause => exact ok_pause
  | xchg dst src =>
    cases dst with
    | reg _ => intro _ _ _ _ _ _ _ h; cases h
    | mem a => exact ok_xchgMem a src
  | lock op a =>
    cases op with
    | inc => exact ok_lockInc a
    | dec => exact ok_lockDec a
    | xadd src => exact ok_lockXadd src a
    | cmpxchg src => exact ok_lockCmpxchg src a
  | _ => intro _ _ _ _ _ _ _ h; cases h

section
variable [Host] {env : Env}

/-- One directive of the program, run from its address, as `Host.eventually_of_interp`: the machine
inevitably reaches what the directive's semantics leads to, its accesses in `env`'s regions. -/
theorem Host.eventually_of_interpE {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllEnv env post) :
    Eventually (step1Env env Host.exe) post ⟨s, Host.addrOf k⟩ := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size k with
  | 0 =>
    apply Eventually.done
    have haddr : Host.addrOf (k + 1) = Host.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.AllAcc] using h
  | _ + 1 =>
    refine .step _ post ?_ fun _ => .done _
    unfold step1Env step1Acc Executable.step
    dsimp only
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

/-- One directive of a block: a label falls through, an instruction is sound, its accesses in
`env`'s regions. -/
theorem stepD_okE {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1Env env Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf k.succ) st) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interpE hdp
  cases d with
  | label l =>
    cases h
    exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 => exact stepOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h hret
      | _ => cases h
    | avx aw w op =>
      cases aw with
      | W64 => exact stepAvx_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h
      | _ => cases h
  | byteArray _ | word _ _ | nop _ | nops _ => cases h
  | align a pad =>
    obtain ⟨b, rfl⟩ : ∃ b, pad = some b := by
      cases pad with
      | none => cases h
      | some b => exact ⟨b, rfl⟩
    by_cases hb : b = 0x90
    · subst hb
      cases h
      simp only [Directive.interp]
      split
      · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
      · split
        · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
        · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
    · simp [stepD, hb] at h

/-- One directive of a block: a label falls through, an instruction is sound. -/
theorem stepD_ok_ro {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf k.succ) st) ⟨m, Host.addrOf k⟩ :=
  (stepD_okE hdp hwf hm h hret).step1

theorem stepD_ok {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WF) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf k.succ) st) ⟨m, Host.addrOf k⟩ :=
  stepD_ok_ro hdp hwf.toWFRo hm h hret

/-- **A call through a symbolic target** (`stepCallVal`): the machine reaches the value's address
with the return address `Host.addrOf k.succ` at RSP, in a state `S'` describes. -/
theorem stepCallVal_okE {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCallVal d S = some (S', v)) (hret : env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1Env env Host.exe) (fun st => Match env S' st.data ∧
      st.pc = Int64.ofBitVec (v.eval env) ∧ retOf st.data = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interpE hdp
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | call t => exact ok_callVal (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h hret
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

theorem stepCallVal_ok {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S S' : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCallVal d S = some (S', v)) (hret : env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧
      st.pc = Int64.ofBitVec (v.eval env) ∧ retOf st.data = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ :=
  (stepCallVal_okE hdp hwf hm h hret).step1

/-- **A jump through a symbolic target** (`stepJmpVal`): the machine reaches the value's address. -/
theorem stepJmpVal_okE {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepJmpVal d S = some v) :
    Eventually (step1Env env Host.exe) (fun st => Match env S st.data ∧
      st.pc = Int64.ofBitVec (v.eval env)) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interpE hdp
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | jmp t => exact ok_jmpVal (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

theorem stepJmpVal_ok {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepJmpVal d S = some v) :
    Eventually (step1 Host.exe) (fun st => Match env S st.data ∧
      st.pc = Int64.ofBitVec (v.eval env)) ⟨m, Host.addrOf k⟩ :=
  (stepJmpVal_okE hdp hwf hm h).step1

/-- **A `lock cmpxchg` that may fail** (`stepCmpxchg`): the machine reaches the next directive in the state
where RAX is the word, with the store (`c` true), or in the other (`c` false). -/
theorem stepCmpxchg_okE {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S St Sf : SState} {c : SBool} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCmpxchg d S = some (St, Sf, c)) :
    Eventually (step1Env env Host.exe) (fun st =>
      ((Match env St st.data ∧ c.eval env = true) ∨ (Match env Sf st.data ∧ c.eval env = false)) ∧
        st.pc = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interpE hdp
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | lock o a =>
          cases o with
          | cmpxchg src => exact ok_lockCmpxchgFork (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

theorem stepCmpxchg_ok {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    {S St Sf : SState} {c : SBool} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCmpxchg d S = some (St, Sf, c)) :
    Eventually (step1 Host.exe) (fun st =>
      ((Match env St st.data ∧ c.eval env = true) ∨ (Match env Sf st.data ∧ c.eval env = false)) ∧
        st.pc = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ :=
  (stepCmpxchg_okE hdp hwf hm h).step1

/-- **The symbolic executor is sound** under `Env.WFRo`, its accesses in `env`'s regions: a read of
bytes of a region, a write of bytes of a writable region. -/
theorem exec_soundE {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m) :
    Eventually (step1Env env Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ := by
  induction ds generalizing k S m with
  | nil =>
    cases hx
    exact Eventually.done _ ⟨hm, rfl⟩
  | cons d ds ih =>
    have hd' := hk.cons
    cases hd : stepD d S with
    | none => simp [exec, hd] at hx
    | some r =>
      obtain ⟨S₁, x₁⟩ := r
      cases x₁ with
      | fall =>
        simp only [exec, hd] at hx
        have hlen : k + 1 + ds.length = k + (d :: ds).length := by
          simp [Nat.add_assoc, Nat.add_comm 1]
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm₁, hpc⟩ => ?_
        obtain ⟨m₁, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        have := ih hd'.2 hx (by rw [hlen]; exact hret) hm₁
        rwa [hlen] at this
      | _ =>
        cases ds with
        | cons _ _ => simp [exec, hd] at hx
        | nil =>
          simp only [exec, hd, Option.some.injEq, Prod.mk.injEq] at hx
          obtain ⟨rfl, rfl⟩ := hx
          exact stepD_okE hk hwf hm hd hret

/-- **The symbolic executor is sound** under `Env.WFRo`. -/
theorem exec_sound_ro {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WFRo)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ :=
  (exec_soundE hk hx hwf hret hm).step1

/-- **The symbolic executor is sound.** Where it runs the block `ds`, placed at directive `k`
of the program, from `S` to `S'` with exit `x`, the machine inevitably goes from any state `S`
describes at the block's address to a state `S'` describes, at the pc `x` says; a block ending in
a call needs `env.ret` to be the address after it. -/
theorem exec_sound {ds : List Directive} {k : Nat} (hk : ds.IsInfixAt Host.prog k)
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    {m : MachineData} (hm : Match env S m) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + ds.length)) st) ⟨m, Host.addrOf k⟩ :=
  exec_sound_ro hk hx hwf.toWFRo hret hm

end

/-! ## The initial state -/

theorem allRegs_map_getElem? (f : Reg64 → Option Sym) (r : Reg64) :
    (allRegs.map f)[r.idx]? = some (f r) := by
  rw [List.getElem?_map, allRegs_idx]
  rfl

/-- The symbolic state `init` describes a machine state whose registers not in `known` are their
atoms, whose registers in `known` are their given values, whose flags are the environment's, whose
memory is the environment's, with regions of the sizes `regions` gives, where the bounds and
aliases hold. -/
theorem match_init [Kraken.Labels] {env : Env} {regions : List Nat} {known : List (Reg64 × Sym)}
    {labels : List (Label × Nat)} {bounds : List (Sym × Nat)} {aliases : List (Sym × Nat × Int)}
    {m : MachineData}
    (hregs : ∀ r, known.lookup r = none → m.regs.get64 r = env.regs r)
    (hknown : ∀ r v, known.lookup r = some v → m.regs.get64 r = v.eval env)
    (hflags : m.status = env.flags)
    (hregions : ∀ (r n : Nat), regions[r]? = some n →
      ∃ b : BitVec 64, env.regions[r]? = some (b, n))
    (hlabels : ∀ l r, labels.lookup l = some r → env.base r = (Kraken.Labels.label! l).toBitVec)
    (hbounds : ∀ x n, (x, n) ∈ bounds → (x.eval env).toNat < n)
    (haliases : ∀ x r o, aliases.lookup x = some (r, o) →
      x.eval env = env.base r + BitVec.ofInt 64 o)
    (hmem : m.dmem = env.mem0)
    (hro : env.roRegions = [] := by rfl) (hdf : m.df = env.df := by rfl) :
    Match env (init regions known labels bounds aliases) m where
  regs r v h := by
    unfold SState.reg init at h
    rw [allRegs_map_getElem?] at h
    cases hl : known.lookup r with
    | none =>
      rw [hl] at h
      cases h
      exact hregs r hl
    | some u =>
      rw [hl] at h
      cases h
      exact hknown r u hl
  flags := by
    refine ⟨fun b h => ?_, fun b h => ?_, fun b h => ?_, fun b h => ?_⟩ <;> cases h <;>
      rw [hflags] <;> rfl
  regions := hregions
  mem r b n _ i _ := by
    rw [hmem]
    rfl
  labels := hlabels
  bounds := hbounds
  aliases := haliases
  outside a _ := by rw [hmem]
  known := by intro w h; cases h
  roRegions := hro.symm
  vregs := by intro r ls h; cases h
  df := hdf

end

end NativeRustcX64.Sym
