module

public import Elf.X64.Sym.Sound
public import Elf.X64.Sym.Cfg.At2

open Kraken.X64 (Operation)

/-!
# One instruction as one machine step

`Eventually (step1 …)` hides how many steps a walk takes. A boundary right after an atomic access (the pool's
`AtomicAt`, then `step1` to the boundary) needs the access's own step: an instruction has a positive size
(`Kraken.Layout.instrSize_pos`), so its address holds it and one `step1` runs it (`step1_of_interp`).
`stepOp_step1`: an instruction the symbolic executor steps (`stepOp_ok`) is one `step1` to a state its
result describes; `At2.step1_op`: from a cut, the instruction at the cut.
-/

namespace NativeRustcX64.Sym

public section

section
variable [Host]

omit [Host] in
/-- `Effects.All` is monotone in its postcondition. -/
theorem all_mono {p q : MachineState → Prop} (h : ∀ s, p s → q s) {e : Effects} : e.All p → e.All q := by
  induction e with
  | done a => exact h a
  | undefined _ ih => exact fun hp v => ih v (hp v)
  | require_read_access _ _ ih => exact ih ()
  | require_write_access _ _ ih => exact ih ()
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact id

/-- A step's postcondition weakens. -/
theorem step1_mono {s : MachineState} {p q : MachineState → Prop} (hs : step1 Host.exe s p)
    (h : ∀ s, p s → q s) : step1 Host.exe s q :=
  all_mono h hs

/-- An instruction has a positive size. -/
theorem instr_size_pos {k : Nat} {i : Instr} (hd : Host.prog[k]? = some (.instr i)) : 0 < Host.layout.size k := by
  simp only [Kraken.Layout.size, hd]
  exact Host.layout.instrSize_pos k

/-- **An instruction of the program, run from its address, is one machine step** to what its semantics
leads to. -/
theorem step1_of_interp {k : Nat} {i : Instr} {p : Program}
    (hdp : (.instr i :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (Directive.interp (.instr i) s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (instr_size_pos hd)).symm⟩
  unfold step1 Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))]
  rw [hsucc, hsize] at h
  simp only [Directives.interp, hsize]
  exact h

/-- **An instruction the symbolic executor steps is one machine step** to a state its result describes. -/
theorem stepOp_step1 {env : Env} {w : Width} {op : Operation w} {p : Program} {k : Nat}
    (hdp : (.instr (.regular .W64 w op) :: p).IsInfixAt Host.prog k) {S S' : SState} {x : Exit}
    {m : MachineData} (hwf : env.WFRo) (hm : Match env S m) (h : stepOp op S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + 1)).toBitVec) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st => Match env S' st.data ∧ PcOk env x (Host.addrOf (k + 1)) st) :=
  step1_of_interp hdp (stepOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ hwf hm h hret).all

end

end

end NativeRustcX64.Sym

namespace NativeRustcX64.Sym.Cfg

public section

section
variable [Host]

/-- **The instruction at a cut is one machine step**: at cut `A` of code placed at `k`, the instruction
`A.i` that the symbolic executor steps from `A.S` to `S'`, falling through, takes the machine in one step to
a state `S'` describes, at the next directive. -/
theorem At2.step1_op {code : List Directive} {k : Nat} (hp : Placed code k) {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {w : Width} {op : Operation w}
    (hi : code[A.i]? = some (.instr (.regular .W64 w op))) {S' : SState} (hs : stepOp op A.S = some (S', .fall)) :
    step1 Host.exe st (fun st' => Match (A.envAt k g st.data) S' st'.data ∧ st'.pc = Host.addrOf (k + A.i + 1)) := by
  have hdp : [Kraken.Directive.instr (.regular .W64 w op)].IsInfixAt Host.prog (k + A.i) :=
    List.isInfixAt_iff_getElem?.mpr fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      exact hp.1.getElem?_of hi rfl
  obtain ⟨d, pc⟩ := st
  have hpc : pc = Host.addrOf (k + A.i) := hA.pc
  subst hpc
  exact stepOp_step1 hdp hA.wf hA.m hs nofun

/-- The symbolic state after directive `i` of `code` from `S`: an instruction the symbolic executor steps,
falling through. -/
@[expose] def stepAt (code : List Directive) (i : Nat) (S : SState) : Option SState :=
  match code[i]? with
  | some (.instr (.regular .W64 _ op)) =>
    match stepOp op S with
    | some (S', .fall) => some S'
    | _ => none
  | _ => none

/-- **The instruction at a cut is one machine step** (`At2.step1_op`), the step computed (`stepAt`). -/
theorem At2.step1_at {code : List Directive} {k : Nat} (hp : Placed code k) {m0 : MachineData} {fsz : Nat}
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz Out H A P g st rel) {S' : SState} (hs : stepAt code A.i A.S = some S') :
    step1 Host.exe st (fun st' => Match (A.envAt k g st.data) S' st'.data ∧ st'.pc = Host.addrOf (k + A.i + 1)) := by
  unfold stepAt at hs
  split at hs
  · rename_i op hi
    split at hs
    · cases hs
      rename_i h
      exact hA.step1_op hp hi h
    · cases hs
  · cases hs

end

end

end NativeRustcX64.Sym.Cfg
