module

public import Elf.Arm.ByteMachine.Match
public import Elf.Arm.Host

/-!
# The byte machine simulates the host

`Agrees code` says that the code memory `code` holds, at the address of each instruction of a
`Host`'s program, a word that decodes to an instruction with the semantics of that instruction.
Under it, whatever every run of the host reaches, every run of the byte machine over `code` reaches
(`run_of_eventually`).
-/

namespace NativeRustcArm.ByteMachine

open NativeRustc.Binary.Arm

/-- The code memory `code` agrees with the host's program: each instruction of the program is four
bytes in the layout, and at its address `code` holds a word that `decodeArmWord` decodes to an
instruction which the byte machine runs with the semantics the program's instruction has under the
host's labels. -/
public structure Agrees [Host] (code : CodeMem) : Prop where
  /-- Each instruction is four bytes in the layout. -/
  size : ∀ k i, Host.prog[k]? = some (.instr i) → Host.layout.size (.instr i) k = 4
  /-- The word at an instruction's address decodes to an instruction of the same semantics. -/
  instr : ∀ k i, Host.prog[k]? = some (.instr i) →
    ∃ w dec, fetch code (pcAddr (Host.addrOf k)) = some w ∧
      decodeArmWord (pcAddr (Host.addrOf k)) w = .ok dec ∧
      ∀ s next jmp, Instr.interp i s ⟨Host.addrOf k, Host.addrOf k + 4⟩ next jmp =
        @Instr.interp noLabels (relativize (pcAddr (Host.addrOf k)) dec) s
          ⟨Host.addrOf k, Host.addrOf k + 4⟩ next jmp

private theorem all_mono {p q : MachineState → Prop} (h : ∀ m, p m → q m) :
    ∀ e : Effects, e.All p → e.All q := by
  intro e
  induction e with
  | done a => exact h a
  | unimplemented msg => exact id
  | unaligned_sp sp => exact id
  | nonmem_load dmem addr w ret => exact id
  | nonmem_store dmem addr v ret => exact id
  | undefined ret ih => exact fun hp v => ih v (hp v)
  | require_read_access addr w ok ih => exact ih ()
  | require_write_access addr w ok ih => exact ih ()
  | require_exec_access p ok ih => exact ih ()

private theorem of_mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {x : α}
    (h : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · cases h

section
variable [Host]

/-- A directive that the host runs at an address is a directive of the program at that address. -/
private theorem mem_directivesAtAddress {a : Int64} {c : Kraken.Sized Directive}
    (h : c ∈ Host.exe.directivesAtAddress a) :
    ∃ k, Host.exe.program[k]? = some c ∧ Host.addrOf k = a := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  have hax : x.addr = a := by simpa using of_mem_takeWhile hx
  have hmem : x ∈ Host.exe.withAddresses := (List.dropWhile_sublist _).subset
    ((List.takeWhile_sublist _).subset hx)
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hmem
  rw [Kraken.Executable.getElem?_withAddresses_eq] at hk
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
  exact ⟨k, hc, hax⟩

/-- Directives of size zero do nothing. -/
private theorem interp_zero_prefix (pre rest : List (Kraken.Sized Directive))
    (hz : ∀ c ∈ pre, c.size = 0) (hmem : ∀ c ∈ pre, c ∈ Host.exe.program)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects) :
    Directives.interp (pre ++ rest) s pc ret = Directives.interp rest s pc ret := by
  induction pre with
  | nil => rfl
  | cons c pre ih =>
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? m ▸ hm)
    have hz0 : Host.layout.size d' m = 0 := hz _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hz0]
    exact ih (fun c' hc' => hz c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- What the host runs at an address: nothing but directives of size zero, or such directives and
then the one directive of positive size at that address. -/
private theorem directivesAtAddress_cases (a : Int64) :
    (∀ c ∈ Host.exe.directivesAtAddress a, c.size = 0) ∨
    ∃ k c pre, Host.exe.program[k]? = some c ∧ 0 < c.size ∧ Host.addrOf k = a ∧
      Host.exe.directivesAtAddress a = pre ++ [c] ∧ ∀ c ∈ pre, c.size = 0 := by
  by_cases hex : ∃ c ∈ Host.exe.directivesAtAddress a, 0 < c.size
  · refine .inr ?_
    obtain ⟨c, hc, hsz⟩ := hex
    obtain ⟨k, hk, rfl⟩ := mem_directivesAtAddress hc
    obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hk hsz
    exact ⟨k, c, pre, hk, hsz, rfl, hat, hpre⟩
  · exact .inl fun c hc => Nat.eq_zero_of_not_pos fun hpos => hex ⟨c, hc, hpos⟩

/-- **The byte machine simulates the host.** If the code memory agrees with the host's program,
then whatever every run of the host from `s` reaches, every run of the byte machine from `s` over
that code memory reaches, with the code memory unchanged. -/
public theorem run_of_eventually {code : CodeMem} (hag : Agrees code) {post : @Post MachineState}
    {s : MachineState} (h : Eventually (_root_.step1 Host.exe) post s) :
    Run (fun b => b.code = code ∧ post b.cpu) ⟨code, s⟩ := by
  induction h with
  | done s hp => exact .done _ ⟨rfl, hp⟩
  | step s mid hstep _ ih =>
    unfold _root_.step1 Executable.step at hstep
    change (Directives.interp (Host.exe.directivesAtAddress s.pc) s.data s.pc _).All mid at hstep
    rcases directivesAtAddress_cases s.pc with hz | ⟨k, c, pre, hk, hpos, hpc, hat, hpre⟩
    · have := interp_zero_prefix (Host.exe.directivesAtAddress s.pc) [] hz
        (fun c hc => Kraken.Executable.mem_of_mem_directivesAtAddress hc) s.data s.pc
        (fun pc s => .done ⟨s, pc⟩)
      rw [List.append_nil] at this
      rw [this] at hstep
      exact ih s hstep
    · rw [hat, interp_zero_prefix pre [c] hpre (fun c' hc' =>
        Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc'))] at hstep
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hk)
      cases d with
      | instr i =>
        obtain ⟨w, dec, hw, hdec, hsem⟩ := hag.instr k i hd
        have hsz := hag.size k i hd
        refine .step _ (fun b => b.code = code ∧ mid b.cpu) ?_ fun b hb => ?_
        · rw [hsz] at hstep
          rw [← hpc] at hstep
          simp only [Directives.interp, Directive.interp, Int64.reduceOfNat, hsem] at hstep
          unfold step1 step
          simp only [← hpc, hw, hdec]
          exact all_mono (fun m hm => ⟨trivial, hm⟩) _ hstep
        · obtain ⟨code', cpu⟩ := b
          obtain ⟨rfl, hm⟩ := hb
          exact ih cpu hm
      | label l => exact absurd hpos (Nat.lt_irrefl 0)
      | byteArray bs =>
        have hne : bs.isEmpty = false := by
          have : 0 < bs.size := hpos
          simp only [ByteArray.isEmpty]
          cases hs : bs.size with
          | zero => omega
          | succ n => rfl
        simp only [Directives.interp, Directive.interp, hne] at hstep
        exact hstep.elim
      | word n c =>
        cases n with
        | zero => exact absurd hpos (Nat.lt_irrefl 0)
        | succ n => exact hstep.elim

end

end NativeRustcArm.ByteMachine
