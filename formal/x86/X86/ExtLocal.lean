module

public import X86.Basic

/-!
# External contracts away from the code a proof runs

`stepX` takes an external contract's step wherever `XHost0.ext` has one. Kraken's step is the machine's at `a` when
no contract at `a` replaces a step Kraken has there (`ExtOk a`, `XHost.ext_trap` at one address, `stepX_of_step1L`).
`ExtOkAt k`: `ExtOk` at directive `k`'s address if `k` takes a step (positive size). The symbolic executor's soundness
asks it for the directives it runs (`eventually_of_interpL`), so its theorems hold in every `XHost0` that has it there:
an `XHost` everywhere (`ExtOkAt.of_trap`).

`XHostV`, the view host: a host whose `ext` may take one function's place, `exemptL`'s (`dispatch`). Every directive
has `ExtOkAt` but a push right after the label `exemptL`, `dispatch`'s first instruction. A host of traps is one
(`XHostV.ofTrap`); a view host that is also one (`TrapHost`, a host of traps) runs `exemptL`'s code. A directive
other than a push has it (`ExtOkAt.of_instr`), and so does every directive of a
function whose code starts with a label and holds no `exemptL` (`noExempt`, `ExtOkAt.of_code`).
-/

namespace X86

@[expose] public section

section
variable [XHost0]

/-- No external contract at `a` replaces a step Kraken's machine has there. -/
def ExtOk (a : Int64) : Prop :=
  ∀ c, XHost0.ext a = some c → ∀ m post, ¬ step1 Host.exe ⟨m, a⟩ post

/-- `ExtOk` at directive `k`'s address, if `k` takes a step. -/
def ExtOkAt (k : Nat) : Prop :=
  ∀ d, Host.prog[k]? = some d → 0 < Host.layout.size d k → ExtOk (Host.addrOf k)

theorem ExtOk.of_none {a : Int64} (h : XHost0.ext a = none) : ExtOk a := fun c hc ↦ by rw [h] at hc; cases hc

/-- **Kraken's step is the machine's** where no contract replaces it. -/
theorem stepX_of_step1L {s : MachineState} {post : MachineState → Prop} (hx : ExtOk s.pc)
    (h : step1 Host.exe s post) : stepX s post := by
  unfold stepX
  cases hc : XHost0.ext s.pc with
  | some c => exact absurd h (hx c hc s.data post)
  | none => exact h

end

theorem ExtOk.of_trap [XHost] (a : Int64) : ExtOk a := XHost.ext_trap a

theorem ExtOkAt.of_trap [XHost] (k : Nat) : ExtOkAt k := fun _ _ _ ↦ ExtOk.of_trap _

/-- **A host of traps**, as a fact of an `XHost0`: no contract replaces a step Kraken has anywhere (`XHost.ext_trap`).
A theorem of a view host that runs `exemptL`'s own code takes it. -/
class TrapHost [XHost0] : Prop where
  ext_ok : ∀ a, ExtOk a

instance TrapHost.ofTrap [XHost] : TrapHost := ⟨ExtOk.of_trap⟩

theorem ExtOkAt.of_trapH [XHost0] [TrapHost] (k : Nat) : ExtOkAt k := fun _ _ _ ↦ TrapHost.ext_ok _

/-- **A run of Kraken's machine is a run of the machine**, in a host of traps (`Eventually.lift`). -/
theorem Eventually.liftT [XHost0] [TrapHost] {p : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) p s) : Eventually stepX p s := by
  induction h with
  | done s h => exact .done s h
  | step s mid hs _ ih => exact .step s mid (stepX_of_step1L (TrapHost.ext_ok _) hs) ih

/-- `Host.eventually_of_interp`, its run's shape: one directive takes no step (size zero) or one step. -/
theorem step_of_interp [Host] {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    post ⟨s, Host.addrOf k⟩ ∨ (0 < Host.layout.size d k ∧ step1 Host.exe ⟨s, Host.addrOf k⟩ post) := by
  have hd : Host.exe.program[k]? = some {directive := d, size := Host.layout.size d k : Kraken.Sized Directive} := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  rw [Host.addrOf_succ hdp.cons.1] at h
  match hsize : Host.layout.size d k with
  | 0 =>
    left
    simpa [hsize, inert_of_size_zero hsize, Effects.All] using h
  | n + 1 =>
    refine Or.inr ⟨Nat.succ_pos n, ?_⟩
    obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hd <| by grind only
    have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc =>
      Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
    unfold step1 Executable.step
    change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) s (Host.addrOf k) _).All post
    rw [hat]
    clear hat
    induction pre with
    | nil => simpa [Directives.interp] using h
    | cons c pre ih =>
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
      obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? m ▸ hm)
      have hz0 : Host.layout.size d' m = 0 := hpre _ List.mem_cons_self
      simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
        inert_of_size_zero hz0]
      exact ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- **`eventually_of_interp`, locally**: one directive run by its semantics, no contract replacing its step. -/
theorem eventually_of_interpL [XHost0] {k : Nat} {d : Directive} {p : Program} (hx : ExtOkAt k)
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually stepX post ⟨s, Host.addrOf k⟩ := by
  rcases step_of_interp hdp h with h0 | ⟨hpos, h1⟩
  · exact .done _ h0
  · exact .step _ post (stepX_of_step1L (hx d hdp.cons.1 hpos) h1) fun st h ↦ .done st h

/-! ## The view host -/

/-- `dispatch`'s label (`X86.End.dispatchLabel`): the function whose entry `XHostV`'s contract may take. -/
def exemptL : Label := "_RNvCs6Asrera4wPK_15stable_parallel8dispatch"

/-- A push: `dispatch`'s first instruction is one. -/
def isPush : Directive → Bool
  | .instr (.regular _ _ (.push _)) => true
  | _ => false

/-- `code` starts with a label and holds no label `exemptL`. Irreducible: the elaborator never evaluates it when it
unfolds `Sym.run`; the kernel does, where a walk is checked. -/
@[irreducible] def noExempt (code : List Directive) : Bool :=
  (match code with | .label _ :: _ => true | _ => false) &&
    code.all fun d => match d with | .label l => l != exemptL | _ => true

/-- **A host whose external contracts take no step but at `exemptL`**: `ExtOkAt` at every directive but a push right
after the label `exemptL`. -/
class XHostV extends XHost0 where
  ext_ok : ∀ j d, prog[j]? = some d → (prog[j - 1]? = some (.label exemptL) → isPush d = false) →
    letI : Host := ⟨prog, layout, gotSlot, tpoff, addr_determines_offset⟩
    0 < Host.layout.size d j → ∀ c, ext (Host.addrOf j) = some c → ∀ m post,
      ¬ step1 Host.exe ⟨m, Host.addrOf j⟩ post

theorem XHostV.extOkAt [XHostV] {j : Nat}
    (h : ∀ d, Host.prog[j]? = some d → Host.prog[j - 1]? = some (.label exemptL) → isPush d = false) : ExtOkAt j :=
  fun d hd hpos ↦ XHostV.ext_ok j d hd (h d hd) hpos

/-- A host of traps is a view host. -/
instance XHostV.ofTrap [XHost] : XHostV where
  ext_ok _ _ _ _ _ c hc m post := XHost.ext_trap _ c hc m post

/-- **A directive other than a push has `ExtOkAt`** in a view host. -/
theorem ExtOkAt.of_instr [XHostV] {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    (hd : isPush d = false) : ExtOkAt k :=
  XHostV.extOkAt fun d' hd' _ ↦ by
    rw [hdp.cons.1] at hd'
    cases hd'
    exact hd

/-- **A function's directives have `ExtOkAt`** in a view host, its code starting with a label and holding no
`exemptL`. -/
theorem ExtOkAt.of_code [XHostV] {code : List Directive} {k : Nat} (hp : code.IsInfixAt Host.prog k)
    (hc : noExempt code = true) {i : Nat} (hi : i < code.length) : ExtOkAt (k + i) := by
  unfold noExempt at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨h0, hall⟩ := hc
  cases i with
  | zero =>
    intro d hd hpos
    rcases code with _ | ⟨c, rest⟩
    · simp at hi
    cases c with
    | label l =>
      rw [hp.getElem? (i := 0) rfl] at hd
      cases hd
      exact absurd hpos (Nat.lt_irrefl 0)
    | _ => simp at h0
  | succ i =>
    refine XHostV.extOkAt fun _ _ he ↦ False.elim ?_
    have hg : code[i]? = some code[i] := List.getElem?_eq_getElem (by omega)
    have hpi := hp.getElem? hg
    rw [show k + i = k + (i + 1) - 1 by omega, he] at hpi
    have := hall _ (List.getElem_mem (by omega : i < code.length))
    rw [← Option.some_inj.mp hpi] at this
    simp at this

end

end X86
