module

public import Bridge.Elf.X64.Returns
public import Elf.X64.Frame

/-!
# A contract that states the return, for x86-64

`Spec entry P Q` says that the machine reaches a state at the return address, with RSP 8 above its
value at entry, that `Q` accepts. It says nothing of the states before it, so it also holds of a
run that passes the return address with that RSP while the function is still running: RSP 8 above
its value at entry excludes a stop at the entry, not a stop at a later instruction that the code
reaches with that RSP, as after a `pop` of the return address. `SpecIn Fs entry P Q` states the return: when the return
address is outside the placed code of the functions `Fs` (`Inside`), every execution from `entry`
stays at directives of `Fs` until its first state outside them, and that state is at the return
address, with RSP 8 above its value at entry, and `Q` accepts it (`RunsUntilExit`). A program counter in a callee's code counts as
inside when `Fs` lists the callee. Without the premise on the return address the conclusion is
false (`not_runsUntilExit_of_inside`).

No function is proved again for it. A theorem that holds in every `Host` holds in the host whose
instructions outside `Fs` are data of the same size (`Host.confine`): the layout, the addresses,
the labels, the GOT slots and the placed functions of `Fs` are the same there (`Host.addrOf_confine`,
`Host.labels_confine`, `Placed.confine`), an address outside functions without data bytes is
outside them there (`not_inside_confineTo`), and Kraken's machine cannot execute data, so a run
there is a run of the program that never leaves `Fs` (`eventually_of_confine`). `SpecIn.of_spec` is that
argument for a contract, `RunsUntilExit.of_confine` for any run. Such a run frames over data
memory as `Eventually` does (`RunsUntilExit.frame_restrict`).
-/

namespace NativeRustcX64

@[expose] public section

variable [Host]

/-- **A function's contract that states the return**: from `entry`, in any state `m` that satisfies
`P` and whose return address is outside the code of `Fs`, every execution stays in the code of `Fs`
until it leaves it, and it leaves it at the return address, with RSP 8 above its value in `m`, in a
state `m'` with `Q m m'`. `Fs` is
the function's code and that of every function it runs. -/
def SpecIn (Fs : List (List Directive)) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → ¬ Inside Fs (retOf m) →
    RunsUntilExit Fs (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data)
      ⟨m, entry⟩

/-- The machine's step in the host `H`. -/
abbrev stepOf (H : Host) : MachineState → (MachineState → Prop) → Prop :=
  @step1 (@instLayoutOfHost H) (@instLabelsOfHost H) (@Host.exe H)

/-- The directives of the functions of `Fs`, by their index in the program. -/
def Host.codeOf (Fs : List (List Directive)) (i : Nat) : Prop :=
  ∃ F ∈ Fs, ∃ k, Placed F k ∧ k ≤ i ∧ i < k + F.length

/-- A directive of the confined program: an instruction that `keep` rejects becomes data of the
instruction's size, which the machine cannot execute. -/
def confineAt (keep : Nat → Prop) [DecidablePred keep] (layout : Layout) (i : Nat) :
    Directive → Directive
  | .instr ins => if keep i then .instr ins else .byteArray ⟨Array.replicate (layout.instrSize i) 0⟩
  | d => d

end

public section

/-- `F ∈ Fs` for a literal list `Fs` of codes that names `F`. -/
macro "mem_codes" : tactic => `(tactic| simp only [List.mem_cons, eq_self, true_or, or_true])

/-! ## Runs -/

/-- A run under a transition relation is a run under any relation that holds whenever it does. -/
theorem eventually_of_imp {σ : Type} {tr tr' : σ → (σ → Prop) → Prop} {post : σ → Prop} {s : σ}
    (h : Eventually tr post s) (himp : ∀ s p, tr s p → tr' s p) : Eventually tr' post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid ht _ ih => exact .step s mid (himp s mid ht) ih

/-- A run ends: some state satisfies its goal, when every step has a next state. -/
theorem exists_of_eventually {σ : Type} {tr : σ → (σ → Prop) → Prop} {post : σ → Prop} {s : σ}
    (h : Eventually tr post s) (hnext : ∀ s p, tr s p → ∃ s', p s') : ∃ s', post s' := by
  induction h with
  | done s hp => exact ⟨s, hp⟩
  | step s mid ht _ ih =>
    obtain ⟨s', hs'⟩ := hnext s mid ht
    exact ih s' hs'

theorem mem_takeWhile {α : Type} {p : α → Bool} {x : α} : ∀ {l : List α}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: l, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact mem_takeWhile h
    · simp at h

/-- What the machine can do next is not empty. -/
theorem Effects.exists_of_all {post : MachineState → Prop} :
    ∀ {e : Effects}, e.All post → ∃ s, post s
  | .done a, h => ⟨a, h⟩
  | @Effects.undefined α _ _, h => exists_of_all (h (NondetSupportingType.from_hash (α := α) 0))
  | .require_read_access _ ok, h => exists_of_all (e := ok ()) h
  | .require_write_access _ ok, h => exists_of_all (e := ok ()) h
  | .require_exec_access _ ok, h => exists_of_all (e := ok ()) h

section
variable [Host] {Fs : List (List Directive)}

/-- The directives of `Fs` are those of any list that holds its functions. -/
theorem Inside.mono {Fs' : List (List Directive)} (hsub : ∀ F ∈ Fs, F ∈ Fs') {pc : Int64}
    (h : Inside Fs pc) : Inside Fs' pc := by
  obtain ⟨F, hF, rest⟩ := h
  exact ⟨F, hsub F hF, rest⟩

/-- An address is outside `Fs` when no directive of a function of `Fs` is at it, wherever the
program holds the function. -/
theorem not_inside_iff {pc : Int64} : ¬ Inside Fs pc ↔
    ∀ F ∈ Fs, ∀ k, Placed F k → ∀ j < F.length, pc ≠ Host.addrOf (k + j) :=
  ⟨fun h F hF k hp j hj he => h ⟨F, hF, k, hp, j, hj, he⟩,
    fun h ⟨F, hF, k, hp, j, hj, he⟩ => h F hF k hp j hj he⟩

/-- The address after the program's last directive is outside every function that ends in an
instruction: a return address a statement's premise allows, in every program. -/
theorem not_inside_end (hFs : ∀ F ∈ Fs, ∃ i, F.getLast? = some (.instr i)) :
    ¬ Inside Fs (Host.addrOf Host.prog.length) := by
  refine not_inside_iff.mpr ?_
  intro F hF k ⟨⟨t, ht⟩, _⟩ j hj heq
  obtain ⟨i, hi⟩ := hFs F hF
  -- Equal addresses are equal offsets, and the last instruction of `F` has a positive size.
  have hsz : Host.exe.sizeBefore (k + j) = Host.exe.sizeBefore Host.prog.length :=
    Host.addr_determines_offset _ _ heq.symm
  have hlen : k + F.length ≤ Host.prog.length := by
    have := congrArg List.length ht
    simp only [List.length_drop, List.length_append] at this
    omega
  have hlast : Host.prog[k + (F.length - 1)]? = some (.instr i) := by
    have h : (Host.prog.drop k)[F.length - 1]? = some (.instr i) := by
      rw [← ht, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
      exact hi
    simpa [List.getElem?_drop] using h
  have hc := Host.exe_getElem? (k + (F.length - 1))
  rw [hlast] at hc
  have hs := Kraken.Executable.sizeBefore_succ (e := Host.exe) hc
  have hpos : 0 < Host.layout.size (.instr i) (k + (F.length - 1)) := Host.layout.instrSize_pos _
  have h1 := Kraken.Executable.sizeBefore_mono Host.exe (show k + j ≤ k + (F.length - 1) by omega)
  have h2 := Kraken.Executable.sizeBefore_mono Host.exe
    (show k + (F.length - 1) + 1 ≤ Host.prog.length by omega)
  dsimp only at hs
  omega

/-- A label of a placed function of `Fs` is inside `Fs`. -/
theorem Placed.inside_label {F : List Directive} {k : Nat} (h : Placed F k) (hF : F ∈ Fs) {j : Nat}
    {l : Label} (hj : F[j]? = some (.label l)) : Inside Fs (Labels.label l) :=
  ⟨F, hF, k, h, j, (List.getElem?_eq_some_iff.mp hj).1, h.label hj⟩

/-- A run that stays in `Fs` until it leaves it is a run of the machine. -/
theorem RunsUntilExit.eventually {post : MachineState → Prop} {s : MachineState}
    (h : RunsUntilExit Fs post s) : Eventually (step1 Host.exe) post s :=
  Eventually.mono (eventually_of_imp h fun _ _ hs => hs.2) fun _ hs => hs.2

/-- Weakening the goal of a run that stays in `Fs` until it leaves it. -/
theorem RunsUntilExit.mono {p q : MachineState → Prop} {s : MachineState}
    (h : RunsUntilExit Fs p s) (k : ∀ s', p s' → q s') : RunsUntilExit Fs q s :=
  eventually_weaken _ _ _ _ (fun s' hs => ⟨hs.1, k s' hs.2⟩) h

/-- **Data-memory framing of a run that stays in `Fs`**: a run from the memory restricted to
`areas` is a run from the whole memory, which keeps every byte outside the restricted one
(`Eventually.frame_restrict`, for `RunsUntilExit`). -/
theorem RunsUntilExit.frame_restrict {m : MachineData} {pc : Int64}
    {areas : List (BitVec 64 × Nat)} {Q : MachineState → Prop}
    (hev : RunsUntilExit Fs Q ⟨{ m with dmem := NativeRustc.restrictMemory m.dmem areas }, pc⟩) :
    RunsUntilExit Fs
      (fun st₂ => ∃ d₁',
        NativeRustc.MemFrame (NativeRustc.restrictMemory m.dmem areas) m.dmem d₁' st₂.data.dmem ∧
        Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
      ⟨m, pc⟩ := by
  have hgen : ∀ st : MachineState, RunsUntilExit Fs Q st → ∀ d₂' : DataMem,
      NativeRustc.MemFrame (NativeRustc.restrictMemory m.dmem areas) m.dmem st.data.dmem d₂' →
      RunsUntilExit Fs
        (fun st₂ => ∃ d₁',
          NativeRustc.MemFrame (NativeRustc.restrictMemory m.dmem areas) m.dmem d₁' st₂.data.dmem ∧
          Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
        ⟨{ st.data with dmem := d₂' }, st.pc⟩ := by
    intro st h
    induction h with
    | done s hq =>
      intro d₂' hf
      exact Eventually.done _ ⟨hq.1, s.data.dmem, hf, by simpa using hq.2⟩
    | step s mid hstep _ ih =>
      intro d₂' hf
      refine Eventually.step _ _ ⟨hstep.1, ?_⟩ (fun _ hnext => hnext)
      exact step1_frame_dmem hf hstep.2 (fun m₁ d₂'' pc' hf' hmid => ih ⟨m₁, pc'⟩ hmid d₂'' hf')
  have h := hgen _ hev m.dmem (NativeRustc.MemFrame.init (NativeRustc.restrictMemory_sub m.dmem areas))
  simpa using h

/-- The contract that states the return gives the contract that does not, for the states whose
return address is outside `Fs`. -/
theorem SpecIn.spec {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecIn Fs entry P Q) :
    Spec entry (fun m => P m ∧ ¬ Inside Fs (retOf m)) Q :=
  fun m hm => (h m hm.1 hm.2).eventually

/-- **The premise on the return address is needed**: no run stays in `Fs` until it leaves it at an
address inside `Fs`. -/
theorem not_runsUntilExit_of_inside {a : Int64} (ha : Inside Fs a) {post : MachineState → Prop}
    {s : MachineState} : ¬ RunsUntilExit Fs (fun st ↦ st.pc = a ∧ post st) s := by
  intro h
  obtain ⟨st, hout, hpc, -⟩ := exists_of_eventually h fun _ _ hs => Effects.exists_of_all hs.2
  exact hout (hpc ▸ ha)

end

/-! ## One step at an address -/

section
variable [Host]

/-- The step at the address of a directive that takes space is that directive's. -/
theorem Host.step1_addrOf {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d)
    (hpos : 0 < Host.layout.size d k) {post : MachineState → Prop} {s : MachineData} :
    step1 Host.exe ⟨s, Host.addrOf k⟩ post ↔
      (d.interp s ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.size d k)⟩
        (fun s' => .done ⟨s', Host.addrOf k + .ofNat (Host.layout.size d k)⟩)
        (fun a s' => .done ⟨s', a⟩)).All post := by
  have hd' : Host.exe.program[k]? =
      some {directive := d, size := Host.layout.size d k : Kraken.Sized Directive} := by
    rw [Host.exe_getElem?, hd]
    rfl
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hd' hpos
  have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc =>
    Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
  unfold step1 Executable.step
  change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) s (Host.addrOf k)
    _).All post ↔ _
  rw [hat]
  clear hat
  induction pre with
  | nil => simp [Directives.interp]
  | cons c pre ih =>
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? m ▸ hm)
    have hz0 : Host.layout.size d' m = 0 := hpre _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero,
      inert_of_size_zero hz0]
    exact ih (fun c' hc' => hpre c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc'))

/-- Directives of the program that take no space leave the machine where it is. -/
theorem Host.interp_of_size_zero {s : MachineData} {pc : Int64}
    {ret : Int64 → MachineData → Effects} :
    ∀ {ds : List (Kraken.Sized Directive)}, (∀ c ∈ ds, c ∈ Host.exe.program ∧ c.size = 0) →
      Directives.interp ds s pc ret = ret pc s
  | [], _ => rfl
  | c :: ds, h => by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp (h c List.mem_cons_self).1
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? m ▸ hm)
    have hz0 : Host.layout.size d' m = 0 := (h _ List.mem_cons_self).2
    simp only [hz0, Directives.interp, Int64.reduceOfNat, Int64.add_zero, inert_of_size_zero hz0]
    exact interp_of_size_zero fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

/-- An address is that of a directive that takes space, or the step there leaves the machine where
it is. -/
theorem Host.step1_cases (s : MachineData) (a : Int64) :
    (∃ k d, Host.prog[k]? = some d ∧ 0 < Host.layout.size d k ∧ Host.addrOf k = a) ∨
      ∀ post : MachineState → Prop, step1 Host.exe ⟨s, a⟩ post ↔ post ⟨s, a⟩ := by
  by_cases h : ∃ k d, Host.prog[k]? = some d ∧ 0 < Host.layout.size d k ∧ Host.addrOf k = a
  · exact .inl h
  refine .inr fun post => ?_
  unfold step1 Executable.step
  change (Directives.interp (Host.exe.directivesAtAddress a) s a _).All post ↔ _
  rw [Host.interp_of_size_zero]
  · rfl
  intro c hc
  refine ⟨Kraken.Executable.mem_of_mem_directivesAtAddress hc, ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hxa : x.addr = a := by simpa using mem_takeWhile hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp
    ((List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx))
  rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hi
  obtain ⟨c, hc', rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hc'
  exact Nat.eq_zero_of_not_pos fun hpos => h ⟨i, d, hd, hpos, hxa⟩

end

/-! ## The confined host -/

section
variable (keep : Nat → Prop) [DecidablePred keep]

theorem confineAt_of_keep {layout : Layout} {i : Nat} (h : keep i) (d : Directive) :
    confineAt keep layout i d = d := by
  cases d <;> simp [confineAt, h]

theorem size_confineAt (layout : Layout) (i : Nat) (d : Directive) :
    layout.size (confineAt keep layout i d) i = layout.size d i := by
  cases d with
  | instr ins =>
    by_cases h : keep i
    · rw [confineAt_of_keep keep h]
    · simp [confineAt, h, Kraken.Layout.size, ByteArray.size]
  | _ => rfl

theorem confineAt_eq_label {layout : Layout} {i : Nat} {d : Directive} {l : Label} :
    confineAt keep layout i d = .label l ↔ d = .label l := by
  cases d with
  | instr ins => by_cases h : keep i <;> simp [confineAt, h]
  | _ => rfl

theorem sizeBefore_confine (layout : Layout) (prog : Program) (n : Nat) :
    (layout.apply (prog.mapIdx (confineAt keep layout))).sizeBefore n =
      (layout.apply prog).sizeBefore n := by
  unfold Kraken.Executable.sizeBefore
  congr 1
  rw [List.map_take, List.map_take]
  congr 1
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, Layout.apply_getElem?, List.getElem?_mapIdx, Option.map_map]
  cases prog[i]? with
  | none => rfl
  | some d => simp [size_confineAt]

variable [H : Host]

/-- **The confined host**: the program with every instruction that `keep` rejects made data of the
instruction's size, in the same layout. -/
@[expose, implicit_reducible] def Host.confine : Host where
  prog := H.prog.mapIdx (confineAt keep H.layout)
  layout := H.layout
  gotSlot := H.gotSlot
  addr_determines_offset := by
    intro j k h
    unfold Kraken.Executable.addrOf at h
    rw [sizeBefore_confine, sizeBefore_confine] at h ⊢
    exact H.addr_determines_offset j k h

theorem Host.prog_confine_getElem? (i : Nat) :
    (Host.confine keep).prog[i]? = (H.prog[i]?).map (confineAt keep H.layout i) :=
  List.getElem?_mapIdx

/-- The confined host's addresses are the program's. -/
theorem Host.addrOf_confine (k : Nat) : @Host.addrOf (Host.confine keep) k = Host.addrOf k := by
  show (H.layout.apply (H.prog.mapIdx (confineAt keep H.layout))).addrOf k =
    (H.layout.apply H.prog).addrOf k
  unfold Kraken.Executable.addrOf
  rw [sizeBefore_confine]
  rfl

/-- The confined host's labels are the program's. -/
theorem Host.labels_confine :
    @instLabelsOfHost (Host.confine keep) = @instLabelsOfHost H := by
  show Executable.labels (@Host.exe (Host.confine keep)) H.gotSlot =
    Executable.labels Host.exe H.gotSlot
  unfold Executable.labels
  congr 1
  funext l
  congr 1
  have hmap : ∀ {e : Executable} (f : Kraken.Addressable Directive → Option Int64),
      e.withAddresses.findSome? f = (e.withAddresses.map f).findSome? id := fun f => by
    rw [List.findSome?_map]
    rfl
  rw [hmap, hmap]
  congr 1
  refine List.ext_getElem? fun i => ?_
  simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?,
    Host.prog_confine_getElem?, Option.map_map]
  have ha := Host.addrOf_confine keep i
  unfold Host.addrOf at ha
  cases H.prog[i]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Function.comp_apply, ha, confineAt_eq_label]

/-- A label's address in the confined host is its address in the program. -/
theorem Host.label_confine (l : Label) :
    @label (@instLabelsOfHost (Host.confine keep)) l = label l := by
  rw [Host.labels_confine]

/-- A label's first directive in the confined program is its first in the program. -/
theorem Host.findIdx?_confine (l : Label) :
    (Host.confine keep).prog.findIdx? (· = .label l) = H.prog.findIdx? (· = .label l) := by
  show (H.prog.mapIdx (confineAt keep H.layout)).findIdx? (· = .label l) = _
  refine Option.ext fun n => ?_
  rw [List.findIdx?_eq_some_iff_getElem, List.findIdx?_eq_some_iff_getElem]
  simp [confineAt_eq_label]

/-- A function whose directives `keep` accepts is placed in the confined host where it is in the
program. -/
theorem Placed.confine {F : List Directive} {k : Nat} (h : Placed F k)
    (hkeep : ∀ j < F.length, keep (k + j)) : @Placed (Host.confine keep) F k := by
  refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi => ?_, fun j hj => ?_⟩
  · rw [Host.prog_confine_getElem?, List.isInfixAt_iff_getElem?.mp h.1 i hi, Option.map_some,
      confineAt_of_keep keep (hkeep i hi)]
  · have hl := h.2 j hj
    generalize F[j] = d at hl ⊢
    cases d with
    | label l => exact (Host.findIdx?_confine keep l).trans hl
    | _ => trivial

/-- A function without data bytes that is placed in the confined host is placed there in the
program: the confined host holds data where the program holds an instruction. -/
theorem Placed.of_confine {F : List Directive} {k : Nat} (h : @Placed (Host.confine keep) F k)
    (hF : ∀ bs, .byteArray bs ∉ F) : Placed F k := by
  refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi => ?_, fun j hj => ?_⟩
  · have hi' := List.isInfixAt_iff_getElem?.mp h.1 i hi
    rw [Host.prog_confine_getElem?] at hi'
    obtain ⟨d, hd, hconf⟩ := Option.map_eq_some_iff.mp hi'
    rw [hd]
    cases d with
    | instr ins =>
      by_cases hk : keep (k + i)
      · rw [← hconf, confineAt_of_keep keep hk]
      · simp only [confineAt, hk, ite_false] at hconf
        exact absurd (hconf ▸ List.getElem_mem hi) (hF _)
    | _ => exact congrArg some hconf
  · have hl := h.2 j hj
    generalize F[j] = d at hl ⊢
    cases d with
    | label l => exact (Host.findIdx?_confine keep l).symm.trans hl
    | _ => trivial

/-- **A step of the confined host**: a step of the program from an instruction that `keep` accepts,
or no move at all. -/
theorem step1_of_confine {s : MachineState} {post : MachineState → Prop}
    (h : stepOf (Host.confine keep) s post) :
    ((∃ k ins, H.prog[k]? = some (.instr ins) ∧ keep k ∧ s.pc = Host.addrOf k) ∧
      step1 Host.exe s post) ∨ post s := by
  obtain ⟨m, pc⟩ := s
  rcases @Host.step1_cases (Host.confine keep) m pc with hat | hstay
  case inr => exact .inr ((hstay post).mp h)
  obtain ⟨k, d', hd', hpos, rfl⟩ := hat
  replace h := (@Host.step1_addrOf (Host.confine keep) k d' hd' hpos (post := post) (s := m)).mp h
  rw [Host.prog_confine_getElem?] at hd'
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp hd'
  have hsize : (Host.confine keep).layout.size (confineAt keep H.layout k d) k =
      H.layout.size d k := size_confineAt keep H.layout k d
  rw [hsize] at h hpos
  rw [Host.addrOf_confine] at h ⊢
  cases d with
  | instr ins =>
    by_cases hk : keep k
    · refine .inl ⟨⟨k, ins, hd, hk, rfl⟩, (Host.step1_addrOf hd hpos).mpr ?_⟩
      rw [confineAt_of_keep keep hk] at h
      rw [Host.labels_confine] at h
      exact h
    · simp [confineAt, hk, Directive.interp, ByteArray.isEmpty, ByteArray.size,
        Nat.ne_of_gt (H.layout.instrSize_pos k), Effects.All] at h
  | label l => exact absurd hpos (Nat.lt_irrefl 0)
  | byteArray bs =>
    have hne : bs.size ≠ 0 := Nat.ne_of_gt hpos
    simp [confineAt, Directive.interp, ByteArray.isEmpty, hne, Effects.All] at h
  | word n e =>
    cases n with
    | zero => exact absurd hpos (Nat.lt_irrefl 0)
    | succ n => simp [confineAt, Directive.interp, Effects.All] at h

/-- **A run of the confined host** is a run of the program whose every step is from an instruction
that `keep` accepts. -/
theorem eventually_of_confine {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (stepOf (Host.confine keep)) post s) :
    Eventually (fun s p => (∃ k ins, H.prog[k]? = some (.instr ins) ∧ keep k ∧
      s.pc = Host.addrOf k) ∧ step1 Host.exe s p) post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid ht _ ih =>
    rcases step1_of_confine keep ht with hs | hmid
    · exact .step s mid hs ih
    · exact ih s hmid

end

/-! ## The contract from a theorem of every host -/

section
variable [H : Host] (Fs : List (List Directive))

open Classical in
/-- The host whose instructions outside the functions of `Fs` are data. -/
@[expose, implicit_reducible] noncomputable def Host.confineTo : Host :=
  Host.confine (Host.codeOf Fs)

variable {Fs}

/-- A function of `Fs` is placed in the host confined to `Fs` where it is in the program. -/
theorem Placed.confineTo {F : List Directive} {k : Nat} (h : Placed F k) (hF : F ∈ Fs) :
    @Placed (Host.confineTo Fs) F k :=
  open Classical in
  h.confine _ fun j hj => ⟨F, hF, k, h, Nat.le_add_right k j, Nat.add_lt_add_left hj k⟩

/-- The labels of the host confined to `Fs` are the program's. -/
theorem Host.labels_confineTo : @instLabelsOfHost (Host.confineTo Fs) = @instLabelsOfHost H :=
  open Classical in Host.labels_confine _

/-- The addresses of the host confined to `Fs` are the program's. -/
theorem Host.addrOf_confineTo (k : Nat) : @Host.addrOf (Host.confineTo Fs) k = Host.addrOf k :=
  open Classical in Host.addrOf_confine _ k

/-- A label's address in the host confined to `Fs` is its address in the program. -/
theorem Host.label_confineTo (l : Label) :
    @label (@instLabelsOfHost (Host.confineTo Fs)) l = label l :=
  open Classical in Host.label_confine _ l

/-- An address outside functions without data bytes is outside them in the host confined to `Fs`:
a premise on the return address holds there when it holds in the program. -/
theorem not_inside_confineTo {Fs' : List (List Directive)} (hFs' : ∀ F ∈ Fs', ∀ bs, .byteArray bs ∉ F)
    {pc : Int64} (h : ¬ Inside Fs' pc) : ¬ @Inside (Host.confineTo Fs) Fs' pc := by
  classical
  rintro ⟨F, hF, k, hp, j, hj, hpc⟩
  exact h ⟨F, hF, k, hp.of_confine _ (hFs' F hF), j, hj, hpc.trans (Host.addrOf_confineTo (k + j))⟩

/-- **A run of the host confined to `Fs`** to states outside `Fs` stays in `Fs` until it leaves
it. -/
theorem RunsUntilExit.of_confine {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (stepOf (Host.confineTo Fs)) post s)
    (hout : ∀ st, post st → ¬ Inside Fs st.pc) : RunsUntilExit Fs post s := by
  classical
  refine eventually_weaken _ _ _ _ (fun st hst => ⟨hout st hst, hst⟩)
    (eventually_of_imp (tr' := stepIn Fs) (eventually_of_confine _ h) ?_)
  rintro st p ⟨⟨i, ins, -, ⟨F, hF, k, hp, hki, hik⟩, hpc⟩, hstep⟩
  exact ⟨⟨F, hF, k, hp, i - k, by omega, by rw [hpc, Nat.add_sub_cancel' hki]⟩, hstep⟩

/-- **The contract that states the return, from the contract in the confined host.** A contract
proved in every host holds in the host confined to `Fs`, where the functions of `Fs` are placed as
in the program (`Placed.confineTo`). -/
theorem SpecIn.of_spec {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : @Spec (Host.confineTo Fs) entry P Q) :
    SpecIn Fs entry P Q :=
  fun m hP hret => RunsUntilExit.of_confine (h m hP) fun _ hst => hst.1 ▸ hret

end

end

end NativeRustcX64
