module

public import Kraken.X64.WP
public import X86.Infix

/-!
# Contracts of rustc's x86-64 functions

The machine (`stepX`): Kraken's step, except at the entry of an external function (libc's, a
trap in the program), where it is one step of the function's contract (`XHost0.ext`, `extCall`):
CompCert's external calls. A call outside the contract's precondition is a fault, and so is a
call with no return, unless the function allocates (`Contract.aborts`): such a call may instead
end the run in **Abort**, an allocation request failed (the binary's immediate-abort handling
ends the process). Abort is no machine state: a run ended there satisfies every goal, so
`Eventually stepX p s` reads "every run reaches `p` or aborts", and an allocating call obliges
its caller only for its returns. `stepA` makes Abort an explicit terminal state, `none`;
`eventually_iff_stepA` shows the two agree, and every step of `stepA` has an outcome
(`stepA.exists`), so a contract cannot make the semantics vacuous: every run that `Eventually`
reaches its goal reaches a state of it or Abort (`Eventually.existsA`).

A function's contract `Spec entry P Q`: from its entry, in a state satisfying `P`, the machine
inevitably reaches the address at RSP (`retOf`, the 8 bytes `call` pushed), with RSP 8 above
its value at entry (the return address popped), in a state that `Q` relates to the one it was
entered in, or aborts. That state is one the run reaches, not necessarily the first return: a proof may
follow the run past the return into the caller's code and back. A call site applies its
callee's contract (`Spec.apply`) where the symbolic executor leaves it at the callee's entry with
the return address at RSP.

A label's address is its first `.label` directive's (`label_eq_addrOf`), the way Kraken resolves
branch targets (`Executable.labels`).

The memory predicates: `Mapped d a n`, the `n` bytes from `a` are data memory; `BytesAt d a bs`,
they hold `bs`; `SameOutside d d' R`, `d'` agrees with `d` outside the addresses `R` holds.

`Mathlib.Data.BitVec` supplies the ring instances used by address arithmetic proofs.
-/

namespace X86

@[expose] public section

/-- RSP's value. -/
def rspOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsp

/-- Where `ret` goes from `m`: the 8 bytes at RSP, as Kraken's `ret` reads them. -/
def retOf (m : MachineData) : Int64 :=
  Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))

/-- An external function's contract: its precondition, its returns, `post m m'` from a call in
state `m` (the return address at RSP) to `m'`, and whether a call may abort the run instead: an
allocation request failed. -/
structure Contract where
  pre : MachineData → Prop
  post : MachineData → MachineData → Prop
  aborts : Bool

/-- **A host with external functions**: `ext a`, the contract of the external function entered at `a`. -/
class XHost0 extends Host where
  ext : Int64 → Option Contract

/-- **A host whose external functions are traps**: Kraken's machine has no step at an external function's entry
(`ext_trap`: the program's trap, a label then data). -/
class XHost extends XHost0 where
  ext_trap : ∀ a c, ext a = some c → ∀ m post,
    ¬ (letI : Host := ⟨prog, layout, gotSlot, tpoff, addr_determines_offset⟩; step1 Host.exe ⟨m, a⟩ post)

/-- **A call to an external function** from `s`: its precondition holds, it has a return unless
it may abort (Abort, an allocation request failed, ends the run and satisfies every goal), and
every return (RSP 8 above, at the return address) satisfies `post`. -/
def extCall (c : Contract) (s : MachineState) (post : MachineState → Prop) : Prop :=
  c.pre s.data ∧ (c.aborts = false → ∃ d, c.post s.data d ∧ rspOf d = rspOf s.data + 8#64) ∧
    ∀ d, c.post s.data d → rspOf d = rspOf s.data + 8#64 → post ⟨d, retOf s.data⟩

/-- **The machine's step**: at an external function's entry its call, elsewhere Kraken's step. -/
def stepX [XHost0] (s : MachineState) (post : MachineState → Prop) : Prop :=
  match XHost0.ext s.pc with
  | some c => extCall c s post
  | none => step1 Host.exe s post

/-- **The machine with Abort explicit**: a state `some s`, or `none`, Abort, where an allocation
request failed and the run ended. -/
def stepA [XHost0] : Option MachineState → (Option MachineState → Prop) → Prop
  | none, _ => False
  | some s, post =>
    match XHost0.ext s.pc with
    | some c => c.pre s.data ∧ (c.aborts = true → post none) ∧
        (c.aborts = false → ∃ d, c.post s.data d ∧ rspOf d = rspOf s.data + 8#64) ∧
        ∀ d, c.post s.data d → rspOf d = rspOf s.data + 8#64 → post (some ⟨d, retOf s.data⟩)
    | none => step1 Host.exe s fun st ↦ post (some st)

/-- A goal over `stepA`'s states: Abort, or a state of `p`. -/
def orAbort (p : MachineState → Prop) : Option MachineState → Prop
  | none => True
  | some s => p s

/-- **A function's contract**: from `entry`, in any state `m` satisfying `P`, the machine
inevitably reaches the return address `retOf m`, with RSP 8 above its value in `m`, in a state
`m'` with `Q m m'`, or aborts: an allocation request failed. -/
def Spec [XHost0] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually stepX
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

/-- The registers the System V ABI asks a function to preserve besides RSP: RBX, RBP, R12 to
R15. -/
def calleeSaved : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Every byte of data memory of `d` is still data memory in `d'`. -/
def Kept (d d' : DataMem) : Prop := ∀ p, (d.get? p).isSome → (d'.get? p).isSome

/-- What a function keeps: `m'` holds the callee-saved registers of `m`, every byte of data memory
of `m`, and its direction flag, which the ABI has clear at every call and return. (RSP after the
return, 8 above `m`'s, is `Spec`'s.) -/
def Saved (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem ∧ m'.df = m.df

/-- The `n` bytes from `a` are data memory. -/
def Mapped (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome

/-- The bytes from `a` are `bs`. -/
def BytesAt (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), d.get? (a + BitVec.ofNat 64 i) = some bs[i]

/-- The address `p` is one of the `n` bytes from `a`. -/
def InRange (a : BitVec 64) (n : Nat) (p : BitVec 64) : Prop := (p - a).toNat < n

/-- `d'` agrees with `d` at every address outside `R`. -/
def SameOutside (d d' : DataMem) (R : BitVec 64 → Prop) : Prop :=
  ∀ p, ¬ R p → d'.get? p = d.get? p

/-- The stack: the `n` bytes below RSP and the 8 bytes at RSP (the return address) data memory
that does not wrap around. -/
def StackOk (m : MachineData) (n : Nat) : Prop :=
  n ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 n) (n + 8)

section
variable [Host]

/-- Directive `d` of a function placed at `k`, its `j`th: if a label, the first of that name in
the program is it. -/
def labelFirst (k j : Nat) : Directive → Prop
  | .label l => Host.prog.findIdx? (· = .label l) = some (k + j)
  | _ => True

instance (k j : Nat) : (d : Directive) → Decidable (labelFirst k j d)
  | .label _ => inferInstanceAs (Decidable (_ = some (k + j)))
  | .instr _ => isTrue trivial
  | .byteArray _ => isTrue trivial
  | .word _ _ => isTrue trivial

/-- A function's code `F` sits in the program from directive `k`, and each of its labels is the
first of that name in the program, so that a branch to it lands in `F`. -/
def Placed (F : List Directive) (k : Nat) : Prop :=
  F.IsInfixAt Host.prog k ∧ ∀ j (h : j < F.length), labelFirst k j F[j]

instance (F : List Directive) (k : Nat) : Decidable (Placed F k) :=
  inferInstanceAs (Decidable (F.IsPrefix (Host.prog.drop k) ∧
    ∀ j (h : j < F.length), labelFirst k j F[j]))

end

end

public section

/-- The return address `ret` reads, from the 8 bytes at RSP. -/
theorem retOf_of_loadInt {m : MachineData} {x : BitVec 64}
    (h : Mem.loadInt m.dmem (rspOf m) 8 = some (x.toNat : Int)) : retOf m = Int64.ofBitVec x := by
  rw [retOf, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHost]

/-- Kraken's step is the machine's: an external function's entry has none. -/
theorem stepX_of_step1 {s : MachineState} {post : MachineState → Prop} (h : step1 Host.exe s post) :
    stepX s post := by
  unfold stepX
  cases hc : XHost0.ext s.pc with
  | some c => exact absurd h (XHost.ext_trap _ c hc s.data post)
  | none => exact h

/-- A run of Kraken's machine is a run of the machine. -/
theorem Eventually.lift {p : MachineState → Prop} {s : MachineState} (h : Eventually (step1 Host.exe) p s) :
    Eventually stepX p s := by
  induction h with
  | done s h => exact .done s h
  | step s mid hs _ ih => exact .step s mid (stepX_of_step1 hs) ih

/-- `Host.eventually_of_interp` on the machine: one directive run by its semantics. -/
theorem eventually_of_interp {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All post) :
    Eventually stepX post ⟨s, Host.addrOf k⟩ :=
  Eventually.lift (Host.eventually_of_interp hdp h)

end

section
variable [XHost0]

/-- **An external function's contract**, from the host: at its entry, a contract each of whose
calls has a return unless it may abort, its returns weakened to `Q`. -/
theorem Spec.of_ext {a : Int64} {c : Contract} {Q : MachineData → MachineData → Prop}
    (hc : XHost0.ext a = some c)
    (hr : c.aborts = false → ∀ m, c.pre m → ∃ d, c.post m d ∧ rspOf d = rspOf m + 8#64)
    (hq : ∀ m d, c.pre m → c.post m d → Q m d) : Spec a c.pre Q := by
  intro m hm
  refine .step _ (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ?_
    fun st h ↦ .done st h
  unfold stepX
  dsimp only
  rw [hc]
  exact ⟨hm, fun hb ↦ hr hb m hm, fun d hd hsp ↦ ⟨rfl, hsp, hq m d hm hd⟩⟩

/-- **Abort ends the run**: an allocating call with no return reaches every goal. -/
theorem Eventually.abort {c : Contract} {s : MachineState} {p : MachineState → Prop} (hc : XHost0.ext s.pc = some c)
    (ha : c.aborts = true) (hpre : c.pre s.data) (hno : ∀ d, ¬ c.post s.data d) : Eventually stepX p s := by
  refine .step s (fun _ ↦ False) ?_ fun _ h ↦ h.elim
  unfold stepX
  rw [hc]
  exact ⟨hpre, fun hb ↦ Bool.noConfusion (ha.symm.trans hb), fun d hd ↦ (hno d hd).elim⟩

end

/-! ## Abort explicit, and no miracles: a run that reaches its goal reaches a state of it or Abort -/

theorem Effects.All.exists {p : MachineState → Prop} : ∀ e : Effects, e.All p → ∃ x, p x
  | .done a, h => ⟨a, h⟩
  | .unimplemented _, h => h.elim
  | .gp_unaligned .., h => h.elim
  | .divide_error, h => h.elim
  | .invalid_opcode, h => h.elim
  | .nonmem_load .., h => h.elim
  | .nonmem_store .., h => h.elim
  | @Effects.undefined _ _ cont, h => Effects.All.exists (cont (NondetSupportingType.from_hash 0)) (h _)
  | .require_read_access _ ok, h => Effects.All.exists (ok ()) h
  | .require_write_access _ ok, h => Effects.All.exists (ok ()) h
  | .require_exec_access _ ok, h => Effects.All.exists (ok ()) h

section
variable [XHost0]

/-- **Every step of `stepA` has an outcome**: Abort, a return, or a state Kraken's step gives. -/
theorem stepA.exists {o : Option MachineState} {p : Option MachineState → Prop} (h : stepA o p) : ∃ x, p x := by
  cases o with
  | none => exact h.elim
  | some s =>
    cases hc : XHost0.ext s.pc with
    | some c =>
      simp only [stepA, hc] at h
      obtain ⟨_, hab, hex, hall⟩ := h
      cases hb : c.aborts
      · obtain ⟨d, hd, hsp⟩ := hex hb
        exact ⟨_, hall d hd hsp⟩
      · exact ⟨none, hab hb⟩
    | none =>
      simp only [stepA, hc] at h
      obtain ⟨x, hx⟩ := Effects.All.exists _ h
      exact ⟨some x, hx⟩

/-- **A run that reaches its goal reaches a state of it**, Abort included. -/
theorem Eventually.existsA {p : Option MachineState → Prop} {o : Option MachineState} (h : Eventually stepA p o) :
    ∃ x, p x := by
  induction h with
  | done o h => exact ⟨o, h⟩
  | step o mid hs _ ih =>
    obtain ⟨x, hx⟩ := stepA.exists hs
    exact ih x hx

theorem Eventually.toA {p : MachineState → Prop} {s : MachineState} (h : Eventually stepX p s) :
    Eventually stepA (orAbort p) (some s) := by
  induction h with
  | done s h => exact .done _ h
  | step s mid hs _ ih =>
    refine .step _ (orAbort mid) ?_ fun o ho ↦ ?_
    · cases hc : XHost0.ext s.pc with
      | some c =>
        simp only [stepX, hc] at hs
        simp only [stepA, hc]
        exact ⟨hs.1, fun _ ↦ trivial, hs.2.1, hs.2.2⟩
      | none =>
        simp only [stepX, hc] at hs
        simp only [stepA, hc]
        exact hs
    · cases o with
      | none => exact .done _ trivial
      | some st => exact ih st ho

theorem Eventually.ofA {p : MachineState → Prop} {o : Option MachineState} (h : Eventually stepA (orAbort p) o) :
    ∀ s, o = some s → Eventually stepX p s := by
  induction h with
  | done o h => rintro s rfl; exact .done s h
  | step o mid hs _ ih =>
    rintro s rfl
    refine .step s (fun st ↦ mid (some st)) ?_ fun st hm ↦ ih (some st) hm st rfl
    cases hc : XHost0.ext s.pc with
    | some c =>
      simp only [stepA, hc] at hs
      simp only [stepX, hc]
      exact ⟨hs.1, hs.2.2.1, hs.2.2.2⟩
    | none =>
      simp only [stepA, hc] at hs
      simp only [stepX, hc]
      exact hs

/-- **Abort is a terminal state**: a run of `stepX` is a run of `stepA` that reaches its goal or Abort. -/
theorem eventually_iff_stepA {p : MachineState → Prop} {s : MachineState} :
    Eventually stepX p s ↔ Eventually stepA (orAbort p) (some s) :=
  ⟨Eventually.toA, fun h ↦ Eventually.ofA h s rfl⟩

/-- **A contract with Abort explicit**: from a state of its precondition, every run returns in a state its
postcondition relates to it, or reaches Abort. -/
theorem Spec.stepA {entry : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec entry P Q) {m : MachineData} (hm : P m) :
    Eventually stepA (orAbort fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data)
      (some ⟨m, entry⟩) :=
  Eventually.toA (h m hm)

/-- A call site: the machine at the callee's entry, in a state satisfying the callee's
precondition, inevitably reaches the return address at its RSP, with RSP 8 above, in a state the
callee's postcondition relates to it. -/
theorem Spec.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually stepX (fun st ↦ st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- Sequencing: what inevitably reaches `p`, from where each state of `p` inevitably reaches `q`,
inevitably reaches `q`. -/
theorem Eventually.bind {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually stepX p s)
    (k : ∀ s', p s' → Eventually stepX q s') :
    Eventually stepX q s :=
  eventually_trans _ p q s h k

/-- Weakening the goal. -/
theorem Eventually.mono {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually stepX p s) (k : ∀ s', p s' → q s') :
    Eventually stepX q s :=
  eventually_weaken _ p q s k h

end

/-! ## Labels -/

section
variable [Host]

theorem withAddresses_directive (i : Nat) :
    (Host.exe.withAddresses[i]?).map (·.directive) = Host.prog[i]? := by
  rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?]
  cases Host.prog[i]? <;> rfl

omit [Host] in
private theorem findSome?_label {l : Label} :
    ∀ (L : List (Kraken.Addressable (Kraken.Directive Instr ConstExpr))) (k : Nat),
      L.findIdx? (·.directive = .label l) = some k →
      L.findSome? (fun x ↦ if x.directive = .label l then some x.addr else none) =
        (L[k]?).map (·.addr)
  | [], k, h => by simp at h
  | x :: L, k, h => by
    rw [List.findIdx?_cons] at h
    by_cases hx : x.directive = .label l
    · simp only [hx, decide_true] at h
      cases h
      simp [hx]
    · simp only [hx, decide_false] at h
      cases hj : L.findIdx? (·.directive = .label l) with
      | none => simp [hj] at h
      | some j =>
        simp only [hj, Option.map_some, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp [hx, findSome?_label L j hj]

/-- **A label's address**: the address of the first `.label l` directive. -/
theorem label_eq_addrOf {l : Label} {k : Nat}
    (h : Host.prog.findIdx? (· = .label l) = some k) :
    label l = Host.addrOf k := by
  have hlen : Host.exe.withAddresses.length = Host.prog.length := by
    have := congrArg List.length
      (Kraken.Executable.withAddresses_map_snd Host.exe.program Host.exe.startAddr)
    simpa [Host.exe, Kraken.Layout.apply] using this
  have hidx : Host.exe.withAddresses.findIdx? (·.directive = .label l) = some k := by
    rw [List.findIdx?_eq_some_iff_getElem] at h ⊢
    obtain ⟨hk, hkl, hpre⟩ := h
    refine ⟨hlen ▸ hk, ?_, fun j hj ↦ ?_⟩
    · have := withAddresses_directive k
      rw [List.getElem?_eq_getElem (hlen ▸ hk), List.getElem?_eq_getElem hk] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simpa [this] using hkl
    · have := withAddresses_directive j
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
      simp only [Option.map_some, Option.some.injEq] at this
      simpa [this] using hpre j hj
  show (Host.exe.withAddresses.findSome?
    (fun x ↦ if x.directive = .label l then some x.addr else none)).getD (-1) = _
  have := findSome?_label Host.exe.withAddresses k hidx
  rw [this, Kraken.Executable.getElem?_withAddresses_eq]
  have hk : k < Host.exe.program.length := by
    rw [List.findIdx?_eq_some_iff_getElem] at hidx
    have := hidx.1
    rw [hlen] at this
    simpa [Host.exe, Kraken.Layout.apply] using this
  rw [List.getElem?_eq_getElem hk]
  rfl

/-- A label of a placed function is at its directive's address. -/
theorem Placed.label {F : List Directive} {k : Nat} (h : Placed F k) {j : Nat} {l : Label}
    (hj : F[j]? = some (.label l)) : label l = Host.addrOf (k + j) := by
  obtain ⟨hjl, hF⟩ := List.getElem?_eq_some_iff.mp hj
  have := h.2 j hjl
  rw [hF] at this
  exact label_eq_addrOf this

/-- A nonempty block of a placed function sits in the program at the function's offset plus its own. -/
theorem Placed.block {F b : List Directive} {k o : Nat} (h : Placed F k) (hb : b.IsInfixAt F o) (hne : b ≠ []) :
    b.IsInfixAt Host.prog (k + o) :=
  hb.trans h.1 hne

end

end

end X86
