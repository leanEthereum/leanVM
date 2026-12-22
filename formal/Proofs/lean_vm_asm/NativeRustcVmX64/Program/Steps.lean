module

public import NativeRustcVmX64.Ring.Seq
public import NativeRustcVmX64.Transcript.Glue

/-!
# Steps between templates, for any frame (x86-64)

`NativeRustcVmX64.Ring.Seq`'s blocks and calls, with what the kernel checks of a block's run
(`JOk`, `COk`) and an invariant `I` of the machine state carried along (`At`), for a frame of `F`
bytes and `N` bytes of stack:

- `jfall`, `jjump`, `jcond`: a block without a call;
- `cstep`: a block ending in a call, the callee's contract, its results in RAX, RDX;
- `At.relay`: the same state under another template and other windows.
-/

namespace NativeRustcVmX64.Program

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring
open NativeRustcVmX64.Transcript (after)

@[expose] public section

/-! ## Checks of a block -/

/-- A block without a call from `T`, ending in `x`, its writes in the frame or the writable windows
(`sizes`, `wr`), linked to the template `T'` by `L`, `LW`. -/
def JOk (F : Nat) (ds : List Directive) (T T' : SState) (x : Exit) (sizes : List Nat)
    (wr : Nat → Bool) (L LW : List (Nat × Sym)) : Bool :=
  decide (exec ds T = some (after ds T, x)) &&
    (after ds T).mem.all (writeOk F sizes wr) &&
    decide (rlinks false (after ds T) T' = some L) && decide (wlinks (after ds T) T'.mem = some LW)

/-- A block ending in a call of `l`, RSP at the call slot, its writes in the frame or the writable
windows. -/
def COk (F : Nat) (l : Label) (ds : List Directive) (T T' : SState) (sizes : List Nat)
    (wr : Nat → Bool) (L LW : List (Nat × Sym)) : Bool :=
  decide (exec ds T = some (after ds T, .call l)) &&
    (after ds T).mem.all (writeOk F sizes wr) &&
    decide ((after ds T).reg .rsp = some (.ptr 0 0)) &&
    decide (rlinks true (after ds T) T' = some L) && decide (wlinks (after ds T) T'.mem = some LW)

/-- Switching templates: `T'`'s registers and writes are `T`'s (identity links), its flags atoms,
no labels or bounds. -/
def SwOk (T T' : SState) : Bool :=
  tplOk T' && T'.flags == atomFlags && T'.labels.isEmpty && T'.bounds.isEmpty &&
    (match rlinks false T T', wlinks T T'.mem with
      | some L, some LW => (L ++ LW).all fun p ↦ p.2 == .var p.1
      | _, _ => false)

section
variable [Host]

/-- Before the block at `off` of the function placed at `k`: the template `T` with the values
`vals`, in the windows `rs` (`wr` the writable ones), and the invariant `I`. -/
def At (m0 : MachineData) (F N k off : Nat) (rs : List (BitVec 64 × Nat)) (wr : Nat → Bool)
    (T : SState) (vals : Nat → BitVec 64) (I : MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + off) ∧ Bnd m0 F N rs wr T vals st.data ∧ I st.data

end

end

public section

variable {m0 : MachineData} {F N : Nat}

theorem JOk.spec {ds : List Directive} {T T' : SState} {x : Exit} {sizes : List Nat}
    {wr : Nat → Bool} {L LW : List (Nat × Sym)} (h : JOk F ds T T' x sizes wr L LW = true) :
    exec ds T = some (after ds T, x) ∧ (after ds T).mem.all (writeOk F sizes wr) = true ∧
      rlinks false (after ds T) T' = some L ∧ wlinks (after ds T) T'.mem = some LW := by
  simp only [JOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem COk.spec {l : Label} {ds : List Directive} {T T' : SState} {sizes : List Nat}
    {wr : Nat → Bool} {L LW : List (Nat × Sym)} (h : COk F l ds T T' sizes wr L LW = true) :
    exec ds T = some (after ds T, .call l) ∧
      (after ds T).mem.all (writeOk F sizes wr) = true ∧
      (after ds T).reg .rsp = some (.ptr 0 0) ∧
      rlinks true (after ds T) T' = some L ∧ wlinks (after ds T) T'.mem = some LW := by
  simp only [COk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

section
variable [Kraken.Labels] {env : Env}

/-- An empty list of aliases holds. -/
theorem alOk_nil : ∀ x r o, ([] : List (Sym × Nat × Int)).lookup x = some (r, o) →
    x.eval env = env.base r + BitVec.ofInt 64 o := fun _ _ _ h ↦ by cases h

theorem alOk_cons {l : List (Sym × Nat × Int)} {x : Sym} {r : Nat} {o : Int}
    (hx : x.eval env = env.base r + BitVec.ofInt 64 o)
    (hl : ∀ x r o, l.lookup x = some (r, o) → x.eval env = env.base r + BitVec.ofInt 64 o) :
    ∀ x' r' o', ((x, r, o) :: l).lookup x' = some (r', o') →
      x'.eval env = env.base r' + BitVec.ofInt 64 o' := by
  intro x' r' o' h
  simp only [List.lookup] at h
  split at h
  · rename_i he
    rw [beq_iff_eq] at he
    subst he
    cases h
    exact hx
  · exact hl x' r' o' h

end

theorem noAl [Kraken.Labels] {T : SState} (hT : T.aliases = []) {env : Env} : AliasesOk T env := by
  intro x r o hx
  rw [hT] at hx
  cases hx

/-- **The same state under a template with the same registers and writes**, in other windows. -/
theorem Bnd.sw [Kraken.Labels] {rs rs' : List (BitVec 64 × Nat)} {wr wr' : Nat → Bool}
    {T T' : SState} {vals : Nat → BitVec 64} {m : MachineData}
    (hB : Bnd m0 F N rs wr T vals m) (hok : SwOk T T' = true)
    (hsz : T'.regions = (F + 8) :: rs'.map Prod.snd)
    (hal : ∀ ret, AliasesOk T' (envS m0 m F rs' vals ret))
    (hwr : ∀ q, outsOf rs wr q → outsOf rs' wr' q) (hknown : T'.known = [] := by rfl)
    (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Bnd m0 F N rs' wr' T' vals m := by
  unfold SwOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  obtain ⟨⟨⟨⟨htpl, hfl⟩, hlab⟩, hbd⟩, hl⟩ := hok
  revert hl
  cases hL : rlinks false T T' with
  | none => intro hl; cases hl
  | some L =>
    cases hLW : wlinks T T'.mem with
    | none => intro hl; cases hl
    | some LW =>
      intro hl
      refine Bnd.relayout (hknown := hknown) (hro := hro) (hvregs := hvregs) hB htpl hL hLW
        (fun _ p hp ↦ ?_) hfl hsz hlab (fun _ _ _ h ↦ by rw [hbd] at h; cases h) hal hwr
      have := List.all_eq_true.mp hl p hp
      rw [beq_iff_eq] at this
      rw [this]
      rfl

section
variable [Host] {k : Nat}

/-- **Switching templates and windows** at a block's start. -/
theorem At.relay {off : Nat} {rs rs' : List (BitVec 64 × Nat)} {wr wr' : Nat → Bool}
    {T T' : SState} {vals : Nat → BitVec 64} {I : MachineData → Prop} {st : MachineState}
    (hA : At m0 F N k off rs wr T vals I st) (hok : SwOk T T' = true)
    (hsz : T'.regions = (F + 8) :: rs'.map Prod.snd)
    (hal : ∀ m ret, AliasesOk T' (envS m0 m F rs' vals ret))
    (hwr : ∀ q, outsOf rs wr q → outsOf rs' wr' q) (hknown : T'.known = [] := by rfl)
    (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    At m0 F N k off rs' wr' T' vals I st :=
  ⟨hA.1, Bnd.sw (hknown := hknown) (hro := hro) (hvregs := hvregs) hA.2.1 hok hsz (hal st.data) hwr, hA.2.2⟩

/-- **A block without a call**, ending in `x`, to the block `PcOk` says, with the invariant `I'`
from `I` and the block's run (`hI`). -/
theorem jstep {code : List Directive} (hp : Placed code k) {rs : List (BitVec 64 × Nat)}
    {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive} {off : Nat}
    (hds : ds.IsInfixAt code off) (hne : ds ≠ []) {x : Exit} (hx : ∀ l, x ≠ .call l)
    {T T' : SState} {vals vals' : Nat → BitVec 64} {L LW : List (Nat × Sym)}
    (hok : JOk F ds T T' x ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop}
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m m', Bnd m0 F N rs wr T vals m → I m →
      Match (envS m0 m F rs vals 0) (after ds T) m' → I' m')
    {R : MachineState → Prop}
    (cont : ∀ m st, Bnd m0 F N rs wr T vals m → I m →
      PcOk (envS m0 m F rs vals 0) x (Host.addrOf (k + off + ds.length)) st →
      Bnd m0 F N rs wr T' vals' st.data → I' st.data → Eventually (step1 Host.exe) R st)
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hrun, hwr, hL, hLW⟩ := JOk.spec hok
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hB, hId⟩ := hA
  simp only at hpc hB hId
  subst hpc
  exact jumpStep (hknown := hknown) (hro := hro) (hvregs := hvregs) h hB (hds.trans hp.1 hne) hrun hx hwr hL hLW
    (hvals d hB hId) hsz hfl hlab hal (fun _ _ _ _ h ↦ by rw [hbd] at h; cases h)
    fun st' hpc hB' hm ↦ cont d st' hB hId hpc hB' (hI d st'.data hB hId hm)

/-- **A block falling through** to the block at `next`. -/
theorem jfall {code : List Directive} (hp : Placed code k) {rs : List (BitVec 64 × Nat)}
    {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive} {off next : Nat}
    (hds : ds.IsInfixAt code off) (hne : ds ≠ []) (hnext : off + ds.length = next)
    {T T' : SState} {vals vals' : Nat → BitVec 64} {L LW : List (Nat × Sym)}
    (hok : JOk F ds T T' .fall ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop}
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m m', Bnd m0 F N rs wr T vals m → I m →
      Match (envS m0 m F rs vals 0) (after ds T) m' → I' m')
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At m0 F N k next rs wr T' vals' I') st :=
  jstep (hknown := hknown) (hro := hro) (hvregs := hvregs) hp h hds hne (fun _ h ↦ by cases h) hok hvals hsz hfl hlab
    hal hbd hI (fun _ st _ _ hpc hB' hI' ↦ .done _ ⟨by
      simp only [PcOk] at hpc; rw [hpc, Nat.add_assoc, hnext], hB', hI'⟩) hA

/-- **A block ending in a jump** to the block at `off'`. -/
theorem jjump {code : List Directive} (hp : Placed code k) {rs : List (BitVec 64 × Nat)}
    {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive} {off off' : Nat}
    (hds : ds.IsInfixAt code off) (hne : ds ≠ []) {l : Label}
    (hl : Kraken.Labels.label! l = Host.addrOf (k + off'))
    {T T' : SState} {vals vals' : Nat → BitVec 64} {L LW : List (Nat × Sym)}
    (hok : JOk F ds T T' (.jump l) ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop}
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m m', Bnd m0 F N rs wr T vals m → I m →
      Match (envS m0 m F rs vals 0) (after ds T) m' → I' m')
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At m0 F N k off' rs wr T' vals' I') st :=
  jstep (hknown := hknown) (hro := hro) (hvregs := hvregs) hp h hds hne (fun _ h ↦ by cases h) hok hvals hsz hfl hlab
    hal hbd hI (fun _ st _ _ hpc hB' hI' ↦ .done _ ⟨by
      simp only [PcOk] at hpc; rw [hpc, hl], hB', hI'⟩) hA

/-- **A block ending in a conditional branch** to the block at `off'`, else to `next`; its
condition `b` (`hc`), the invariant on each side (`hI`). -/
theorem jcond {code : List Directive} (hp : Placed code k) {rs : List (BitVec 64 × Nat)}
    {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive} {off off' next : Nat}
    (hds : ds.IsInfixAt code off) (hne : ds ≠ []) (hnext : off + ds.length = next) {l : Label}
    (hl : Kraken.Labels.label! l = Host.addrOf (k + off'))
    {T T' : SState} {vals vals' : Nat → BitVec 64} {c : SBool} {L LW : List (Nat × Sym)}
    (hok : JOk F ds T T' (.cond c l) ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop} {b : Bool}
    (hc : ∀ m, Bnd m0 F N rs wr T vals m → I m → c.eval (envS m0 m F rs vals 0) = b)
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m m', Bnd m0 F N rs wr T vals m → I m →
      Match (envS m0 m F rs vals 0) (after ds T) m' → I' m')
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At m0 F N k (if b then off' else next) rs wr T' vals' I') st :=
  jstep (hknown := hknown) (hro := hro) (hvregs := hvregs) hp h hds hne (fun _ h ↦ by cases h) hok hvals hsz hfl hlab
    hal hbd hI (fun d st hB hId hpc hB' hI' ↦ .done _ ⟨by
      simp only [PcOk, hc d hB hId] at hpc
      rw [hpc]
      cases b
      · simp [Nat.add_assoc, hnext]
      · simp [hl], hB', hI'⟩) hA

/-- **A block ending in a call of `l`, and the call**: the callee's contract (`hspec`, `S` bytes of
stack, its precondition from the call's state, `hP`) changes only its stack (`hQ`); RAX and RDX
what it returns there (`hrax`, `hrdx`); the invariant through the block and the callee (`hI`). -/
theorem cstep {code : List Directive} (hp : Placed code k) {l : Label}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) P Q) {S : Nat} (hS : F + S ≤ N)
    {rs : List (BitVec 64 × Nat)} {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive}
    {off next : Nat} (hds : ds.IsInfixAt code off) (hne : ds ≠ [])
    (hnext : off + ds.length = next) {T T' : SState} {vals vals' : Nat → BitVec 64}
    {L LW : List (Nat × Sym)}
    (hok : COk F l ds T T' ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop}
    (hP : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ mc,
      Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec) (after ds T) mc →
      Kept m0.dmem mc.dmem → StackOk mc S → P mc)
    (hQ : ∀ m m', Q m m' → SameOutside m.dmem m'.dmem (InRange (stackBelow m S) S) ∧ Saved m m')
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hrax : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ i, T'.reg .rax = some (.var i) →
      ∀ mc m', Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec)
        (after ds T) mc → Q mc m' → reg m' .rax = vals' i)
    (hrdx : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ i, T'.reg .rdx = some (.var i) →
      ∀ mc m', Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec)
        (after ds T) mc → Q mc m' → reg m' .rdx = vals' i)
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m mc m', Bnd m0 F N rs wr T vals m → I m →
      (∃ ret, Match (envS m0 m F rs vals ret) (after ds T) mc) →
      rspOf mc = stackBelow m0 F → Q mc m' → I' m')
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At m0 F N k next rs wr T' vals' I') st := by
  obtain ⟨hrun, hwr, hsp, hL, hLW⟩ := COk.spec hok
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hB, hId⟩ := hA
  simp only at hpc hB hId
  subst hpc
  refine callStep (hknown := hknown) (hro := hro) (hvregs := hvregs) h hB (hds.trans hp.1 hne) hrun hwr hsp hspec hS
    (hP d hB hId) (W := fun _ ↦ False)
    (fun _ _ hq ↦ ⟨fun p hp ↦ (hQ _ _ hq).1 p fun h ↦ hp (.inl h), (hQ _ _ hq).2⟩)
    (fun _ h ↦ h.elim) hL hLW (hvals d hB hId)
    (fun i hi mc m' hm hq ↦ hrax d hB hId i hi mc m' hm hq)
    (fun i hi mc m' hm hq ↦ hrdx d hB hId i hi mc m' hm hq)
    (fun _ _ _ _ _ _ _ _ _ _ _ h ↦ h) hsz hfl hlab hal
    (fun _ _ _ _ hx ↦ by rw [hbd] at hx; cases hx)
    fun st hpc' hB' ⟨mc, hm, hsp', hq⟩ ↦ .done _ ⟨by rw [hpc', Nat.add_assoc, hnext], hB',
      hI d mc st.data hB hId ⟨_, hm⟩ hsp' hq⟩

/-- **A block ending in a call that also writes `W`** (`cstep` with the callee's outputs `W` in
the stack or the writable windows, not in the next template's writes, `hWT`). -/
theorem cstepW {code : List Directive} (hp : Placed code k) {l : Label}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) P Q) {S : Nat} (hS : F + S ≤ N)
    {rs : List (BitVec 64 × Nat)} {wr : Nat → Bool} (h : Lay m0 F N rs) {ds : List Directive}
    {off next : Nat} (hds : ds.IsInfixAt code off) (hne : ds ≠ [])
    (hnext : off + ds.length = next) {T T' : SState} {vals vals' : Nat → BitVec 64}
    {L LW : List (Nat × Sym)}
    (hok : COk F l ds T T' ((F + 8) :: rs.map Prod.snd) wr L LW = true)
    {I I' : MachineData → Prop}
    (hP : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ mc,
      Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec) (after ds T) mc →
      Kept m0.dmem mc.dmem → StackOk mc S → P mc)
    {W : BitVec 64 → Prop}
    (hQ : ∀ m m', Q m m' → SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m S) S q ∨ W q) ∧
      Saved m m')
    (hWo : ∀ q, W q → InRange (stackBelow m0 N) N q ∨ outsOf rs wr q)
    (hvals : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ ret, ∀ p ∈ L ++ LW,
      p.2.eval (envS m0 m F rs vals ret) = vals' p.1)
    (hrax : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ i, T'.reg .rax = some (.var i) →
      ∀ mc m', Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec)
        (after ds T) mc → Q mc m' → reg m' .rax = vals' i)
    (hrdx : ∀ m, Bnd m0 F N rs wr T vals m → I m → ∀ i, T'.reg .rdx = some (.var i) →
      ∀ mc m', Match (envS m0 m F rs vals (Host.addrOf (k + off + ds.length)).toBitVec)
        (after ds T) mc → Q mc m' → reg m' .rdx = vals' i)
    (hWT : ∀ (mc : MachineData) ret r b sz j v t,
      (envS m0 mc F rs vals' ret).regions[r]? = some (b, sz) → j < sz →
      findWrite r j T'.mem = some (v, t) → ¬W (b + BitVec.ofNat 64 j))
    (hsz : T'.regions = (F + 8) :: rs.map Prod.snd) (hfl : T'.flags = atomFlags)
    (hlab : T'.labels = []) (hal : ∀ m' ret, AliasesOk T' (envS m0 m' F rs vals' ret))
    (hbd : T'.bounds = [])
    (hI : ∀ m mc m', Bnd m0 F N rs wr T vals m → I m →
      (∃ ret, Match (envS m0 m F rs vals ret) (after ds T) mc) →
      rspOf mc = stackBelow m0 F → Q mc m' → I' m')
    {st : MachineState} (hA : At m0 F N k off rs wr T vals I st)
    (hknown : T'.known = [] := by rfl) (hro : T'.roRegions = [] := by rfl)
    (hvregs : T'.vregs = [] := by rfl) :
    Eventually (step1 Host.exe) (At m0 F N k next rs wr T' vals' I') st := by
  obtain ⟨hrun, hwr, hsp, hL, hLW⟩ := COk.spec hok
  obtain ⟨d, pc⟩ := st
  obtain ⟨hpc, hB, hId⟩ := hA
  simp only at hpc hB hId
  subst hpc
  refine callStep (hknown := hknown) (hro := hro) (hvregs := hvregs) h hB (hds.trans hp.1 hne) hrun hwr hsp hspec hS
    (hP d hB hId) (W := W) hQ hWo hL hLW (hvals d hB hId)
    (fun i hi mc m' hm hq ↦ hrax d hB hId i hi mc m' hm hq)
    (fun i hi mc m' hm hq ↦ hrdx d hB hId i hi mc m' hm hq)
    hWT hsz hfl hlab hal
    (fun _ _ _ _ hx ↦ by rw [hbd] at hx; cases hx)
    fun st hpc' hB' ⟨mc, hm, hsp', hq⟩ ↦ .done _ ⟨by rw [hpc', Nat.add_assoc, hnext], hB',
      hI d mc st.data hB hId ⟨_, hm⟩ hsp' hq⟩

omit [Host] in
/-- **A read-only window's bytes** between blocks are the entry's. -/
theorem _root_.NativeRustcVmX64.Ring.Lay.ro_same [Kraken.Labels] {rs : List (BitVec 64 × Nat)} (hL : Lay m0 F N rs) {wr : Nat → Bool} {T : SState}
    {vals : Nat → BitVec 64} {m : MachineData} (hB : Bnd m0 F N rs wr T vals m) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : rs[r]? = some (b, sz)) (hw : wr (r + 1) = false) {j : Nat}
    (hj : j < sz) : m.dmem.get? (b + BitVec.ofNat 64 j) = m0.dmem.get? (b + BitVec.ofNat 64 j) := by
  have he := mem_of_allOf hL.arr (List.mem_of_getElem? hr)
  obtain ⟨-, hnw, hap⟩ := he
  refine hB.same _ fun hq ↦ hq.elim (fun hs ↦ ?_) fun ⟨i, e, hwi, hei, hin⟩ ↦ ?_
  · refine NativeRustcVm.Apart.not_inRange_add hap hnw (noWrap_stackBelow hL.ok) hj ?_
    exact Nat.lt_of_lt_of_le hs (Nat.le_add_right _ _)
  · have hir : i ≠ r := fun h ↦ by subst h; rw [hw] at hwi; cases hwi
    have hpw := List.pairwise_iff_getElem.mp hL.disj
    obtain ⟨hr', hre⟩ := List.getElem?_eq_some_iff.mp hr
    obtain ⟨hi', hie⟩ := List.getElem?_eq_some_iff.mp hei
    have hap' : NativeRustcVm.Apart b sz e.1 e.2 := by
      rcases Nat.lt_or_gt_of_ne hir with h | h
      · have := hpw i r hi' hr' h
        rw [hre, hie] at this
        exact NativeRustcVm.Apart.symm this
      · have := hpw r i hr' hi' h
        rwa [hre, hie] at this
    have hnw' := (mem_of_allOf hL.arr (List.mem_of_getElem? hei)).2.1
    exact NativeRustcVm.Apart.not_inRange_add hap' hnw hnw' hj hin

omit [Host] in
/-- **A region kept** by a block that writes none of it. -/
theorem region_keep [Kraken.Labels] {env : Env} {S : SState} {m' : MachineData} (hm : Match env S m')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hno : S.mem.all (fun w ↦ w.r != r) = true) {o : Nat} {bs : List UInt8}
    (hsz : o + bs.length ≤ sz) (h : NativeRustcVm.BytesAt env.mem0 (b + BitVec.ofNat 64 o) bs) :
    NativeRustcVm.BytesAt m'.dmem (b + BitVec.ofNat 64 o) bs := by
  intro i hi
  rw [NativeRustcVm.addr_add_add, hm.mem r b sz hb (o + i) (by omega), memByte]
  have : findWrite r (o + i) S.mem = none := by
    cases hf : findWrite r (o + i) S.mem with
    | none => rfl
    | some vt =>
      obtain ⟨w', hw', hr, -⟩ := findWrite_spec hf
      have := List.all_eq_true.mp hno w' hw'
      rw [hr] at this
      simp at this
  rw [this, ← NativeRustcVm.addr_add_add]
  exact h i hi

end


end

end NativeRustcVmX64.Program
