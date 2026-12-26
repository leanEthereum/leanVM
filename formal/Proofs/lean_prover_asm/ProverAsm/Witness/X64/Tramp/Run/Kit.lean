module

public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Witness.X64.Tramp.Run.Range
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# `run`'s trampoline: steps of a cut proof that walk nothing

`At2.reshape`: the machine at a cut `A` is at `B`, `A` with other known words and aliases, when
those hold. The head of `run`'s task loop is first reached knowing less of the closure than the
loop's cuts know (its pointers are loads of the closure's words there, ghosts in the loop); this
step turns the one into the other.

`At2.ofPieceG`, `At2.ofPiece`: a piece of the code with its own contract between two cuts of the
same regions, with new ghosts or the same. `symAvoids`, `eval_avoids`: a value that reads no
ghost of `J` is the same under ghosts that differ only there.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup x = some v → (x, v) ∈ l
  | [], h => by cases h
  | (a, b) :: l, h => by
    by_cases hx : x = a
    · subst hx
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self
    · simp only [List.lookup, beq_eq_false_iff_ne.mpr hx] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **Other words and aliases at a cut**: at `A`, the machine is at `A` with the known words `ws`
and the aliases `al`, when they hold. -/
theorem At2.reshape (hA : At2 k m0 fsz Out H A P g st rel) {ws : List Write}
    {al : List (Sym × Nat × Int)}
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (A.envAt k g st.data)) i))
    (ha : ∀ q ∈ al, q.1.eval (A.envAt k g st.data) =
      (A.envAt k g st.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' g st.data) :
    At2 k m0 fsz Out H { A with words := ws, aliases := al } P' g st rel :=
  ⟨hA.pc, hA.fixed, hA.wf,
    { hA.m with
      known := fun w hw i hi ↦ hk w hw i hi
      aliases := fun x r o h ↦ ha (x, r, o) (lookup_mem h) },
    hA.kept, hA.frame, hA.outer, hA.born, hP⟩

variable {B : Cut2} {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {st' : MachineState}
  {g' : Nat → BitVec 64}

/-- **A piece between two cuts of the same regions**, the ghosts `g'` after it (the regions' and
the fixed ones kept): `B`'s words are `A`'s, of the same values, and the piece leaves their bytes
(it writes only `W`); `B`'s registers, aliases and bounds hold after it. -/
theorem At2.ofPieceG (hA : At2 k m0 fsz Out H A P g st rel) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hg : ∀ q ∈ A.rs, g' q.1 = g q.1) (hfix : ∀ j < 18, g' j = g j)
    (hdirty : ∀ q ∈ A.dirty, q ∈ B.dirty) (hH : ∀ a, H g a → H' g' a)
    (hkept : Kept st.data.dmem st'.data.dmem) {W : BitVec 64 → Prop}
    (hframe : SameOutside st.data.dmem st'.data.dmem W)
    (hW : ∀ a, W a → InLim (B.envAt k g' st'.data) B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a)
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g' st'.data))
    (hwords : ∀ w ∈ B.words, w ∈ A.words ∧
      w.v.eval (B.envAt k g' st'.data) = w.v.eval (A.envAt k g st.data) ∧
      ∀ i < w.n, ¬ W ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hl : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' st'.data) =
      (B.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' st'.data)).toNat < q.2)
    (hv : B.vregs = []) (hP : P' g' st'.data) :
    At2 k m0 fsz Out H' B P' g' st' rel := by
  have hreg : B.regions g' = A.regions g := regions_same hrs hg
  have hb : ∀ r, (B.envAt k g' st'.data).base r = (A.envAt k g st.data).base r := fun r ↦ by
    show (((B.regions g')[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
    rw [hreg]
  refine hA.ofRange hpc hrs hro hborn hg hfix hdirty hH hkept hframe hW
    (Cut2.match_of hregs (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_) hal
      (fun p hp ↦ by rw [hv] at hp; cases hp) hbd) hP
  · obtain ⟨hwA, hval, hnot⟩ := hwords w hw
    show st'.data.dmem.get? ((B.envAt k g' st'.data).base w.r + _) =
      some (byteOf (w.v.eval (B.envAt k g' st'.data)) i)
    rw [hb, hframe _ (hnot i hi), hval]
    exact hA.m.known w hwA i hi
  · show (B.envAt k g' st'.data).base p.2 = _
    rw [hb]
    exact hA.m.labels p.1 p.2 (hl p hp)

/-- **A piece between two cuts of the same regions and ghosts** (`At2.ofPieceG` with the ghosts
kept). -/
theorem At2.ofPiece (hA : At2 k m0 fsz Out H A P g st rel) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hborn : B.born = A.born)
    (hdirty : ∀ q ∈ A.dirty, q ∈ B.dirty) (hH : ∀ a, H g a → H' g a)
    (hkept : Kept st.data.dmem st'.data.dmem) {W : BitVec 64 → Prop}
    (hframe : SameOutside st.data.dmem st'.data.dmem W)
    (hW : ∀ a, W a → InLim (B.envAt k g st'.data) B.dirty a ∨ H' g a ∨ Out a ∨ Unm m0 a)
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hwords : ∀ w ∈ B.words, w ∈ A.words ∧
      w.v.eval (B.envAt k g st'.data) = w.v.eval (A.envAt k g st.data) ∧
      ∀ i < w.n, ¬ W ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)))
    (hl : ∀ p ∈ B.labels, A.labels.lookup p.1 = some p.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k g st'.data) =
      (B.envAt k g st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g st'.data)).toNat < q.2)
    (hv : B.vregs = []) (hP : P' g st'.data) :
    At2 k m0 fsz Out H' B P' g st' rel :=
  hA.ofPieceG hpc hrs hro hborn (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hdirty hH hkept hframe hW hregs
    hwords hl hal hbd hv hP

end

/-! ## Directives -/

/-- A directive of a placed code is a placed one-directive code. -/
theorem infix_one [Host] {code' : List Directive} {k' i : Nat} {d : Directive}
    (hc : code'.IsInfixAt Host.prog k') (h : code'[i]? = some d) :
    [d].IsInfixAt Host.prog (k' + i) := by
  rw [List.isInfixAt_iff_getElem?] at hc ⊢
  intro j hj
  have hj0 : j = 0 := by simpa using hj
  subst hj0
  obtain ⟨hi, hd⟩ := List.getElem?_eq_some_iff.mp h
  rw [Nat.add_zero, hc i hi, hd]
  rfl

/-- The low `w` bits of a value, as a number. -/
theorem low_toNat' (w : Width) (x : BitVec 64) : (low w x).toNat = x.toNat % 2 ^ w.bits := by
  simp [low, BitVec.toNat_setWidth]

/-! ## Values that read only ghosts -/

/-- A value of literals, labels and ghosts outside `J`, by binary operations. -/
def symAvoids (J : List Nat) : Sym → Bool
  | .var j => !J.contains j
  | .lit _ => true
  | .label _ => true
  | .bin _ _ a b => symAvoids J a && symAvoids J b
  | _ => false

/-- **A value that avoids `J`** is the same in two environments whose ghosts agree outside `J`. -/
theorem eval_avoids [Kraken.Labels] {J : List Nat} {env env' : Env}
    (hv : ∀ j, j ∉ J → env.vars j = env'.vars j) : ∀ v : Sym, symAvoids J v = true → v.eval env = v.eval env'
  | .var j, h => hv j (by simpa [symAvoids] using h)
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [symAvoids, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_avoids hv a h.1, eval_avoids hv b h.2]
  | .reg _, h | .ptr _ _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .un _ _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [symAvoids] at h

end

end NativeRustcX64.Sym.Cfg
