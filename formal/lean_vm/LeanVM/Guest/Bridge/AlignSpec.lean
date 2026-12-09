/-
  LeanVM.Guest.Bridge.AlignSpec

  What the tree track reads of a function's alignment: the body position at each offset and what each offset's hints and instruction do to it, by positions only (`AlignSpec`).
-/

module

public import LeanVM.Guest.Bridge.AlignSound
public import LeanVM.Guest.Bridge.AlignRun
public import LeanVM.Guest.Pops
public import Batteries.Data.List.Basic

/-!
# The alignment's interface

The tree track reads a function's alignment only through `AlignSpec X body code d al`: `al o` is the body position at offset `o` (the statements left to run), `al 0` the body, and at an offset with a position (`StepAtA`) its hints consume the position's head atoms, the flow ones compiling its flow hints one for one, then

* an instruction other than a jump: the next offset at the position past them;
* a jump (`JumpAtA`): never taken, the next offset at the position; a forward jump in the frame, its target at the position; or by the head statement (`HeadAt`), a statement of the body (`HeadIn`), each successor at the side it enters.

Each successor is at its side past atoms that are no flow hints (`Lands flowAtom`), which pop nothing, so a frame at the side is at the successor's pc. `Aligned X body code d`: the checks on the context and the advice (`alignPre`) and positions meeting the interface, each hinted value's hint pinned to its `KECCAK` (`PinOk`: at an offset whose instruction is a `KECCAK` and whose last hint is a hinted value's, the last flow atom its hints consume is followed by a `KECCAK` atom taking a hinted value), vacuous on advice with no such hint (`pinOk_of_noKf`).

`Skips`, `Lands` and `HeadAt` take the atoms a normalization skips (`stop a = false`): the pairing's interface (`CoreMode.PairSpec`) states its jumps with the same `HeadAt` past the atoms that are no heap events, and its positions meet this interface (`CoreMode.PairSpec.align`), so the bridge reads the pairing's positions and needs no pass of its own.
-/

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check (getF)

@[expose] public section

/-! ## The interface -/

/-- **`p` is atoms a normalization stopping at `stop` skips, then `p'`.** -/
def Skips (stop : Atom → Bool) (p p' : List Stmt) : Prop :=
  ∃ as : List Atom, (∀ a ∈ as, stop a = false) ∧ p = as.map Stmt.atom ++ p'

/-- **Offset `o` is at `p`**, past atoms a normalization stopping at `stop` skips. -/
def Lands (stop : Atom → Bool) (pa : ℕ → Option (List Stmt)) (o : ℕ) (p : List Stmt) : Prop :=
  ∃ p', Skips stop p p' ∧ pa o = some p'

/-- **`s` is a statement of the body**, at a cursor into it, `rest` what runs after it. -/
def HeadIn (body : List Stmt) (s : Stmt) (rest : List Stmt) : Prop :=
  ∃ z ss, ZOk body z ∧ z.cur = s :: ss ∧ rest = (z.next ss).pos

/-- **A `JUMP oc od of` at offset `i` by its head statement `s`**, `rest` after it: the cells it reads,
its successors at the sides they enter past atoms not stopping `stop`. -/
def HeadAt (stop : Atom → Bool) (X : AlignCtx) (pa : ℕ → Option (List Stmt)) (i oc od of : ℕ) :
    Stmt → List Stmt → Prop
  | .ite c zb nb, rest => X.locAt c.idx = oc ∧ X.selfAt of = true ∧ ∃ t o, X.pcAt od = some t ∧
      X.fwdOff i t = some o ∧ Lands stop pa (i + 1) (zb ++ rest) ∧ Lands stop pa o (nb ++ rest)
  | .match_ x arms, rest => X.nzAt oc = true ∧ X.selfAt of = true ∧ ∃ a, getF X.arms od = some a ∧ a.1 = x.idx ∧
      ∀ j (hj : j < arms.length), ∃ t, getF X.jt (a.2 + j) = some t ∧ X.entry + i < t ∧
        Lands stop pa (t - X.entry) (arms[j] ++ rest)
  | .call f args rets, rest => X.nzAt oc = true ∧ ∃ s t o, X.siteAt of args rets = some s ∧ X.pcAt od = some t ∧
      X.entOk t f = true ∧ X.fwdOff i s.r = some o ∧ Lands stop pa o rest
  | .callIf c f args, rest => X.locAt c.idx = oc ∧ ∃ t, X.pcAt od = some t ∧ X.entOk t f = true ∧ ∃ p,
      Skips stop rest p ∧ pa (i + 1) = some p ∧ ((X.nextAt of = true ∧ retNil p = true) ∨
        (X.nextAt of = false ∧ ∃ s, X.siteAt of args [] = some s ∧ s.r = X.entry + i + 1))
  | .dispatch _ _ args rets, rest => X.nzAt oc = true ∧ od ≠ 0 ∧ ∃ s o, X.siteAt of args rets = some s ∧
      s.tgt = od ∧ X.fwdOff i s.r = some o ∧ Lands stop pa o rest
  | .ret _, _ => X.nzAt oc = true ∧
      if X.main then X.selfAt of = true ∧ X.pcAt od = some X.halt else od = 0 ∧ of = 1
  | .atom _, _ => False

/-- **A `JUMP oc od of` at offset `i`**, at `p` past its hints: never taken, the next offset at `p`; a
forward jump in the frame, its target at `p`; or by the head statement of `p`. -/
def JumpAtA (X : AlignCtx) (body : List Stmt) (al : ℕ → Option (List Stmt)) (i oc od of : ℕ) (p : List Stmt) :
    Prop :=
  (X.zeroAt oc = true ∧ Lands flowAtom al (i + 1) p) ∨
  (X.zeroAt oc = false ∧ fwdJ X i oc od of = true ∧ X.nzAt oc = true ∧ X.selfAt of = true ∧
    ∃ t o, X.pcAt od = some t ∧ X.fwdOff i t = some o ∧ Lands flowAtom al o p) ∨
  (X.zeroAt oc = false ∧ fwdJ X i oc od of = false ∧ ∃ (s : Stmt) (rest : List Stmt), p = s :: rest ∧
    HeadIn body s rest ∧ HeadAt flowAtom X al i oc od of s rest)

/-- **Offset `i` at `pos`**: its hints consume `pos`'s head atoms, the flow ones compiling its flow
hints one for one, then its instruction steps from the position past them. -/
def StepAtA (X : AlignCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (al : ℕ → Option (List Stmt)) (i : ℕ) (pos : List Stmt) : Prop :=
  ∃ (ins : OffsetInstruction) (as : List Atom) (p : List Stmt), code[i]? = some ins ∧ pos = as.map Stmt.atom ++ p ∧
    List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
    (((∀ oc od of, ins ≠ .jump oc od of) ∧ Lands flowAtom al (i + 1) p) ∨
      ∃ oc od of, ins = .jump oc od of ∧ JumpAtA X body al i oc od of p)

/-- **The alignment's interface**: `al o`, the body position at offset `o`, is the body at offset `0`,
and each offset with a position steps as `StepAtA` says. -/
structure AlignSpec (X : AlignCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (al : ℕ → Option (List Stmt)) : Prop where
  zero : al 0 = some body
  step : ∀ {i : ℕ} {pos : List Stmt}, al i = some pos → StepAtA X body code d al i pos

/-- A `KECCAK`. -/
def isKeccak : OffsetInstruction → Bool
  | .keccak .. => true
  | _ => false

/-- Hints whose last is a hinted value's (`keccakFree`). -/
def lastKf (hs : List Prover.Exec.Hint) : Bool :=
  match hs.getLast? with
  | some (.keccakFree _) => true
  | _ => false

/-- A hinted value's hint. -/
def isKf : Prover.Exec.Hint → Bool
  | .keccakFree _ => true
  | _ => false

/-- A `KECCAK` atom taking a hinted value. -/
def freeKAtom : Atom → Bool
  | .keccak _ _ _ _ flags => flags.free
  | _ => false

/-- **Each hinted value's hint is pinned to its `KECCAK`**: at an offset with a position whose instruction is a
`KECCAK` and whose last hint is a hinted value's, the position is atoms `as`, a flow atom `a` and a `KECCAK` atom
`κ` taking a hinted value, the flow atoms of `as ++ [a]` compiling the offset's flow hints one for one. -/
def PinOk (X : AlignCtx) (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint))
    (al : ℕ → Option (List Stmt)) : Prop :=
  ∀ {i : ℕ} {pos : List Stmt} {ins : OffsetInstruction}, al i = some pos → code[i]? = some ins →
    isKeccak ins = true → lastKf ((d.2.2.lookup (X.entry + i)).getD []) = true →
    ∃ (as : List Atom) (a κ : Atom) (p : List Stmt),
      pos = (as ++ [a, κ]).map Stmt.atom ++ p ∧ flowAtom a = true ∧ freeKAtom κ = true ∧
      List.Forall₂ (Pairs X) ((as ++ [a]).filter flowAtom)
        (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint)

/-- No hint of the advice is a hinted value's. -/
def noKf (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Bool := d.2.2.all fun p ↦ p.2.all fun h ↦ !isKf h

/-- **A function aligns with its body**: its context and advice pass `alignPre`, and positions at its
offsets meet the interface, each hinted value's hint pinned to its `KECCAK`. -/
def Aligned (X : AlignCtx) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) : Prop :=
  alignPre X d = true ∧ ∃ al, AlignSpec X body code d al ∧ PinOk X code d al

end

public section

/-! ## What it gives -/

/-- An entry a lookup finds is in the list. -/
theorem lookup_mem_snd {β : Type} : ∀ {l : List (ℕ × β)} {k : ℕ} {b : β}, l.lookup k = some b → ∃ q ∈ l, q.2 = b
  | [], _, _, h => by simp [List.lookup] at h
  | q :: l, k, b, h => by
    simp only [List.lookup] at h
    split at h
    · exact ⟨q, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨q', hq', he⟩ := lookup_mem_snd h
      exact ⟨q', List.mem_cons_of_mem _ hq', he⟩

/-- **Advice with no hinted value's hint pins at every position.** -/
theorem pinOk_of_noKf {X : AlignCtx} {code : List OffsetInstruction}
    {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {al : ℕ → Option (List Stmt)} (h : noKf d = true) :
    PinOk X code d al := fun {i _ _} _ _ _ hl ↦ by
  exfalso
  cases hlk : d.2.2.lookup (X.entry + i) with
  | none => rw [hlk] at hl; simp [lastKf] at hl
  | some L =>
    rw [hlk, Option.getD_some] at hl
    unfold lastKf at hl
    split at hl
    · rename_i S hS
      obtain ⟨q, hq, rfl⟩ := lookup_mem_snd hlk
      have := List.all_eq_true.mp (List.all_eq_true.mp h q hq) _ (List.mem_of_getLast? hS)
      simp [isKf] at this
    · cases hl

theorem flowAtom_pops {a : Atom} (h : flowAtom a = false) (rd : Reader) (σ : Val) : a.pops rd σ = [] := by
  cases a
  case hint hc => cases hc <;> simp_all [flowAtom, coreFlow, Atom.pops, Core.Hint.pops]
  all_goals rfl

theorem Zip.pos_head {z : Zip} {s : Stmt} {ss : List Stmt} (hz : z.cur = s :: ss) :
    z.pos = s :: (z.next ss).pos := by
  rw [Zip.next_eq]
  simp [Zip.pos, hz]

theorem Zip.enter_pos (z : Zip) (s : Stmt) (ss : List Stmt) (c : ℕ) :
    (z.enter s ss c).pos = subBlock s c ++ (z.next ss).pos := by
  rw [Zip.next_eq]
  simp [Zip.pos, Zip.enter]

theorem Skips.mono {stop stop' : Atom → Bool} (hst : ∀ a, stop a = false → stop' a = false) {p p' : List Stmt}
    (h : Skips stop p p') : Skips stop' p p' := by
  obtain ⟨as, has, hp⟩ := h
  exact ⟨as, fun a ha ↦ hst a (has a ha), hp⟩

theorem Lands.mono {stop stop' : Atom → Bool} (hst : ∀ a, stop a = false → stop' a = false)
    {pa : ℕ → Option (List Stmt)} {o : ℕ} {p : List Stmt} (h : Lands stop pa o p) : Lands stop' pa o p := by
  obtain ⟨p', hs, hat⟩ := h
  exact ⟨p', hs.mono hst, hat⟩

theorem Lands.of_eq (stop : Atom → Bool) {pa : ℕ → Option (List Stmt)} {o : ℕ} {p : List Stmt}
    (h : pa o = some p) : Lands stop pa o p :=
  ⟨p, ⟨[], by simp, rfl⟩, h⟩

/-- **`HeadAt` past fewer atoms**: a normalization skipping more atoms. -/
theorem HeadAt.mono {stop stop' : Atom → Bool} (hst : ∀ a, stop a = false → stop' a = false) {X : AlignCtx}
    {pa : ℕ → Option (List Stmt)} {i oc od of : ℕ} :
    ∀ {s : Stmt} {rest : List Stmt}, HeadAt stop X pa i oc od of s rest → HeadAt stop' X pa i oc od of s rest
  | .ite _ _ _, _, ⟨hl, hs, t, o, ht, ho, h1, h2⟩ => ⟨hl, hs, t, o, ht, ho, h1.mono hst, h2.mono hst⟩
  | .match_ _ _, _, ⟨hn, hs, a, ha, hax, h⟩ => ⟨hn, hs, a, ha, hax, fun j hj ↦
      let ⟨t, ht, hlt, hl⟩ := h j hj; ⟨t, ht, hlt, hl.mono hst⟩⟩
  | .call _ _ _, _, ⟨hn, s, t, o, hs, ht, he, ho, hl⟩ => ⟨hn, s, t, o, hs, ht, he, ho, hl.mono hst⟩
  | .callIf _ _ _, _, ⟨hl, t, ht, he, p, hp, hat, hc⟩ => ⟨hl, t, ht, he, p, hp.mono hst, hat, hc⟩
  | .dispatch _ _ _ _, _, ⟨hn, hd, s, o, hs, htg, ho, hl⟩ => ⟨hn, hd, s, o, hs, htg, ho, hl.mono hst⟩
  | .ret _, _, h => h
  | .atom _, _, h => h.elim

namespace AlignSpec

variable {X : AlignCtx} {body : List Stmt} {code : List OffsetInstruction}
  {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {al : ℕ → Option (List Stmt)}

/-- **An offset with a position is one of the code's.** -/
theorem code_at (hs : AlignSpec X body code d al) {o : ℕ} {pos : List Stmt} (hat : al o = some pos) :
    ∃ ins, code[o]? = some ins := by
  obtain ⟨ins, -, -, hins, -⟩ := hs.step hat
  exact ⟨ins, hins⟩

end AlignSpec

end

end LeanVM.Guest.Bridge
