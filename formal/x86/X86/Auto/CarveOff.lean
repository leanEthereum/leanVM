module

public import X86.Auto.Rules
public import X86.Auto.Cuts
public import X86.Sym.Sound.Vec

/-!
# Carving an element whose address the code forms with a displacement

`carveOk` takes only aliases at offset 0 of the element. A loop reading element `j - 1` through `base + 16 j` (the
address `-16(%r12,%r15)`, then `-8(...)`) names the register sum `base + 16 j`, 16 bytes past the element's base:
the executor reads both words through one alias at offset 16 plus the displacement (`SState.toPtr`). `aliasOkO`
decides an alias at any offset modulo affine forms; `At2H.carveO` is `At2H.carveH` with it. `auto_cutsO` is
`auto_cuts` whose carves also take aliases at offsets `0, 8, …, sz` (`carveCut`) and whose heads locate a born
value with forms only by its forms.

`At2H.walkAl16`: a walk from a cut whose frame is 16-byte aligned (`vmovdqa`/`vmovaps` on the frame): a template
carries no alignment, so the walk runs from `S.withAlign 0 4`.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- `B`'s alias `q` modulo affine forms: at offset `q.2.2` of a region whose base ghost `σ` gives. -/
def aliasOkO (σ : List (Nat × Sym)) (A B : Cut) (q : Sym × Nat × Int) : Bool :=
  match B.rs[q.2.1]?, tsub σ [] A B q.1 with
  | some (j, _), some t => linEq t (.bin .add .W64 (sv σ j) (.lit (BitVec.ofInt 64 q.2.2).toNat))
  | _, _ => false

theorem aliasO_of [Labels] {σ : List (Nat × Sym)} {A B : Cut} {g g' : Nat → BitVec 64} {d d' : MachineData}
    {ret ret' : BitVec 64} (hv : GOk σ [] (A.env g d ret) g') {q : Sym × Nat × Int} (h : aliasOkO σ A B q = true) :
    q.1.eval (B.env g' d' ret') = (B.env g' d' ret').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  unfold aliasOkO at h
  split at h
  · rename_i j n t hj ht
    have hb : (B.regions g')[q.2.1]? = some (g' j, n) := by rw [Cut.regions_get, hj]; rfl
    rw [tsub_eval hv ht, linEq_eval _ h, eval_add_lit, Env.base_eq (env := B.env g' d' ret') hb,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact congrArg (· + _) (hv j (by simp)).symm
  · cases h

/-- `carveOk` with aliases at any offset of the element (`aliasOkO`). -/
def carveOkO (A B : Cut2H) (j n h : Nat) (x : Sym) : Bool :=
  B.i == A.i && B.rs == A.rs ++ [(j, n)] && B.hregs == [(A.rs.length, h)] &&
    edgeOk2H [(j, x)] A B A.rs.length A.toCut2.S [] &&
    B.aliases.all (aliasOkO (infer [(j, x)] [] A.toCut B.toCut A.toCut2.S) A.toCut B.toCut)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk from a cut, its frame 16-byte aligned.** -/
theorem At2H.walkAl16 {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2H k m0 fsz O A P g st) (hal : (g 17).toNat % 2 ^ 4 = 0) {lv : List Leaf}
    (hw : run code jt cuts A.i (A.toCut2.S.withAlign 0 4) = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (stepX) R st') lv)
    (h0 : A.rs[0]? = some (17, fsz + 8)) : Eventually (stepX) R st :=
  walk_then hp hw hA.wf hret hA.pc (hA.m.withAlign (by
    rw [Env.base_eq (b := g 17) (n := fsz + 8) (by show (A.regions g)[0]? = _; rw [Cut.regions_get, h0]; rfl)]
    exact hal)) cont

/-- **An element carved** at a cut, its aliases at any offset: region `(j, n)` at `x` inside heap range `h`. -/
theorem At2H.carveO (hA : At2H k m0 fsz O A P g st) (j n h : Nat) (x : Sym) (hok : carveOkO A B j n h x = true)
    {y : BitVec 64 × Nat} (hy : (A.H k g st.data)[h]? = some y)
    (hel : Within (carveG A B j x (A.envAt k g st.data) j) n y.1 y.2)
    (hP : P' (carveG A B j x (A.envAt k g st.data)) st.data) :
    At2H k m0 fsz O B P' (carveG A B j x (A.envAt k g st.data)) st := by
  simp only [carveOkO, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hi, hrs⟩, hh⟩, he⟩, hal⟩ := hok
  refine hA.next hA.m (hA.pc.trans (by rw [hi])) he (fun q hq b n' hb => ?_)
    (pw_one (by rw [hrs, List.length_append]; exact Nat.le_refl _))
    (fun q hq => aliasO_of (fun _ _ => rfl) (List.all_eq_true.mp hal q hq)) hP
  rw [hh, List.mem_singleton] at hq
  subst hq
  rw [Cut.regions_get, hrs, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hb
  simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨y, hy, hel⟩

end

/-- A carve's template: `A` with region `(g, sz)` at `x` from heap range `h`, its aliases the register forms of
`x + o` at offset `o`, `o = 0, 8, …, sz`. -/
def carveCut (A : Cut2H) (g : Nat) (x : Sym) (sz h : Nat) : Cut2H :=
  let r := A.rs.length
  let al : List (Sym × Nat × Int) := (List.range (sz / 8 + 1)).flatMap fun i =>
    (aliasCands A.toCut2.S (.bin .add .W64 x (.lit (8 * i)))).map fun t => (t, r, ((8 * i : Nat) : Int))
  { A with rs := A.rs ++ [(g, sz)], hregs := [(r, h)], aliases := al }

namespace Skel

variable (sk : Skel)

/-- `infer1` with carves by `carveCut` (their walks' call returns where they say), and a value born at a head with
forms located only by the forms (at the first edge it may coincide with a register: `j = n` in RSI, never stepped). -/
def infer1O (cs : List Cut2H) (j : Nat) : CutKind → Option Cut2H
  | .carve src g x sz h => (cs[src]?).map fun A =>
    let c := carveCut A g x sz h
    { c with ret := retOf sk.code sk.jumps sk.stops c }
  | c@(.head _ _ init _ forms _ _) => (sk.infer1 cs j c).map fun B => if forms.isEmpty then B else
    { B with regs := B.regs.filter fun q => !(init.any fun p => q.2 == .var p.1) }
  | c => sk.infer1 cs j c

/-- `round` with `infer1O`. -/
def roundO (cs : List Cut2H) : List Cut2H :=
  let cs1 := sk.cuts.zipIdx.foldl (fun acc q => acc.set (q.2 + 1) ((sk.infer1O acc q.2 q.1).getD sk.entry)) cs
  let cs2 := sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. => acc.set (q.2 + 1) (sk.prune1 cs1 q.2 (acc[q.2 + 1]?.getD sk.entry))
    | _ => acc) cs1
  sk.cuts.zipIdx.foldl (fun acc q => match q.1 with
    | .head .. => acc
    | _ => acc.set (q.2 + 1) ((sk.infer1O acc q.2 q.1).getD sk.entry)) cs2

def fixO : Nat → List Cut2H → List Cut2H
  | 0, cs => cs
  | n + 1, cs => let cs' := sk.roundO cs; if (cs'.zip cs).all fun p => cutEq p.1 p.2 then cs else fixO n cs'

end Skel

def autoCutsO (sk : Skel) : List Cut2H := (sk.fixO 8 (sk.entry :: sk.cuts.map fun _ => sk.entry)).drop 1

end

/-- `auto_cutsO [c₁, …] := sk`: `auto_cuts` with carves at any offset (`carveCut`). -/
syntax (name := autoCutsOCmd) "auto_cutsO " "[" ident,* "]" " := " term : command

open Lean in
macro_rules
  | `(auto_cutsO [$ns,*] := $t) => do
    let names := ns.getElems.toList.map (·.getId)
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addCuts $(quote names) (X86.Auto.autoCutsO $t))

end X86.Auto
