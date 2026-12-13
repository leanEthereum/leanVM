/-
  Guest.Emit.ShareK

  The sharing check as a companion of the emitter's kernel walk (`EmitKH.lean`): each value a path
  names holds its cell's word, from the emitter's own scope.
-/

module

public import Guest.Emit.CplK
public import Guest.Emit.HooksMap
public import Guest.BytecodeLevel.ShareW
import Mathlib.Util.CompileInductive
import Mathlib.Tactic.Set

/-!
# Sharing on the emitter's walk

`ShareOk.path` asks, on every returning path, for one word per cell that every value the path
names holds. The companion `SC` builds that binding as the emitter walks: the values named on
every path to here (`vn`), the cells a value claimed on some path or a fixed constant holds
(`pend`), and the core loads every path to here ran, by their output cell (`lk`, scoped like the
emitter's `Scope`).

A value named (`nm`) is a hit when every path named it; in a cell below `2` it is named; in a cell
`pend` lacks it claims the cell; in a cell of `pend` it needs a justification that its word is the
cell's: only atoms that emit nothing are justified, so the emitter's scope after the statement is
the one its plumbing left: a constant the scope's `SET` holds, or a fixed cell's constant; a sum or
product whose identical instruction dominates (a product not of a frame address: `emitFa`'s product
is plumbing); a load a dominating core load of the same cells and offset gave (`lk`); a copy within
one cell of a value named. Each value first named on a path passes `ShareW.valOk` (`vk`), each range
check's temporaries and frame run are listed (`ShareW.listedA`).

A core load is filed in `lk` only if its output cell is in the function's hint `lkc`: filing fewer
loads is always sound, and few loads are ever used.

A join keeps the values named on every branch and the cells claimed on any; a `match`'s running
companion starts empty (`top`). The hooks read the emitter's states' scope and sites alone, never
their output, and the cells through the emitter's own cell function.

Written for the kernel, whose cost is its reduction steps and the terms it instantiates: `Bool.rec`
for every test; a hit tested first and returning the companion unchanged, a miss taken apart in
`nmMiss`; an atom's and a statement's cases closed terms (`atomS`, `stmtS`), so that unfolding
them copies none; the companion never forced.

Each statement's site is checked as the walk pops it (`chk`): its pooled constants are fixed cells
of those constants, so their `SET`s hold of the cells' words.

`emitOkK2CLS` is `emitOkK2CL` with this companion beside completeness's, its verdict and the
function's static lists (`staticsK`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

namespace ShareK

open BytecodeLevel

/-- What the companion reads of the function: its cells and lists (`ShareW.Fx`), its fixed cells
with a constant (`statK`, a bit set), their constants by cell (`stat`, `BytecodeLevel.statCst`, which
`listsOk` builds), the cells no value but a
listed temporary may take (`bad`: the fixed frame pointer cells and the temporaries'), and the
output cells of the core loads to file (`lkc`). -/
structure SQ where
  F : ShareW.Fx
  statK : ℕ
  stat : Trie (ℕ × ℕ)
  bad : ℕ
  lkc : ℕ

/-- **The sharing companion**: the values named on every path (`vn`) and the cells claimed on some
path or fixed (`pend`), tagged bit sets; the core loads by output cell (`lk`); the verdict; and
whether a `match`'s running companion has no arm yet (`top`). -/
structure SC where
  vn : ℕ
  pend : ℕ
  lk : Trie (List (ℕ × ℕ))
  ok : Bool
  top : Bool

section Name

variable (q : SQ) (cl : Core.V → ℕ)

/-- Fixed cell `c` holds the constant of limbs `(k0, k1)`. -/
noncomputable def statC (c k0 k1 : ℕ) : Bool :=
  match getF q.stat c with
  | some (a, b) => Nat.beq a k0 && Nat.beq b k1
  | none => false

/-- Cell `c` is in the frame or the next frame's. -/
def inFr (c : ℕ) : Bool := Bool.rec (ShareW.memN c q.F.nx) true (Nat.blt c q.F.fs)

/-- `ShareW.valOk q.F u c`, the temporaries' and frame pointers' cells tested together first. -/
noncomputable def vk (u : Core.V) (c : ℕ) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec true (Bool.rec (listedT q.F.tt u c) false (bitN q.F.fpg c))
    (bitN q.bad c)) (inFr q c)) (ShareW.vnOk u)

/-- The verdict and a check. -/
def andOk (b : Bool) (c : SC) : SC := ⟨c.vn, c.pend, c.lk, c.ok && b, c.top⟩

/-- A value named first on the path, `cu` its cell: in a cell below `2` named; in a cell `pend`
lacks claimed; else justified by `j`. Its static facts checked (`vk`). -/
noncomputable def nmMiss (u : Core.V) (j : ℕ → Bool) (cu : ℕ) (c : SC) : SC :=
  SC.casesOn (motive := fun _ ↦ SC) c fun vn pend lk ok top ↦
  Bool.rec
    (Bool.rec
      ⟨ShareW.setT vn u.idx, ShareW.setT pend cu, lk, Bool.rec false ok (vk q u cu), top⟩
      ⟨ShareW.setT vn u.idx, pend, lk, Bool.rec false (Bool.rec false ok (j cu)) (vk q u cu), top⟩
      (ShareW.bitT pend cu))
    ⟨ShareW.setT vn u.idx, pend, lk, Bool.rec false ok (vk q u cu), top⟩
    (Nat.blt cu 2)

/-- **A value named**, `j` its justification given its cell: a hit when every path named it (the
value `V.n` of its number); else `nmMiss`. -/
noncomputable def nm (u : Core.V) (j : ℕ → Bool) (c : SC) : SC :=
  Bool.rec (nmMiss q u j (cl u) c) (Bool.rec (andOk false c) c (ShareW.vnOk u)) (ShareW.bitT c.vn u.idx)

/-- No justification. -/
def no (_ : ℕ) : Bool := false

/-- Values named with no justification. -/
noncomputable def nmL (us : List Core.V) (c : SC) : SC :=
  List.rec (motive := fun _ ↦ SC → SC) (fun c ↦ c) (fun u _ r c ↦ r (nm q cl u no c)) us c

/-- `w` named on every path, in a cell from `2`. -/
noncomputable def inV (c : SC) (w : Core.V) : Bool := ShareW.bitT c.vn w.idx && Nat.ble 2 (cl w)

/-- A dominating core load of `(p, off)` into cell `d`. -/
noncomputable def lkHas (lk : Trie (List (ℕ × ℕ))) (d p off : ℕ) : Bool :=
  match getF lk d with
  | some l => l.any fun e ↦ Nat.beq e.1 p && Nat.beq e.2 off
  | none => false

/-- A core load of `(p, off)` into cell `d` filed. -/
noncomputable def lkAdd (lk : Trie (List (ℕ × ℕ))) (d p off : ℕ) : Trie (List (ℕ × ℕ)) :=
  bif ShareW.keyable d then setF ((p, off) :: (getF lk d).getD []) indexDepth lk d else lk

/-- Core load `d = [p + off]` at site `s` filed, if it emitted its `DEREF`, its output cell is
hinted and both cells are from `2`. -/
noncomputable def fileLd (s : Site) (d p : Core.V) (off : ℕ) (c : SC) : SC :=
  Bool.rec c
    (Bool.rec
      (Bool.rec c ⟨c.vn, c.pend, lkAdd c.lk (cl d) (cl p) off, c.ok, c.top⟩
        (Nat.ble 2 (cl d) && Nat.ble 2 (cl p)))
      c (Nat.beq s.form 1))
    (bitN q.lkc (cl d))

end Name

/-- What an atom's or a statement's case of the companion takes. -/
abbrev SK := SQ → (Core.V → ℕ) → Site → St → SC → SC

/-- **An atom's values named** at its site `s`, `st'` the emitter's state after it (its scope the
one its plumbing left when it emits nothing); its temporaries and run listed; a core load filed.
Each case is closed, so that unfolding `atomS` copies none of them. -/
noncomputable def atomS (q : SQ) (cl : Core.V → ℕ) (s : Site) (st' : St) (a : Core.Atom) (c : SC) : SC :=
  Core.Atom.casesOn (motive := fun _ ↦ SK) a
    (fun d x q cl s st' c ↦ nm q cl d (fun cu ↦ statC q cu (limbNat x 0) (limbNat x 1) ||
      (Nat.beq s.form 1 && availSet st'.sc cu (.lit (limbNat x 0) (limbNat x 1)))) c)
    (fun d x y q cl s st' c ↦ nm q cl y no (nm q cl x no (nm q cl d (fun cu ↦ Nat.beq s.form 1 &&
      inV cl c x && inV cl c y && availXor st'.sc cu (cl x) (cl y)) c)))
    (fun d x y q cl s st' c ↦ nm q cl y no (nm q cl x no (nm q cl d (fun cu ↦ Nat.beq s.form 1 &&
      inV cl c x && inV cl c y && availMul st'.sc cu (cl x) (cl y) &&
      Option.casesOn (motive := fun _ ↦ Bool) (getF st'.sc.fa cu) true fun _ ↦ false) c)))
    (fun d s' q cl _ _ c ↦ nm q cl s' (fun cu ↦ Nat.beq (cl d) cu && ShareW.bitT c.vn d.idx)
      (nm q cl d (fun cu ↦ Nat.beq (cl s') cu && ShareW.bitT c.vn s'.idx) c))
    (fun d p off q cl s _ c ↦ fileLd q cl s d p off
      (nm q cl p no (nm q cl d (fun cu ↦ Nat.beq s.form 1 && inV cl c p && lkHas c.lk cu (cl p) off) c)))
    (fun x y q cl _ _ c ↦ nm q cl y no (nm q cl x no c))
    (fun x i p q cl _ _ c ↦ nm q cl p no (nm q cl i no (nm q cl x no c)))
    (fun x y t1 t2 k q cl _ _ c ↦ andOk (ShareW.listedA q.F (.rangeCheck x y t1 t2 k))
      (nm q cl k no (nm q cl y no (nm q cl x no c))))
    (fun x y q cl _ _ c ↦ nm q cl y no (nm q cl x no c))
    (fun ins outs _ q cl _ _ c ↦ nmL q cl outs (nmL q cl ins c))
    (fun p run q cl _ _ c ↦ andOk (ShareW.listedA q.F (.frameAddr p run)) (nmL q cl (p :: run) c))
    (fun h q cl _ _ c ↦ nmL q cl h.vals c)
    (fun t p q cl _ _ c ↦ andOk (ShareW.listedA q.F (.touch t p)) (nm q cl p no c))
    q cl s st' c

/-- A statement that does not branch, at its site `s`, `st'` the emitter's state after it. -/
noncomputable def stmtS (q : SQ) (cl : Core.V → ℕ) (s : Site) (st' : St) (t : Core.Stmt) (c : SC) : SC :=
  Core.Stmt.casesOn (motive_1 := fun _ ↦ SK) t
    (fun a q cl s st' c ↦ atomS q cl s st' a c)
    (fun _ _ _ _ _ _ _ c ↦ andOk false c)
    (fun _ _ _ _ _ _ c ↦ andOk false c)
    (fun _ args rets q cl _ _ c ↦ nmL q cl rets (nmL q cl args c))
    (fun cv _ args q cl _ _ c ↦ nmL q cl args (nm q cl cv no c))
    (fun x _ args rets q cl _ _ c ↦ nmL q cl rets (nmL q cl args (nm q cl x no c)))
    (fun vs q cl _ _ c ↦ nmL q cl vs c)
    q cl s st' c

/-- A pooled constant is a fixed cell of that constant. -/
noncomputable def constOk (q : SQ) (p : Plumb) : Bool :=
  match p with
  | .const c k0 k1 => statC q c k0 k1
  | _ => true

/-- Pooled constants `ps` are fixed cells of those constants. -/
noncomputable def constsOk (q : SQ) (ps : List Plumb) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ Bool.rec false r (constOk q p)) ps

/-- A site's pooled constants are fixed cells of those constants. -/
noncomputable def siteOk (q : SQ) (s : Site) : Bool := Bool.rec false (constsOk q s.mid) (constsOk q s.pre)

/-- The companion, its verdict failed unless site `s` passes `siteOk`. -/
noncomputable def chk (q : SQ) (s : Site) (c : SC) : SC := Bool.rec (andOk false c) c (siteOk q s)

/-- **The sharing hooks.** A statement's site is checked (`chk`); a branch's selector is named at
its header; a block starts from the header's companion; a join keeps the values named on every
branch, the cells claimed on any, the header's loads. -/
noncomputable def hooks (q : SQ) (cl : Core.V → ℕ) : Hooks SC where
  stmt t st st' c := (fun s ↦ stmtS q cl s st' t (chk q s c)) (pop st).1
  iteIn cv st _ c := nm q cl cv no (chk q (pop st).1 c)
  iteElse _ _ c2 cA := ⟨c2.vn, c2.pend, c2.lk, cA.ok, false⟩
  iteEnd1 _ c2 cA := ⟨Nat.land c2.vn cA.vn, Nat.lor c2.pend cA.pend, c2.lk, cA.ok, false⟩
  iteEnd _ _ c2 cA cB := ⟨Nat.land cA.vn cB.vn, Nat.lor cA.pend cB.pend, c2.lk, cB.ok, false⟩
  matchIn x st _ c := match nm q cl x no (chk q (pop st).1 c) with
    | c' => ⟨c'.vn, c'.pend, c'.lk, c'.ok, true⟩
  armIn c0 r := ⟨c0.vn, c0.pend, c0.lk, r.ok, false⟩
  armOut _ _ c0 r a := ⟨bif r.top then a.vn else Nat.land r.vn a.vn, Nat.lor r.pend a.pend, c0.lk, a.ok, false⟩
  matchOut c r := ⟨r.vn, r.pend, c.lk, r.ok, false⟩
  nil _ c := c

/-- The fixed cells with a constant, as a bit set. -/
noncomputable def statKOf (P : BytecodeLevel.Plumb) : ℕ :=
  bitsOf (P.stat.filterMap fun e ↦ match e.2 with
    | .k _ _ => some e.1
    | .fpg _ => none)

/-- What the companion reads of function `cf` at choices `A`, its cells through `cl`, the output
cells of the core loads to file `lkc`. -/
noncomputable def sqOf (cf : Core.Fn) (A : Choices) (P : BytecodeLevel.Plumb) (cl : ℕ → ℕ) (lkc : ℕ) : SQ :=
  match ShareW.fx cf P A.fs cl with
  | F => ⟨F, statKOf P, BytecodeLevel.statCst P, Nat.lor F.fpg F.tc, lkc⟩

/-- The companion at a function's entry: the fixed cells claimed, its parameters named. -/
noncomputable def c0Of (q : SQ) (cl : Core.V → ℕ) (cf : Core.Fn) : SC :=
  nmL q cl cf.params ⟨0, Nat.shiftLeft q.statK 64, .nil, true, false⟩

/-- `l.all f` on the recursor. -/
def allK (f : ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun c _ r ↦ Bool.rec false r (f c)) l

/-- **The function's lists**: the fixed cells, temporaries, runs, call sites and table targets as `listsOk` and
`apartOkL` check them, no value's cell among `l` (the choices' cells, which `CellsOk` bounds) a call site's or a
table target's, and in `main` every one below `mc`. -/
noncomputable def staticsK (C : Cert) (P : BytecodeLevel.Plumb) (fs : ℕ) (main : Bool) (mc : ℕ) (l : List ℕ) : Bool :=
  BytecodeLevel.listsOk P fs && BytecodeLevel.apartOkL C P main mc &&
    natSeq (BytecodeLevel.bitsOf (BytecodeLevel.siteCells P ++ P.arms.map fun a ↦ a.2.1)) (fun sa ↦
      allK (fun c ↦ !BytecodeLevel.bitN sa c && (bif main then Nat.blt c mc else true)) l)

end ShareK

open CplK in
/-- **The emitter's check, completeness's and sharing's in one run**: `emitOkK2CL`'s walk with the
sharing companion beside the completeness one, its verdict and the static lists (`staticsK`); the cells read through
`cl`, which `ck` checks; `main` whether it is `main`, `mc` `main`'s bound on its cells, `lkc` the core loads to file. -/
noncomputable def emitOkK2CLS (X : Ctx) (jt : Trie ℕ) (cf : Core.Fn) (A : Choices) (code : List OffsetInstruction)
    (fresh : Bool) (C : Cert) (ss : List Sig) (P : BytecodeLevel.Plumb) (acs : List (ℕ × List (List ℕ)))
    (selfs : List (FnId × List ℕ)) (cl : Core.V → ℕ) (ck : Bool) (main : Bool) (mc lkc : ℕ) : Bool :=
  BytecodeLevel.lastOkC cf.body &&
    (bif has A.fp0 then statFpg (qOf cf A P selfs acs) A.fp0 0 else true) &&
    ck && ShareK.staticsK C P A.fs main mc A.locs &&
    ((fun sq : ShareK.SQ ↦
        cf.params.all (fun v ↦ Nat.blt (cl v) A.fs) &&
        (fun q : (St × CplK.CS × ShareK.SC) × Bool ↦
            finalOk X jt code fresh q.1.1 && finalC P q.1.2.1 && q.1.2.2.ok && q.2)
          (walkCutsH ((hooks X cl cf.params.length (qOf cf A P selfs acs)).prod (ShareK.hooks sq cl)) X cl A.fs
            cf.params.length cf.body 0 X.cuts true
            (init cf.params.length X.main A.fp0 A.sites,
              c0Of cf A X (qOf cf A P selfs acs), ShareK.c0Of sq cl cf)))
        (ShareK.sqOf cf A P (fun i ↦ cl ⟨[], 0, i⟩) lkc) &&
        retOkK cf C && arityOkK cf ss && entryOkR cf C A cl)


/-- **`emitOkK2CLS` decides `emitOkK2CL`**: the paired walk's completeness companion and cuts are the
walk's with the completeness hooks alone. -/
theorem ShareK.emitOkK2CL_of_CLS {X : Ctx} {jt : Trie ℕ} {cf : Core.Fn} {A : Choices} {code : List OffsetInstruction}
    {fresh : Bool} {C : Cert} {ss : List Sig} {P : BytecodeLevel.Plumb} {acs : List (ℕ × List (List ℕ))}
    {selfs : List (FnId × List ℕ)} {cl : Core.V → ℕ} {ck : Bool} {main : Bool} {mc lkc : ℕ}
    (h : emitOkK2CLS X jt cf A code fresh C ss P acs selfs cl ck main mc lkc = true) :
    emitOkK2CL X jt cf A code fresh C ss P acs selfs cl ck = true := by
  unfold emitOkK2CLS at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hlast, hfp⟩, hT⟩, -⟩, ⟨⟨⟨⟨-, ⟨⟨⟨hfo, hfc⟩, -⟩, hcut⟩⟩, hret⟩, har⟩, hen⟩⟩ := h
  set np := cf.params.length
  set H1 := CplK.hooks X cl np (CplK.qOf cf A P selfs acs)
  set H2 := ShareK.hooks (ShareK.sqOf cf A P (fun i ↦ cl ⟨[], 0, i⟩) lkc) cl
  set p1 : St × CplK.CS := (init np X.main A.fp0 A.sites, CplK.c0Of cf A X (CplK.qOf cf A P selfs acs))
  set p : St × CplK.CS × ShareK.SC := (p1.1, p1.2, ShareK.c0Of (ShareK.sqOf cf A P (fun i ↦ cl ⟨[], 0, i⟩) lkc) cl cf)
  have e1 : (walkCutsH H1 X cl A.fs np cf.body 0 X.cuts true p1).1 =
      ((walkCutsH (H1.prod H2) X cl A.fs np cf.body 0 X.cuts true p).1.1,
        (walkCutsH (H1.prod H2) X cl A.fs np cf.body 0 X.cuts true p).1.2.1) := by
    rw [walkCutsH_fst, walkCutsH_fst]
    exact (walkLH_map (Hooks.hom_fst H1 H2) X cl A.fs np cf.body p).symm
  have e2 : (walkCutsH H1 X cl A.fs np cf.body 0 X.cuts true p1).2 =
      (walkCutsH (H1.prod H2) X cl A.fs np cf.body 0 X.cuts true p).2 := by
    rw [walkCutsH_snd, walkCutsH_snd]
  unfold emitOkK2CL
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hlast, hfp⟩, hT⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, hret⟩, har⟩, hen⟩
  · rw [e1]; exact hfo
  · rw [e1]; exact hfc
  · rw [e2]; exact hcut

end
end LeanVM.Guest.Emit
