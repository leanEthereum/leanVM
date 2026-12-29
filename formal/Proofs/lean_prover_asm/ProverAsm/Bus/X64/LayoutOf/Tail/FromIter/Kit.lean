module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Tree
import ProverAsm.Heavy

/-!
# The steps of `from_iter`

At a cut the heap is closed. It has a fact of the ghosts and a fact `Q` of the
memory that depends on the blocks alone.

- `pk_open`: some bytes of a block open, for the loads and stores of the next walk;
- `pk_leaf`: a leaf of that walk, at a closed cut. The memory is then the one before but for the open bytes, and there
  too if the walk stores nothing in them (`pk_read`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks inRegions_one inRegions_nil)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut)

@[expose] public section

/-- The function's regions: the frame, the result, the GOT slots. -/
abbrev AtF [Host] (z : Pm) (k : Nat) := AtO z k 4 [1]

/-- The ghost of an opened place. -/
def σp (x : Sym) (o : Nat) : List (Nat × Sym) := [(60, .bin .add .W64 x (.lit o))]

/-- The check of an opening. -/
def pkCk (F : Nat) (A : Cut2) (x : Sym) (o n : Nat) : Bool :=
  toOk F 4 [1] A (pk0 A n) (σp x o) A.S && decide (A.rs.length = 4) &&
    decide (tsub (σp x o) [] A.toCut (pk0 A n).toCut x = some x)

/-- The check of a leaf that stores nothing in the opened bytes. -/
def rdOk (F : Nat) (A B : Cut2) (x : Sym) (o n : Nat) (σ : List (Nat × Sym)) (Sy : SState) : Bool :=
  toOk F 4 [1] (pk A x o n) B σ Sy

/-- The check of a leaf that may store there. -/
def wrOk (F : Nat) (A B : Cut2) (x : Sym) (o n : Nat) (σ : List (Nat × Sym)) (Sy : SState) : Bool :=
  edgeOk2 σ (pk A x o n) B 4 Sy [(0, 0, F), (4, 0, n)] && edgeCk F 4 [1] (pk A x o n) B σ 4 [(0, 0, F), (4, 0, n)]

/-- `d` has the bytes of `d0` in the blocks `bl`, but for the `n` from `a`. -/
def Was (bl : List Blk) (a : BitVec 64) (n : Nat) (d0 d : DataMem) : Prop :=
  ∀ y, InRegions bl y → ¬ InRange a n y → d.get? y = d0.get? y

/-- `d` has the bytes of `d0` in the blocks `bl`. -/
def Eqs (bl : List Blk) (d0 d : DataMem) : Prop := ∀ y, InRegions bl y → d.get? y = d0.get? y

/-- **A fact of the ghosts `js` alone.** -/
def Dep (js : List Nat) (R : (Nat → BitVec 64) → Prop) : Prop :=
  ∀ g g' : Nat → BitVec 64, (∀ j ∈ js, g' j = g j) → R g → R g'

/-- The check that `σ` gives none of the ghosts `js` a value. -/
def noG (σ : List (Nat × Sym)) (js : List Nat) : Bool := js.all fun j ↦ decide (j ≠ 60) && (σ.lookup j).isNone

/-- **What the code reads**: the blocks `T` of the trees, with the bytes of `D`, are among the blocks `bl`; `Q` depends
on `bl` alone and says so. -/
structure Rd [Host] (z : Pm) (k : Nat) (T : List Blk) (D : DataMem) (bl : List Blk) (Q : DataMem → Prop) : Prop where
  hp : Placed ProverX64V3Clmul.Bus.LeafCoordFromIter.code k
  hz : z.Ok
  hF : z.F = 272
  hT : Blks T
  hL : Loc bl [] Q
  hD : ∀ d, Q d → ∀ y, InRegions T y → d.get? y = D.get? y
  hb : ∀ y, InRegions T y → InRegions bl y

end

public section

variable [Host] {z : Pm} {k n o : Nat} {A B : Cut2} {x : Sym} {bl bl' : List Blk} {a : BitVec 64}
  {G G' : (Nat → BitVec 64) → Prop} {Q Q' : DataMem → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
  {σ : List (Nat × Sym)}

omit [Host] in
theorem blks_pk (h : A.rs.length = 4) (g : Nat → BitVec 64) : blks 4 (pk A x o n) g = [(g 60, n)] := by
  show (List.map (fun p : Nat × Nat ↦ (g p.1, p.2)) (A.rs ++ [(60, n)])).drop 4 = _
  rw [List.map_append, List.drop_append_of_le_length (by rw [List.length_map, h]),
    List.drop_eq_nil_of_le (by rw [List.length_map, h])]
  rfl

omit [Host] in
theorem blks_closed (h : A.rs.length = 4) (g : Nat → BitVec 64) : blks 4 A g = [] :=
  List.drop_eq_nil_of_le (by rw [Cut.regions, List.length_map, h])

theorem base_pk (h : A.rs.length = 4) (g : Nat → BitVec 64) (d : MachineData) :
    ((pk A x o n).envAt k g d).base 4 = g 60 := by
  refine Env.base_eq (env := (pk A x o n).envAt k g d) (n := n) ?_
  have h1 : (((pk A x o n).regions g).drop 4)[0]? = some (g 60, n) := by
    rw [show ((pk A x o n).regions g).drop 4 = _ from blks_pk h g]
    rfl
  rwa [List.getElem?_drop, Nat.add_zero] at h1

/-- **Bytes of a block open**: `n` from `a`, which is `o` after the value of `x`. -/
theorem pk_open (hz : z.Ok) (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st) (hck : pkCk z.F A x o n = true)
    (hx : off (x.eval (A.envAt k g st.data)) o = a) (h0 : 0 < n) (hw : a.toNat + n ≤ 2 ^ 64)
    (hin : ∀ y, InRange a n y → InRegions bl y) :
    ∃ g', AtF z k (pk A x o n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n st.data.dmem d) g' st ∧ g' 60 = a ∧
      ∀ j, j ≠ 60 → g' j = g j := by
  simp only [pkCk, Bool.and_eq_true, toOk, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨h1, h2⟩, hl⟩, ht⟩ := hck
  have h60 : gOf (σp x o) (A.envAt k g st.data) 60 = a :=
    (gOf_some (v := .bin .add .W64 x (.lit o)) rfl).trans (add_off.trans hx)
  have hne : ∀ j, j ≠ 60 → gOf (σp x o) (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_cut (by simp [σp, hj])
  have hb0 : blks 4 (pk0 A n) (gOf (σp x o) (A.envAt k g st.data)) = [(a, n)] := by
    rw [← h60]
    exact blks_pk (x := x) (o := o) hl _
  have hB : AtF z k (pk0 A n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n st.data.dmem d)
      (gOf (σp x o) (A.envAt k g st.data)) st := by
    refine AtO.edge hz hA hA.m hA.pc h1 h2 fun σ' H ↦ ?_
    rw [hb0]
    rw [blks_closed hl] at H
    refine H.move .rfl ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩ fun d hd y hy hn ↦
      hd y hy fun h ↦ hn (inRegions_one.mp h)
    rw [List.mem_singleton] at hr
    subst hr
    exact ⟨h0, hw, hin⟩
  refine ⟨_, ⟨hB.pc, hB.fixed, hB.wf, { hB.m with
    aliases := fun x' r o' hlk ↦ ?_ }, hB.kept, hB.frame, hB.outer, hB.born, hB.p⟩, h60, hne⟩
  have hlk : List.lookup x' [(x, 4, -(o : Int))] = some (r, o') := hlk
  by_cases he : x' = x
  swap
  · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr he] at hlk
    cases hlk
  subst he
  rw [List.lookup_cons_self, Option.some.injEq, Prod.mk.injEq] at hlk
  obtain ⟨rfl, rfl⟩ := hlk
  have hv : GOk (σp x' o) [] (A.env g st.data (Host.addrOf (k + A.ret)).toBitVec) (gOf
      (σp x' o) (A.envAt k g st.data)) := fun _ _ => rfl
  have he := tsub_eval (g' := gOf (σp x' o) (A.envAt k g st.data)) (d' := st.data)
    (ret' := (Host.addrOf (k + (pk0 A n).ret)).toBitVec) hv ht
  refine (show x'.eval ((pk0 A n).envAt k _ st.data) = x'.eval (A.envAt k g st.data) from he).trans ?_
  have hb := base_pk (x := x') (o := o) (n := n) (k := k) hl (gOf (σp x' o) (A.envAt k g st.data)) st.data
  rw [h60] at hb
  refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-(o : Int))) hb.symm)
  rw [← hx, off, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  exact (BitVec.add_sub_cancel _ _).symm.trans (BitVec.sub_eq_add_neg _ _)

/-- **A leaf of a walk with open bytes**, at the closed cut `B`. -/
theorem pk_leaf (hz : z.Ok) (hl : A.rs.length = 4)
    {d0 : DataMem} (hA : AtF z k (pk A x o n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n d0 d) g st) (h60 : g 60 = a)
    (hm : Match ((pk A x o n).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : wrOk z.F A B x o n σ Sy = true) (hB : B.rs.length = 4) (hp : bl'.Perm bl)
    (hG : G' (gOf σ ((pk A x o n).envAt k g st.data))) (hL : Loc bl' [] Q')
    (hQ : Was bl a n d0 st1.data.dmem → Q' st1.data.dmem) :
    AtF z k B (fun _ ↦ bl') (fun g d ↦ G' g ∧ Q' d) (gOf σ ((pk A x o n).envAt k g st.data)) st1 := by
  rw [wrOk, Bool.and_eq_true] at hck
  refine AtO.edge hz hA hm hpc hck.1 hck.2 fun σ' H ↦ ?_
  rw [blks_closed hB]
  rw [blks_pk hl, h60] at H
  have hw := H.box _ fun _ _ _ ↦ rfl
  exact H.move hp opIn_nil fun d hd ↦ ⟨hG, hL _ _ hd (hQ hw)⟩

/-- **A leaf of a walk that only reads the open bytes.** -/
theorem pk_read (hz : z.Ok) (hl : A.rs.length = 4) {d0 : DataMem} (h0 : st.data.dmem = d0)
    (hA : AtF z k (pk A x o n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n d0 d) g st) (h60 : g 60 = a)
    (hm : Match ((pk A x o n).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : rdOk z.F A B x o n σ Sy = true) (hB : B.rs.length = 4)
    (hG : G' (gOf σ ((pk A x o n).envAt k g st.data))) (hL : Loc bl [] Q) (hQ : Q d0) :
    AtF z k B (fun _ ↦ bl) (fun g d ↦ G' g ∧ Q d) (gOf σ ((pk A x o n).envAt k g st.data)) st1 := by
  rw [rdOk, toOk, Bool.and_eq_true] at hck
  obtain ⟨c1, c2⟩ := hck
  refine AtO.edge hz hA hm hpc c1 c2 fun σ' H ↦ ?_
  rw [blks_closed hB]
  rw [blks_pk hl, h60] at H
  have hw := H.box _ fun _ _ _ ↦ rfl
  have hr : rsOk z.F 4 (pk A x o n) = true := by
    simp only [edgeCk, Bool.and_eq_true] at c2
    exact c2.1.1.1.2
  have hwr : writesWithin Sy [(0, 0, z.F)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at c1
    exact c1.1.1.2
  refine H.move .rfl opIn_nil fun d hd ↦ ⟨hG, hL _ _ (fun y hy hn ↦ (hd y hy hn).trans ?_) hQ⟩
  by_cases hy' : InRange a n y
  · rw [← h0]
    refine hm.sameOutside_within hA.wf hwr y fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ ?_
    rw [List.mem_singleton] at hq
    subst hq
    have hb : ((pk A x o n).regions g)[0]? = some (b, sz) := hb
    rw [hA.reg0 hr] at hb
    cases hb
    obtain ⟨s1, s2, s3, s4⟩ := hz.stack
    refine (hz.mine (.inl ((NativeRustcX64.Sym.inRange_iff (by omega)).mpr ?_))).2.1 (H.block_byte hy).2.2.2
    simp only at h1 h2
    omega
  · exact hw y hy hy'

theorem Dep.go {js : List Nat} {R : (Nat → BitVec 64) → Prop} (hR : Dep js R) (h : R g) {g' : Nat → BitVec 64}
    (hg : ∀ j, j ≠ 60 → g' j = g j) (hσ : noG σ js = true) {d : MachineData} {C : Cut2} :
    R (gOf σ (C.envAt k g' d)) := by
  refine hR g _ (fun j hj ↦ ?_) h
  have := List.all_eq_true.mp hσ j hj
  rw [Bool.and_eq_true, decide_eq_true_eq] at this
  exact (gOf_cut (Option.isNone_iff_eq_none.mp this.2)).trans (hg j this.1)

variable {T : List Blk} {D : DataMem}

/-- **The bytes that a walk loads from a tree open.** -/
theorem Rd.open (R : Rd z k T D bl Q) (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st)
    (hck : pkCk 272 A x o n = true) (hx : off (x.eval (A.envAt k g st.data)) o = a) (h0 : 0 < n) (hi : InT T a n) :
    ∃ g', AtF z k (pk A x o n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n st.data.dmem d) g' st ∧ g' 60 = a ∧
      (∀ j, j ≠ 60 → g' j = g j) ∧
      (∀ o' v, o' + 8 ≤ n → UsizeAt D (off a o') v →
        ((Sym.load 4 o' 8).eval ((pk A x o n).envAt k g' st.data)).toNat = v) ∧
      ∀ o' v, o' + 2 ≤ n → v < 2 ^ 16 → WordAt D (off a o') 2 v →
        ((pk A x o n).envAt k g' st.data).load 4 o' 2 = BitVec.ofNat 64 v := by
  have hQ := (AtO.fact hA).2
  obtain ⟨g', h1, h2, h3⟩ := pk_open R.hz hA (R.hF ▸ hck) hx h0 hi.1 fun y hy ↦ R.hb y (hi.2 y hy)
  have hl : A.rs.length = 4 := by
    simp only [pkCk, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact hck.1.2
  have hbs := (base_pk (k := k) (x := x) (o := o) (n := n) hl g' st.data).trans h2
  have hw := hi.1
  have he : ∀ o' m, o' + m ≤ n → ∀ i < m, st.data.dmem.get? (off a o' + BitVec.ofNat 64 i) =
      D.get? (off a o' + BitVec.ofNat 64 i) := fun o' m hm i hlt ↦ by
    refine R.hD _ hQ _ (hi.2 _ ?_)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_base (by omega)
  refine ⟨g', h1, h2, h3, fun o' v ho hu ↦ load_of hbs (ProverAsm.Bus.X64.UsizeAt.of_eq hu (he o' 8 ho)),
    fun o' v ho hv hu ↦ ?_⟩
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ hv
  rw [hbs]
  exact ⟨fun i hlt ↦ by
    have := hu.1 i hlt
    rwa [← he o' 2 ho i hlt] at this, by
    rw [← hu.2]
    exact ProverAsm.Runtime.wordOf_congr fun i hlt ↦ he o' 2 ho i hlt⟩

/-- **A leaf after it.** -/
theorem Rd.leaf (R : Rd z k T D bl Q) (hl : A.rs.length = 4) (hQ : Q st.data.dmem)
    (hA : AtF z k (pk A x o n) (fun _ ↦ bl) (fun _ d ↦ Was bl a n st.data.dmem d) g st) (h60 : g 60 = a)
    (hm : Match ((pk A x o n).envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : rdOk 272 A B x o n σ Sy = true) (hB : B.rs.length = 4)
    (hG : G' (gOf σ ((pk A x o n).envAt k g st.data))) :
    AtF z k B (fun _ ↦ bl) (fun g d ↦ G' g ∧ Q d) (gOf σ ((pk A x o n).envAt k g st.data)) st1 :=
  pk_read R.hz hl rfl hA h60 hm hpc (R.hF ▸ hck) hB hG R.hL hQ

/-- **A leaf of a walk that opens nothing.** -/
theorem Rd.edge (R : Rd z k T D bl Q) (hl : A.rs.length = 4) (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ G g ∧ Q d) g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hck : toOk 272 4 [1] A B σ Sy = true) (hB : B.rs.length = 4) (hG : G' (gOf σ (A.envAt k g st.data))) :
    AtF z k B (fun _ ↦ bl) (fun g d ↦ G' g ∧ Q d) (gOf σ (A.envAt k g st.data)) st1 :=
  go_edge R.hz hA hm hpc (R.hF ▸ hck) (blks_closed hB) .rfl (by rw [blks_closed hl]; exact R.hL) hG

end

#guard_axioms pk_open
#guard_axioms pk_leaf
#guard_axioms pk_read
#guard_axioms Rd.open
#guard_axioms Rd.leaf

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
