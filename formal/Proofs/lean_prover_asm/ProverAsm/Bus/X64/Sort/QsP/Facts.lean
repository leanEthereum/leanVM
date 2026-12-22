module

public import ProverAsm.Bus.X64.Sort.QsP.Walks
public import ProverAsm.Bus.X64.Sort.Kit
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Model.Sort.Quick

/-!
# `quicksort<(usize, Placement)>`: the facts its cuts carry

Over the slice `xs` the function was called on, at `v0` (RDI at the entry), with the ancestor pivot `a0` (RDX) and the
limit at most `L`:

- `Out`: the function's outer memory: the runtime's, the stack below the frame, the slice (which the recursion
  writes); the heap part `Hs` the slice too.
- `RtNow σc`: the runtime's state `σc` now, after the recursive calls: its invariant, its live blocks the entry's,
  its memory the entry's runtime's or unmapped at the entry.
- `Loop pre cur`: the loop's state: the slice holds `pre ++ cur`, a permutation of `xs`; `pre` is done (`Done`),
  `cur` at `v` (ghost 20) of `n` (ghost 21) elements; the limit (ghost 22) at most `L`; the ancestor pivot (ghost 23)
  none, the entry's (`pre` empty) or the last of `pre`.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- An element: `(usize, (variables, index))`. -/
abbrev T := Nat × Nat × Nat

/-- The order: by `index`. -/
abbrev Le (x y : T) : Prop := x.2.2 ≤ y.2.2

theorem le_trans' : ∀ a b c : T, Le a b → Le b c → Le a c := fun _ _ _ h1 h2 => Nat.le_trans h1 h2

theorem le_total' : ∀ a b : T, Le a b ∨ Le b a := fun a b => Nat.le_total a.2.2 b.2.2

/-- The precondition. -/
abbrev Pre [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : Prop :=
  QuicksortPre rt S σ TripleAt 24 Le L xs m0

section
variable [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- The function's outer memory: the runtime's, the stack below the frame, the slice. -/
def Out (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 96) a ∨ InRange (reg m0 .rdi) (24 * xs.length) a

/-- The heap part: the slice. -/
abbrev H : (Nat → BitVec 64) → BitVec 64 → Prop := Hs m0 24 xs.length

/-- The runtime now, at `σc`, and memory since the entry: `RtPost` but for the registers, the slice the bytes given
(`G`), which the runtime owns none of. -/
def RtNow (σc : RtState) (d : MachineData) : Prop :=
  rt.Inv σc d.dmem ∧ LiveApart σc d.dmem ∧
    SameOutside m0.dmem d.dmem
      (fun p ↦ σ.own p ∨ scratch m0 S p ∨ InRange (reg m0 .rdi) (24 * xs.length) p ∨ (m0.dmem.get? p).isNone) ∧
    (∀ p, σc.own p → σ.own p ∨ (m0.dmem.get? p).isNone) ∧ GotSlots σc d.dmem ∧ σc.live = σ.live ∧
    (∀ p, InRange (reg m0 .rdi) (24 * xs.length) p → ¬σc.own p)

/-- The ancestor pivot `a` of the loop over `cur` after `pre`: none; the entry's, before the first partition; or the
last of `pre`, the pivot the last partition placed. -/
def AncOk (a : BitVec 64) (pre cur : List T) : Prop :=
  a = 0 ∨ (pre = [] ∧ a = reg m0 .rdx ∧ a ≠ 0 ∧ ∃ p, TripleAt m0.dmem a p ∧ ∀ x ∈ cur, Le p x) ∨
    (pre ≠ [] ∧ a = off (reg m0 .rdi) (24 * (pre.length - 1)))

/-- The loop's state: the slice holds `pre ++ cur`, a permutation of `xs`, `pre` done; `cur` at ghost 20, its
length ghost 21; the ancestor pivot ghost 23. -/
def Loop (g : Nat → BitVec 64) (d : MachineData) (pre cur : List T) : Prop :=
  ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    g 20 = off (reg m0 .rdi) (24 * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length ∧ AncOk m0 (g 23) pre cur

/-- The limit, ghost 22: below `2^32`, at most `B`. -/
def Lim (B : Nat) (g : Nat → BitVec 64) : Prop := (g 22).toNat < 2 ^ 32 ∧ (g 22).toNat ≤ B

/-- The limit after its decrement: at most `L - 1`, `L` not `0`. -/
def Lim1 (g : Nat → BitVec 64) : Prop := 0 < L ∧ Lim (L - 1) g

/-- At the loop's head: the loop's state, the runtime now, the direction flag clear, at least `33` elements. -/
def PLp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 33 ≤ (g 21).toNat ∧ Lim L g ∧ ∃ σc pre cur, RtNow rt S σ xs m0 σc d ∧ Loop xs m0 g d pre cur

/-- After `median3_rec`: the pivot's address (ghost 28) an element of `cur`. -/
def PM3 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLp rt S L σ xs m0 g d ∧ ∃ i, i < (g 21).toNat ∧ g 28 = off (g 20) (24 * i)

/-- The pivot chosen, element `i` of `cur` at the offset ghost 24, the limit decremented; `Q` of `pre`, `cur`, `i`. -/
def Piv (Q : List T → List T → Nat → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 33 ≤ (g 21).toNat ∧ Lim1 L g ∧ ∃ σc pre cur i, RtNow rt S σ xs m0 σc d ∧
    Loop xs m0 g d pre cur ∧ i < cur.length ∧ g 24 = BitVec.ofNat 64 (24 * i) ∧ Q pre cur i

/-- At `an`: an ancestor pivot, the entry's (`born` false) or one the function placed. -/
def PAn (born : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Piv rt S L σ xs m0 (fun pre _ _ => g 23 ≠ 0 ∧ (born = true ↔ pre ≠ [])) g d

/-- The pivot's region and offset in a partition's start (`pl r o`, `pe r o`): `v[0]` or `v[1]` in region 1, or
region 2. -/
def PosOk (r : Nat) (o : Int) (i : Nat) : Prop := (r = 2 ∧ 2 ≤ i) ∨ (r = 1 ∧ o = 24 * (i : Int) ∧ i ≤ 1)

/-- At `pl r o`. -/
def PPl (r : Nat) (o : Int) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Piv rt S L σ xs m0 (fun _ _ i => PosOk r o i) g d

/-- At `pe r o`: the pivot at most every element. -/
def PPe (r : Nat) (o : Int) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Piv rt S L σ xs m0 (fun _ cur i => PosOk r o i ∧ ∀ y ∈ cur, Le (cur.getD i default) y) g d

/-- The partition's predicate: `is_less(x, p)`, or `!is_less(p, x)` in the equal partition (`eq`). -/
def qOf (eq : Bool) (p x : T) : Prop := if eq then x.2.2 ≤ p.2.2 else x.2.2 < p.2.2

instance (eq : Bool) (p : T) : DecidablePred (qOf eq p) := fun x => by unfold qOf; split <;> infer_instance

/-- **A partition's state**: the slice `pre ++ p :: M`, `M` the cyclic partition so far of `ys` (the slice after the
pivot `p` went to the front) by `qOf eq p`. -/
structure Part (eq : Bool) (g : Nat → BitVec 64) (d : MachineData) (σc : RtState) (pre : List T) (p : T)
    (ys M : List T) : Prop where
  rt : RtNow rt S σ xs m0 σc d
  df : d.df = false
  lim : Lim1 L g
  mem : ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (pre ++ p :: M)
  perm : (pre ++ p :: ys).Perm xs
  done : Model.Sort.Done Le pre (p :: ys)
  anc : AncOk m0 (g 23) pre (p :: ys)
  low : eq = true → ∀ y ∈ ys, Le p y
  v : g 20 = off (reg m0 .rdi) (24 * pre.length)
  n : g 21 = BitVec.ofNat 64 (ys.length + 1)
  big : 32 ≤ ys.length

/-- The partition's copy of `ys[0]` (ghosts 45 to 47). -/
def Copy (g : Nat → BitVec 64) (ys : List T) : Prop :=
  g 45 = BitVec.ofNat 64 (ys.getD 0 default).1 ∧ g 46 = BitVec.ofNat 64 (ys.getD 0 default).2.1 ∧
    g 47 = BitVec.ofNat 64 (ys.getD 0 default).2.2

/-- A turn of the partition, the gap at `gp`, the count `k` (`same`: the count at the gap). -/
def PMl (eq same : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gp k, Part rt S L σ xs m0 eq g d σc pre p ys M ∧ Cyc (qOf eq p) ys M gp k ∧
    gp + 2 < ys.length ∧ (same = true ↔ k = gp) ∧ g 30 = BitVec.ofNat 64 k ∧
    g 31 = off (g 20) (24 * (gp + 1)) ∧ g 44 = off (g 20) (24 * (gp + 2)) ∧ g 32 = off (g 20) (24 * (ys.length + 1)) ∧
    g 33 = BitVec.ofNat 64 p.2.2 ∧ g 34 = BitVec.ofNat 64 (24 * (ys.length - 2 - gp)) ∧
    g 35 = BitVec.ofNat 64 (24 * (ys.length - 1 - gp)) ∧ Copy g ys

/-- The last turn, on the copy. -/
def PTl (eq same : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gp k, Part rt S L σ xs m0 eq g d σc pre p ys M ∧ Cyc (qOf eq p) ys M gp k ∧
    gp + 1 = ys.length ∧ (same = true ↔ k = gp) ∧ g 30 = BitVec.ofNat 64 k ∧ g 31 = off (g 20) (24 * (gp + 1)) ∧
    g 33 = BitVec.ofNat 64 p.2.2 ∧ g 38 = 0 ∧ g 39 = BitVec.ofNat 64 24 ∧ Copy g ys

/-- The partition done, split at the count `k` (`zero`: `k = 0`), the pivot still at the front. -/
def PFs (eq zero : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M k, Part rt S L σ xs m0 eq g d σc pre p ys M ∧ M.Perm ys ∧ Split (qOf eq p) k M ∧
    k ≤ M.length ∧ (zero = true ↔ k = 0) ∧ g 30 = BitVec.ofNat 64 k

/-- After the call on the left part: `pre` ends with the pivot (ghost 41); `cur` at ghost 42, its length ghost 43. -/
def PRq (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Lim1 L g ∧ ∃ σc pre cur, RtNow rt S σ xs m0 σc d ∧
    ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    pre ≠ [] ∧ g 41 = off (reg m0 .rdi) (24 * (pre.length - 1)) ∧ g 42 = off (reg m0 .rdi) (24 * pre.length) ∧
    g 43 = BitVec.ofNat 64 cur.length

end

/-! ## The frame -/

/-- The frame's base, 96 bytes below RSP at the entry, is 8 past a multiple of 16: the copy at `8` is 16-aligned
(`bd0`). -/
theorem bd0_ok [Kraken.Labels] {env : Env} {b : BitVec 64} (hb : env.regions[0]? = some (b, 104))
    (hal : (b.toNat + 8) % 16 = 0) (hnw : b.toNat + 104 ≤ 2 ^ 64) :
    ∀ q ∈ bd0, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bd0, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((Sym.ptr 0 8).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr 0 8).eval env = b + BitVec.ofNat 64 8 from eval_ptr hb 8]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 96 []

/-- The stack's bounds. -/
theorem stack_facts (hpre : Pre rt S L σ xs m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  stack_bounds hpre.1

/-- **At the entry**: the frame its one region, apart from the outer memory. -/
theorem entry_at (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) :
    At2 k m0 96 (Out S σ xs m0) (H xs m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hal := pre_align hpre.1
  have hF := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [g0, entryG_low (by decide)]; rfl
  have hrs : ((Cut2.entry 96 [] [] [] 0 [] bd0).envAt k (entryG m0 96 []) m0).regions = [(rspOf m0 - BitVec.ofNat 64 96, 104)] := by
    show [(g0 m0 17, 104)] = _
    rw [h17]
  have hfr : ∀ i < 104, (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 96 + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  refine At2.entry2b (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_) (bd0_ok (by rw [hrs]; rfl) (by rw [hF]; omega) (by rw [hF]; omega))
    hpre.1.2.2.2.2.2.2.2.1
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    unfold NoWrap; rw [hF]; omega
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    intro i hi
    have := hpre.1.1.1.2.2 (S - 96 + i) (by omega)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 96 + i) =
        rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hfr i hi]
      omega
    rwa [he] at this
  · rw [hrs]; exact List.pairwise_singleton _ _
  · have hr' : ((Cut2.entry 96 [] [] [] 0 [] bd0).envAt k (entryG m0 96 []) m0).regions[r]? = some (b, n) := hr
    rw [hrs] at hr'
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      have ha := hfr i hi
      rcases hout with h | h | h
      · refine hpre.1.1.2.2.2.1 _ ?_ h
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha]
        omega
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h
        omega
      · obtain ⟨hnw, hap⟩ := (slice_facts hpre.1).1
        unfold NoWrap at hnw
        unfold Apart at hap
        rw [rsp_sub hS0] at hap
        rw [inRange_iff (by omega), ha] at h
        omega

end

end

end ProverAsm.Bus.X64.Sort.QsP
