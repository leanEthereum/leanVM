module

public import ProverAsm.Bus.X64.Sort.QsP.Walks
public import ProverAsm.Bus.X64.Sort.Qs.Call

/-!
# `quicksort<(usize, Placement)>`: the facts its cuts carry

The shared facts (`Qs.Base`) at `TripleAt`, `24` bytes, the frame `96`, the order on `index`; and this function's own:
the pivot's place at a partition's start (`PosOk`), the partition by `qOf`, its turns (`PMl`), its last turn on the
copy (`PTl`, the copy's words `Copy`), the pivot back to the count (`PFs`), the call's return (`PRq`). The entry's cut
(`entry_at`) and the frame's alignment (`bd0_ok`).
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)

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
  Qs.Pre TripleAt 24 Le rt S L σ xs m0

/-- A cut of the function. -/
abbrev AtP [Host] (k S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Qs.AtQ 24 96 k S σ xs m0 c P g st

section
variable [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData)

/-- The pivot's region and offset in a partition's start (`pl r o`, `pe r o`): `v[0]` or `v[1]` in region 1, or
region 2. -/
def PosOk (r : Nat) (o : Int) (i : Nat) : Prop := (r = 2 ∧ o = 0 ∧ 2 ≤ i) ∨ (r = 1 ∧ o = 24 * (i : Int) ∧ i ≤ 1)

/-- At `pl r o`. -/
def PPl (r : Nat) (o : Int) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qs.Piv TripleAt 24 Le rt S L σ xs m0 (fun _ _ i => PosOk r o i) g d

/-- At `pe r o`: the pivot at most every element. -/
def PPe (r : Nat) (o : Int) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qs.Piv TripleAt 24 Le rt S L σ xs m0 (fun _ cur i => PosOk r o i ∧ ∀ y ∈ cur, Le (cur.getD i default) y) g d

/-- The partition's predicate: `is_less(x, p)`, or `!is_less(p, x)` in the equal partition (`eq`). -/
def qOf (eq : Bool) (p x : T) : Prop := if eq then x.2.2 ≤ p.2.2 else x.2.2 < p.2.2

instance (eq : Bool) (p : T) : DecidablePred (qOf eq p) := fun x => by unfold qOf; split <;> infer_instance

/-- The partition's copy of `ys[0]` (ghosts 45 to 47). -/
def Copy (g : Nat → BitVec 64) (ys : List T) : Prop :=
  g 45 = BitVec.ofNat 64 (ys.getD 0 default).1 ∧ g 46 = BitVec.ofNat 64 (ys.getD 0 default).2.1 ∧
    g 47 = BitVec.ofNat 64 (ys.getD 0 default).2.2

/-- A turn of the partition, the gap at `gp`, the count `k` (`same`: the count at the gap). -/
def PMl (eq same : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gp k, Qs.Part TripleAt 24 Le rt S L σ xs m0 eq g d σc pre p ys M ∧ Cyc (qOf eq p) ys M gp k ∧
    gp + 2 < ys.length ∧ (same = true ↔ k = gp) ∧ g 30 = BitVec.ofNat 64 k ∧
    g 31 = off (g 20) (24 * (gp + 1)) ∧ g 44 = off (g 20) (24 * (gp + 2)) ∧ g 32 = off (g 20) (24 * (ys.length + 1)) ∧
    g 33 = BitVec.ofNat 64 p.2.2 ∧ g 34 = BitVec.ofNat 64 (24 * (ys.length - 2 - gp)) ∧
    g 35 = BitVec.ofNat 64 (24 * (ys.length - 1 - gp)) ∧ Copy g ys

/-- The last turn, on the copy. -/
def PTl (eq same : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gp k, Qs.Part TripleAt 24 Le rt S L σ xs m0 eq g d σc pre p ys M ∧ Cyc (qOf eq p) ys M gp k ∧
    gp + 1 = ys.length ∧ (same = true ↔ k = gp) ∧ g 30 = BitVec.ofNat 64 k ∧ g 31 = off (g 20) (24 * (gp + 1)) ∧
    g 33 = BitVec.ofNat 64 p.2.2 ∧ g 38 = 0 ∧ g 39 = BitVec.ofNat 64 24 ∧ Copy g ys

/-- The partition done, split at the count `k` (`zero`: `k = 0`), the pivot still at the front. -/
def PFs (eq zero : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M k, Qs.Part TripleAt 24 Le rt S L σ xs m0 eq g d σc pre p ys M ∧ M.Perm ys ∧ Split (qOf eq p) k M ∧
    k ≤ M.length ∧ (zero = true ↔ k = 0) ∧ g 30 = BitVec.ofNat 64 k

/-- After the call on the left part: `pre` ends with the pivot (ghost 41); `cur` at ghost 42, its length ghost 43. -/
def PRq (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Qs.Lim1 L g ∧ ∃ σc pre cur, Qs.RtNow 24 rt S σ xs m0 σc d ∧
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
  stack_bounds hpre.1.1

/-- **At the entry**: the frame its one region, apart from the outer memory. -/
theorem entry_at (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) :
    AtP k S σ xs m0 entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hal := pre_align hpre.1.1
  have hF := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [g0, entryG_low (by decide)]; rfl
  have hrs : ((Cut2.entry 96 [] [] [] 0 [] bd0).envAt k (entryG m0 96 []) m0).regions = [(rspOf m0 - BitVec.ofNat 64 96, 104)] := by
    show [(g0 m0 17, 104)] = _
    rw [h17]
  have hfr : ∀ i < 104, (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 96 + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  refine At2.toRel <| At2.entry2b (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_) (bd0_ok (by rw [hrs]; rfl) (by rw [hF]; omega) (by rw [hF]; omega))
    hpre.1.1.2.2.2.2.2.2.2.1
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    unfold NoWrap; rw [hF]; omega
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    intro i hi
    have := hpre.1.1.1.1.2.2 (S - 96 + i) (by omega)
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
      · refine hpre.1.1.1.2.2.2.1 _ ?_ h
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha]
        omega
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h
        omega
      · obtain ⟨hnw, hap⟩ := (slice_facts hpre.1.1).1
        unfold NoWrap at hnw
        unfold Apart at hap
        rw [rsp_sub hS0] at hap
        rw [inRange_iff (by omega), ha] at h
        omega

end

end

end ProverAsm.Bus.X64.Sort.QsP
