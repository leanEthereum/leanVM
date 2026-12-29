module

public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import ProverAsm.Bus.X64.Sort.Qs.Call

/-!
# A Lomuto `quicksort`'s facts

The monomorph's element (`Elem`): `At` of `sz` bytes, ordered by a `usize` key (`key`, the word at `ko`); its shape's
facts (`ShapeOk`): the frame's facts at the entry's alignment, the code's element addresses. The shared facts
(`Qs.Base`) at these; and the function's own: the pivot's place at a partition's start (`PosOk`), the partition by
`qOf`, the pivot back to the count (`PFs`), the
call's return (`PRq`). The entry's cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)

set_option Elab.async false

@[expose] public section

/-- An element of `sz` bytes ordered by its `usize` key, the word at `ko`. -/
structure Elem (α : Type) (sz ko : Nat) where
  At : DataMem → BitVec 64 → α → Prop
  key : α → Nat
  moves : Moves At sz
  mapped : ElemMapped At sz
  hkey : ∀ d a x, At d a x → UsizeAt d (off a ko) (key x)
  hko : ko + 8 ≤ sz

/-- The order: by the key. -/
def Elem.Le {α : Type} {sz ko : Nat} (E : Elem α sz ko) (x y : α) : Prop := E.key x ≤ E.key y

theorem Elem.le_trans {α : Type} {sz ko : Nat} (E : Elem α sz ko) : ∀ a b c : α, E.Le a b → E.Le b c → E.Le a c :=
  fun _ _ _ h1 h2 => Nat.le_trans h1 h2

theorem Elem.le_total {α : Type} {sz ko : Nat} (E : Elem α sz ko) : ∀ a b : α, E.Le a b ∨ E.Le b a :=
  fun a b => Nat.le_total (E.key a) (E.key b)

/-- A shape's facts: the frame's at the entry's alignment (`bounds`); the code's addresses of the median's
candidates, of the element at the left count `k` (ghost 30) after `v + sz` and of the element at the count. -/
structure ShapeOk (s : Shape) : Prop where
  hbd : ∀ [Kraken.Labels] (env : Env) (b : BitVec 64), env.regions[0]? = some (b, 104) → (b.toNat + 8) % 16 = 0 →
    b.toNat + 104 ≤ 2 ^ 64 → ∀ q ∈ s.bounds, (q.1.eval env).toNat < q.2
  hvB : ∀ [Kraken.Labels] (env : Env) (v n : Sym) (w : BitVec 64) (N : Nat), v.eval env = w →
    n.eval env = BitVec.ofNat 64 N → N < 2 ^ 60 → (s.vBOf v n).eval env = w + BitVec.ofNat 64 (s.sz * (4 * (N / 8)))
  hvC : ∀ [Kraken.Labels] (env : Env) (v n : Sym) (w : BitVec 64) (N : Nat), v.eval env = w →
    n.eval env = BitVec.ofNat 64 N → N < 2 ^ 60 → (s.vCOf v n).eval env = w + BitVec.ofNat 64 (s.sz * (7 * (N / 8)))
  hleft : ∀ [Kraken.Labels] (env : Env) (k : Nat), env.vars 30 = BitVec.ofNat 64 k → k < 2 ^ 60 →
    s.leftA.eval env = env.vars 20 + BitVec.ofNat 64 (s.sz * (k + 1))
  hcnt : ∀ [Kraken.Labels] (env : Env) (k : Nat), env.vars 30 = BitVec.ofNat 64 k → k < 2 ^ 60 →
    s.cntA.eval env = env.vars 20 + BitVec.ofNat 64 (s.sz * k)
  hcntOf : ∀ [Kraken.Labels] (env : Env) (eq : Bool) (x : Sym) (k kx : Nat), env.vars 30 = BitVec.ofNat 64 k →
    k < 2 ^ 60 → x.eval env = BitVec.ofNat 64 kx → kx < 2 ^ 64 → (env.vars 33).toNat < 2 ^ 64 →
    (s.cntOf eq x).eval env = BitVec.ofNat 64
      (k + if (if eq then kx ≤ (env.vars 33).toNat else kx < (env.vars 33).toNat) then 1 else 0)
  hnSz : ∀ [Kraken.Labels] (env : Env) (N : Nat), env.vars 21 = BitVec.ofNat 64 N → N < 2 ^ 60 →
    s.nSz.eval env = BitVec.ofNat 64 (s.sz * N)
  sz8 : 8 ≤ s.sz
  /-- Elements are whole words, the key one of them. -/
  sz_w : s.sz % 8 = 0
  ko_w : s.ko % 8 = 0
  /-- The code's element addresses are sums of ghosts and literals. -/
  subst_ok : substOk s.leftA = true ∧ substOk s.cntA = true
  /-- The element at the count is not named as `v`. -/
  cnt_ne : (s.cntA == Sym.var 20) = false
  hal : [(Sym.var 20, 1, (0 : Int)), (s.vB, 2, 0), (s.vC, 3, 0)].lookup s.vB = some (2, 0) ∧
    [(Sym.var 20, 1, (0 : Int)), (s.vB, 2, 0), (s.vC, 3, 0)].lookup s.vC = some (3, 0)

/-- **The count after a turn.** -/
theorem ev_carryCnt [Kraken.Labels] (env : Env) (eq : Bool) (x : Sym) (k kx : Nat)
    (h30 : env.vars 30 = BitVec.ofNat 64 k) (_ : k < 2 ^ 60) (hx : x.eval env = BitVec.ofNat 64 kx)
    (hkx : kx < 2 ^ 64) (_ : (env.vars 33).toNat < 2 ^ 64) :
    (carryCnt eq x).eval env = BitVec.ofNat 64
      (k + if (if eq then kx ≤ (env.vars 33).toNat else kx < (env.vars 33).toNat) then 1 else 0) := by
  have e1 : ∀ c : Bool, (if c then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 (if c then 1 else 0) :=
    fun c => by cases c <;> rfl
  have hult : ∀ a b : BitVec 64, a.ult b = decide (a.toNat < b.toNat) := fun _ _ => rfl
  cases eq
  · show BinOp.apply .add .W64 (env.vars 30) (if CmpOp.apply .ult .W64 (x.eval env) (env.vars 33) then
      BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, Bool.false_eq_true, ↓reduceIte, hult, hx, h30,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkx, decide_eq_true_eq]
    split <;> simp [BitVec.ofNat_add]
  · show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 30) (BitVec.ofNat 64 (2 ^ 64 - 1)))
      (if CmpOp.apply .ult .W64 (env.vars 33) (x.eval env) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, ↓reduceIte, hult, hx, h30, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hkx, decide_eq_true_eq]
    have hm1 : BitVec.ofNat 64 (2 ^ 64 - 1) = -1#64 := by decide
    rw [hm1, BitVec.sub_neg]
    by_cases hc : (env.vars 33).toNat < kx
    · rw [ite_eq_left hc, ite_eq_right (by omega), Nat.add_zero, BitVec.add_sub_cancel]
    · rw [ite_eq_right hc, ite_eq_left (by omega), BitVec.sub_zero, BitVec.ofNat_add]

theorem limF_fr : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ 96 := by
  intro q hq; simp only [limF, frD, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩

theorem limF_ok [Kraken.Labels] {sz : Nat} {α : Type} {xs : List α} {m0 : MachineData} {A : Cut2}
    {g : Nat → BitVec 64} : Qs.LimOk sz 96 xs m0 A g limF := fun q hq => .inl (limF_fr q hq)

/-- The precondition. -/
abbrev Pre [Kraken.Labels] (s : Shape) {α : Type} (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat) (σ : RtState)
    (xs : List α) (m0 : MachineData) : Prop :=
  Qs.Pre E.At s.sz E.Le rt S L σ xs m0

/-- A cut of the function. -/
abbrev AtP [Host] (s : Shape) {α : Type} (k S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Qs.AtQ s.sz 96 k S σ xs m0 c P g st

section
variable [Kraken.Labels] (s : Shape) {α : Type} [Inhabited α] (E : Elem α s.sz s.ko) (rt : Runtime) (S L : Nat)
  (σ : RtState) (xs : List α) (m0 : MachineData)

/-- The pivot's region and offset in a partition's start (`pl r o`, `pe r o`): `v[0]` or `v[1]` in region 1, or
region 2. -/
def PosOk (r : Nat) (o : Int) (i : Nat) : Prop := (r = 2 ∧ o = 0 ∧ 2 ≤ i) ∨ (r = 1 ∧ o = s.sz * (i : Int) ∧ i ≤ 1)

/-- At a partition's start `part s i r o` (`pl r o`, `pe r o`): the pivot at `o` of region `r`; in the equal
partition (`eq`) at most every element. -/
def PPc (eq : Bool) (r : Nat) (o : Int) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Qs.Piv E.At s.sz E.Le rt S L σ xs m0
    (fun _ cur i => PosOk s r o i ∧ (eq = true → ∀ y ∈ cur, E.Le (cur.getD i default) y)) g d

/-- The partition's predicate: `is_less(x, p)`, or `!is_less(p, x)` in the equal partition (`eq`). -/
def qOf (eq : Bool) (p x : α) : Prop := if eq then E.key x ≤ E.key p else E.key x < E.key p

instance (eq : Bool) (p : α) : DecidablePred (qOf s E eq p) := fun x => by unfold qOf; split <;> infer_instance

/-- The partition done, split at the count `k` (`zero`: `k = 0`), the pivot still at the front. -/
def PFs (eq zero : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M k, Qs.Part E.At s.sz E.Le rt S L σ xs m0 eq g d σc pre p ys M ∧ M.Perm ys ∧ Split (qOf s E eq p) k M ∧
    k ≤ M.length ∧ (zero = true ↔ k = 0) ∧ g 30 = BitVec.ofNat 64 k

/-- After the call on the left part: `pre` ends with the pivot (ghost 41); `cur` at ghost 42, its length ghost 43. -/
def PRq (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ Qs.Lim1 L g ∧ ∃ σc pre cur, Qs.RtNow s.sz rt S σ xs m0 σc d ∧
    ElemsAt E.At s.sz d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done E.Le pre cur ∧
    pre ≠ [] ∧ g 41 = off (reg m0 .rdi) (s.sz * (pre.length - 1)) ∧ g 42 = off (reg m0 .rdi) (s.sz * pre.length) ∧
    g 43 = BitVec.ofNat 64 cur.length

end

section
variable [Host] {s : Shape} {α : Type} {E : Elem α s.sz s.ko} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List α}
  {m0 : MachineData} {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 96 []

/-- The stack's bounds. -/
theorem stack_facts (hpre : Pre s E rt S L σ xs m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  stack_bounds hpre.1.1

/-- **At the entry**: the frame its one region, apart from the outer memory. -/
theorem entry_at (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) :
    AtP s k S σ xs m0 (entry s) (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hal := pre_align hpre.1.1
  have hF := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 96 := by
    rw [g0, entryG_low (by decide)]; rfl
  have hrs : ((Cut2.entry 96 [] [] [] 0 [] s.bounds).envAt k (entryG m0 96 []) m0).regions =
    [(rspOf m0 - BitVec.ofNat 64 96, 104)] := by
    show [(g0 m0 17, 104)] = _
    rw [h17]
  have hfr : ∀ i < 104, (rspOf m0 - BitVec.ofNat 64 96 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 96 + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  refine At2.toRel <| At2.entry2b (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_) (hs.hbd _ _ (by rw [hrs]; rfl) (by rw [hF]; omega) (by rw [hF]; omega))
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
  · have hr' : ((Cut2.entry 96 [] [] [] 0 [] s.bounds).envAt k (entryG m0 96 []) m0).regions[r]? = some (b, n) := hr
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

end ProverAsm.Bus.X64.Sort.QsL
