module

public import Elf.X64.Sym.Cfg.Frame
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Affine

/-!
# Symbolic cuts: invariants as templates

A cut's invariant is a template (`Cut`): each live register a symbolic value over ghost variables
(the environment's `vars`) and region pointers, each live vector register the list of its lanes
likewise, the regions with a ghost as each base, the words the cut knows (`SState.known`). At a
machine state `d` with ghosts `g` it holds when `Match (c.env g d ret) c.S d`. The environment is
the state's own, so a walk starts from the template itself, with nothing to build.

An edge, a walk's leaf `S` (over the source cut `A`'s environment) to a cut `B`, is one decision
under a substitution `σ`: `B`'s ghosts as symbolic values over `A`'s environment (`sv`; a ghost `σ`
leaves out keeps its value). Each of `B`'s registers, rewritten by `σ` (`tsub`), must be the
leaf's (`regOk`); each of `B`'s vector registers lane by lane (`vregOk`); each of `B`'s words the
leaf's bytes there (`wordOk`); each of `B`'s first `p` regions one of `A`'s (`inherits`). Ghosts in
`ex` take values the decision does not see (a callee's results); `tsub` rejects them.

Ported from `X86.Cfg.Sim` of Tom Wambsgans's pull request 909, with the vector registers
(`Cut.vregs`, `vregOk`) added.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A cut's template. -/
structure Cut where
  /-- The directive. -/
  i : Nat
  /-- Each region's base ghost and size. -/
  rs : List (Nat × Nat)
  /-- The live registers, over ghosts and region pointers. -/
  regs : List (Reg64 × Sym)
  /-- The live vector registers, each the list of its 64-bit lanes (zero past the list), over
  ghosts and region pointers. -/
  vregs : List (RegMm × List Sym) := []
  /-- The words the cut knows. -/
  words : List Write
  /-- Facts `(x, B)`: `x`'s value is below `B`, which bound an indexed access. -/
  bounds : List (Sym × Nat) := []
  aliases : List (Sym × Nat × Int) := []
  /-- The directive after the call that walks from the cut reach. -/
  ret : Nat := 0
  /-- The read-only regions (indices): the walks from the cut never write them, and they may
  overlap each other. -/
  ro : List Nat := []

/-- The cut's symbolic state. -/
def Cut.S (c : Cut) : SState :=
  { init (c.rs.map (·.2)) c.regs [] c.bounds c.aliases with
    known := c.words, vregs := c.vregs, roRegions := c.ro }

def Cut.regions (c : Cut) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  c.rs.map fun p => (g p.1, p.2)

/-- The cut's environment at `d`, ghosts `g`. -/
def Cut.env (c : Cut) (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d (c.regions g) g ret with roRegions := c.ro }

def sizeAt (c : Cut) (r : Nat) : Nat := ((c.rs[r]?).map (·.2)).getD 0

theorem Cut.regions_get (c : Cut) (g : Nat → BitVec 64) (r : Nat) :
    (c.regions g)[r]? = (c.rs[r]?).map fun p => (g p.1, p.2) := by
  simp [Cut.regions]

theorem sizeAt_of {c : Cut} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) : sizeAt c r = n := by
  rw [Cut.regions_get] at h
  unfold sizeAt
  cases hc : c.rs[r]? with
  | none => rw [hc] at h; cases h
  | some q =>
    rw [hc] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    simp [h.2]

theorem regionsOk_map (rs : List (Nat × Nat)) (g : Nat → BitVec 64) :
    RegionsOk (rs.map (·.2)) (rs.map fun p => (g p.1, p.2)) := by
  induction rs with
  | nil => trivial
  | cons p rs ih => exact ⟨rfl, ih⟩

theorem allOf_of_forall {α : Type} {P : α → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, P a) → AllOf P l
  | [], _ => trivial
  | a :: _, h => ⟨h a List.mem_cons_self,
    allOf_of_forall fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

theorem vlookup_mem {r : RegMm} {ls : List Sym} :
    ∀ {l : List (RegMm × List Sym)}, vlookup r l = some ls → (r, ls) ∈ l
  | [], h => by cases h
  | (r', ls') :: l, h => by
    unfold vlookup at h
    split at h
    · rename_i hr
      cases h
      subst hr
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (vlookup_mem h)

/-- **A template holds** given its registers, vector registers, words and aliases. -/
theorem Cut.match_of [Kraken.Labels] {c : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64}
    (hr : ∀ p ∈ c.regs, d.regs.get64 p.1 = p.2.eval (c.env g d ret))
    (hk : ∀ w ∈ c.words, ∀ i < w.n,
      d.dmem.get? ((c.env g d ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (c.env g d ret)) i))
    (ha : ∀ p ∈ c.aliases,
      p.1.eval (c.env g d ret) = (c.env g d ret).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ c.vregs, VecOk (c.env g d ret) p.2 (d.zmms.get512 p.1))
    (hb : ∀ p ∈ c.bounds, (p.1.eval (c.env g d ret)).toNat < p.2) :
    Match (c.env g d ret) c.S d :=
  { match_ofMachine_ro (ro := c.ro) (labels := []) (regionsOk_map c.rs g) (allOf_of_forall hr)
      trivial (allOf_of_forall hb) (allOf_of_forall ha) with
    known := hk
    vregs := fun r ls h => hv (r, ls) (vlookup_mem h) }

/-! ## Substitution -/

/-- Ghost `j` under `σ`. -/
def sv (σ : List (Nat × Sym)) (j : Nat) : Sym := (σ.lookup j).getD (.var j)

/-- The ghosts `σ` gives, over an environment. -/
def gOf (σ : List (Nat × Sym)) (env : Env) [Kraken.Labels] (j : Nat) : BitVec 64 :=
  (sv σ j).eval env

def findVar (u : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | p :: ps => if p.1 = u then some 0 else (findVar u ps).map (· + 1)

theorem findVar_spec {u : Nat} :
    ∀ {l : List (Nat × Nat)} {r : Nat}, findVar u l = some r → ∃ n, l[r]? = some (u, n)
  | [], _, h => by cases h
  | p :: ps, r, h => by
    unfold findVar at h
    split at h
    · rename_i hp
      cases h
      obtain ⟨a, b⟩ := p
      simp only at hp
      subst hp
      exact ⟨b, rfl⟩
    · cases hf : findVar u ps with
      | none => rw [hf] at h; cases h
      | some r' =>
        rw [hf] at h
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        obtain ⟨n, hn⟩ := findVar_spec hf
        exact ⟨n, by simpa using hn⟩

/-- `B`'s region `r` as one of `A`'s: its base ghost under `σ` is the base ghost of `A`'s. -/
def rmap (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (r : Nat) : Option Nat :=
  match B.rs[r]? with
  | some (v, _) => if ex.contains v then none else
    match sv σ v with
    | .var u => findVar u A.rs
    | _ => none
  | none => none

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut}
  {g g' : Nat → BitVec 64} {d d' : MachineData} {ret ret' : BitVec 64}

/-- The ghosts outside `ex` are `σ`'s. -/
abbrev GOk (σ : List (Nat × Sym)) (ex : List Nat) (env : Env) (g' : Nat → BitVec 64) : Prop :=
  ∀ j, ex.contains j = false → g' j = (sv σ j).eval env

theorem rmap_spec (hv : GOk σ ex (A.env g d ret) g') {r r' : Nat} (h : rmap σ ex A B r = some r') :
    ∃ b nB nA, (B.regions g')[r]? = some (b, nB) ∧ (A.regions g)[r']? = some (b, nA) := by
  unfold rmap at h
  split at h
  · rename_i v nB hB
    split at h
    · cases h
    · rename_i hx
      split at h
      · rename_i u hu
        obtain ⟨nA, hA⟩ := findVar_spec h
        refine ⟨g u, nB, nA, ?_, ?_⟩
        · rw [Cut.regions_get, hB]
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
          rw [hv v (by simpa using hx), hu]
          rfl
        · rw [Cut.regions_get, hA]
          rfl
      · cases h
  · cases h

/-- `B`'s region `r`'s base ghost under `σ`, outside `ex`: the base of a region new at the edge
(a realigned frame) as the value `σ` gives it. -/
def baseSub (σ : List (Nat × Sym)) (ex : List Nat) (B : Cut) (r : Nat) : Option Sym :=
  match B.rs[r]? with
  | some (v, _) => if ex.contains v then none else some (sv σ v)
  | none => none

/-- A pointer `o > 0` bytes into a region new at the edge whose base is `x - c`, `o ≤ c`: `x` less
`c - o` (a frame realigned below RSP, RSP `o` bytes into it). -/
def ptrSub (b : Sym) (o : Int) : Option Sym :=
  match b with
  | .bin .sub .W64 x (.lit c) =>
    if 0 < o ∧ o.toNat ≤ c ∧ c < 2 ^ 64 then
      some (if o.toNat = c then x else .bin .sub .W64 x (.lit (c - o.toNat)))
    else none
  | _ => none

/-- Rewrite `B`'s value by `σ` into `A`'s environment. A pointer into a region of `A` is that
pointer; a pointer into a region new at the edge is its base ghost's value, plus its offset when
that value is a difference (`ptrSub`). -/
def tsub (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) : Sym → Option Sym
  | .lit n => some (.lit n)
  | .var j => if ex.contains j then none else some (sv σ j)
  | .label l => some (.label l)
  | .ptr r o => match rmap σ ex A B r with
    | some r' => some (.ptr r' o)
    | none => if o = 0 then baseSub σ ex B r else (baseSub σ ex B r).bind (ptrSub · o)
  | .bin op w a b => match tsub σ ex A B a, tsub σ ex A B b with
    | some a', some b' => some (.bin op w a' b')
    | _, _ => none
  | .un op w a => match tsub σ ex A B a with
    | some a' => some (.un op w a')
    | none => none
  | _ => none

/-- Rewrite the lanes of a vector register. -/
def tsubL (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) : List Sym → Option (List Sym)
  | [] => some []
  | a :: l => match tsub σ ex A B a, tsubL σ ex A B l with
    | some a', some l' => some (a' :: l')
    | _, _ => none

theorem tsub_eval (hv : GOk σ ex (A.env g d ret) g') :
    ∀ {e e' : Sym}, tsub σ ex A B e = some e' →
      e.eval (B.env g' d' ret') = e'.eval (A.env g d ret)
  | .lit n, e', h => by simp only [tsub, Option.some.injEq] at h; subst h; rfl
  | .var j, e', h => by
    unfold tsub at h
    split at h
    · cases h
    · rename_i hx
      cases h
      exact hv j (by simpa using hx)
  | .label l, e', h => by simp only [tsub, Option.some.injEq] at h; subst h; rfl
  | .ptr r o, e', h => by
    unfold tsub at h
    cases hr : rmap σ ex A B r with
    | none =>
      rw [hr] at h
      simp only at h
      split at h
      · rename_i ho
        subst ho
        unfold baseSub at h
        split at h
        · rename_i v nB hB
          split at h
          · cases h
          · rename_i hx
            cases h
            show (B.env g' d' ret').base r + BitVec.ofInt 64 0 = _
            rw [Env.base_eq (env := B.env g' d' ret') (b := g' v) (n := nB)
              (by show (B.regions g')[r]? = _; rw [Cut.regions_get, hB]; rfl), hv v (by simpa using hx)]
            exact BitVec.add_zero _
        · cases h
      · unfold baseSub at h
        split at h
        · rename_i v nB hB
          split at h
          · cases h
          · rename_i hx
            simp only [Option.bind_some] at h
            have hbase : (B.env g' d' ret').base r = (sv σ v).eval (A.env g d ret) := by
              rw [Env.base_eq (env := B.env g' d' ret') (b := g' v) (n := nB)
                (by show (B.regions g')[r]? = _; rw [Cut.regions_get, hB]; rfl),
                hv v (by simpa using hx)]
            show (B.env g' d' ret').base r + BitVec.ofInt 64 o = _
            rw [hbase]
            generalize sv σ v = b at h
            unfold ptrSub at h
            split at h
            · rename_i x c
              split at h
              · rename_i hoc
                obtain ⟨ho0, hoc, hc⟩ := hoc
                have hoi : BitVec.ofInt 64 o = BitVec.ofNat 64 o.toNat := by
                  rw [← Int.toNat_of_nonneg (show 0 ≤ o by omega), BitVec.ofInt_natCast,
                    Int.toNat_of_nonneg (show 0 ≤ o by omega)]
                simp only [Option.some.injEq] at h
                subst h
                simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
                rw [hoi]
                split
                · rename_i he
                  rw [he, BitVec.sub_add_cancel]
                · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
                  have := x.eval (A.env g d ret) |>.isLt
                  omega
              · cases h
            · cases h
        · cases h
    | some r' =>
      rw [hr] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨b, nB, nA, hB, hA⟩ := rmap_spec hv hr
      show (B.env g' d' ret').base r + _ = (A.env g d ret).base r' + _
      rw [Env.base_eq (env := B.env g' d' ret') hB, Env.base_eq (env := A.env g d ret) hA]
  | .bin op w a b, e', h => by
    unfold tsub at h
    split at h
    · rename_i a' b' ha hb
      cases h
      show op.apply w (a.eval _) (b.eval _) = op.apply w (a'.eval _) (b'.eval _)
      rw [tsub_eval hv ha, tsub_eval hv hb]
    · cases h
  | .un op w a, e', h => by
    unfold tsub at h
    split at h
    · rename_i a' ha
      cases h
      show op.apply w (a.eval _) = op.apply w (a'.eval _)
      rw [tsub_eval hv ha]
    · cases h
  | .reg _, _, h => by simp [tsub] at h
  | .load _ _ _, _, h => by simp [tsub] at h
  | .loadx _ _ _ _, _, h => by simp [tsub] at h
  | .retAddr, _, h => by simp [tsub] at h
  | .tern _ _ _ _ _, _, h => by simp [tsub] at h
  | .ite _ _ _, _, h => by simp [tsub] at h
  | .vreg _ _, _, h => by simp [tsub] at h

/-- Lane `j` of the rewritten lanes is the rewritten lane `j`. -/
theorem tsubL_eval (hv : GOk σ ex (A.env g d ret) g') :
    ∀ {ls ls' : List Sym}, tsubL σ ex A B ls = some ls' → ∀ j,
      (vlaneAt ls j).eval (B.env g' d' ret') = (vlaneAt ls' j).eval (A.env g d ret)
  | [], ls', h, j => by
    simp only [tsubL, Option.some.injEq] at h
    subst h
    rfl
  | a :: l, ls', h, j => by
    unfold tsubL at h
    split at h
    · rename_i a' l' ha hl
      cases h
      cases j with
      | zero => exact tsub_eval hv ha
      | succ j => exact tsubL_eval hv hl j
    · cases h

end

/-! ## The checks -/

/-- `B`'s register `p.1`, rewritten, is the leaf's. -/
def regOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) (p : Reg64 × Sym) :
    Bool :=
  match tsub σ ex A B p.2, S.reg p.1 with
  | some e, some e' => e' == e || affEq e' e
  | _, _ => false

/-- The lanes `a` and `b` are the same vector: equal lane by lane (up to `affEq`), zero past the list. -/
def lanesEq (a b : List Sym) : Bool :=
  (List.range (max a.length b.length)).all fun j => vlaneAt a j == vlaneAt b j || affEq (vlaneAt a j) (vlaneAt b j)

theorem vlaneAt_eval_of_lanesEq [Kraken.Labels] {env : Env} {a b : List Sym}
    (h : lanesEq a b = true) (j : Nat) : (vlaneAt a j).eval env = (vlaneAt b j).eval env := by
  by_cases hj : j < max a.length b.length
  · have := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h | h
    · rw [h]
    · exact affEq_eval h
  · unfold vlaneAt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `B`'s vector register `p.1`, its lanes rewritten, are the leaf's. -/
def vregOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState)
    (p : RegMm × List Sym) : Bool :=
  match tsubL σ ex A B p.2, S.vreg p.1 with
  | some ls, some ls' => lanesEq ls ls'
  | _, _ => false

/-- `B`'s word `w`, rewritten, is the leaf's bytes there. -/
def wordOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) (w : Write) : Bool :=
  match rmap σ ex A B w.r, tsub σ ex A B w.v with
  | some r', some v => decide (w.off + w.n ≤ sizeAt A r') &&
      (List.range w.n).all fun i => findWrite r' (w.off + i) (S.mem ++ S.known) == some (v, i)
  | _, _ => false

/-- `B`'s first `p` regions are distinct regions of `A`, no larger. -/
def inherits (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (p : Nat) : Bool :=
  (List.range p).all (fun r => match rmap σ ex A B r with
    | some r' => decide (sizeAt B r ≤ sizeAt A r')
    | none => false) &&
  (List.range p).all fun r1 => (List.range p).all fun r2 =>
    r1 == r2 || rmap σ ex A B r1 != rmap σ ex A B r2

/-- `B`'s read-only regions include those `A`'s inherited ones are. -/
def roOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (p : Nat) : Bool :=
  (List.range p).all fun r => match rmap σ ex A B r with
    | some r' => !A.ro.contains r' || B.ro.contains r
    | none => false

/-- `B`'s regions from `p` on, its fresh ones, are mapped in `m0`, do not wrap and are apart from
the others unless both are read-only. -/
def Fresh (m0 : MachineData) (B : Cut) (g' : Nat → BitVec 64) (p : Nat) : Prop :=
  ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
    Mapped m0.dmem b n ∧ NoWrap b n ∧
    ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2

theorem fresh_none {m0 : MachineData} {B : Cut} {g' : Nat → BitVec 64} {p : Nat}
    (h : B.rs.length ≤ p) : Fresh m0 B g' p := by
  intro r hr b n hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut}
  {g g' : Nat → BitVec 64} {d d' : MachineData} {ret ret' : BitVec 64} {S : SState}

theorem regOk_eval (hv : GOk σ ex (A.env g d ret) g') {d1 : MachineData}
    (hm : Match (A.env g d ret) S d1) {p : Reg64 × Sym} (h : regOk σ ex A B S p = true) :
    d1.regs.get64 p.1 = p.2.eval (B.env g' d' ret') := by
  unfold regOk at h
  split at h
  · rename_i e e' he hs
    rw [hm.regs p.1 e' hs, tsub_eval hv he]
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · rw [h]
    · exact affEq_eval h
  · cases h

theorem vregOk_eval (hv : GOk σ ex (A.env g d ret) g') {d1 : MachineData}
    (hm : Match (A.env g d ret) S d1) {p : RegMm × List Sym} (h : vregOk σ ex A B S p = true) :
    VecOk (B.env g' d' ret') p.2 (d1.zmms.get512 p.1) := by
  unfold vregOk at h
  split at h
  · rename_i ls ls' hl hs
    intro j hj
    rw [hm.vregs p.1 ls' hs j hj, tsubL_eval hv hl j]
    exact (vlaneAt_eval_of_lanesEq h j).symm
  · cases h

/-- A checked word's bytes at a leaf, and where they lie in `A`'s regions. -/
theorem wordOk_bytes (hv : GOk σ ex (A.env g d ret) g') {d1 : MachineData}
    (hm : Match (A.env g d ret) S d1) {w : Write} (h : wordOk σ ex A B S w = true) :
    ∃ r' b nA, (A.regions g)[r']? = some (b, nA) ∧ rmap σ ex A B w.r = some r' ∧
      w.off + w.n ≤ nA ∧ (B.env g' d' ret').base w.r = b ∧
      ∀ i < w.n, d1.dmem.get? (b + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval (B.env g' d' ret')) i) := by
  unfold wordOk at h
  split at h
  · rename_i r' v hr htv
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      beq_iff_eq] at h
    obtain ⟨hsz, hb⟩ := h
    obtain ⟨b, nB, nA, hB, hA⟩ := rmap_spec hv hr
    rw [sizeAt_of hA] at hsz
    refine ⟨r', b, nA, hA, hr, hsz, Env.base_eq (env := B.env g' d' ret') hB, fun i hi => ?_⟩
    rw [hm.withKnownMemory.mem r' b nA hA (w.off + i) (by omega)]
    unfold memByte
    rw [hb i hi, tsub_eval hv htv]
  · cases h

/-- **The edge's template**: a leaf of a walk from `A` matches `B` under `σ`. -/
theorem match_edge (hv : GOk σ ex (A.env g d ret) g') (hm : Match (A.env g d ret) S d')
    (hr : B.regs.all (regOk σ ex A B S) = true) (hvr : B.vregs.all (vregOk σ ex A B S) = true)
    (hw : B.words.all (wordOk σ ex A B S) = true)
    (ha : ∀ p ∈ B.aliases, p.1.eval (B.env g' d' ret') =
      (B.env g' d' ret').base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hb : ∀ p ∈ B.bounds, (p.1.eval (B.env g' d' ret')).toNat < p.2) :
    Match (B.env g' d' ret') B.S d' :=
  Cut.match_of (fun p hp => regOk_eval hv hm (List.all_eq_true.mp hr p hp))
    (fun w hw' i hi => by
      obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
      rw [hb]
      exact hby i hi) ha
    (fun p hp => vregOk_eval hv hm (List.all_eq_true.mp hvr p hp)) hb

omit [Kraken.Labels] in
theorem inherits_spec {p : Nat} (h : inherits σ ex A B p = true) :
    (∀ r < p, ∃ r', rmap σ ex A B r = some r' ∧ sizeAt B r ≤ sizeAt A r') ∧
      ∀ r1 < p, ∀ r2 < p, r1 ≠ r2 → rmap σ ex A B r1 ≠ rmap σ ex A B r2 := by
  simp only [inherits, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  refine ⟨fun r hr => ?_, fun r1 h1 r2 h2 hne => ?_⟩
  · have := h.1 r hr
    split at this
    · rename_i r' hr'
      exact ⟨r', hr', by simpa using this⟩
    · cases this
  · have := h.2 r1 h1 r2 h2
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
    exact this.resolve_left hne

omit [Kraken.Labels] in
theorem roOk_spec {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut} {p r r' : Nat}
    (h : roOk σ ex A B p = true) (hr : r < p) (hm : rmap σ ex A B r = some r') (hB : r ∉ B.ro) :
    r' ∉ A.ro := by
  have := List.all_eq_true.mp h r (List.mem_range.mpr hr)
  rw [hm] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq] at this
  exact this.resolve_right hB

/-- **The regions of `B` are well formed**: the inherited ones as `A`'s, the fresh ones by
`Fresh`; the regions that are not read-only are apart from all others. -/
theorem wf_inherit (hv : GOk σ ex (A.env g d ret) g') (hwf : (A.env g d ret).WFRo)
    {m0 : MachineData} (hk : Kept d.dmem d'.dmem) (hk0 : Kept m0.dmem d'.dmem) {p : Nat}
    (hinh : inherits σ ex A B p = true) (hro : roOk σ ex A B p = true) (hf : Fresh m0 B g' p) :
    (B.env g' d' ret').WFRo := by
  obtain ⟨h1, h2⟩ := inherits_spec hinh
  have inh : ∀ r b n, r < p → (B.regions g')[r]? = some (b, n) →
      ∃ r' nA, rmap σ ex A B r = some r' ∧ (A.regions g)[r']? = some (b, nA) ∧ n ≤ nA := by
    intro r b n hr hb
    obtain ⟨r', hr', hs⟩ := h1 r hr
    obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr'
    rw [hB, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [sizeAt_of hB, sizeAt_of hA] at hs
    exact ⟨r', nA, hr', hA, hs⟩
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_,
    fun r r' b b' n n' hr hne hb hb' => ?_⟩
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inh r b n hr hb
      have := hwf.noWrap r' b nA hA
      omega
    · exact (hf r (by omega) b n hb).2.1
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inh r b n hr hb
      exact hk _ (hwf.mapped r' b nA hA i (by omega))
    · exact hk0 _ ((hf r (by omega) b n hb).1 i hi)
  · have hr : r ∉ B.ro := hr
    by_cases hr1 : r < p
    · by_cases hr2 : r' < p
      · obtain ⟨r1', nA1, hm1, hA1, hs1⟩ := inh r b n hr1 hb
        obtain ⟨r2', nA2, hm2, hA2, hs2⟩ := inh r' b' n' hr2 hb'
        have hne' : r1' ≠ r2' := fun he => h2 r hr1 r' hr2 hne (by rw [hm1, hm2, he])
        have := hwf.disjointOf r1' r2' b b' nA1 nA2 (roOk_spec hro hr1 hm1 hr) hne' hA1 hA2
        omega
      · have := (hf r' (by omega) b' n' hb').2.2 r b n hne hb (.inr hr)
        unfold Apart at this
        omega
    · have := (hf r (by omega) b n hb).2.2 r' b' n' (Ne.symm hne) hb' (.inl hr)
      exact this

end

end

end NativeRustcX64.Sym.Cfg
