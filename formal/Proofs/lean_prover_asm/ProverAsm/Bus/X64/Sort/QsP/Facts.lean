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
length ghost 21; the limit ghost 22, at most `L`; the ancestor pivot ghost 23. -/
def Loop (g : Nat → BitVec 64) (d : MachineData) (pre cur : List T) : Prop :=
  ElemsAt TripleAt 24 d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    g 20 = off (reg m0 .rdi) (24 * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length ∧
    (g 22).toNat < 2 ^ 32 ∧ (g 22).toNat ≤ L ∧ AncOk m0 (g 23) pre cur

/-- At the loop's head: the loop's state, the runtime now, the direction flag clear, at least `33` elements. -/
def PLp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 33 ≤ (g 21).toNat ∧ ∃ σc pre cur, RtNow rt S σ xs m0 σc d ∧ Loop L xs m0 g d pre cur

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
