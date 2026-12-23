module

public import Elf.X64.Sym.Cfg.At2
public import ProverAsm.Layout.FillJob.Block.Ghosts
public import ProverAsm.Layout.FillJob.Block.Words
public import ProverAsm.Layout.FillJob.Block.InitCall
public import ProverAsm.Layout.FillJob.Inv

/-!
# The fills' block closures: an edge's ghosts, and what a cut's step shares

A piece entered as a fragment (`Layout.FillJob.Block.Base`): region 0 the frame from the callees' return slot
(base ghost 17), `fsz + 8` bytes; `TABLES` a label region; the dirty ranges the frame and `TABLES`.

The ghosts of an edge from cut `A` to cut `B` at a leaf state (`mkσ`): a register's ghost the leaf's value, a word's
ghost the value the leaf wrote there, a new region's base its alias's key (`absLd`). `B` takes `A`'s regions up to
`pOf cap A B`, `cap B` at most (a piece's regions new at each edge, a load's or a row's, come later). `alNew σ B`:
`B`'s new regions' keys are the ghosts the edge gives their bases.

What a cut's step shares: `frame_word`, a kept frame word's bytes; `dirty_cases`, a dirty byte a frame byte or one of
`TABLES`'; `stackOk_call`, the stack of a callee entered at the frame's base.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

@[expose] public section

/-! ## The ghosts an edge gives -/

/-- `A`'s index of the region whose base ghost is `B`'s region `r`'s. -/
def regIdxOf (A B : Cut2) (r : Nat) : Option Nat := (B.rs[r]?).bind fun q => findVar q.1 A.rs

/-- The regions `B` takes from `A`: its first, as long as `A` has them, `cap B` at most (the regions new at each
edge into `B`, a load's or a row's, though their base ghosts are the same, come later). -/
def pOf (cap : Cut2 → Nat) (A B : Cut2) : Nat :=
  min (cap B) ((List.range B.rs.length).takeWhile fun r => (regIdxOf A B r).isSome).length

/-- `e` with the ghosts `σ` gives in place of theirs. -/
def subst (σ : List (Nat × Sym)) : Sym → Sym
  | .var j => (σ.lookup j).getD (.var j)
  | .loadx r o i n => .loadx r o (subst σ i) n
  | .bin op w a b => .bin op w (subst σ a) (subst σ b)
  | .un op w a => .un op w (subst σ a)
  | e => e

/-- `B`'s alias key `e` with each load of a region from `p` on, new at the edge, as a load at its address from the
frame's base (region 0, ghost 17): `A` has no such region, or another (at a row's head, the previous row's). -/
def absLd (B : Cut2) (p : Nat) : Sym → Sym
  | .load r o n => if p ≤ r then
      match B.rs[r]? with
      | some (v, _) => .loadx 0 o (.bin .sub .W64 (.var v) (.var 17)) n
      | none => .load r o n
    else .load r o n
  | .bin op w a b => .bin op w (absLd B p a) (absLd B p b)
  | .un op w a => .un op w (absLd B p a)
  | e => e

/-- **The ghosts of an edge from `A` to `B`** at the leaf state `S` (`ex` a call's results): a register's ghost the
leaf's value, a word's ghost the value the leaf wrote there, a new region's base its alias's key (`absLd`). -/
def mkσ (cap : Cut2 → Nat) (ex : List Nat) (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  let σ1 := B.regs.foldl (fun σ q => match q.2 with
    | .var j => if 18 ≤ j ∧ j ∉ ex ∧ (σ.lookup j).isNone then
        (match S.reg q.1 with | some v => σ ++ [(j, v)] | none => σ) else σ
    | _ => σ) []
  let σ2 := B.words.foldl (fun σ w => match w.v with
    | .var j => if 18 ≤ j ∧ (σ.lookup j).isNone then
        match regIdxOf A B w.r with
        | some r' => match findWrite r' w.off (S.mem ++ S.known) with
          | some (v, 0) => σ ++ [(j, v)]
          | _ => σ
        | none => σ
      else σ
    | _ => σ) σ1
  (List.range B.rs.length).foldl (fun σ r => if pOf cap A B ≤ r then
      match B.rs[r]?, B.aliases.find? (·.2.1 == r) with
      | some (v, _), some (key, _, _) => σ ++ [(v, subst σ (absLd B (pOf cap A B) key))]
      | _, _ => σ
    else σ) σ2

/-- Ghost `q.1` after the edge is ghost `q.2` before. -/
def ren (R : List (Nat × Nat)) : List (Nat × Sym) := R.map fun q => (q.1, .var q.2)

/-- A key of only ghosts and literals. -/
def varsOnly : Sym → Bool
  | .var _ => true
  | .lit _ => true
  | .bin _ _ a b => varsOnly a && varsOnly b
  | .un _ _ a => varsOnly a
  | _ => false

/-- `B`'s new regions' keys (from region 13 on) are the ghosts the edge gives their bases. -/
def alNew (σ : List (Nat × Sym)) (B : Cut2) : Bool :=
  B.aliases.all fun q => decide (q.2.1 < 13) || (q.2.2 == 0 && varsOnly q.1 &&
    match B.rs[q.2.1]? with
    | some (v, _) => sv σ v == subst σ q.1
    | none => false)

theorem sv_of_svIs {σ : List (Nat × Sym)} {l : List (Nat × Sym)} (h : svIs σ l = true) {x : Nat} {e : Sym}
    (hx : (x, e) ∈ l) : sv σ x = e :=
  beq_iff_eq.mp (List.all_eq_true.mp h _ hx)

theorem gOf_of_sv [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {x : Nat} {e : Sym} (h : sv σ x = e) :
    gOf σ env x = e.eval env := by
  unfold gOf
  rw [h]

/-! ## What a cut's step shares -/

section
variable [Host] {k fsz : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- A frame word `o(%rsp)` (`o + 8 ≤ fsz`) whose cut word holds the start's keeps its bytes. -/
theorem frame_word (hA : At2 k m0 8 Out H c P g st) (h0 : c.rs[0]? = some (17, fsz + 8))
    (hmap : Mapped m0.dmem (rspOf m0) fsz) {o : Nat} (ho : o + 8 ≤ fsz) {v : Sym}
    (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ c.words)
    (hv : v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 o) 8))
    {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o + i)) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 (o + i)) := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hk := hA.m.known _ hw i hi
  have hb : (c.envAt k g st.data).base 0 = Fragment.fragBase m0 := Env.base_eq hr0
  have ha : Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8 + i) = rspOf m0 + BitVec.ofNat 64 (o + i) := by
    unfold Fragment.fragBase
    rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hm0 := slot_byte_w (slotAt_self hmap ho) hi
  rw [ha] at hm0
  show (c.envAt k g st.data).mem0.get? _ = _
  rw [← ha, ← hb, hk, hv, hb, ha, hm0]

/-- A dirty byte of a cut whose dirty ranges are the frame and `TABLES` (region `t`, base ghost `v`): a frame byte or
one of `TABLES`'. -/
theorem dirty_cases (hA : At2 k m0 8 Out H c P g st) (h0 : c.rs[0]? = some (17, fsz + 8)) {t v : Nat}
    (ht : c.rs[t]? = some (v, 56)) (hd : c.dirty = [(0, 0, fsz + 8), (t, 0, 56)])
    (hv : g v = addrOf gPowTablesLabel) (hfnw : NoWrap (Fragment.fragBase m0) (fsz + 8))
    (htnw : NoWrap (addrOf gPowTablesLabel) 56) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : InFrameB m0 fsz a ∨ T56 a := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hrt : (c.envAt k g st.data).regions[t]? = some (addrOf gPowTablesLabel, 56) := by
    show (c.regions g)[t]? = _
    rw [Cut.regions_get, ht, Option.map_some, hv]
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    unfold InFrameB
    unfold NoWrap at hfnw
    rw [inRange_iff hfnw]
    simp only at h1 h2 ⊢
    omega
  · rw [hrt, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    unfold T56
    unfold NoWrap at htnw
    rw [inRange_iff htnw]
    simp only at h1 h2
    omega

omit [Host] in
/-- **The stack of a callee entered at the frame's base** with `Sc + 8 ≤ S` bytes: the block's, kept mapped. -/
theorem stackOk_call {S Sc : Nat} {d1 : MachineData} (hstk : StackOk m0 S) (hSc : Sc + 8 ≤ S)
    (hrsp : rspOf d1 = Fragment.fragBase m0) (hk : Kept m0.dmem d1.dmem) : StackOk d1 Sc := by
  have hstk0 := hstk
  obtain ⟨hS0, hS1, hmapS⟩ := hstk
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat (x := rspOf m0) hS0
  have hsub1 : (rspOf d1 - BitVec.ofNat 64 Sc).toNat = (rspOf m0).toNat - 8 - Sc := by
    rw [Fragment.sub_toNat (by rw [hrsp, hfb]; omega), hrsp, hfb]
  refine ⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; omega, fun i hi ↦ ?_⟩
  have hin : scratchRet d1 Sc (rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsub1]; omega), hsub1,
      toNat_add_ofNat _ _ (by rw [hsub1]; omega), hsub1]
    omega
  obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega)
    (scratchRet_below hrsp hSc hstk0 hin)
  rw [he]
  exact hk _ (hmapS j hj)

end

end

end ProverAsm.Layout.FillJob.Block
