/-
  Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Loops

  **The two fill loops of `vec![o; n]`** (wave T3), each writing the first `n - 1` slots of the new block, one a pass,
  counted up (`Auto.loopUp`), then the tail (`tailT`); the element's tag, read at label 40 (`fillT`), chooses one:

  * `Some e` (labels 48 to 52): the tag `1` and the two limbs of `e`, from registers loaded before the loop;
  * `None` (labels 64 to 66): the tag `0` alone, the payload left stale (`OptEAtH none` reads only the tag).

  ## Main definitions

  * `SomeR`, `NoneR`, `FillR`: the registers at each loop's head and at label 40

  ## Main results

  * `loopS`, `loopN`, `fillT`
-/

import Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Tail
import Rv64mcFaithful.ProofF.Auto.Loop

namespace Rv64mc.ProofF.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0)
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The registers at the `Some` loop's head** (label 48), `j` slots written: `TailR`'s, the tag `1` in `t1`, the
limbs in `a6`, `a7`, the cursor `a5` at slot `j`, the end `t0` at slot `n - 1`. -/
def SomeR (top Qb : Word) (q : Nat) (e : Word × Word) (regs : Reg → Word) (j : Nat) (R : Reg → Word) : Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x6 = 1#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = Qb ∧ R .x14 = regs .x12 ∧ R .x16 = e.1 ∧ R .x17 = e.2 ∧ R .x21 = regs .x21 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27) ∧
    (R .x15).toNat = q + 24 * j ∧ (R .x5).toNat = q + 24 * ((regs .x12).toNat - 1)

/-- **The registers at the `None` loop's head** (label 64), `j` slots written: `TailR`'s, the cursor `a5` at slot `j`,
the end `a6` at slot `n - 1`. -/
def NoneR (top Qb : Word) (q : Nat) (regs : Reg → Word) (j : Nat) (R : Reg → Word) : Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = Qb ∧ R .x14 = regs .x12 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
    (R .x15).toNat = q + 24 * j ∧ (R .x16).toNat = q + 24 * ((regs .x12).toNat - 1)

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The `Some e` loop** (label 48), from any pass `j < n - 1` with the first `j` slots written. -/
theorem loopS {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : Nat} {e : Word × Word} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : Cont env p live τ (some e) Q ret top rest regs m)
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : OptPre env (some e) live regs m)
    (hgk : GhostOk env.alloc g live) (hτ : g.list.hi ≤ τ) {q : Nat} {g' : LHeap} {Qb : Word}
    (hg : galloc g (24 * (regs .x12).toNat) 8 = some (q, g'))
    (hfresh : (⟨q, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live) (hq : Qb.toNat = q)
    (hn0 : (regs .x12).toNat ≠ 0) :
    ∀ j R M, j < (regs .x12).toNat - 1 →
      (SomeR top Qb q e regs j R ∧ Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m M ∧
        ∀ t, t < j → ∀ w : Word, w.toNat = q + 24 * t → OptEAtH M w (some e)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  refine Auto.loopUp _ fun j R M hj hI ih => ?_
  obtain ⟨⟨hR, r15, r5⟩, hK, hel⟩ := hI
  have hn := hpre.2.2.2.2.2.2.2.2
  have hW := hK.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hly := env.layout
  have hk := hK.1.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hK.1.1.1, hK.1.1.2.1] at hk
  simp only [Hole.stop] at hk
  obtain ⟨-, hq8, -, hqb, hqt⟩ := hk
  have hal := le_alignSize (24 * (regs .x12).toNat)
  have e8 : (R .x15 + 8#64).toNat = (R .x15).toNat + 8 := toNat_add_lt (by omega)
  have e16 : (R .x15 + 16#64).toNat = (R .x15).toNat + 16 := toNat_add_lt (by omega)
  have e24 : (R .x15 + 24#64).toNat = (R .x15).toNat + 24 := toNat_add_lt (by omega)
  have hK' : Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m
      (((M.setMem (R .x15) 1#64).setMem (R .x15 + 8#64) e.1).setMem (R .x15 + 16#64) e.2) :=
    ((hK.setMem (by omega) (by omega) (by omega) _).setMem (by omega) (by omega) (by omega) _).setMem (by omega)
      (by omega) (by omega) _
  have hel' : ∀ t, t < j + 1 → ∀ w : Word, w.toNat = q + 24 * t →
      OptEAtH (((M.setMem (R .x15) 1#64).setMem (R .x15 + 8#64) e.1).setMem (R .x15 + 16#64) e.2) w (some e) :=
    fun t ht w hw => by
      rcases Nat.lt_or_ge t j with ht' | ht'
      · refine optEAt_keep (by omega) (fun y h1 h2 => ?_) (hel t ht' w hw)
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      · rw [show w = R .x15 from BitVec.eq_of_toNat_eq (by omega)]
        exact optEAt_stores (o := some e) ⟨rfl, rfl, rfl⟩
  rv_introT hR
  rv_symTH hp stop [96, 134] with [hL]
  · omega
  · omega
  · omega
  · have hne : (R .x15 + 24#64).toNat ≠ (R .x5).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact ih _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by show (R .x15 + 24#64).toNat = _; omega, r5⟩, hK', hel'⟩
  · have := congrArg BitVec.toNat hc
    exact tailT hp hL hk hpre_2 hlim h16 hpre hgk hτ hg hfresh hq hn0
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by show (R .x15 + 24#64).toNat = _; omega⟩
      hK' fun t ht => hel' t (by omega)

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The `None` loop** (label 64), from any pass `j < n - 1` with the first `j` slots' tags written. -/
theorem loopN {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : Cont env p live τ none Q ret top rest regs m)
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : OptPre env none live regs m)
    (hgk : GhostOk env.alloc g live) (hτ : g.list.hi ≤ τ) {q : Nat} {g' : LHeap} {Qb : Word}
    (hg : galloc g (24 * (regs .x12).toNat) 8 = some (q, g'))
    (hfresh : (⟨q, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live) (hq : Qb.toNat = q)
    (hn0 : (regs .x12).toNat ≠ 0) :
    ∀ j R M, j < (regs .x12).toNat - 1 →
      (NoneR top Qb q regs j R ∧ Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m M ∧
        ∀ t, t < j → ∀ w : Word, w.toNat = q + 24 * t → OptEAtH M w none) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 128, ret, top⟩ :: rest, R, M⟩ := by
  refine Auto.loopUp _ fun j R M hj hI ih => ?_
  obtain ⟨⟨hR, r15, r16⟩, hK, hel⟩ := hI
  have hn := hpre.2.2.2.2.2.2.2.2
  have hW := hK.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hly := env.layout
  have hk := hK.1.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hK.1.1.1, hK.1.1.2.1] at hk
  simp only [Hole.stop] at hk
  obtain ⟨-, hq8, -, hqb, hqt⟩ := hk
  have hal := le_alignSize (24 * (regs .x12).toNat)
  have e24 : (R .x15 + 24#64).toNat = (R .x15).toNat + 24 := toNat_add_lt (by omega)
  have hK' : Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m (M.setMem (R .x15) 0#64) :=
    hK.setMem (by omega) (by omega) (by omega) _
  have hel' : ∀ t, t < j + 1 → ∀ w : Word, w.toNat = q + 24 * t → OptEAtH (M.setMem (R .x15) 0#64) w none :=
    fun t ht w hw => by
      rcases Nat.lt_or_ge t j with ht' | ht'
      · exact optEAt_keep (by omega) (fun y h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
          (hel t ht' w hw)
      · rw [show w = R .x15 from BitVec.eq_of_toNat_eq (by omega)]
        simp [OptEAtH]
  rv_introT hR
  rv_symTH hp stop [128, 134] with [hL]
  · omega
  · have hne : (R .x15 + 24#64).toNat ≠ (R .x16).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    exact ih _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by show (R .x15 + 24#64).toNat = _; omega, r16⟩, hK', hel'⟩
  · have := congrArg BitVec.toNat hc
    exact tailT hp hL hk hpre_2 hlim h16 hpre hgk hτ hg hfresh hq hn0
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by show (R .x15 + 24#64).toNat = _; omega⟩
      hK' fun t ht => hel' t (by omega)

/-- **The registers at the fill's entry** (label 40), the block allocated: the byte count `24 n` in `s0`, the block in
`a3`, the rest as `TailR`'s. -/
def FillR (top Qb : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x13 = Qb ∧ R .x14 = regs .x12 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
    (R .x8).toNat = 24 * (regs .x12).toNat

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **The fill for `n ≥ 2`** (label 40): the element's tag chooses the loop, entered at its first pass. -/
theorem fillT {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : Nat} {o : Option (Word × Word)} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : Cont env p live τ o Q ret top rest regs m)
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : OptPre env o live regs m)
    (hgk : GhostOk env.alloc g live) (hτ : g.list.hi ≤ τ) {q : Nat} {g' : LHeap} {Qb : Word}
    (hg : galloc g (24 * (regs .x12).toNat) 8 = some (q, g'))
    (hfresh : (⟨q, alignSize (24 * (regs .x12).toNat)⟩ : Hole) ∉ live) (hq : Qb.toNat = q)
    (hn2 : 2 ≤ (regs .x12).toNat) {R : Reg → Word} {M : MachineState} (hR : FillR top Qb regs R)
    (hK : Kept env live g' q (alignSize (24 * (regs .x12).toNat)) top ret regs m M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 80, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hR, r8⟩ := hR
  have hn := hpre.2.2.2.2.2.2.2.2
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hK.2.2.2.2.1.winFacts
  have hly := env.layout
  have hk' := hK.1.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hK.1.1.1, hK.1.1.2.1] at hk'
  simp only [Hole.stop] at hk'
  obtain ⟨-, hq8, -, hqb, hqt⟩ := hk'
  have hal := le_alignSize (24 * (regs .x12).toNat)
  have hw11 := inWindow_iff.1 hpre.2.2.1
  have heM : OptEAtH M (regs .x11) o :=
    optEAt_keep (by omega) (fun y h1 h2 => hK.2.1 y (hpre.2.2.2.1 y h1 h2)) hpre.2.1
  have hx : (R .x8 + Qb + 18446744073709551592#64).toNat = q + 24 * ((regs .x12).toNat - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, r8, hq]; simp only [BitVec.toNat_ofNat]; omega
  have hn0 : (regs .x12).toNat ≠ 0 := by omega
  cases o with
  | none =>
    have ht : M.getMem (regs .x11) = 0#64 := by simpa [OptEAtH, GenF.Layouts.OptionE.tagOffset] using heM
    rv_introT hR
    rv_symTH hp stop [128] with [hL]
    · exact loopN hp hL hk hpre_2 hlim h16 hpre hgk hτ hg hfresh hq hn0 0 _ _ (by omega)
        ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by show Qb.toNat = _; omega, hx⟩, hK,
          fun t ht => absurd ht (by omega)⟩
    · exact absurd ht hc
  | some e =>
    obtain ⟨ht, he1, he2⟩ : M.getMem (regs .x11) = 1#64 ∧ M.getMem (regs .x11 + 8#64) = e.1 ∧
        M.getMem (regs .x11 + 16#64) = e.2 := by
      simpa [OptEAtH, EAtH, GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1, BitVec.add_assoc] using heM
    rv_introT hR
    rv_symTH hp stop [96] with [hL]
    · rw [ht] at hc; exact absurd hc (by decide)
    · exact loopS hp hL hk hpre_2 hlim h16 hpre hgk hτ hg hfresh hq hn0 0 _ _ (by omega)
        ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, he1, he2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by show Qb.toNat = _; omega,
          hx⟩, hK, fun t ht => absurd ht (by omega)⟩

end Rv64mc.ProofF.Runtime.FromElemOpt
