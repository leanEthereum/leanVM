/-
  Rv64mc.Proof.WalkC.S7EDDefs

  What `walk`'s combined part `S7E` carries from `ring_switch` (template label 589) to label 661: the functional
  facts at the cuts after label 585 (`J606E`, `J632E`, `J634E`), each the no-abort cut of `WalkB.S7XB`/`S7XC` with the
  Model's rest of the run and the values the code has moved out of `ring_switch`'s result.

  **The facts.** `St7`: the transcript at `tr top`, `GhOk`, `FrF` and the column claims (pointer `sp + 0x3d0`), kept
  by a memory agreeing with the state on the heap below `NEXT`, at and above `top` and on the frame words they read
  (`St7.keep`). `Wt7`: the ring target's limbs and the ring weight's two vectors given by their words (`WV`, a
  `Vec<E>` apart from its header), kept by `HeapKept`. `F606` (after `ring_switch`, before `committed`): the rest is
  `committed(QKECCAK)` and `verify_stacked_opening`; `F632`: the rest is `verify_stacked_opening` on the stack claims
  with the placement `q`, its variables and index in `s11`, `s10`. `J634E` states `F632` at the memory before the
  box, which the box's stores then keep.

  **The Model.** `runEq_pos`, `runEq_ring`, `runNone_ring` step `F585`'s rest across `ring_switch`; `runEq_cm`,
  `runNone_cm` across `committed`. `committed_vars`: a placement of the ghost layout has at most `36` variables
  (`build_layout`'s).

  ## Main definitions

  * `WV`, `St7`, `KW7`, `Wt7`, `F606`, `J606E`, `F632`, `J632E`, `J634E`

  ## Main results

  * `wv_of_evec`, `evec_of_wv`, `WV.keep`, `St7.keep`, `Wt7.keep`
  * `runEq_pos`, `runEq_ring`, `runNone_ring`, `runEq_cm`, `runNone_cm`, `committed_vars`
-/

import Rv64mc.Proof.WalkC.S7EC
import Rv64mc.Proof.WalkC.S8Defs
import Rv64mc.Proof.WalkB.S7XC
import Rv64mc.Proof.Whir.RingSwitchW
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr BaseM)
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Rest FrF CCs kRing kOpen stackClaims outClaims summary slot lay sclA)
open Rv64mc.Proof.WalkB (J606X J632X J634X)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## A vector by its words -/

/-- **The `Vec<E>` `xs` with capacity `c`, pointer `p` and length `l`**, its elements live. -/
def WV (env : Env) (M : MachineState) (c p l : Word) (xs : List E) : Prop :=
  l = BitVec.ofNat 64 xs.length ∧ xs.length ≤ c.toNat ∧ c.toNat < 2 ^ 63 ∧ EListAt M p (xs.map Model.limbs) ∧
    env.Live M p (Layouts.E.byteSize * xs.length)

theorem wv_of_evec {M : MachineState} {a : Word} {xs : List E} (h : EVecAt env M a xs) :
    WV env M (vecCap M a) (vecPtr M a) (vecLen M a) xs := by
  obtain ⟨ptr, cap, hV, hl⟩ := h
  have hc := hV.cap_lt
  have hle := hV.len_le
  rw [List.length_map] at hle
  refine ⟨by rw [hV.len_eq, List.length_map], ?_, ?_, by rw [hV.ptr_eq]; exact hV.elems, by rw [hV.ptr_eq]; exact hl⟩
  · rw [hV.cap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hle
  · rw [hV.cap_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc

/-- **The vector at `a` from its words**: a header holding `c`, `p`, `l`. -/
theorem evec_of_wv {M : MachineState} {a c p l : Word} {xs : List E} (h : WV env M c p l xs)
    (hc : vecCap M a = c) (hp : vecPtr M a = p) (hl : vecLen M a = l) : EVecAt env M a xs := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨p, c.toNat, ⟨hp, by rw [hc]; exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm,
    by rw [hl, h1, List.length_map], by rw [List.length_map]; exact h2, h3, h4⟩, h5⟩

theorem WV.keep {M X : MachineState} {c p l : Word} {xs : List E} (h : WV env M c p l xs) (hH : HeapKept env M X) :
    WV env X c p l xs :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.keep (by rw [List.length_map]; exact hH.keeps h.2.2.2.2), hH.live h.2.2.2.2⟩

/-! ## The facts the code keeps -/

/-- **The transcript `t`, the ghosts `g` and the column claims `cl`** (pointer `sp + 0x3d0`, `n` of them) at `M`. -/
def St7 (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (g : Gh) (cl : List ColumnClaim)
    (t : Model.TState) (n : Word) : Prop :=
  TranscriptAt env M (tr top) t ∧ GhOk bc g ∧ FrF env bc top M g ∧
    CCs env M (M.getMem (top + 18446744073709551328#64)) n cl

/-- The frame words `St7` reads: the transcript (`sp + 0x98` to `sp + 0x200`), `FrW`, the claims' pointer. -/
def KW7 (top b : Word) : Prop :=
  (top.toNat - 1112 ≤ b.toNat ∧ b.toNat < top.toNat - 752) ∨ FrW top b ∨
    (top.toNat - 288 ≤ b.toNat ∧ b.toNat < top.toNat - 280)

/-- **`St7` kept** by a memory agreeing with `M` on the heap below `NEXT`, at and above `top` and on `KW7`. -/
theorem St7.keep {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top n : Word}
    {regs : Reg → Word} {m M X : MachineState} {g : Gh} {cl : List ColumnClaim} {t : Model.TState}
    (h : St7 env bc top M g cl t n) (hC : Ctx env top regs m) (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m)
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0)
    (hq : M.getMem (lay top + 144#64) = regs .x11) (hA : WalkT.Agree env top M X)
    (hk : ∀ b, KW7 top b → X.getMem b = M.getMem b) : St7 env bc top X g cl t n := by
  have hlay := env.layout
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  obtain ⟨hT, hG, hF, hCC⟩ := h
  refine ⟨trAt_keepE hC hAl hB hlim hT hA.next (fun b hb => hA.below b (by omega)) hA.above
    (fun b h1 h2 => hk b (.inl ⟨by omega, by omega⟩)), hG,
    frF_keep hF hA (fun b hb => hk b (.inr (.inl hb))) (by omega) hal hq hC.bc.2.1
      ⟨hC.bc.2.2.1.1.imp_left fun h => le_trans h hnm, hC.bc.2.2.1.2⟩, ?_⟩
  rw [hk _ (.inr (.inr ⟨by tn, by tn⟩))]
  exact WalkW.cCs_keep ⟨hA.next, hA.below⟩ hCC

/-- **The ring target `rt` and weight `rw`**: the target's limbs `t0`, `t1`, the point's and the coefficients' words
    (capacity, pointer, length). -/
def Wt7 (env : Env) (M : MachineState) (rt : E) (rw : Model.RingWeightRust) (t0 t1 c1 p1 l1 c2 p2 l2 : Word) :
    Prop :=
  t0 = (Model.limbs rt).1 ∧ t1 = (Model.limbs rt).2 ∧ WV env M c1 p1 l1 rw.point ∧
    WV env M c2 p2 l2 rw.coefficients

theorem Wt7.keep {M X : MachineState} {rt : E} {rw : Model.RingWeightRust} {t0 t1 c1 p1 l1 c2 p2 l2 : Word}
    (h : Wt7 env M rt rw t0 t1 c1 p1 l1 c2 p2 l2) (hH : HeapKept env M X) :
    Wt7 env X rt rw t0 t1 c1 p1 l1 c2 p2 l2 :=
  ⟨h.1, h.2.1, h.2.2.1.keep hH, h.2.2.2.keep hH⟩

/-! ## The cuts -/

section Facts

variable (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
  (M : MachineState)

/-- **After `ring_switch`** (label 606): the rest is `committed(QKECCAK)`, then `verify_stacked_opening` on the
    stack claims of the ring claim and the column claims `cl` (`s6` of them); the target's limbs in `s7`, `s5`, the
    weight's point (capacity `s8`, words at `sp + 0x420`, `0x428`) and coefficients (capacity `s9`, words at
    `sp + 0x410`, `0x418`). -/
def F606 : Prop :=
  ∃ (g : Gh) (cl : List ColumnClaim) (s : Model.SummaryRust) (t : Model.TState) (rt : E)
    (rw : Model.RingWeightRust),
    RunEq bc pi pf (Model.TM.ofOption (g.layout.committed 4) >>= fun q =>
      kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) t ∧
    St7 env bc top M g cl t (R .x22) ∧
    Wt7 env M rt rw (R .x23) (R .x21) (R .x24) (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)) (R .x25) (M.getMem (top + 18446744073709551392#64))
      (M.getMem (top + 18446744073709551400#64))

/-- **After `committed`** (label 632): as `F606`, the placement `q` its result, its variables in `s11` and its index
    in `s10`. -/
def F632 : Prop :=
  ∃ (g : Gh) (cl : List ColumnClaim) (s : Model.SummaryRust) (t : Model.TState) (rt : E)
    (rw : Model.RingWeightRust) (q : Model.PlacementRust),
    RunEq bc pi pf
      (kOpen g.root g.layout.stackLog g.rate.toNat (stackClaims g.layout q rw rt cl g.oodPoint g.oodValue) s) t ∧
    St7 env bc top M g cl t (R .x22) ∧
    Wt7 env M rt rw (R .x23) (R .x21) (R .x24) (M.getMem (top + 18446744073709551408#64))
      (M.getMem (top + 18446744073709551416#64)) (R .x25) (M.getMem (top + 18446744073709551392#64))
      (M.getMem (top + 18446744073709551400#64)) ∧
    R .x27 = BitVec.ofNat 64 q.variableCount ∧ q.variableCount < 2 ^ 64 ∧ R .x26 = q.index

end Facts

/-- **Step 1212**, before `committed`: `J606X` with `F606`. -/
def J606E : InvW := fun bc pi pf env ret top regs m R M => J606X env ret top regs m R M ∧ F606 env bc pi pf top R M

/-- **Step 1264**, before the box: `J632X` with `F632`. -/
def J632E : InvW := fun bc pi pf env ret top regs m R M => J632X env ret top regs m R M ∧ F632 env bc pi pf top R M

/-- **Step 1268**, the box (`a0`) allocated: `J634X`, and a memory `M1` before the box (`NEXT` at most the box) where
    `BaseM`, the `Layout`'s bytecode word and `F632` hold, the memory agreeing with it below its `NEXT` and from the
    stack pointer on. -/
def J634E : InvW := fun bc pi pf env ret top regs m R M =>
  J634X env ret top regs m R M ∧ ∃ M1 : MachineState, BaseM env ret top regs m M1 ∧
    M1.getMem (lay top + 144#64) = regs .x11 ∧ (env.next M1).toNat ≤ (R .x10).toNat ∧
    (∀ b : Word, (b.toNat < (env.next M1).toNat ∨ top.toNat - 1264 ≤ b.toNat) → M.getMem b = M1.getMem b) ∧
    F632 env bc pi pf top R M1

/-! ## The Model -/

/-- `F585`'s rest past the stream's position. -/
theorem runEq_pos {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {layout : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {op : List E} {ov : E}
    {bus : Model.BusResultRust} {claims : List ColumnClaim} {o : Model.KeccakOpenings} {ks : ℕ}
    {tk : Model.TState}
    (h : RunEq bc pi pf (Model.TM.streamPosition >>= fun ke =>
      kRing layout rows rate root op ov bus claims o ks ke) tk) :
    RunEq bc pi pf (kRing layout rows rate root op ov bus claims o ks tk.streamOffset) tk := by
  exact h.bind_some (x := Model.TM.streamPosition) (a := tk.streamOffset) (t' := tk) rfl

/-- **`kRing`'s rest across `ring_switch`**, where it returns. -/
theorem runEq_ring {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {layout : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {op : List E} {ov : E}
    {bus : Model.BusResultRust} {claims : List ColumnClaim} {o : Model.KeccakOpenings} {ks ke : ℕ}
    {tk t' : Model.TState} {rt : E} {rw : Model.RingWeightRust}
    (h : RunEq bc pi pf (kRing layout rows rate root op ov bus claims o ks ke) tk)
    (hx : (Model.ringSwitchRust o.inputs.1 o.inputs.2).run tk = some ((rt, rw), t')) :
    RunEq bc pi pf (Model.TM.ofOption (layout.committed 4) >>= fun q =>
      kOpen root layout.stackLog rate.toNat (stackClaims layout q rw rt (claims ++ outClaims o) op ov)
        (summary layout rows rate bus ks ke)) t' := by
  unfold kRing at h
  have h2 := h.bind_some hx
  exact h2

/-- **The run fails** where `ring_switch` fails. -/
theorem runNone_ring {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {layout : Model.LayoutRust}
    {rows : List (BitVec 64)} {rate : BitVec 64} {root : List (BitVec 8)} {op : List E} {ov : E}
    {bus : Model.BusResultRust} {claims : List ColumnClaim} {o : Model.KeccakOpenings} {ks ke : ℕ}
    {tk : Model.TState}
    (h : RunEq bc pi pf (kRing layout rows rate root op ov bus claims o ks ke) tk)
    (hx : (Model.ringSwitchRust o.inputs.1 o.inputs.2).run tk = none) :
    ((WalkW.kAnn bc pi).run (WalkW.t0 bc pi pf)).isSome = false := by
  unfold kRing at h
  exact h.bind_none hx

/-- **`F606`'s rest across `committed`**, where it returns `q`. -/
theorem runEq_cm {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {o : Option Model.PlacementRust}
    {k : Model.PlacementRust → Model.TM Model.SummaryRust} {t : Model.TState} {q : Model.PlacementRust}
    (h : RunEq bc pi pf (Model.TM.ofOption o >>= k) t) (ho : o = some q) : RunEq bc pi pf (k q) t :=
  h.bind_some (by subst ho; rfl)

/-- **The run fails** where `committed` fails. -/
theorem runNone_cm {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {o : Option Model.PlacementRust}
    {k : Model.PlacementRust → Model.TM Model.SummaryRust} {t : Model.TState}
    (h : RunEq bc pi pf (Model.TM.ofOption o >>= k) t) (ho : o = none) :
    ((WalkW.kAnn bc pi).run (WalkW.t0 bc pi pf)).isSome = false :=
  h.bind_none (by subst ho; rfl)

/-! ## The placements' variables -/

private theorem mapM_mem7 {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {r : List β}, l.mapM f = some r → ∀ x ∈ r, ∃ a ∈ l, f a = some x
  | [], r, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    simp
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, List.mem_cons_self .., hb⟩
    · obtain ⟨a', ha', h'⟩ := mapM_mem7 hr' x hx
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

private theorem placementRust_vars7 {offs : List (Option (BitVec 64))} {kc : ℕ × ℕ} {q : Model.PlacementRust}
    (h : Model.placementRust offs kc = some (some q)) : q.variableCount = kc.1 := by
  unfold Model.placementRust at h
  split at h
  · simp only [Option.map_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, -, rfl⟩ := h
    rfl
  · split_ifs at h
    · simp at h
    cases ho : offs.getD kc.2 none with
    | none => rw [ho] at h; simp at h
    | some o =>
      rw [ho] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact h ▸ rfl

/-- Every placement `build_layout` returns has at most `36` variables (`S8Fun.buildLayoutRust_vars`'s proof). -/
private theorem build_vars7 {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) :
    ∀ q ∈ l.placements, ∀ pl, q = some pl → pl.variableCount ≤ 36 := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, hps, rfl⟩ := h
    obtain ⟨-, h2, h3, -, h5⟩ := hc
    have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      have := List.all_eq_true.mp h3 x hx
      simp only [decide_eq_true_eq, BitVec.le_def] at this
      simpa using this
    have hH := Model.tableLogHeights_le _ hrows'
    rw [← Model.tableLogHeightsRust_eq] at hH
    have hlm : lm.toNat ≤ 30 := by rw [BitVec.le_def] at h2; simpa using h2
    intro q hq pl hpl
    subst hpl
    obtain ⟨a, ha, hpa⟩ := mapM_mem7 hps _ hq
    rw [placementRust_vars7 hpa]
    have hk := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 ha)
    rw [Layout.LayoutOkModel.columnKappasRust_src] at hk
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hk
    rw [← hs]
    exact Layout.LayoutOkModel.src_eval_le hlm (by omega) hH s

/-- **The ghost layout's committed column has at most `36` variables.** -/
theorem committed_vars {bc : Model.BytecodeRust} {g : Gh} {q : Model.PlacementRust} (hG : GhOk bc g)
    (h : g.layout.committed 4 = some q) : q.variableCount ≤ 36 := by
  obtain ⟨⟨lm, hb⟩, -⟩ := hG
  unfold Model.LayoutRust.committed at h
  rw [List.getD_eq_getElem?_getD] at h
  cases h4 : g.layout.placements[4]? with
  | none => rw [h4] at h; simp at h
  | some o =>
    rw [h4] at h
    simp only [Option.getD_some] at h
    exact build_vars7 hb o (List.mem_of_getElem? h4) q h

end Rv64mc.Proof.WalkC
