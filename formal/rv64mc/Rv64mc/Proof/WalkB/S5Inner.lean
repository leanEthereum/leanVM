/-
  Rv64mc.Proof.WalkB.S5Inner

  The column claims' inner loop in `walk`'s part `S5X` with no abort (template labels 347 to 371), `WalkT.il` re-run
  with `XL5`: each of row `k`'s values cloned with no abort (`clSealedB`, over `BoolB1a3.cloneEW`'s statement: the
  point at most `30` long, so the clone within `cC5`), the claim pushed at the claims' length fits the Model layout
  (`tabFit`: its column `cb5 k + t`, its point `table_log_heights[k]` long), back to the head or on to the next row
  (`N321B`).

  ## Main definitions

  * `ClPB`, `ClQB`

  ## Main results

  * `heights_le`, `clSealedB`, `ilB`
-/

import Rv64mc.Proof.WalkB.S5Row

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS IInv N321 ClP ClQ W5)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A Model layout's heights are at most `30`.** -/
theorem heights_le {La : Model.LayoutRust} (h : LayoutOkI La) (k : Nat) : La.tableLogHeights.getD k 0 ≤ 30 := by
  rcases Nat.lt_or_ge k La.tableLogHeights.length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨b, hbm, -, hb⟩ := h.heights k hk
    rw [← hb]
    exact (h.ok.bounds.blocks b (List.mem_append_left _ (List.mem_append_left _ hbm))).1
  · rw [List.getD_eq_default _ _ hk]; omega

theorem cb5_le {k : Nat} (hk : k < 6) : cb5 k ≤ 66 := by interval_cases k <;> decide

/-- `clone`'s precondition with no abort at label 353: `ClP`, the source at most `30` long, the heap holding a
    clone's charge. -/
@[irreducible] def ClPB (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ClP env ret top regs m Ms c0 q0 c q l r M ∧ (r .x12).toNat ≤ 30 ∧ (env.next M).toNat + cC5 ≤ env.heapEnd.toNat

/-- `clone`'s postcondition with no abort at label 353: `ClQ`, the clone's length (`sp + 0x468`) the source's,
    `NEXT` within `cC5`, the heap below `NEXT` kept. -/
@[irreducible] def ClQB (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 c q l : Word)
    (r : Reg → Word) (M : MachineState) (r' : Reg → Word) (M' : MachineState) : Prop :=
  ClQ env ret top regs m Ms c0 q0 c q l r M r' M' ∧
    (M'.getMem (top + 18446744073709551480#64)).toNat = (r .x12).toNat ∧
    (env.next M').toNat ≤ (env.next M).toNat + cC5 ∧ ∀ a : Word, a.toNat < (env.next M).toNat → M'.getMem a = M.getMem a

/-- **`clone`'s no-abort contract at label 353**, from `ClPB` to `ClQB`. -/
theorem clSealedB {p : Lprog (Op Reg) Reg} {j needC : Nat}
    (hcl : HoldsT env p j needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hC : Ctx env top regs m) {Ms : MachineState} {c0 q0 c q l : Word} (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needC (ClPB env ret top regs m Ms c0 q0 c q l) (ClQB env ret top regs m Ms c0 q0 c q l)
      SretVecOut := by
  have hl := env.layout
  have htl := top.isLt
  have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  refine Isa.TContract.mono hcl (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold ClPB at hcp
    obtain ⟨hcp, h30, hfit⟩ := hcp
    unfold ClP at hcp
    obtain ⟨e2, e10, hb, -⟩ := hcp
    have esp : (sp top).toNat = top.toNat - 1264 := by tn
    refine ⟨⟨⟨.inr (by rw [e2, e10, es, esp]; omega), by rw [e10, es]; simp only [Layouts.Vec.byteSize]; omega⟩, ?_,
      by rw [e10, es]; omega, hb⟩, ?_⟩
    · unfold Runtime.MemsetT.InWin; rw [e10, es]; simp only [Layouts.Vec.byteSize]; right; omega
    · unfold Fits Runtime.CloneB.cloneBudget; unfold cC5 at hfit; omega
  · have hcp := hpre.1.2.2.2.2.1
    unfold ClPB at hcp
    obtain ⟨hcp, h30, -⟩ := hcp
    unfold ClP at hcp
    obtain ⟨e2, e10, -, hS⟩ := hcp
    have e2' : top' = sp top := hpre.1.1.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold ClQB ClQ
    obtain ⟨⟨hV, hlen, -⟩, hnx⟩ := hP
    have hO : ∀ a, SretVecOut r M' a → top.toNat - 152 ≤ a.toNat ∧ a.toNat < top.toNat - 128 := fun a h => by
      unfold SretVecOut InRange at h; rw [e10, es] at h; simp only [Layouts.Vec.byteSize] at h; omega
    obtain ⟨hS', rd, hbel⟩ := hS.callK hC hH hlim hf hc hst (fun a h => by have := hO a h; omega)
      fun b hb h => by have := hO b h; unfold W5 at hb; omega
    refine ⟨⟨hS', by rw [← e10]; exact hV, fun a h1 h2 => rd a h1 fun h => h2 ?_⟩, ?_, ?_, hbel⟩
    · unfold SretVecOut at h; rwa [e10] at h
    · rw [e10, Runtime.VecHdrT.vecLen_eq] at hlen
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlen
      rw [hlen]
    · unfold Runtime.CloneB.cloneBudget at hnx; unfold cC5; omega

/-- `St5.heap` at an address equal to the claims' element `j`'s word `o`. -/
private theorem St5.heapAt {ret top : Word} {regs : Reg → Word} {m M : MachineState} {Ms : MachineState}
    {c0 q0 c q l v a : Word} {j : Nat} (o : Nat)
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hj : j < c.toNat) (hl : l.toNat ≤ j) (ho : o + 8 ≤ 48)
    (ha : a = q + BitVec.ofNat 64 (48 * j + o)) : St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  subst ha; exact h.heap hC hlim hj hl ho

/-- `St5` with a claim pushed at its length. -/
private theorem St5.push {ret top : Word} {regs : Reg → Word} {m M : MachineState} {Ms : MachineState}
    {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hl : l.toNat < c.toNat) (hv : VecT env M (q + BitVec.ofNat 64 (48 * l.toNat)) 16) :
    St5 env ret top regs m Ms c0 q0 M c q (l + 1#64) :=
  ⟨h.base, h.rel, WalkT.push h.cl hl hv, h.buf, h.ent⟩

set_option hygiene false in
/-- Two addresses apart, as numbers. -/
local macro "nea" : tactic => `(tactic| (apply Tactic.ne_of_toNat; first
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  | omega))

set_option hygiene false in
/-- A read through the loop's stores, each apart from the address read. -/
local macro "rdm" : tactic => `(tactic| simp (disch := nea) only [MachineState.getMem_setMem_ne])

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- The claim's six stores and the frame's three, from the clone's state. -/
local macro "chain" : tactic => `(tactic| (
  refine St5.heapAt 0 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, Nat.add_zero])
  refine St5.heapAt 8 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 16 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 40 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 32 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  refine St5.heapAt 24 ?_ hC hlim hlv (by rw [hl63]) (by omega) (by rw [h25, BitVec.add_assoc, ← BitVec.ofNat_add])
  s5f; s5f; s5f; exact hS1))

/-- The inner loop's nine stores (three into the frame above the clone, six into the claim at `x25`). -/
abbrev chain9 (m1 : MachineState) (top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word) : MachineState :=
  ((((((((m1.setMem (top + 18446744073709551488#64) v1).setMem (top + 18446744073709551496#64) v2).setMem
    (top + 18446744073709551504#64) v3).setMem (x25 + 24#64) v4).setMem (x25 + 32#64) v5).setMem
    (x25 + 40#64) v6).setMem (x25 + 16#64) v7).setMem (x25 + 8#64) v8).setMem x25 v9

/-- **A word apart from the nine stores** reads as before them. -/
theorem chain9_get {m1 : MachineState} {top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 b : Word}
    (hlim : 1264 ≤ top.toNat) (h25 : x25.toNat + 48 < 2 ^ 64)
    (hb : b.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ b.toNat)
    (hc : b.toNat < x25.toNat ∨ x25.toNat + 48 ≤ b.toNat) :
    (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem b = m1.getMem b := by
  have f : ∀ o : Nat, o + 8 ≤ 48 → (x25 + BitVec.ofNat 64 o).toNat = x25.toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have ne : ∀ a : Word, b.toNat ≠ a.toNat → b ≠ a := fun a h => Tactic.ne_of_toNat h
  have e1 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have e2 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := by tn
  have e3 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by tn
  rw [chain9, MachineState.getMem_setMem_ne (ne _ (by omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 8 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 16 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 40 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 32 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [f 24 (by omega)]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [e3]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [e2]; omega)),
    MachineState.getMem_setMem_ne (ne _ (by rw [e1]; omega))]

/-- **`XL5` after the inner loop's nine stores**: the pushed claim, of column `cb5 k + t` and a point
    `table_log_heights[k]` long, fits. -/
theorem xl_chain {top q l x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} {La : Model.LayoutRust} {n : Nat}
    {m1 : MachineState} {k t : Nat} (h : XL5 env top La q l n m1) (hOk : LayoutOkI La)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hnh : (env.next m1).toNat ≤ env.heapEnd.toNat) (hq : x25 = q + BitVec.ofNat 64 (48 * l.toNat))
    (hb : q.toNat + 48 * l.toNat + 48 ≤ (env.next m1).toNat) (hk : k < 6) (ht : t < Bus.BusBalB.wOf k)
    (hcol : v4.toNat = cb5 k + t) (hlen : v7.toNat = La.tableLogHeights.getD k 0) :
    XL5 env top La q (l + 1#64) n (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9) := by
  have hlay := env.layout
  have hnl := (env.next m1).isLt
  have e25 : x25.toNat = q.toNat + 48 * l.toNat := by rw [hq, toNat_add_ofNat (by omega)]
  have g : ∀ b : Word, (b.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ b.toNat) →
      (b.toNat < x25.toNat ∨ x25.toNat + 48 ≤ b.toNat) →
      (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem b = m1.getMem b :=
    fun b hb hc => chain9_get (by omega) (by omega) hb hc
  refine XL5.push ?_ (by omega) ?_
  · refine h.keep ?_ ?_ ?_ ?_
    · unfold Env.next; rw [g _ (by omega) (by omega)]; exact h.nx
    · have et : (tr top).toNat = top.toNat - 1112 := by tn
      exact g _ (by omega) (by omega)
    · intro k' hk'
      have e0 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := by tn
      have e : (cbA top k').toNat = top.toNat - 528 + 8 * k' := by
        rw [BitVec.toNat_add, e0, BitVec.toNat_ofNat]; omega
      exact g _ (by omega) (by omega)
    · intro j hj
      have ej : ∀ o, o + 8 ≤ 48 → (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o).toNat = q.toNat + 48 * j + o :=
        fun o ho => by rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by omega)]; omega
      have e16 := ej 16 (by omega)
      have e24 := ej 24 (by omega)
      exact ⟨g _ (by omega) (by omega), g _ (by omega) (by omega)⟩
  · rw [← hq]
    have f : ∀ o : Nat, o + 8 ≤ 48 → (x25 + BitVec.ofNat 64 o).toNat = x25.toNat + o :=
      fun o ho => toNat_add_ofNat (by omega)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h => Tactic.ne_of_toNat h
    refine tabFit hOk.ok hk ht ?_ ?_
    · rw [chain9, MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 8 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 16 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 40 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 24 (by omega), f 32 (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
      exact hcol
    · rw [chain9, MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega)]; omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by rw [f 16 (by omega), f 8 (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
      exact hlen

/- One executor run through the clone and the nine stores, then the reads through the stores' chain, each store's
   address told apart by `omega`, together exceed the default heartbeats. -/
set_option maxHeartbeats 1250000 in
set_option rv_sym.heap true in
/-- **The column claims' inner loop with no abort**, from its head: a claim pushed for each of row `k`'s values,
    each fitting the Model layout, then on to the next row. -/
theorem ilB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnC : 1264 + needC ≤ need)
    (hcl : HoldsT env p L.clone.idx needC (Runtime.CloneB.ClonePreB env 16)
      (fun regs m r' m' => Runtime.CloneT.ClonePostT env 16 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.CloneB.cloneBudget 16 regs m) SretVecOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) {k : Nat} {c q l0 vn vp : Word}
    (gN : Goes env p i Q ret top rest regs m 642 (N321B Ms c0 q0 rq rn La k)) :
    ∀ n R M, (∃ t, n = vn.toNat - t ∧ IInvB Ms c0 q0 rq rn La k c q l0 vn vp t env ret top regs m R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 694, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun n R M => ∃ t, n = vn.toNat - t ∧
    IInvB Ms c0 q0 rq rn La k c q l0 vn vp t env ret top regs m R M) fun n R M ⟨t, hn, hI⟩ ih => ?_
  obtain ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, v1, v2, v3, hPt, ht, hlc, h26, h24, h18, h25, hS, hc8, hd0,
    h90⟩, h20, hvn, hl0, hXL⟩ := hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hend := hW.heapEnd_le
  have hna : 0xa0000000 + 8 ≤ env.stackLimit.toNat := by have := hW.nextAddr_ge; have := hlay.2.2.2; omega
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hst : env.Static M := hS.base.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have hnMs := hS.rel.1
  have hcs := clSealedB (ret := ret) (Ms := Ms) (c0 := c0) (q0 := q0) (c := c) (q := q)
    (l := BitVec.ofNat 64 (l0.toNat + t)) hcl hC hH hlim htop hal
  have hlv : l0.toNat + t < c.toNat := by omega
  have hl63 : (BitVec.ofNat 64 (l0.toNat + t)).toNat = l0.toNat + t := by
    have := hS.cl.2.2.1; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨w25, q1, q2, q3⟩ := hS.win (j := l0.toNat + t) (o := 0) hlv (by omega)
  rw [Nat.add_zero] at w25
  have e25 : (R .x25).toNat = q.toNat + 48 * (l0.toNat + t) := by rw [h25, w25]; omega
  have hnl := (env.next Ms).isLt
  have e26 : (R .x26).toNat = vp.toNat + 8 + 16 * t := by
    rw [h26, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e24 : (R .x24).toNat = vp.toNat + 8 + 16 * vn.toNat := by
    rw [h24, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨w27, r1, r2, r3, -⟩ := WalkT.RowsS.word (k := k) (o := 0) hRS hS.rel hkn (by omega)
  simp only [Nat.add_zero] at w27
  have e27 : (R .x27).toNat = rq.toNat + 48 * k := by rw [h27, w27]
  have ehs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
  have hOk := hSB.ok
  have hhk := (rowsW_words hSB.rows hk6).1
  have hh30 := heights_le hOk k
  have hlt157 : l0.toNat + t + 1 ≤ 157 := by
    have := wPre5_succ hk6; have := wPre5_le (k := k + 1) (by omega); omega
  have hroom : (env.next M).toNat + 1000000 ≤ env.heapEnd.toNat :=
    room5 hXL.nx hSB.nx hCB.fit (by omega) (by omega)
  have hX := PLift.up (And.intro hS hXL)
  have hY := PLift.up (And.intro hvn (And.intro hl0 (And.intro hhk (And.intro hh30 (And.intro hlt157 hroom)))))
  clear hS hXL hvn hl0 hhk hh30 hlt157 hroom
  rv_introT hR'
  rv_symT hp stop [694, 642] with [hL, hlim] using [hcs]
  all_goals obtain ⟨hvn, hl0, hhk, hh30, hlt157, hroom⟩ := hY.down
  all_goals try (rw [inWindow_iff, BitVec.toNat_add, e27, BitVec.toNat_ofNat]; omega)
  · obtain ⟨hS, -⟩ := hX.down
    unfold ClPB ClP
    obtain ⟨-, -, -, -, k8⟩ := WalkT.RowsS.word (o := 8) hRS hS.rel hkn (by omega)
    obtain ⟨-, -, -, -, k16⟩ := WalkT.RowsS.word (o := 16) hRS hS.rel hkn (by omega)
    refine ⟨⟨rfl, rfl, ?_, hS⟩, ?_, by unfold cC5; omega⟩
    · rw [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl,
        show ∀ (r : Reg → Word) v, updReg r .x1 v .x11 = r .x11 from fun _ _ => rfl]
      simp only [Tactic.rf]
      rw [h27, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, k8, k16]
      exact hPt.mono hnMs
    · rw [show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
      simp only [Tactic.rf]
      rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk]
      exact hh30
  all_goals
    unfold ClQB at hret1_16
    obtain ⟨hQ, hlen, hnx1, hbel⟩ := hret1_16
    unfold ClQ at hQ
    obtain ⟨hS1, hV1, hk1⟩ := hQ
    have rdM : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → (b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat) →
        m1.getMem b = M.getMem b := fun b h1 h2 => hk1 b h1 fun h => by unfold InRange at h; rw [ehs] at h; omega
    obtain ⟨hS, hXL⟩ := hX.down
    obtain ⟨-, -, -, -, k16⟩ := WalkT.RowsS.word (o := 16) hRS hS.rel hkn (by omega)
    have hXL1 : XL5 env top La q (BitVec.ofNat 64 (l0.toNat + t))
        ((env.next Ms).toNat + (cC5 * (l0.toNat + t + 1) + cR5 * (k + 1))) m1 := by
      refine hXL.keep ?_ (rdM _ (by tn) (.inl (by tn))) (fun k' hk' => rdM _ ?_ (.inl ?_)) fun j hj => ⟨?_, ?_⟩
      · have := hXL.nx; rw [Nat.mul_succ]; omega
      · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn,
          BitVec.toNat_ofNat]; omega
      · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn,
          BitVec.toNat_ofNat]; omega
      · obtain ⟨e, b⟩ := claimW hS (o := 16) hj (by omega)
        exact hbel _ (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e]; omega)
      · obtain ⟨e, b⟩ := claimW hS (o := 24) hj (by omega)
        exact hbel _ (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, e]; omega)
    clear hXL
  · have ht1 : t + 1 < vn.toNat := Nat.lt_of_le_of_ne ht fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, e26, e24]; simp only [BitVec.toNat_ofNat]; omega))
    have el : BitVec.ofNat 64 (l0.toNat + (t + 1)) = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      rw [← Nat.add_assoc, BitVec.ofNat_add]
    refine ih (n - 1) _ _ (by omega) ⟨t + 1, by omega, ⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, v1, v2, v3,
      hPt, ht1, hlc, ?_, h24, h18, ?_, ?_, ?_, ?_, ?_⟩, ?_, hvn, hl0, ?_⟩⟩
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h88
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h28
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h30
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, e26]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, e25]; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [el]
      refine St5.push ?_ (by rw [hl63]; omega) ?_
      · chain
      rw [hl63, ← h25]
      refine Layout.CloneFormsT.vecT_copy hV1 (.inl ⟨by rw [e25]; omega, by rw [e25]; omega⟩) (by rw [e25]; omega)
        ?_ ?_ ?_ ?_
      · unfold Env.next; rdm; exact Nat.le_refl _
      · rw [MachineState.getMem_setMem_eq]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hc8
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hd0
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h90
    · simp only [Tactic.rf]
      rw [h20]
      apply BitVec.eq_of_toNat_eq
      have := cb5_le hk6
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [el]
      exact xl_chain (hXL1.mono (Nat.le_of_eq (by rw [Nat.add_assoc]))) hOk hlim hS1.base.1.1.2.1 (by rw [h25, hl63])
        (by rw [hl63]; have := (hS1.win (j := l0.toNat + t) (o := 0) hlv (by omega)).2.2.1; omega) hk6
        (by rw [← hvn]; exact ht)
        (by rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cb5_le hk6; omega)])
        (by rw [hlen, show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
            simp only [Tactic.rf]
            rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk])
  · have ht1 : t + 1 = vn.toNat := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, e26, e24] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have el : l0 + vn = BitVec.ofNat 64 (l0.toNat + t) + 1#64 := by
      apply BitVec.eq_of_toNat_eq
      have := hS.cl.2.2.1
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine gN _ _ ⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, c, q, l0 + vn, ?_, h18, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h88
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h28
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h30
    · rw [el]
      refine St5.push ?_ (by rw [hl63]; omega) ?_
      · chain
      rw [hl63, ← h25]
      refine Layout.CloneFormsT.vecT_copy hV1 (.inl ⟨by rw [e25]; omega, by rw [e25]; omega⟩) (by rw [e25]; omega)
        ?_ ?_ ?_ ?_
      · unfold Env.next; rdm; exact Nat.le_refl _
      · rw [MachineState.getMem_setMem_eq]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
      · simp (disch := nea) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, BitVec.add_assoc,
          BitVec.reduceAdd]
    · simp only [Tactic.rf]; exact h90
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hc8
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact hd0
    · rdm; rw [rdM _ (by tn) (by left; tn)]; exact h90
    · simp only [Tactic.rf]
      rw [h18, el, BitVec.toNat_add, hl63]
      have := wPre5_succ hk6
      simp only [BitVec.toNat_ofNat]; omega
    · simp only [Tactic.rf]
      rdm
      rw [rdM _ (by tn) (by left; tn), hd0, h18, el]
      have en : (BitVec.ofNat 64 (l0.toNat + t) + 1#64).toNat = l0.toNat + (t + 1) := by
        rw [BitVec.toNat_add, hl63]; simp only [BitVec.toNat_ofNat]; omega
      rw [en]
      exact xl_chain (hXL1.mono (Nat.le_of_eq (by rw [Nat.add_assoc]))) hOk hlim hS1.base.1.1.2.1 (by rw [h25, hl63])
        (by rw [hl63]; have := (hS1.win (j := l0.toNat + t) (o := 0) hlv (by omega)).2.2.1; omega) hk6
        (by rw [← hvn]; exact ht)
        (by rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cb5_le hk6; omega)])
        (by rw [hlen, show ∀ (r : Reg → Word) v, updReg r .x1 v .x12 = r .x12 from fun _ _ => rfl]
            simp only [Tactic.rf]
            rw [h27, BitVec.add_assoc, ← BitVec.ofNat_add, k16, hhk])

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.clSealedB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.clSealedB

/-- info: 'Rv64mc.Proof.WalkB.ilB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.ilB
