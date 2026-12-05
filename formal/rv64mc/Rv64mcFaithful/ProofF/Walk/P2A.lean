/-
  Rv64mcFaithful.ProofF.Walk.P2A

  **P2's middle segments** (labels 167 to 207, 318 to 322): the public input's words stored, `table_rows`' 48 bytes
  allocated (`segA`, to `S184`), the allocator's `used` and the six rows stored (`mem202`), the rate checked
  (`segR`, out of `1 ..= 4` to `E501`), to `S208`. `W2` is the part of the frame these segments write.

  ## Main definitions

  * `W2`, `S184`, `rowsSt`, `S208`, `usedSt`, `mem202M`

  ## Main results

  * `W2.of`, `W2.out`, `Ok.fr_w2`, `Ok.tr_w2`: a callee's or a segment's frame as `W2`, keeping `Fr` and `Tr`
  * `rowsSt_frame`, `rowsSt_read`, `mem202`
  * `segA`, `segR`
-/

import Rv64mcFaithful.ProofF.Walk.P2Err
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Walk.Obligations.CutCharges

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)

variable {V : Ent} {L : Link} {need : Nat}

/-- **P2's write set from `C1`** with `lv` in use: the stack below `sp`, the public input's slots (`0xc8` to
`0xe8`) and `table_rows`' and `build_layout`'s result slot (`0x418` to `0x4d8`), the allocator's static, the heap
outside the blocks in use. -/
def W2 (V : Ent) (lv : List Hole) : Word → Prop :=
  WS V lv fun a =>
    (V.sp.toNat + 0xc8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xe8) ∨
      (V.sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x4d8)

/-- **Label 184**: `allocate_first_fit` returned `Ok` into `sp + 0x418` (`AffNew`, before the caller's `used`
store), the announced buffer in `s10`, `s11` and its length in `s5`, `log_memory` in `s6`, the allocator in `s9`,
`s4`, the public input's words stored, the write set `W2` since `C1`'s memory `M1`. -/
structure S184 (V : Ent) (lv : List Hole) (M1 : MachineState) (ann : List E) (r : Reg → Word) (M : MachineState) :
    Prop where
  x2 : r .x2 = V.sp
  x18 : r .x18 = V.R0 .x11
  x23 : r .x23 = V.R0 .x10
  x21 : r .x21 = 8#64
  x26 : r .x26 = M1.getMem (V.sp + 1056#64)
  x27 : r .x27 = 8#64
  x22 : r .x22 = Cut.lmOf ann
  x25 : r .x25 = 2684362760#64
  x20 : r .x20 = 2684362768#64
  all : (ann.all fun v => (Model.limbs v).2 = 0#64) = true
  frame : FrameW (W2 V lv) M1 M
  code : M.code = V.m0.code
  static : V.env.Static M
  words : Cut.PubWords V.pi V.R0 M
  alloc : ∃ g τ q g', AllocAt V.env.alloc M1 g lv ∧ g.list.hi ≤ τ ∧
    τ + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 2 + 0 ∧
    AffNew V.env g lv τ 48 8 q g' (V.sp.toNat + 1048) 2684362760#64 M

/-- **A write set within `W2`**: the stack below at most `sp`, `out` within `W2`'s slots, the blocks in use a
superset of `lv` (none owned). -/
theorem W2.of {lv lv' own : List Hole} {sp' : Word} {out : Word → Prop} (hsp : sp'.toNat ≤ V.sp.toNat)
    (hout : ∀ a, out a → V.sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x4d8)
    (hlv : ∀ b ∈ lv, b ∈ lv' ∧ b ∉ own) (a : Word)
    (ha : MayWriteH V.env.stackLimit V.env.alloc lv' own sp' out a) : W2 V lv a := by
  rcases ha with ha | ha | ha | ⟨h1, h2, h3⟩
  · exact .inl ⟨ha.1, by omega⟩
  · exact .inr (.inl (.inr (hout a ha)))
  · exact .inr (.inr (.inl ha))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, (hlv b hb).1, (hlv b hb).2, hm⟩⟩))

/-- `W2`'s slots lie below the saved registers. -/
theorem W2.out {a : Word} (h : (V.sp.toNat + 0xc8 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xe8) ∨
    (V.sp.toNat + 0x418 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x4d8)) :
    V.sp.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  omega

/-- **`Fr` kept by a run within `W2`** whose blocks in use include the entry's. -/
theorem Ok.fr_w2 (hO : Ok V L need) {lv : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    (h : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M) (hf : FrameW (W2 V lv) M M')
    (hlv : ∀ b ∈ V.live, b ∈ lv) (h2 : r' .x2 = V.sp) (hst : V.env.Static M') (hcd : M'.code = M.code) :
    Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' M' :=
  hO.fr_ws (fun _ => W2.out) h hf hlv h2 hst hcd

/-- **The transcript kept by a run within `W2`** whose blocks in use include the entry's. -/
theorem Ok.tr_w2 (hO : Ok V L need) {lv : List Hole} {M M' : MachineState} {t : Model.TState}
    (h : Cut.Tr V.env V.pbs V.R0 M t) (hf : FrameW (W2 V lv) M M') (hlv : ∀ b ∈ V.live, b ∈ lv) :
    Cut.Tr V.env V.pbs V.R0 M' t :=
  hO.tr_ws (fun _ => W2.out) (fun _ h => by simp only [GenF.Layouts.Transcript.byteSize]; omega) h hf hlv

set_option rv_sym.heap true in
/-- **Labels 167 to 183**: the public input's words stored, `log_memory` read, `table_rows`' 48 bytes from
`allocate_first_fit` into `sp + 0x418` (`halt` on `Err`, a stop only without room), to `S184`. -/
theorem segA (hO : Ok V L need) {lv : List Hole} {M : MachineState} {ann : List E} {t1 : Model.TState}
    {bA : List Hole} (hP : Pc V lv M ann t1 bA) (r : Reg → Word) (h2 : r .x2 = V.sp) (h18 : r .x18 = V.R0 .x11)
    (h23 : r .x23 = V.R0 .x10) (h21 : r .x21 = 8#64) (h26 : r .x26 = M.getMem (V.sp + 1056#64))
    (h27 : r .x27 = 8#64) (h24 : r .x24 = Cut.pw V.pi 3) (h22 : r .x22 = Cut.pw V.pi 2)
    (h20 : r .x20 = Cut.pw V.pi 1) (h19 : r .x19 = Cut.pw V.pi 0)
    (hall : (ann.all fun v => (Model.limbs v).2 = 0#64) = true)
    (k : ∀ r' M', S184 V lv M ann r' M' → At V 368 r' M') : At V 334 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfrn := hO.frn
  have hfr := hP.frAt hO h2
  have hWs : WindowsH V.env V.top M := hCx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := allocFacts V.env hWsp
  obtain ⟨hl, hlen, hbuf, hp64, hel⟩ := hP.data
  obtain ⟨b, -, hba, hbs, hblv, -, hbI⟩ := hP.blk
  unfold InHeapB at hbI
  have hbs' : b.size = 128 := by rw [hbs]; rfl
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hP.heap.budget
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hτ eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hA
  have hst := hfr.static
  have hl0 := (hel 0 (by decide)).1
  simp only [Nat.mul_zero, BitVec.add_zero] at hl0
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h23 (And.intro h21 (And.intro h26 (And.intro h27
    (And.intro h24 (And.intro h22 (And.intro h20 h19))))))))
  rv_introT hR
  rv_symTH hp stop [368] with [hL, hAl] using [ha, hH]
  · exact hWs.heap (by rw [← hba]; omega) (by rw [← hba]; omega)
  · rw [← hba]; exact hbI.2.2
  · have hst8 : V.env.stackLimit.toNat ≤ V.sp.toNat := by omega
    have e0 : (V.sp + 1048#64).toNat = V.sp.toNat + 1048 := hO.sl_toNat (by decide)
    have e8 : (V.sp + 1048#64 + 8).toNat = V.sp.toNat + 1056 := by bv_omega
    have e16 : (V.sp + 1048#64 + 16).toNat = V.sp.toNat + 1064 := by bv_omega
    have hfw : FrameW (W2 V lv) M m1 := by
      intro a ha
      unfold W2 at ha
      have hne : ∀ o : Nat, 200 ≤ o → o < 232 → a ≠ V.sp + BitVec.ofNat 64 o := fun o h1 h2 he => by
        subst he; have := hO.sl_toNat (o := o) (by omega); exact ha (.inr (.inl (.inl ⟨by omega, by omega⟩)))
      rw [hret1_14 a ?_]
      · rw [MachineState.getMem_setMem_ne (hne 224 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 216 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 208 (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hne 200 (by decide) (by decide))]
      · rintro (h | h | h | h)
        · rcases h with h | h | h | h
          exacts [ha (.inl h), h.elim, ha (.inr (.inr (.inl h))), ha (.inr (.inr (.inr h)))]
        all_goals subst h
        · exact ha (.inr (.inl (.inr ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inl (.inr ⟨by omega, by omega⟩)))
        · exact ha (.inr (.inl (.inr ⟨by omega, by omega⟩)))
    have hd : ∀ o o' : Nat, o ≠ o' → o < 1568 → o' < 1568 →
        V.sp + BitVec.ofNat 64 o ≠ V.sp + BitVec.ofNat 64 o' := fun o o' h h1 h2 he => by
      have := congrArg BitVec.toNat he; rw [hO.sl_toNat h1, hO.sl_toNat h2] at this; omega
    have hk : ∀ o : Nat, 200 ≤ o → o < 232 → ¬(StepW V.env lv V.sp (V.sp + BitVec.ofNat 64 o) ∨
        V.sp + BitVec.ofNat 64 o = V.sp + 1048#64 ∨ V.sp + BitVec.ofNat 64 o = V.sp + 1048#64 + 8 ∨
        V.sp + BitVec.ofNat 64 o = V.sp + 1048#64 + 16) := fun o h1 h2 => by
      have e := hO.sl_toNat (o := o) (by omega)
      rintro (h | h | h | h)
      · rcases h with h | h | h | h
        · omega
        · exact h
        · omega
        · omega
      all_goals have := congrArg BitVec.toNat h; omega
    have hpn : ∀ o : Nat, o < 1568 → M.getMem (V.sp + 1056#64) ≠ V.sp + BitVec.ofNat 64 o := fun o h1 he => by
      have := congrArg BitVec.toNat he; rw [hO.sl_toNat h1] at this; omega
    simp only [show (48#64).toNat = 48 from rfl, show (8#64).toNat = 8 from rfl, e0] at hret1_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 1056#64) (by rw [hO.sl_toNat (by decide)]) hc
    refine k _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, (Tactic.rf_get_x25 ..).trans hAl,
      (Tactic.rf_get_x20 ..).trans (by rw [hAl]; rfl), hall, hfw, ?_, hret1_15, ?_, g, τc, q, g', hA, hτ, hbud, hN⟩
    · show _ = Cut.lmOf ann
      rw [MachineState.getMem_setMem_ne (hpn 224 (by decide)), MachineState.getMem_setMem_ne (hpn 216 (by decide)),
        MachineState.getMem_setMem_ne (hpn 208 (by decide)), MachineState.getMem_setMem_ne (hpn 200 (by decide)), hl0]
      rfl
    · rw [hret1_17]; simp only [MachineState.code_setMem]; exact hfr.code
    · simp only [Cut.PubWords, hO.sl_eq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hret1_14 _ (hk _ (by decide) (by decide))]
      · rw [MachineState.getMem_setMem_ne (hd 200 224 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hd 200 216 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hd 200 208 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (hd 208 224 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_ne (hd 208 216 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (hd 216 224 (by decide) (by decide) (by decide)),
          MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_eq]
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 (w := V.sp + 1056#64)
      (by rw [hO.sl_toNat (by decide), hO.sl_toNat (by decide)]) hc
    refine hO.hstop fr st r' m' ⟨h10, .inl fun hR => ?_⟩ hacc
    -- Budget note: `allocate_first_fit`'s `Err` halts only without `Room` for `table_rows`' `alignSize 48`
    -- above `τc`, which `Cut.budget_own` at `j = 2` (own `0`) bounds by `walkP` above the entry's `τ`.
    have hb := Cut.budget_own (own := 0) (a := alignSize 48) hbud Cut.tableRows_le_walkOwnP
    exact galloc_none_not_room hA.1 hτ (by decide) hn (by
      have e48 : alignSize (48#64).toNat = alignSize 48 := rfl
      unfold Room at hR ⊢; omega)

/-- **Labels 190 to 201**: `table_rows`' six words at `q` copied from the announced buffer's low limbs `1 ..= 6`
at `p`, as the code stores them. -/
def rowsSt (M : MachineState) (q p v0 : Word) : MachineState :=
  (((((M.setMem q v0).setMem (q + 8#64) (M.getMem (p + 32#64))).setMem (q + 16#64)
    (M.getMem (p + 48#64))).setMem (q + 24#64) (M.getMem (p + 64#64))).setMem (q + 32#64)
    (M.getMem (p + 80#64))).setMem (q + 40#64) (M.getMem (p + 96#64))

/-- `rowsSt` writes only `table_rows`' 48 bytes. -/
theorem rowsSt_frame {M : MachineState} {q p v0 : Word} (hq : q.toNat + 48 < 2 ^ 64) :
    FrameW (fun a => q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + 48) M (rowsSt M q p v0) := by
  have e : ∀ o : Nat, o < 48 → (q + BitVec.ofNat 64 o).toNat = q.toNat + o := fun o ho =>
    toNat_add_ofNat (by omega)
  exact (((((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem (by rw [e 8 (by decide)]; omega)).setMem
    (by rw [e 16 (by decide)]; omega)).setMem (by rw [e 24 (by decide)]; omega)).setMem
    (by rw [e 32 (by decide)]; omega) |>.setMem (by rw [e 40 (by decide)]; omega)

/-- `rowsSt`'s word `j` is the announced buffer's word `2 (j + 1)`. -/
theorem rowsSt_read {M : MachineState} {q p v0 : Word} (hq : q.toNat + 48 < 2 ^ 64)
    (h0 : v0 = M.getMem (p + 16#64)) {j : Nat} (hj : j < 6) :
    (rowsSt M q p v0).getMem (q + BitVec.ofNat 64 (8 * j)) = M.getMem (p + BitVec.ofNat 64 (16 * (j + 1))) := by
  have ne : ∀ a b : Nat, a < 48 → b < 48 → a ≠ b → q + BitVec.ofNat 64 a ≠ q + BitVec.ofNat 64 b :=
    fun a b ha hb h he => by
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega
  have n0 : ∀ b : Nat, 0 < b → b < 48 → q + BitVec.ofNat 64 b ≠ q := fun b h1 h2 he => by
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega)] at this; omega
  have z : q + BitVec.ofNat 64 0 = q := by simp
  unfold rowsSt
  interval_cases j
  all_goals simp only [Nat.reduceMul, Nat.reduceAdd, z]
  · rw [MachineState.getMem_setMem_ne (n0 40 (by decide) (by decide)).symm,
      MachineState.getMem_setMem_ne (n0 32 (by decide) (by decide)).symm,
      MachineState.getMem_setMem_ne (n0 24 (by decide) (by decide)).symm,
      MachineState.getMem_setMem_ne (n0 16 (by decide) (by decide)).symm,
      MachineState.getMem_setMem_ne (n0 8 (by decide) (by decide)).symm, MachineState.getMem_setMem_eq, h0]
  · rw [MachineState.getMem_setMem_ne (ne 8 40 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 8 32 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 8 24 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 8 16 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 16 40 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 16 32 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 16 24 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 24 40 (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 24 32 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 32 40 (by decide) (by decide) (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- **Label 208**: the announced scalars checked (their count, high limbs and rate), `table_rows`' buffer filled in
`s8` and held (`bR`) with the announced buffer (`bA`), charging `alignSize 48`; `s3` the rate, `s6` `log_memory`,
the allocator in `s4`, `s9`. -/
structure S208 (V : Ent) (lv : List Hole) (ann : List E) (t1 : Model.TState) (bA bR : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop where
  fr : Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r M
  model : (Model.TM.nextScalars 8).run (walkT0 V.bc V.pi V.pf) = some (ann, t1) ∧ Cut.AnnChecks ann
  noFail : ¬ nextScalarsFail 8 (walkT0 V.bc V.pi V.pf)
  x18 : r .x18 = V.R0 .x11
  slot : r .x23 = V.R0 .x10
  rate : r .x19 = Cut.rateOf ann
  x22 : r .x22 = Cut.lmOf ann
  alloc : r .x25 = Cut.allocW V.env ∧ r .x20 = Cut.allocW V.env + 8#64
  abuf : Cut.AnnBuf (r .x26) (r .x27) bA
  rows : Cut.RowsBuf M (r .x24) (Cut.rowsOf ann) bR
  words : Cut.PubWords V.pi V.R0 M
  transcript : Cut.Tr V.env V.pbs V.R0 M t1
  heap : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M (bA ++ bR) 2 (alignSize 48)

/-- The allocator's `used` word after the caller's store (label 189). -/
abbrev usedSt (M : MachineState) (V : Ent) : MachineState :=
  M.setMem 2684362760#64 (M.getMem 2684362760#64 + M.getMem (V.sp + 1064#64))

/-- The memory at label 202 from `S184`'s `M` (`C1`'s `M1` holding the announced buffer's pointer). -/
abbrev mem202M (V : Ent) (M1 M : MachineState) : MachineState :=
  rowsSt (usedSt M V) (M.getMem (V.sp + 1048#64)) (M1.getMem (V.sp + 1056#64))
    (M.getMem (M1.getMem (V.sp + 1056#64) + 16#64))

/-- **The memory at label 202** from `S184`'s: the frame, the transcript, the public input's words, `table_rows`'
buffer `bR` filled and the heap holding `bA ++ bR` with `alignSize 48` charged, and the rate's word. -/
theorem mem202 (hO : Ok V L need) {lv : List Hole} {M1 : MachineState} {ann : List E} {t1 : Model.TState}
    {bA : List Hole} (hP : Pc V lv M1 ann t1 bA) {r : Reg → Word} {M : MachineState}
    (hS : S184 V lv M1 ann r M) :
    ∃ lv' bR, (∀ r' : Reg → Word, r' .x2 = V.sp →
        Cut.Fr V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ r' (mem202M V M1 M)) ∧
      Cut.Tr V.env V.pbs V.R0
        (mem202M V M1 M) t1 ∧
      Cut.PubWords V.pi V.R0 (mem202M V M1 M) ∧
      Cut.RowsBuf (mem202M V M1 M)
        (M.getMem (V.sp + 1048#64)) (Cut.rowsOf ann) bR ∧
      BufH (M.getMem (V.sp + 1048#64)) 48 bR ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv'
        (mem202M V M1 M) (bA ++ bR) 2
        (alignSize 48) ∧
      (usedSt M V).getMem (M1.getMem (V.sp + 1056#64) + 112#64) = Cut.rateOf ann := by
  have hCx := hO.fx.ctx
  have hfrn := hO.frn
  have hst8 : V.env.stackLimit.toNat ≤ V.sp.toNat := by omega
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsl := V.env.stat_le_stack
  have hss : 0 < V.env.alloc.statSize := by rw [hCx.hae]; decide
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hCx.hae]; rfl
  obtain ⟨hl, hlen, hbuf, hp64, hel⟩ := hP.data
  obtain ⟨b, hbA, hba, hbs, hblv, hbl0, hbI⟩ := hP.blk
  unfold InHeapB at hbI
  have hbs' : b.size = 128 := by rw [hbs]; rfl
  obtain ⟨g, τc, q, g', hA, hτ, hbud, hN⟩ := hS.alloc
  have e0 : (V.sp + 1048#64).toNat = V.sp.toNat + 1048 := hO.sl_toNat (by decide)
  have e16 : (V.sp + 1064#64).toNat = V.sp.toNat + 1048 + 16 := hO.sl_toNat (by decide)
  have hqv : (M.getMem (V.sp + 1048#64)).toNat = q := hN.ptr _ e0
  have hN' := hN.done _ e16
  have h48 : alignSize 48 = 48 := rfl
  have hqlo := hN'.lo
  have hqhi := hN'.hi
  have hq8 := hN'.al8
  rw [h48] at hqhi
  have hq48 : (M.getMem (V.sp + 1048#64)).toNat + 48 < 2 ^ 64 := by omega
  have hlv : ∀ c ∈ V.live, c ∈ lv := fun c hc => hP.heap.perm.mem_iff.2 (List.mem_append_right _ hc)
  have hbAlv : ∀ c ∈ bA, c ∈ lv := fun c hc => hP.heap.perm.mem_iff.2 (List.mem_append_left _ hc)
  -- what the stores at 189 to 201 write: `used` and `table_rows`' 48 bytes
  have hfq : FrameW (fun a => a = 2684362760#64 ∨ ((M.getMem (V.sp + 1048#64)).toNat ≤ a.toNat ∧
      a.toNat < (M.getMem (V.sp + 1048#64)).toNat + 48)) M
      (mem202M V M1 M) :=
    ((FrameW.refl _ M).setMem (.inl rfl)).trans (rowsSt_frame hq48) fun a ha => .inr ha
  have hfMR : FrameW (W2 V lv) M1
      (mem202M V M1 M) := by
    refine hS.frame.trans hfq fun a ha => ?_
    rcases ha with rfl | ha
    · exact .inr (.inr (.inl ⟨by omega, by omega⟩))
    · have := hN'.stepW (sp := V.sp) (a := a) (by simp only [Hole.Mem, Hole.stop, h48]; omega)
      rcases this with h | h | h | h
      exacts [.inl h, h.elim, .inr (.inr (.inl h)), .inr (.inr (.inr h))]
  have hstat : V.env.Static (mem202M V M1 M) :=
    V.env.static_frameW hS.static hfq fun a ha => by
      rcases ha with rfl | ha
      · omega
      · omega
  have hcode : (mem202M V M1 M).code = M1.code := by
    simp only [rowsSt, usedSt, MachineState.code_setMem]; exact hS.code.trans (hP.frAt hO hS.x2).code.symm
  -- the announced buffer's words, read through the `used` store and the frame since `C1`
  have hrd : ∀ k < 8, (usedSt M V).getMem (M1.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * k)) =
      (Model.limbs (ann.getD k 0)).1 := fun k hk => by
    have ex : (M1.getMem (V.sp + 1056#64) + BitVec.ofNat 64 (16 * k)).toNat =
        (M1.getMem (V.sp + 1056#64)).toNat + 16 * k := toNat_add_ofNat (by omega)
    rw [usedSt, MachineState.getMem_setMem_ne (fun he => by
      have := congrArg BitVec.toNat he; rw [ex] at this; omega)]
    rw [hS.frame _ fun hw => ?_]
    · exact (hel k hk).1
    · rcases hw with hw | (hw | hw) | hw | ⟨-, -, hw⟩
      · omega
      · omega
      · omega
      · omega
      · exact hw ⟨b, hblv, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have h0 : M.getMem (M1.getMem (V.sp + 1056#64) + 16#64) = (usedSt M V).getMem (M1.getMem (V.sp + 1056#64) + 16#64) :=
    (MachineState.getMem_setMem_ne fun he => by
      have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat (by omega)] at this; omega).symm
  refine ⟨⟨q, alignSize 48⟩ :: lv, [⟨q, alignSize 48⟩],
    fun r' h2 => hO.fr_w2 (hP.frAt hO hS.x2) hfMR hlv h2 hstat hcode, hO.tr_w2 hP.tr hfMR hlv,
    ?_, ⟨by simp [Cut.rowsOf, hl], .inr ⟨by decide, _, rfl, hqv.symm, rfl⟩, fun k hk => ?_⟩,
    .inr ⟨by decide, _, rfl, hqv.symm, rfl⟩,
    ⟨?_, ?_, ?_, ⟨τc + alignSize 48, ⟨g', ?_, by simp, hN'.top⟩, by omega⟩,
    Cut.alignSize48_le_walkOwnP⟩, hrd 7 (by decide)⟩
  · obtain ⟨w1, w2, w3, w4⟩ := hS.words
    have hk : ∀ o, 200 ≤ o → o < 232 →
        (mem202M V M1 M).getMem (Cut.sl V.R0 o) =
          M.getMem (Cut.sl V.R0 o) := fun o h1 h2 => by
      rw [hO.sl_eq]
      have := hO.sl_toNat (o := o) (by omega)
      refine hfq _ fun h => ?_
      rcases h with h | h
      · have := congrArg BitVec.toNat h; omega
      · omega
    exact ⟨(hk _ (by decide) (by decide)).trans w1, (hk _ (by decide) (by decide)).trans w2,
      (hk _ (by decide) (by decide)).trans w3, (hk _ (by decide) (by decide)).trans w4⟩
  · have hk6 : k < 6 := by simpa [Cut.rowsOf, hl] using hk
    rw [rowsSt_read hq48 h0 hk6, hrd (k + 1) (by omega)]
    simp [Cut.rowsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k + 1 < ann.length by omega)]
  · rw [List.append_assoc, List.singleton_append]
    exact (hP.heap.perm.cons _).trans List.perm_middle.symm
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hP.heap.fresh c hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact ⟨fun h => hN'.fresh (hlv _ h), by unfold InHeapB; simp only [h48]; omega⟩
  · exact List.nodup_append.2 ⟨hP.heap.nodup, List.nodup_singleton _, by
      simpa using fun c hc (he : c = (⟨q, alignSize 48⟩ : Hole)) => hN'.fresh (he ▸ hbAlv c hc)⟩
  · exact (hN'.keep (rowsSt_frame hq48) fun a ha =>
      hN'.keepA (by simp only [Hole.Mem, Hole.stop, h48]; omega)).mem

set_option rv_sym.heap true in
/-- **Labels 184 to 207**: the `used` store, `table_rows`' six words, the rate checked (to `E501` at 501 when it is
not in `1 ..= 4`), to `S208`. -/
theorem segR (hO : Ok V L need) (hE : KE501 V) {lv : List Hole} {M1 : MachineState} {ann : List E}
    {t1 : Model.TState} {bA : List Hole} (hP : Pc V lv M1 ann t1 bA) (r : Reg → Word) (M : MachineState)
    (hS : S184 V lv M1 ann r M)
    (k : ∀ lv' bR r' M', S208 V lv' ann t1 bA bR r' M' → At V 416 r' M') : At V 368 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hWs : WindowsH V.env V.top M := hCx.win.after hS.code
  obtain ⟨hl, -, hbuf, hp64, -⟩ := hP.data
  obtain ⟨b, -, hba, hbs, hblv, -, hbI⟩ := hP.blk
  unfold InHeapB at hbI
  have hbs' : b.size = 128 := by rw [hbs]; rfl
  obtain ⟨g, τc, q, g', hA, hτ, hbud, hN⟩ := hS.alloc
  have hqv : (M.getMem (V.sp + 1048#64)).toNat = q := hN.ptr _ (hO.sl_toNat (by decide))
  have hN' := hN.done (V.sp + 1064#64) (hO.sl_toNat (by decide))
  have hqlo := hN'.lo
  have hqhi := hN'.hi
  have hq8 := hN'.al8
  have hmem := hN'.mem
  rw [show alignSize 48 = 48 from rfl] at hqhi
  have hdis : q + 48 ≤ b.addr ∨ b.addr + 128 ≤ q := by
    by_contra hx
    have := hmem.1.2.2.1.eq_of_mem (d := ⟨q, alignSize 48⟩) (e := b)
      (List.mem_append_right _ (List.mem_cons_self ..)) (List.mem_append_right _ (List.mem_cons_of_mem _ hblv))
      (x := max q b.addr) (by simp only [Hole.Mem, Hole.stop, show alignSize 48 = 48 from rfl]; omega)
      (by simp only [Hole.Mem, Hole.stop]; omega)
    exact hN'.fresh (this ▸ hblv)
  rw [hba] at hdis
  clear hmem
  rw [hba, hbs'] at hbI
  obtain ⟨lv', bR, hfr, htr, hw, hrows, hbR, hheap, hrate⟩ := mem202 hO hP hS
  simp only [usedSt] at hrate
  have hAW : Cut.allocW V.env = 2684362760#64 := by unfold Cut.allocW; rw [hCx.hae]; rfl
  have hR := And.intro hS.x2 (And.intro hS.x18 (And.intro hS.x23 (And.intro hS.x21 (And.intro hS.x26
    (And.intro hS.x27 (And.intro hS.x22 (And.intro hS.x25 hS.x20)))))))
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [416, 1002]
  · rw [hrate] at hc
    have hr : ¬(1#64 ≤ Cut.rateOf ann ∧ Cut.rateOf ann ≤ 4#64) := by bv_omega
    have H := fun (r' : Reg → Word) (h2' : r' .x2 = r .x2) =>
      hO.err2 (hfr r hS.x2) hheap h2' 18446744073709551615#64 27#64
    exact hE bA bR lv' _ _ ⟨⟨(H _ hS.x2.symm).1, (H r rfl).2.2, errFin_model (ann_none_rate hP.ns hS.all hr)
      hP.noFail⟩, ⟨rfl, hbuf⟩, hbR, ⟨hAW.symm, by rw [hAW]; rfl⟩, ⟨2, alignSize 48, (H r rfl).2.1⟩⟩
  · rw [hrate] at hc
    have hr : 1#64 ≤ Cut.rateOf ann ∧ Cut.rateOf ann ≤ 4#64 := by bv_omega
    exact k lv' bR _ _ ⟨hfr _ rfl, ⟨hP.ns, hl, hS.all, hr⟩, hP.noFail, rfl, rfl, hrate, rfl,
      ⟨hAW.symm, by rw [hAW]; rfl⟩, ⟨rfl, hbuf⟩, hrows, hw, htr, hheap⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.W2.of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W2.of

/-- info: 'Rv64mc.ProofF.Walk.W2.out' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms W2.out

/-- info: 'Rv64mc.ProofF.Walk.Ok.fr_w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fr_w2

/-- info: 'Rv64mc.ProofF.Walk.Ok.tr_w2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.tr_w2

/-- info: 'Rv64mc.ProofF.Walk.segA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segA

/-- info: 'Rv64mc.ProofF.Walk.rowsSt_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rowsSt_frame

/-- info: 'Rv64mc.ProofF.Walk.rowsSt_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rowsSt_read

/-- info: 'Rv64mc.ProofF.Walk.mem202' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem202

/-- info: 'Rv64mc.ProofF.Walk.segR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segR

end Rv64mc.ProofF.Walk
