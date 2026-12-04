/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkOk

  **`TmK`'s `Ok` exit discharged**: from the sumcheck's and the rows' runs, the weights `tableWeightsRust`'s, the
  claim `cv`'s limbs, the rows written at the rows' exit (`RowsOk`) and their blocks, the frame's `Vec` words, the
  transcript kept wherever the caller's memory is, and the budget, the terminal's `Ok` return meets
  `TableSumcheckPost` (`to_post`).

  ## Main results

  * `tmk_ok`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ToPost
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkErr

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- A word of a block in use but not the caller's is no word of the slot, which is above `top` or in a block of
the caller's. -/
theorem slot_ne {Out : Word → Prop} {live F : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live F τ' top ret regs m M) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hlF : ∀ b ∈ live, b ∈ F) {b : Hole} (hb : b ∈ F)
    (hbl : b ∉ live) {x s : Word} (hx : b.Mem x.toNat) (hs : top.toNat ≤ s.toNat ∨ ∃ b ∈ live, b.Mem s.toNat) :
    x ≠ s := by
  rintro rfl
  obtain ⟨⟨g, hA, -⟩, -⟩ := id hM
  rcases hs with hs | ⟨b', hb', hm'⟩
  · obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM.2.2.2.2.1
    have hbb := hM.blk hb
    simp only [Hole.Mem, Hole.stop] at hx
    omega
  · exact hbl (Canon.eq_of_mem hA.1.2.2.1 (List.mem_append_right _ hb) (List.mem_append_right _ (hlF b' hb')) hx
      hm' ▸ hb')

/-- **`TmK`'s `Ok` exit** (its fifth conjunct) for the rows `rows` written at `rp` owning `ebs` (`RowsOk` at the
rows' exit `M'`), the sumcheck's challenges `ch` and the transcript `t'` after the rows, the weights `ws` the
Model's, the claim `cl` the limbs of the sumcheck's `cv`, the blocks `lv'` at the rows' exit the rows' blocks, the
rows' buffer, the weights' block and `lv3`, the transcript kept by any memory keeping the words no step writes
since the entry and the caller's words but the slot's, and the budget `ttau ≤ τ + D`. -/
theorem tmk_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {τ Dd : Nat} {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target : E} {t : Model.TState} {bs : List Hole}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ Dd
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {ch : List E} {cv : E} {t₁ t' : TState} {rows : List (List E × List E)}
    (hrun : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, cv), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t'))
    (hop : ∀ tb ∈ tables, tb.opcode < 6) (hc : (tables.map TableRust.nConstraints).sum ≤ cps.length)
    {ws : List E} (hws : ws = tableWeightsRust tables.length heights eqp ch.reverse)
    (hwl : ((tables.zip rows).zip busForms).length ≤ ws.length) {cl : Word × Word} (hcl : cl = Model.limbs cv)
    {M' : MachineState} {wp rp pp : Word} {n : Nat} {lv' lv3 : List Hole} {ebs : List (List Hole)} {τ' : Nat}
    {bss : Nat → List (List Hole)} (hT0 : 0 < tables.length) (hT58 : tables.length < 2 ^ 58)
    (hrp : rp.toNat + 48 * tables.length < 2 ^ 64) (hn60 : n ≤ 0x0555555555555555) (hnd' : lv'.Nodup)
    (hperm : lv'.Perm (ebs.flatten ++ (⟨rp.toNat, alignSize (48 * tables.length)⟩ ::
      ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)))
    (hnl : ∀ b ∈ ebs.flatten, b ∉ (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ::
      ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
    (hl3 : ∀ b ∈ live, b ∈ lv3) (hlv3 : ∀ b ∈ lv3, b ∈ live ∨ 0 < n ∧ b = ⟨pp.toNat, alignSize (16 * n)⟩)
    (hpp : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∉ live)
    (hpB3 : 0 < n → (⟨pp.toNat, alignSize (16 * n)⟩ : Hole) ∈ lv3) (hlnd : live.Nodup)
    (hrbn : (⟨rp.toNat, alignSize (48 * tables.length)⟩ : Hole) ∉ live)
    (hwbn : (⟨wp.toNat, alignSize (16 * tables.length)⟩ : Hole) ∉ live)
    (hRo : RowsOk M' rp rows ebs) (hrT : rows.length ≤ tables.length)
    (f128 : M'.getMem (top + 18446744073709551488#64) = BitVec.ofNat 64 tables.length)
    (f120 : M'.getMem (top + 18446744073709551496#64) = rp)
    (f112 : M'.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 rows.length)
    (f512 : M'.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (f520 : M'.getMem (top + 18446744073709551096#64) = wp)
    (f552 : M'.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 n)
    (f544 : M'.getMem (top + 18446744073709551072#64) = pp)
    (q0 : top.toNat ≤ (regs .x10).toNat ∨ ∃ b ∈ live, b.Mem (regs .x10).toNat)
    (q8 : top.toNat ≤ (regs .x10 + 8#64).toNat ∨ ∃ b ∈ live, b.Mem (regs .x10 + 8#64).toNat)
    (q16 : top.toNat ≤ (regs .x10 + 16#64).toNat ∨ ∃ b ∈ live, b.Mem (regs .x10 + 16#64).toNat)
    (hTk : ∀ M'' : MachineState, (∀ y, ¬ MayWriteH env.stackLimit env.alloc live [] (regs .x2)
      (TableSumcheckOut regs m) y → M''.getMem y = m.getMem y) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ live, b.Mem y.toNat) →
      y ≠ regs .x10 → y ≠ regs .x10 + 8#64 → y ≠ regs .x10 + 16#64 → M''.getMem y = M'.getMem y) →
      TranscriptAtH env M'' (trAddr regs m) t' bs ∧ proofAddr M'' (trAddr regs m) = proofAddr m (trAddr regs m))
    (hbud : ttau (tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss)
      (tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss).X.length ≤ τ + Dd) :
    let c := tfj L regs m M' tables rows busForms ws cps fps wp rp lv' τ' top bss
    (t'.checked = false ∨ (∀ k, TOk c k) ∧ Model.limbs (tacc c c.X.length).1 = cl) → ∀ r' M'',
      r' .x2 = top + 18446744073709551040#64 →
      Mx env (TableSumcheckOut regs m) live (ers (M'.getMem (top + 18446744073709551064#64)) (ptBlk top M')
        (ers (M'.getMem (top + 18446744073709551104#64))
          (wtBlk top M' (BitVec.ofNat 64 (16 * tables.length))) lv'))
        (ttau c c.X.length) top ret regs m M'' →
      M''.getMem (regs .x10) = M'.getMem (top + 18446744073709551488#64) →
      M''.getMem (regs .x10 + 8#64) = M'.getMem (top + 18446744073709551496#64) →
      M''.getMem (regs .x10 + 16#64) = M'.getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ ers (M'.getMem (top + 18446744073709551064#64)) (ptBlk top M')
        (ers (M'.getMem (top + 18446744073709551104#64))
          (wtBlk top M' (BitVec.ofNat 64 (16 * tables.length))) lv'), b.Mem y.toNat) →
        y ≠ regs .x10 → y ≠ regs .x10 + 8#64 → y ≠ regs .x10 + 16#64 → M''.getMem y = M'.getMem y) →
      At p i Q ret top rest 3042 r' M'' := by
  intro c hcase r' M'' h2 hM s0 s8 s16 hK
  set T := tables.length with hTdef
  set rb : Hole := ⟨rp.toNat, alignSize (48 * T)⟩ with hrb
  set wb : Hole := ⟨wp.toNat, alignSize (16 * T)⟩ with hwb
  set pB : Hole := ⟨pp.toNat, alignSize (16 * n)⟩ with hpB
  set F := ers (M'.getMem (top + 18446744073709551064#64)) (ptBlk top M')
    (ers (M'.getMem (top + 18446744073709551104#64)) (wtBlk top M' (BitVec.ofNat 64 (16 * T))) lv') with hF
  have hX : c.X = ((tables.zip rows).zip busForms).zip ws := rfl
  have ewt : wtBlk top M' (BitVec.ofNat 64 (16 * T)) = wb := by
    unfold wtBlk; rw [f520, BitVec.toNat_ofNat]; congr 2; omega
  have ept : ptBlk top M' = pB := by
    unfold ptBlk; rw [f544, f552]; congr 2
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hT : BitVec.ofNat 64 T ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  have hn : BitVec.ofNat 64 n ≠ 0#64 ↔ 0 < n := by
    constructor
    · intro h; rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact absurd (by rw [h0]) h
      · exact h0
    · intro h e; have := congrArg BitVec.toNat e; simp only [BitVec.toNat_ofNat] at this; omega
  have L0 := hperm.nodup_iff.1 hnd'
  obtain ⟨ndE, ndR, dER⟩ := List.nodup_append.1 L0
  have rb3 : rb ∉ wb :: lv3 := (List.nodup_cons.1 ndR).1
  have nd1 := nodup_ers (w := M'.getMem (top + 18446744073709551104#64))
    (c := wtBlk top M' (BitVec.ofNat 64 (16 * T))) hnd'
  have ndF : F.Nodup := nodup_ers nd1
  have hFmem : ∀ b, b ∈ F ↔ b ∈ rb :: ebs.flatten ∨ b ∈ live := fun b => by
    rw [hF, mem_ers_iff nd1, mem_ers_iff hnd', f512, f552, ewt, ept, hn, hperm.mem_iff, List.mem_append,
      List.mem_cons, List.mem_cons, List.mem_cons]
    constructor
    · rintro ⟨⟨hb | hb | hb | hb, hw⟩, hp⟩
      · exact .inl (.inr hb)
      · exact .inl (.inl hb)
      · exact absurd hb (hw hT)
      · rcases hlv3 b hb with h | ⟨h0, h⟩
        · exact .inr h
        · exact absurd h (hp h0)
    · rintro ((hb | hb) | hb)
      · subst hb
        exact ⟨⟨.inr (.inl rfl), fun _ e => rb3 (e ▸ List.mem_cons_self ..)⟩,
          fun h0 e => rb3 (List.mem_cons_of_mem _ (e ▸ hpB3 h0))⟩
      · have h3 := hnl b hb
        exact ⟨⟨.inl hb, fun _ e => h3 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩,
          fun h0 e => h3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e ▸ hpB3 h0)))⟩
      · exact ⟨⟨.inr (.inr (.inr (hl3 b hb))), fun _ e => hwbn (e ▸ hb)⟩, fun h0 e => hpp h0 (e ▸ hb)⟩
  have hbl : ∀ b ∈ rb :: ebs.flatten, b ∉ live := by
    rintro b (_ | ⟨_, hb⟩) hbl
    · exact hrbn hbl
    · exact hnl b hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl3 b hbl)))
  have ndB : (rb :: ebs.flatten ++ live).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_cons.2 ⟨fun h => hnl rb h (List.mem_cons_self ..), ndE⟩, hlnd,
      fun a ha b hb e => hbl a ha (e ▸ hb)⟩
  have hperm' : F.Perm (rb :: ebs.flatten ++ live) :=
    (List.perm_ext_iff_of_nodup ndF ndB).2 fun b => by rw [hFmem b, List.mem_append]
  have hlF : ∀ b ∈ live, b ∈ F := fun b hb => (hFmem b).2 (.inr hb)
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hfr : FrameW (fun y => ¬ ((top.toNat ≤ y.toNat ∨ ∃ b ∈ F, b.Mem y.toNat) ∧ y ≠ regs .x10 ∧
      y ≠ regs .x10 + 8#64 ∧ y ≠ regs .x10 + 16#64)) M' M'' := fun y hy => by
    obtain ⟨h1, h2, h3, h4⟩ := Classical.not_not.1 hy
    exact hK y h1 h2 h3 h4
  have hnW : ∀ b ∈ F, b ∉ live → ∀ x : Word, b.Mem x.toNat → ¬ ¬ ((top.toNat ≤ x.toNat ∨ ∃ b ∈ F, b.Mem x.toNat) ∧
      x ≠ regs .x10 ∧ x ≠ regs .x10 + 8#64 ∧ x ≠ regs .x10 + 16#64) := fun b hb hbn x hx h =>
    h ⟨.inr ⟨b, hb, hx⟩, slot_ne hM hlim hlF hb hbn hx q0, slot_ne hM hlim hlF hb hbn hx q8,
      slot_ne hM hlim hlF hb hbn hx q16⟩
  have hrbF : rb ∈ F := (hFmem rb).2 (.inl (List.mem_cons_self ..))
  have h48 := le_alignSize (48 * T)
  have hRo2 : RowsOk M'' rp rows ebs := hRo.keep hfr (by omega)
    (fun x h1 h2 => hnW rb hrbF hrbn x (by simp only [Hole.Mem, Hole.stop, hrb]; omega))
    (fun b hb x h1 h2 => hnW b ((hFmem b).2 (.inl (List.mem_cons_of_mem _ hb))) (hbl b (List.mem_cons_of_mem _ hb)) x
      (by simp only [Hole.Mem, Hole.stop]; omega))
  have hTx := hTk M'' hM.2.1 fun y hy n0 n8 n16 => hK y (hy.imp id fun ⟨b, hb, hm⟩ => ⟨b, hlF b hb, hm⟩) n0 n8 n16
  obtain ⟨⟨g, hA, hhi⟩, -⟩ := id hM
  have hrel : PostRel live [] τ Dd F :=
    ⟨fun b hb _ => hlF b hb, fun b hb _ => (Canon.stop_le_hi hA.1.2.2.1 hb).trans (hhi.trans hbud)⟩
  have e0 : M''.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 T := by
    show M''.getMem (regs .x10 + 0#64) = _
    rw [BitVec.add_zero, s0, f128]
  have e8 : M''.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = rp := by
    show M''.getMem (regs .x10 + 8#64) = _
    rw [s8, f120]
  have e16 : M''.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 rows.length := by
    show M''.getMem (regs .x10 + 16#64) = _
    rw [s16, f112]
  have hR : RowsAtH M'' (regs .x10) rows (rb :: ebs.flatten) :=
    ⟨T, rp, [rb], ebs, e0, e8, e16, hrT, by omega, by simp only [GenF.Layouts.VecEVecE.byteSize]; omega,
      .inr ⟨by simp only [GenF.Layouts.VecEVecE.byteSize]; omega, rb, rfl, rfl, rfl⟩, hRo2.1,
      fun k h h' => (hRo2.2 k h h').1, rfl⟩
  have hcase' : t'.checked = false ∨ ¬ termsFail tables rows busForms fps ∧ ((((tables.zip rows).zip busForms).zip
      (tableWeightsRust tables.length heights eqp ch.reverse)).foldl (termStep cps fps) (0, 0)).1 = cv := by
    rcases hcase with h | ⟨hO, he⟩
    · exact .inl h
    · refine .inr ⟨tok_terms hX hwl hO, ?_⟩
      have et : tacc c c.X.length = (((tables.zip rows).zip busForms).zip ws).foldl (termStep cps fps) (0, 0) := by
        simp only [tacc, List.take_length, hX]; rfl
      rw [et, hcl, hws] at he
      rw [← Model.ofLimbsW_limbs cv, ← he, Model.ofLimbsW_limbs]
  refine to_post hp hL hroom h16 hx2 hk hrun hr hop hc hcase' h2 hM hrel hperm' hbl hR e0 (fun k h => ?_)
    (fun k h => ?_) hTx.1 hTx.2
  · rw [e8]; exact (hRo2.2 k h (by rw [hRo2.1]; exact h)).2.1
  · rw [e8]; exact (hRo2.2 k h (by rw [hRo2.1]; exact h)).2.2

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tmk_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tmk_ok

end Rv64mc.ProofF.Bus.TableSumcheck
