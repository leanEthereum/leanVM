/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.GCommon

  **What the term loops' parts share** (`GUT`, `GLT`, `GCC`): a buffer with one more element owning blocks
  (`bufW_pushB`), the blocks of the first `t + 1` tables (`blk_succ`), form `k` and its term `q` read from the tables'
  value (`fm_form`, `tm_at`), `memcpy`'s write set in `Frame.allocG`'s form (`memcpy_w`), `TLp` through writes
  inside one of its extra blocks (`tlp_frameB`), and the `side_head` tactic.

  ## Main results

  * `side_head`, `bufW_pushB`, `blk_succ`, `fm_form`, `tm_at`, `memcpy_w`, `tlp_frameB`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUC
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (sl tab)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link)

namespace GCommon

open Lean Elab Tactic Meta in
/-- `side_head f => tac`: runs `tac` where the goal is an equation whose left side is an application of a constant
named `f` (its last component), checked syntactically (no unfolding); fails otherwise. -/
elab "side_head " n:ident " => " tac:tacticSeq : tactic => do
  let t ← whnfR (← instantiateMVars (← getMainTarget))
  let some (_, l, _) := t.consumeMData.eq? | throwError "side_head: not an equation {t}"
  let some c := l.getAppFn.constName? | throwError "side_head: no constant"
  unless c.getString! == n.getId.getString! do throwError "side_head: {c}"
  evalTactic tac

/-- **A buffer with one more element** at its length, below its capacity, the element owning `eb`. -/
theorem bufW_pushB {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {ptr : Word} {c : Nat} {xs : List α} {bs : List Hole} (h : BufW sz El M ptr c xs bs) (hlt : xs.length < c)
    {x : α} {eb : List Hole} {M' : MachineState}
    (hold : ∀ k (hk : k < xs.length) eb, (∀ b ∈ eb, b ∈ bs) → El M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb →
      El M' (ptr + BitVec.ofNat 64 (sz * k)) xs[k] eb)
    (hnew : El M' (ptr + BitVec.ofNat 64 (sz * xs.length)) x eb) : BufW sz El M' ptr c (xs ++ [x]) (bs ++ eb) := by
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := h
  refine ⟨buf, ebs ++ [eb], by simp; omega, hc, hw, hbuf, by simp [hl], fun k hk hk' => ?_, by simp⟩
  by_cases hkx : k < xs.length
  · rw [List.getElem_append_left hkx, List.getElem_append_left (by omega)]
    exact hold k hkx _ (fun b hb => List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩))
      (he k hkx (by omega))
  · have e : k = xs.length := by simp at hk; omega
    subst e
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simpa [hl] using hnew

/-- The first `t + 1` elements of three zipped lists. -/
theorem zip3_take {α β γ : Type} : ∀ (T : List α) (H : List β) (R : List γ) (t : Nat) (h1 : t < T.length)
    (h2 : t < H.length) (h3 : t < R.length),
    ((T.take (t + 1)).zip H).zip R = ((T.take t).zip H).zip R ++ [((T[t], H[t]), R[t])]
  | [], _, _, _, h1, _, _ => absurd h1 (by simp)
  | _ :: _, [], _, _, _, h2, _ => absurd h2 (by simp)
  | _ :: _, _ :: _, [], _, _, _, h3 => absurd h3 (by simp)
  | a :: T, b :: H, c :: R, 0, _, _, _ => by simp
  | a :: T, b :: H, c :: R, t + 1, h1, h2, h3 => by
    simp only [List.take_succ_cons, List.zip_cons_cons, List.getElem_cons_succ, List.cons_append]
    rw [zip3_take T H R t (by simpa using h1) (by simpa using h2) (by simpa using h3)]

/-- **The blocks of the first `t + 1` tables**: table `t`'s push, pull and count blocks after the first `t`'s. -/
theorem blk_succ (rows : List Word) (hr : rows.length = 6) {t : Nat} (ht : t < 6) :
    (blk rows (t + 1)).1 = (blk rows t).1 ++ (fls false t).map (bb rows t) ∧
    (blk rows (t + 1)).2.1 = (blk rows t).2.1 ++ (fls true t).map (bb rows t) ∧
    (blk rows (t + 1)).2.2 = (blk rows t).2.2 ++ (tab t).countColumns.map (cbb rows t) := by
  have h6 : tablesRust.length = 6 := by decide +kernel
  have hh : (hts rows).length = 6 := by simp [hts, hr, tableLogFloorsRust]
  have e := zip3_take tablesRust (hts rows) rows t (by omega) (by omega) (by omega)
  have htab : tab t = tablesRust[t] := List.getD_eq_getElem _ _ (by omega)
  have hH : (hts rows).getD t 0 = (hts rows)[t] := List.getD_eq_getElem _ _ (by omega)
  have hR : rows.getD t 0 = rows[t] := List.getD_eq_getElem _ _ (by omega)
  unfold blk busBlocksRust
  rw [e, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil, fls, htab, Bool.false_eq_true, ite_false, ite_true]
  refine ⟨?_, ?_, ?_⟩ <;> (congr 2; funext c; simp only [cbb, bb, hH, hR, htab]; rfl)

/-- **Form `k` of table `t`'s flush `j`** (`sd`: pull) in the tables' value, its blocks in `bT`. -/
theorem fm_form {sp : Word} {M : MachineState} {bT : List Hole} (hTl : Tl sp M bT) (sd : Bool) {t j k : Nat}
    (ht : t < 6) (hj : j < nfl sd t) (hk : k < nfm sd t j) :
    ∃ eb, FormAtH M (fmP M (flP sp M sd t j) k) ((cds sd t j).getD k {}) eb ∧ ∀ b ∈ eb, b ∈ bT := by
  obtain ⟨a, c, hv, hc, ea⟩ := FUC.fl_vec hTl sd ht
  have hj' : j < (fls sd t).length := hj
  have hk' : k < (fls sd t)[j].length := by
    have : nfm sd t j = (fls sd t)[j].length := by simp only [nfm, cds, List.getD_eq_getElem _ _ hj']
    omega
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, -, -, -, -, hel, hE, hbs⟩ := hv
  simp only [GenF.Layouts.Vec.ptr] at hptr
  obtain ⟨cap3, ptr3, buf3, ebs3, -, hptr3, -, -, -, -, -, hel3, hE3, hbs3⟩ := hE j hj' (by omega)
  simp only [GenF.Layouts.Vec.ptr] at hptr3
  refine ⟨ebs3[k]'(hel3 ▸ hk'), ?_, fun b hb => hc b ?_⟩
  · have e : fmP M (flP sp M sd t j) k = ptr3 + BitVec.ofNat 64 (GenF.Layouts.Form.byteSize * k) := by
      simp only [fmP, flP, ea, hptr, ← hptr3]
    rw [e, show (cds sd t j).getD k {} = (fls sd t)[j][k] by
      simp only [cds, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']]
    exact hE3 k hk' (by omega)
  · rw [hbs]; refine List.mem_append_right _ (List.mem_flatten.2 ⟨ebs[j]'(by omega), List.getElem_mem _, ?_⟩)
    rw [hbs3]; exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩)

/-- **Term `q` of a form** whose blocks are in use: its monomial's length and pointer words and its coefficient's
limbs in blocks in use, the monomial a buffer of words owning blocks of the form's. -/
theorem tm_at {env : EnvH} {top : Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hW : WindowsH env top M)
    (hA : AllocAt env.alloc M g lv) {fa : Word} {f : Form} {eb : List Hole} (hF : FormAtH M fa f eb)
    (hbl : ∀ b ∈ eb, b ∈ lv) {q : Nat} (hq : q < f.terms.length) :
    (∀ o, o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 → inWindow (tmP M fa q + BitVec.ofNat 64 o) 8 = true ∧
      (tmP M fa q + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ eb, b ∈ lv ∧ b.Mem (tmP M fa q + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (tmP M fa q + 16#64) = BitVec.ofNat 64 (f.terms.getD q default).1.length ∧
    M.getMem (tmP M fa q + 24#64) = (limbs (f.terms.getD q default).2).1 ∧
    M.getMem (tmP M fa q + 32#64) = (limbs (f.terms.getD q default).2).2 ∧
    ∃ c bs, BufW 8 UEl M (M.getMem (tmP M fa q + 8#64)) c (f.terms.getD q default).1 bs ∧ ∀ b ∈ bs, b ∈ eb := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, hc, hpc, hbuf, hel, hE, hbs⟩ := hF
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Form.terms, BitVec.add_zero] at hptr
  have hW2 : BufW 40 TermAtH M ptr cap f.terms eb := ⟨buf, ebs, hle, hc, hpc, hbuf, hel, hE, hbs⟩
  have et : tmP M fa q = ptr + BitVec.ofNat 64 (40 * q) := by
    simp only [tmP, hptr]
  have hg : f.terms.getD q default = f.terms[q] := List.getD_eq_getElem _ _ hq
  obtain ⟨ebq, hT, hsub⟩ := bufW_get hW2 hq
  obtain ⟨⟨cp, mp, mb, mebs, -, hmp, hml, mle, mc, mpc, mbuf, mel, mE, mbs⟩, hc0, hc1⟩ := hT
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.VecUsizeE.f1, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, FOT.aofs] at hmp hml hc0 hc1
  simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at mpc mbuf mE
  rw [et, hg]
  simp only [FOT.aofs]
  rw [hmp]
  refine ⟨fun o ho => ?_, hml, hc0, by rw [show 40 * q + 32 = 40 * q + 24 + 8 by omega]; exact hc1,
    cp, mb ++ mebs.flatten, ⟨mb, mebs, mle, mc, mpc, mbuf, mel, fun i hi hi' => ?_, rfl⟩, fun b hb => hsub b (by
      rw [mbs]; exact hb)⟩
  · obtain ⟨-, w, l, -, b, hb, hbl', hm⟩ := buf_acc hW hW2 hA hbl (t := 40 * q + o)
      (by have : q + 1 ≤ cap := by omega
          rcases ho with rfl | rfl | rfl | rfl <;> omega)
    exact ⟨w, l (by rcases ho with rfl | rfl | rfl | rfl <;> omega), b, hb, hbl', hm⟩
  · obtain ⟨⟨e1, e2⟩, e3⟩ := mE i hi hi'
    exact ⟨e1, e2, e3⟩

/-- **`memcpy`'s write set on a block's first `n ≤ alignSize s` bytes**, from the frame's `sp`: the block and the
stack below `sp`, in `Frame.allocG`'s form. -/
theorem memcpy_w {env : EnvH} {sp q : Word} {n s : Nat} {P : Word → Prop} {M M' : MachineState}
    (hq : q.toNat % 8 = 0) (hn : n ≤ alignSize s)
    (h : FrameW (StackW env sp fun a => q.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < q.toNat + n) M M') :
    FrameW (fun a => (q.toNat ≤ a.toNat ∧ a.toNat < q.toNat + alignSize s) ∨ P a ∨
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat)) M M' :=
  h.mono fun a ha => by
    rcases ha with h1 | h1
    · exact .inr (.inr h1)
    · exact .inl ⟨by omega, by omega⟩

/-- **`TLp` through writes inside one of its extra blocks** `cb` (any registers keeping `sp`). -/
theorem tlp_frameB {V : Ent} {L : Link} {need : Nat} (hO : Ok V L need) {D t cu cl cc : Nat} {u l c : List BusBlock}
    {Bt : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) {cb : Hole} (hcb : cb ∈ Bt)
    (hf : FrameW (fun a => cb.Mem a.toNat) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r' M' g lv := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  have hA := hB0.heap.1
  have hnd0 := hB0.heap.2.1.nodup_iff.1 (canon_nodup hB0.heap.1.1.2.2.1)
  have hnd : (bh ++ (bT ++ bu ++ bl ++ bc ++ Bt)).Nodup := (List.nodup_append.1 hnd0).1
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ Bt), b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hcl : cb ∈ lv := hin cb (by simp [hcb])
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ∨ b ∈ bT ∨ b ∈ bu ∨ b ∈ bl ∨ b ∈ bc) →
      Multilinear.ExtendClaims.BK M M' X := fun X hX y ⟨b, hb, hm⟩ => by
    have hbl : b ∈ lv := hin b (by rcases hX b hb with h | h | h | h | h <;> simp [h])
    have hne : b ≠ cb := by
      rintro rfl
      rcases hX b hb with h | h | h | h | h
      · exact (List.nodup_append.1 hnd).2.2 b h b (by simp [hcb]) rfl
      all_goals
        have hnd' := (List.nodup_append.1 hnd).2.1
        simp only [List.append_assoc] at hnd'
        first
          | exact (List.nodup_append.1 hnd').2.2 b h b (by simp [hcb]) rfl
          | exact (List.nodup_append.1 (List.nodup_append.1 hnd').2.1).2.2 b h b (by simp [hcb]) rfl
          | exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hnd').2.1).2.1).2.2 b h b
              (by simp [hcb]) rfl
          | exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1
              hnd').2.1).2.1).2.1).2.2 b h b hcb rfl
    exact hf.getMem (fun hy => store_out hA hcl hbl hne hy hm rfl)
  have hk' : ∀ p ∈ FOT.tlpSlots, M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := fun p hp =>
    slot_keepB hO.fx.ctx hA hcl hf (by simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp; omega)
  have hs := hk'
  simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have sub : ∀ q ∈ [0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8], q ∈ FOT.tlpSlots := by decide
  have sub' : ∀ q ∈ [0x118, 0x58, 0x88, 0x120, 0x130, 0x138, 0x148, 0x150], q ∈ FOT.tlpSlots := by decide
  refine ⟨ht, bh, bT, bu, bl, bc, ⟨Frame.base_storeB hO.fx.ctx hB0 (by simp [hcb]) hf hc h2 trivial,
    ⟨g1, g2, hs.1.trans g3, hs.2.1.trans g4, hs.2.2.1.trans g5, hs.2.2.2.1.trans g6, hs.2.2.2.2.1.trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (sub q hq)) (bk bT fun b hb => by simp [hb]),
    vecs_keep hVs (fun q hq => hk' q (sub' q hq)) (bk _ fun b hb => by
        simp only [List.mem_append] at hb; rcases hb with (h | h) | h <;> simp [h]),
    (hk' 0xf0 (by decide)).trans hf0, (hk' 0xc0 (by decide)).trans hc0, (hk' 0xc8 (by decide)).trans hc8, ?_⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0

end GCommon

end Rv64mc.ProofF.Layout.BuildLayout
