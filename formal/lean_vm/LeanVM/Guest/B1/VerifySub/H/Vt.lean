/-
  LeanVM.Guest.B1.VerifySub.H.Vt

  `verify_tables`' honest data on an honest child (`ChildSegs.H`): the specification accepts it
  (`VtHonest.Ok`), and the tables' segment ends where the honest run does.

  An accepting run of `tablesSeg` on a claimed evaluator, read back: the words it reads, phase by
  phase, the claim at the bytecode share's point and value, and the sponge it ends on.
-/

module

import LeanVM.Guest.B1.VerifySub.H.Runs
public import LeanVM.Guest.B1.VerifySub.H.Kids
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Facts.Layout
public import LeanVM.Guest.B1.Tables.VtC.AHon
public import LeanVM.Guest.B1.Tables.Vt.AsmForms
import LeanVM.Guest.B1.Tables.Vt.SpecLayout
import LeanVM.Guest.B1.Sumcheck.Run
import LeanVM.Guest.B1.Gkr.Spec

/-!
# `tablesSeg`, read back

`runsG_total`: a run of a program that runs on every `k` words reads `k` words and leaves no
ground challenge. `runsG_readE_inv`, `runsG_readN_inv`, `runsG_require_inv'`: the reads and the
requirements of a run. `vtFillRows`, `tableTerms_any`: the table loop runs on every `219` words,
the tables' rows those words with `KECCAK`'s row index put back.

`vt_inv`: an accepting run of `tablesSeg` on `claimedBytecodeValue cl` from a state with nothing
waiting, over the layout of six row counts, reads four framework words, the bytecode share's ten,
the batching challenge's grind nonce, the table sumcheck's `3 n` and the tables' `219`
evaluations; the claim is the share's point and value (`BytecodeAt`), and the run ends on a
squeeze, nothing waiting.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (sentVals sentOf RowOk)

@[expose] public section

/-! ## Runs read back -/

/-- **A run reads the words every run reads**, and ends with no ground challenge. -/
theorem runsG_total {α : Type} {p : VerifierProgram α} {s t : Fs} {g : Option E} {xs : List E}
    {a : α} (h : RunsG p s none xs a t g) (hc : ∃ sp, s.Carries sp) {k : ℕ}
    (hall : ∀ ys : List E, ys.length = k → ∃ (b : α) (u : Fs), RunsTo p s ys b u) :
    xs.length = k ∧ g = none := by
  obtain ⟨b, u, hb⟩ := hall ((xs ++ List.replicate k 0).take k) (by simp)
  obtain ⟨-, -, -, hr⟩ := RunsG.det h (RunsTo.toG hb) hc (r1 := List.replicate k 0)
    (r2 := (xs ++ List.replicate k 0).drop k) (List.take_append_drop _ _).symm
  have hl := congrArg List.length hr
  simp only [List.length_replicate, List.length_drop, List.length_append] at hl
  have hk : xs.length = k := by omega
  obtain ⟨b', u', hb'⟩ := hall xs hk
  obtain ⟨-, -, eg, -⟩ := RunsG.det h (RunsTo.toG hb') hc (r1 := []) (r2 := []) rfl
  exact ⟨hk, eg⟩

/-- A run on the words a known run reads is that run. -/
theorem runsG_on {α : Type} {p : VerifierProgram α} {s t u : Fs} {g : Option E} {xs : List E}
    {a b : α} (h : RunsG p s none xs a t g) (h' : RunsTo p s xs b u) (hc : ∃ sp, s.Carries sp) :
    a = b ∧ t = u ∧ g = none := by
  obtain ⟨e1, e2, e3, -⟩ := RunsG.det h (RunsTo.toG h') hc (r1 := []) (r2 := []) rfl
  exact ⟨e1, e2, e3⟩

theorem runsG_readE_inv {s t : Fs} {g : Option E} {xs : List E} {a : E}
    (h : RunsG VerifierProgram.readScalar s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = [a] ∧ t = s.absorb a dsObserve ∧ g = none := by
  obtain ⟨hl, -⟩ := runsG_total h hc (k := 1) fun ys hy ↦ by
    match ys, hy with
    | [y], _ => exact ⟨y, _, runsTo_readE s y⟩
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨rfl, rfl, rfl⟩ := runsG_on h (runsTo_readE s y) hc
  exact ⟨rfl, rfl, rfl⟩

theorem runsG_readN_inv {n : ℕ} {s t : Fs} {g : Option E} {xs a : List E}
    (h : RunsG (VerifierProgram.readScalars n) s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = a ∧ a.length = n ∧ t = s.absorbAll a dsObserve ∧ g = none := by
  obtain ⟨hl, -⟩ := runsG_total h hc (k := n) fun ys hy ↦ ⟨ys, _, hy ▸ runsTo_readN s ys⟩
  have hr := runsTo_readN s xs
  rw [hl] at hr
  obtain ⟨rfl, rfl, rfl⟩ := runsG_on h hr hc
  exact ⟨rfl, hl, rfl, rfl⟩

theorem runsG_require_inv' {c : Prop} [Decidable c] {s t : Fs} {g : Option E} {xs : List E}
    {u : Unit} (h : RunsG (VerifierProgram.require c) s none xs u t g) (hc : ∃ sp, s.Carries sp) :
    c ∧ xs = [] ∧ t = s ∧ g = none := by
  have hr := RunsG.require_inv h hc
  obtain ⟨-, et, eg, ex⟩ := RunsG.det h (RunsTo.toG (tb_runsTo_require hr s)) hc (r1 := [])
    (r2 := xs) (by simp)
  exact ⟨hr, by simpa using ex.symm, et, eg⟩

theorem runsG_sample_inv {s t : Fs} {g : Option E} {xs : List E} {a : E}
    (h : RunsG VerifierProgram.sampleChallenge s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = [] ∧ a = s.squeeze.1 ∧ t = s.squeeze.2 ∧ g = none := by
  obtain ⟨ea, et, eg, ex⟩ := RunsG.det h (RunsTo.toG (runsTo_sampleE s)) hc (r1 := [])
    (r2 := xs) (by simp)
  exact ⟨by simpa using ex.symm, ea, et, eg⟩

theorem runsG_carries {α : Type} {p : VerifierProgram α} {s t : Fs} {xs : List E} {a : α}
    (h : RunsG p s none xs a t none) (hc : ∃ sp, s.Carries sp) : ∃ sp, t.Carries sp :=
  RunsG.carries h hc

/-! ## The table loop on every `219` words -/

/-- A list cut in pieces of the given lengths. -/
def chunks : List ℕ → List E → List (List E)
  | [], _ => []
  | k :: ks, l => l.take k :: chunks ks (l.drop k)

theorem chunks_length : ∀ (ks : List ℕ) (l : List E), (chunks ks l).length = ks.length
  | [], _ => rfl
  | _ :: ks, l => by simp [chunks, chunks_length ks]

theorem chunks_flatten : ∀ (ks : List ℕ) (l : List E), l.length = ks.sum →
    (chunks ks l).flatten = l
  | [], l, h => by simp at h; simp [chunks, h]
  | k :: ks, l, h => by
    simp only [List.sum_cons] at h
    rw [chunks, List.flatten_cons, chunks_flatten ks (l.drop k) (by simp; omega),
      List.take_append_drop]

theorem chunks_getElem_length : ∀ (ks : List ℕ) (l : List E), l.length = ks.sum →
    ∀ i (hi : i < (chunks ks l).length), ((chunks ks l)[i]).length = ks.getD i 0
  | [], _, _, i, hi => absurd hi (by simp [chunks])
  | k :: ks, l, h, 0, _ => by simp only [List.sum_cons] at h; simp [chunks]; omega
  | k :: ks, l, h, i + 1, hi => by
    simp only [List.sum_cons] at h
    simp only [chunks, List.getElem_cons_succ, List.getD_cons_succ]
    exact chunks_getElem_length ks (l.drop k) (by simp; omega) i (by simpa [chunks] using hi)

/-- Table `t`'s row from the words it sends, `KECCAK`'s row index `I` put back at its column. -/
def vtFill (t : ℕ) (I : E) (ch : List E) : List E :=
  if t = vtKT then ch.take vtKIdx ++ I :: ch.drop vtKIdx else ch

/-- The six tables' rows from the `219` words they send. -/
def vtFillRows (I : E) (ys : List E) : List (List E) :=
  (chunks vtNE ys).zipIdx.map fun p ↦ vtFill p.2 I p.1

theorem sentVals_all (op : ℕ) : ∀ (cols : List ℕ) (ev : List E), cols.length = ev.length →
    (∀ c ∈ cols, sent op c = true) → sentVals op cols ev = ev
  | [], [], _, _ => rfl
  | c :: cols, x :: ev, hl, h => by
    simp only [sentVals, h c (by simp), ↓reduceIte,
      sentVals_all op cols ev (by simpa using hl) fun c' hc' ↦ h c' (by simp [hc'])]

theorem sentVals_append (op : ℕ) : ∀ (c1 : List ℕ) (e1 : List E) (c2 : List ℕ) (e2 : List E),
    c1.length = e1.length → sentVals op (c1 ++ c2) (e1 ++ e2) = sentVals op c1 e1 ++ sentVals op c2 e2
  | [], [], _, _, _ => rfl
  | c :: c1, x :: e1, c2, e2, hl => by
    simp only [List.cons_append, sentVals, sentVals_append op c1 e1 c2 e2 (by simpa using hl)]
    split_ifs <;> rfl

theorem vt_tables_opcode : ∀ t < 6, (tables.getD t default).opcode = t := by decide

theorem keccakIdx_eq : keccakIdx = 105 := vtKIdx_eq.2.symm

/-- **A row's sent words are the ones it was filled from.** -/
theorem vt_sent_fill (I : E) (t : ℕ) (ht : t < 6) (ch : List E) (hch : ch.length = vtNE.getD t 0) :
    sentVals (tables.getD t default).opcode (List.range (tables.getD t default).width)
      (vtFill t I ch) = ch := by
  rw [vtWd_eq t ht, vt_tables_opcode t ht]
  by_cases hk : t = 5
  · subst hk
    have h158 : ch.length = 158 := hch
    simp only [vtFill, vtKT, ↓reduceIte]
    rw [show vtWd.getD 5 0 = 159 from rfl,
      show List.range 159 = List.range 105 ++ 105 :: (List.range 53).map (106 + ·) by decide,
      sentVals_append _ _ _ _ _ (by simp [vtKIdx]; omega)]
    have hs : sent 5 105 = false := by rw [sent, keccakIdx_eq]; rfl
    have hskip : sentVals 5 (105 :: (List.range 53).map (106 + ·)) (I :: ch.drop vtKIdx) =
        sentVals 5 ((List.range 53).map (106 + ·)) (ch.drop vtKIdx) := by
      simp only [sentVals, hs, Bool.false_eq_true, ↓reduceIte]
    rw [hskip, sentVals_all _ _ (ch.take vtKIdx) (by simp [vtKIdx]; omega)
      (fun c hc ↦ by simp only [sent, keccakIdx_eq]; simp at hc; simp; omega),
      sentVals_all _ _ (ch.drop vtKIdx) (by simp [vtKIdx]; omega) (fun c hc ↦ by
        simp only [sent, keccakIdx_eq]; simp at hc; simp; omega),
      List.take_append_drop]
  · have hw : vtWd.getD t 0 = vtNE.getD t 0 := by interval_cases t <;> first | omega | rfl
    simp only [vtFill, vtKT, hk, ↓reduceIte]
    rw [hw]
    exact sentVals_all _ _ _ (by simp [hch]) fun c _ ↦ by
      simp only [sent, Bool.not_eq_true']
      have : t ≠ opKeccak := hk
      simp [this]

theorem vtFill_length (I : E) (t : ℕ) (ht : t < 6) (ch : List E) (hch : ch.length = vtNE.getD t 0) :
    (vtFill t I ch).length = (tables.getD t default).width := by
  rw [vtWd_eq t ht]
  by_cases hk : t = 5
  · subst hk
    simp only [vtFill, vtKT, ↓reduceIte, List.length_append, List.length_take, List.length_cons,
      List.length_drop, hch]
    decide
  · simp only [vtFill, vtKT, hk, ↓reduceIte]; rw [hch]; interval_cases t <;> first | omega | rfl

/-- **A filled row is one the loop reads**, `I` the row index at the table's point. -/
theorem vt_rowOk_fill (pt : List E) (I : E) (t : ℕ) (ht : t < 6) (h : ℕ) (fw : List Form × E)
    (ch : List E) (hch : ch.length = vtNE.getD t 0) (hI : t = 5 → I = indexMle (pt.take h)) :
    RowOk pt ((tables.getD t default, h, fw), vtFill t I ch) := by
  refine ⟨vtFill_length I t ht ch hch, fun c x hm hs ↦ ?_⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
  simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [vt_tables_opcode t ht] at hs
  by_cases hk : t = 5
  · subst hk
    have hi105 : i = 105 := by
      simp only [sent, keccakIdx_eq] at hs; simp at hs; exact hs.2
    subst hi105
    have h158 : ch.length = 158 := hch
    simp only [vtFill, vtKT, ↓reduceIte, vtKIdx]
    rw [List.getElem_append_right (by simp [h158])]
    simp [h158, hI rfl]
  · simp only [sent] at hs
    have : t ≠ opKeccak := hk
    simp [this] at hs

/-- **The tables' rows filled from `219` words**: the loop's rows read them all, they are
rows the loop reads, and there are six. -/
theorem vt_fill (pt : List E) (hs : List ℕ) (fs : List (List Form)) (ws : List E)
    (h1 : 6 ≤ hs.length) (h2 : 6 ≤ fs.length) (h3 : 6 ≤ ws.length) (ys : List E)
    (hy : ys.length = 219) :
    let rows := List.zip tables (List.zip hs (List.zip fs ws))
    let evs := vtFillRows (indexMle (pt.take (hs.getD 5 0))) ys
    (List.zip rows evs).flatMap sentOf = ys ∧ (∀ p ∈ List.zip rows evs, RowOk pt p) ∧
      evs.length = 6 := by
  match hs, fs, ws, h1, h2, h3 with
  | h0 :: h1' :: h2' :: h3' :: h4 :: h5 :: hs', f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: fs',
    w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: ws', _, _, _ =>
    intro rows evs
    have hsum : ys.length = vtNE.sum := hy
    have hcl : (chunks vtNE ys).length = 6 := by rw [chunks_length]; rfl
    obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ :
        ∃ c0 c1 c2 c3 c4 c5, chunks vtNE ys = [c0, c1, c2, c3, c4, c5] := by
      match h : chunks vtNE ys, hcl with
      | [c0, c1, c2, c3, c4, c5], _ => exact ⟨c0, c1, c2, c3, c4, c5, rfl⟩
    have hlen := chunks_getElem_length vtNE ys hsum
    simp only [hc, List.length_cons, List.length_nil] at hlen
    have l0 : c0.length = 13 := hlen 0 (by omega)
    have l1 : c1.length = 13 := hlen 1 (by omega)
    have l2 : c2.length = 7 := hlen 2 (by omega)
    have l3 : c3.length = 14 := hlen 3 (by omega)
    have l4 : c4.length = 14 := hlen 4 (by omega)
    have l5 : c5.length = 158 := hlen 5 (by omega)
    have hfl : c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ c5)))) = ys := by
      have := chunks_flatten vtNE ys hsum
      rw [hc] at this; simpa using this
    have hevs : evs = [vtFill 0 (indexMle (pt.take h5)) c0, vtFill 1 (indexMle (pt.take h5)) c1,
        vtFill 2 (indexMle (pt.take h5)) c2, vtFill 3 (indexMle (pt.take h5)) c3,
        vtFill 4 (indexMle (pt.take h5)) c4, vtFill 5 (indexMle (pt.take h5)) c5] := by
      simp [evs, vtFillRows, hc, List.zipIdx_cons]
    have hrows : rows = [(tables.getD 0 default, h0, f0, w0), (tables.getD 1 default, h1', f1, w1),
        (tables.getD 2 default, h2', f2, w2), (tables.getD 3 default, h3', f3, w3),
        (tables.getD 4 default, h4, f4, w4), (tables.getD 5 default, h5, f5, w5)] := rfl
    rw [hrows, hevs]
    refine ⟨?_, ?_, rfl⟩
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, sentOf]
      rw [vt_sent_fill _ 0 (by omega) c0 l0, vt_sent_fill _ 1 (by omega) c1 l1,
        vt_sent_fill _ 2 (by omega) c2 l2, vt_sent_fill _ 3 (by omega) c3 l3,
        vt_sent_fill _ 4 (by omega) c4 l4, vt_sent_fill _ 5 (by omega) c5 l5]
      exact hfl
    · intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact vt_rowOk_fill pt _ 0 (by omega) h0 _ c0 l0 (by omega)
      · exact vt_rowOk_fill pt _ 1 (by omega) h1' _ c1 l1 (by omega)
      · exact vt_rowOk_fill pt _ 2 (by omega) h2' _ c2 l2 (by omega)
      · exact vt_rowOk_fill pt _ 3 (by omega) h3' _ c3 l3 (by omega)
      · exact vt_rowOk_fill pt _ 4 (by omega) h4 _ c4 l4 (by omega)
      · exact vt_rowOk_fill pt _ 5 (by omega) h5 _ c5 l5 fun _ ↦ rfl

/-- **The table loop runs on every `219` words.** -/
theorem tableTerms_any (cp fp point : List E) (hs : List ℕ) (fs : List (List Form)) (ws : List E)
    (h1 : 6 ≤ hs.length) (h2 : 6 ≤ fs.length) (h3 : 6 ≤ ws.length) (u : Fs) (ys : List E)
    (hy : ys.length = 219) :
    ∃ (b : E × List ColumnClaim) (v : Fs),
      RunsTo (tableTermsClaims cp fp point (List.zip tables (List.zip hs (List.zip fs ws))) 0 0 [])
        u ys b v := by
  obtain ⟨e2, hw, hl⟩ := vt_fill point hs fs ws h1 h2 h3 ys hy
  have hrl : (List.zip tables (List.zip hs (List.zip fs ws))).length = 6 := by
    simp only [List.length_zip]; show min 6 _ = 6; omega
  have e1 : (List.zip (List.zip tables (List.zip hs (List.zip fs ws)))
      (vtFillRows (indexMle (point.take (hs.getD 5 0))) ys)).map (·.1) =
      List.zip tables (List.zip hs (List.zip fs ws)) := List.map_fst_zip (by omega)
  have h := vt_runsTo_tableTerms cp fp point _ 0 0 [] u hw
  rw [e1, e2] at h
  exact ⟨_, _, h⟩

/-! ## `tablesSeg` -/

theorem list_two {l : List E} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem list_eight {l : List E} (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem bytecodeAt_claimed' (bytecode : List K) (cl : BytecodeClaim) (pt : List E) (v : E)
    (h : pt = cl.bytecodePoint ∧ v = cl.bytecodeValue) :
    BytecodeAt (claimedBytecodeValue cl) bytecode pt v := by
  intro s
  simp [claimedBytecodeValue, tbRun, VerifierProgram.require, h, runTyped]
  rfl

/-- **An accepting run of `tablesSeg` on a claimed evaluator, read back.** -/
theorem vt_inv {cl : BytecodeClaim} {bc : List K} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    {pi : Digest256} {weights point values : List E} {beta : E} {S0 : KeccakState} {xs : List E}
    {res : BusResult × List ColumnClaim} {s' : Fs}
    (h : RunsTo (tablesSeg (claimedBytecodeValue cl) (layoutOf bc lm rows) pi weights beta point
      values) ⟨S0, []⟩ xs res s') :
    ∃ (x4 bcW : List E) (nc : E) (xR evs : List E), xs = x4 ++ bcW ++ [nc] ++ xR ++ evs ∧
      x4.length = 4 ∧ bcW.length = 10 ∧ xR.length = 3 * (tableHeightsOf rows).foldl max 0 ∧
      evs.length = 219 ∧ s'.pend = [] ∧
      BytecodeAt (claimedBytecodeValue cl) (layoutOf bc lm rows).bytecode
        (point.take (layoutOf bc lm rows).logBytecode ++
          bcSlots ((⟨S0, []⟩ : Fs).absorbAll x4 dsObserve) bcW) (bcW.getD 9 0) := by
  have hc : ∃ sp, (⟨S0, []⟩ : Fs).Carries sp := ⟨⟨S0, [], none⟩, rfl, rfl, rfl⟩
  generalize hL : layoutOf bc lm rows = L at h ⊢
  have hhL : L.tableLogHeights = tableHeightsOf rows := by rw [← hL]; rfl
  set s0 : Fs := ⟨S0, []⟩ with hs0
  unfold tablesSeg at h
  obtain ⟨a1, xA, xB, t1, g1, hxs, rA, kA⟩ := RunsG.unbind (RunsTo.toG h) hc
  have rA0 := rA
  unfold busRest at rA
  dsimp only at rA
  -- the framework words
  obtain ⟨m, xm, xA1, u1, gu1, hA1, r1, k1⟩ := RunsG.unbind rA hc
  obtain ⟨rfl, lm2, rfl, rfl⟩ := runsG_readN_inv r1 hc
  have c1 := runsG_carries r1 hc
  obtain ⟨mf, xmf, xA2, u2, gu2, hA2, r2, k2⟩ := RunsG.unbind k1 c1
  obtain ⟨rfl, rfl, rfl⟩ := runsG_readE_inv r2 c1
  have c2 := runsG_carries r2 c1
  obtain ⟨bf, xbf, xA3, u3, gu3, hA3, r3, k3⟩ := RunsG.unbind k2 c2
  obtain ⟨rfl, rfl, rfl⟩ := runsG_readE_inv r3 c2
  have c3 := runsG_carries r3 c2
  -- the bytecode share
  obtain ⟨⟨sh, bp, val⟩, xS, xA4, u4, gu4, hA4, r4, k4⟩ := RunsG.unbind k3 c3
  have r40 := r4
  unfold bytecodeShare at r4
  obtain ⟨sh', xs1, xS1, v1, gv1, hS1, q1, q1k⟩ := RunsG.unbind r4 c3
  obtain ⟨rfl, rfl, rfl⟩ := runsG_readE_inv q1 c3
  have d1 := runsG_carries q1 c3
  obtain ⟨⟨chs, claim⟩, xs2, xS2, v2, gv2, hS2, q2, q2k⟩ := RunsG.unbind q1k d1
  obtain ⟨l8, -⟩ := runsG_total q2 d1 (k := 8) fun ys hy ↦
    ⟨_, _, bc_run _ _ (n := busBits) (by rw [hy]; rfl)⟩
  obtain ⟨e2, rfl, rfl⟩ := runsG_on q2 (bc_run _ _ (n := busBits) (by rw [l8]; rfl)) d1
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, rfl⟩ := e2
  have d2 := runsG_carries q2 d1
  dsimp only at q2k
  obtain ⟨val', xs3, xS3, v3, gv3, hS3, q3, q3k⟩ := RunsG.unbind q2k d2
  obtain ⟨rfl, rfl, rfl⟩ := runsG_readE_inv q3 d2
  have d3 := runsG_carries q3 d2
  obtain ⟨u, xs4, xS4, v4, gv4, hS4, q4, q4k⟩ := RunsG.unbind q3k d3
  obtain ⟨hreq, rfl, rfl, rfl⟩ := runsG_require_inv' q4 d3
  obtain ⟨eret, rfl, rfl, rfl⟩ := RunsG.ret_inv q4k d3
  simp only [Prod.mk.injEq] at eret
  obtain ⟨rfl, rfl, rfl⟩ := eret
  -- the claimed evaluator
  dsimp only at k4
  obtain ⟨u5, xe, xA5, u6, gu6, hA5, r5, k5⟩ := RunsG.unbind k4 (runsG_carries r4 c3)
  unfold claimedBytecodeValue at r5
  obtain ⟨hcl, rfl, rfl, rfl⟩ := runsG_require_inv' r5 (runsG_carries r4 c3)
  -- the bus, as a whole
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, rfl⟩ := list_eight l8
  set bcW : List E := [sh, y0, y1, y2, y3, y4, y5, y6, y7, val] with hbcW
  set u3' := ((s0.absorbAll xm dsObserve).absorb mf dsObserve).absorb bf dsObserve with hu3
  have hsl : bcSlots u3' bcW = (List.range busBits).map (bcCh (u3'.absorb sh dsObserve) sh
      [y0, y1, y2, y3, y4, y5, y6, y7]) := rfl
  have hreq' : bcClaim u3' bcW = dot (eqKernel (bcSlots u3' bcW)) weights * bcW.getD 9 0 := hreq
  have hbv : BytecodeAt (claimedBytecodeValue cl) L.bytecode
      (point.take L.logBytecode ++ bcSlots u3' bcW) val :=
    bytecodeAt_claimed' _ _ _ _ ⟨by rw [hsl]; exact hcl.1, hcl.2⟩
  have hsh := bcShare_run weights (point.take L.logBytecode) u3' (bcW := bcW) rfl hreq'
  obtain ⟨m0, m1, hm⟩ := list_two lm2
  have hs3 : u3' = s0.absorbAll (xm ++ [mf, bf]) dsObserve := by
    rw [hu3, hm]; rfl
  have hfw := vt_busRest_run (claimedBytecodeValue cl) L weights beta point values xm lm2 mf bf
    sh val (bcSlots u3' bcW) bcW s0 _ (hsh.of_eq hs3 rfl rfl rfl) hbv
  obtain ⟨ea1, et1, eg1, ex5⟩ := RunsG.det rA0 (RunsTo.toG hfw) hc (r1 := xB) (r2 := xA5 ++ xB)
    (by rw [hA1, hA2, hA3, hA4, hS1, hS2, hS3, hS4, hA5, hbcW]; simp)
  have hx5 : xA5 = [] := by simpa using ex5
  subst ea1 et1 eg1 hx5
  have cB := runsG_carries rA0 hc
  -- the table phase
  obtain ⟨a2, xC, xD, t2, g2, hxB, rT, kT⟩ := RunsG.unbind kA cB
  unfold tablePhaseClaims at rT
  dsimp only at rT
  obtain ⟨u0, ys0, ys1, w0, h0, hy0, p0, p0k⟩ := RunsG.unbind rT cB
  obtain ⟨nc, rfl, -, rfl, rfl⟩ := runsG_grind_inv (bits := vtXiBits) vtXiBits_ne p0
  have cG := RunsG.carries p0 cB
  obtain ⟨xi, ys2, ys3, w1, h1, hy1, p1, p1k⟩ := RunsG.unbind p0k cG
  obtain ⟨-, rfl, rfl, ey2⟩ := RunsG.det (runsG_sampleG _ _) p1 cG (r1 := ys2 ++ ys3) (r2 := ys3)
    (by simp)
  have ey2' : ys2 = [] := by simpa using ey2
  subst ey2'
  have cS := RunsG.carries p1 cG
  obtain ⟨tc, zs1, zs2, w2, h2, hz, p2, p2k⟩ := RunsG.unbind p1k cS
  obtain ⟨-, rfl, rfl, rfl⟩ := RunsG.ret_inv p2k (RunsG.carries p2 cS)
  unfold tableSumcheckClaims at p2
  dsimp only at p2
  obtain ⟨⟨ch, cl'⟩, v1s, v2s, w3, h3, hv, m1, m2⟩ := RunsG.unbind p2 cS
  rw [hhL] at m1
  obtain ⟨l3, -⟩ := runsG_total m1 cS (k := 3 * (tableHeightsOf rows).foldl max 0) fun ys hy ↦
    ⟨_, _, zc_run _ _ hy⟩
  obtain ⟨-, rfl, rfl⟩ := runsG_on m1 (zc_run _ _ l3) cS
  have cZ := runsG_carries m1 cS
  dsimp only at m2
  obtain ⟨⟨fin, cls⟩, x1, x2, w4, h4, hx, n1, n2⟩ := RunsG.unbind m2 cZ
  have hf : (vtBus L weights beta point values xm mf bf sh (bcSlots u3' bcW) val).forms.length = 6 := by
    rw [← hL]
    exact (vt_forms3_shape bc lm hr weights beta point xm mf bf sh (values.getD 0 0)
      (values.getD 1 0) (values.getD 2 0)).1
  have h6 : L.tableLogHeights.length = 6 := by rw [hhL]; exact vt_tableHeightsOf_length hr
  obtain ⟨l219, -⟩ := runsG_total n1 cZ (k := 219) fun ys hy ↦ tableTerms_any _ _ _ _ _ _
    (by rw [h6]) (by rw [hf]) (by rw [LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, h6])
    _ ys hy
  obtain ⟨-, -, eg4⟩ := runsG_on n1 (tableTerms_any _ _ _ _ _ _
    (by rw [h6]) (by rw [hf]) (by rw [LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, h6])
    _ x1 l219).choose_spec.choose_spec cZ
  subst eg4
  have cT := runsG_carries n1 cZ
  obtain ⟨u7, y1s, y2s, w5, h5, hy', o1, o2⟩ := RunsG.unbind n2 cT
  obtain ⟨-, rfl, rfl, rfl⟩ := runsG_require_inv' o1 cT
  obtain ⟨-, rfl, rfl, rfl⟩ := RunsG.ret_inv o2 cT
  -- the public input
  obtain ⟨pc, p1s, p2s, w6, h6', hp, o3, o4⟩ := RunsG.unbind kT (RunsG.carries rT cB)
  obtain ⟨-, rfl, rfl, ep⟩ := RunsG.det o3 (RunsTo.toG (vt_publicInputPhase_run L pi _))
    (RunsG.carries rT cB) (r1 := p2s) (r2 := p1s ++ p2s) (by simp)
  have ep' : p1s = [] := by simpa using ep
  subst ep'
  obtain ⟨-, rfl, -, rfl⟩ := RunsG.ret_inv o4
    (RunsTo.carries (vt_publicInputPhase_run L pi _) (RunsG.carries rT cB))
  refine ⟨xm ++ [mf, bf], bcW, nc, v1s, x1, ?_, by simp [lm2], rfl, l3, l219, rfl, ?_⟩
  · rw [hxs, hA1, hA2, hA3, hA4, hS1, hS2, hS3, hS4, hA5, hxB, hy0, hy1, hz, hv, hx, hy', hp, hbcW]
    simp
  · rw [← hs3]
    exact hbv

end
end LeanVM.Guest.B1.Tables

/-!
# `verify_tables`' honest data

`rowsT_fst`, `rowsT_length`: the table loop's six rows. On an honest child (`ChildSegs`, the
guest's bytecode of `2^23` words), `S.H` cuts the tables' segment's words in its phases and fills
the tables' rows from the words they send (`vtFillRows`):

* `H_run`: `S.H` is `Ok`, the tables' words are its words (four, ten, the nonce, `3 n`, `219`),
  and the segment ends with nothing waiting;
* `H_spec`: the bus result and the claims are the honest ones (`vt_spec`), and the segment ends on
  `S.H.s3.squeeze.2`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace VtHonest

theorem busH_forms_length {H : VtHonest} (hr : H.rows.length = 6) : H.busH.forms.length = 6 :=
  (vt_forms3_shape H.bc H.lm hr H.weights H.beta H.point (H.xs4.take 2) (H.xs4.getD 2 0)
    (H.xs4.getD 3 0) H.share (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1

theorem rowsT_fst (H : VtHonest) (hr : H.rows.length = 6) : H.rowsT.map (·.1) = tables := by
  have hh : H.L.tableLogHeights.length = 6 := vt_tableHeightsOf_length hr
  simp only [VtHonest.rowsT, vtRows]
  refine List.map_fst_zip ?_
  simp only [List.length_zip, hh, busH_forms_length hr,
    LeanVM.Protocol.EndToEnd.Complete.length_tableWeights]
  decide

theorem rowsT_length (H : VtHonest) (hr : H.rows.length = 6) : H.rowsT.length = 6 := by
  have := congrArg List.length (rowsT_fst H hr)
  rw [List.length_map] at this
  rw [this]; rfl

end VtHonest

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- The table sumcheck's rounds: the tables' largest log-height. -/
def nT : ℕ := (Tables.tableHeightsOf S.rowsN).foldl max 0

/-- `verify_tables`' honest data but the tables' rows: the segment's words cut in its phases. -/
noncomputable def H0 : Tables.VtHonest where
  bc := bytecode
  lm := S.logMem
  pi := Node.statementDigest iv c.statement
  weights := S.wb.1
  point := S.rG.2.1
  values := S.rG.2.2
  beta := S.wb.2
  rows := S.rowsN
  S := S.s4.state
  ev := claimedBytecodeValue c.freshClaim
  xs4 := S.xsT.take 4
  bcW := (S.xsT.drop 4).take 10
  nc := (S.xsT.drop 14).headD 0
  xsR := (S.xsT.drop 15).take (3 * S.nT)
  evsT := []
  bus := S.bus
  claims := S.claims
  S' := S.s5.state

/-- **`verify_tables`' honest data**: the tables' rows are the words they send, `KECCAK`'s row
index put back. -/
noncomputable def H : Tables.VtHonest :=
  { S.H0 with
    evsT := Tables.vtFillRows (indexMle (S.H0.pts.reverse.take ((Tables.tableHeightsOf S.rowsN).getD 5 0)))
      (S.xsT.drop (15 + 3 * S.nT)) }

/-- **`verify_tables`' honest data is accepted**: `S.H` is `Ok`, the tables' words are its words,
and the segment ends with nothing waiting. -/
theorem H_run (hbl : bytecode.length = 2 ^ 23) :
    S.H.Ok ∧ S.xsT = S.H.words ∧ S.s5 = ⟨S.H.S', []⟩ ∧ S.xsT.length = 15 + 3 * S.nT + 219 := by
  obtain ⟨-, h4, -, -⟩ := S.gkr_inv hbl
  have hrun : RunsTo (Tables.tablesSeg (claimedBytecodeValue c.freshClaim)
      (Tables.layoutOf bytecode S.logMem S.rowsN) (Node.statementDigest iv c.statement) S.wb.1
      S.wb.2 S.rG.2.1 S.rG.2.2) ⟨S.s4.state, []⟩ S.xsT (S.bus, S.claims) S.s5 := by
    rw [← h4, ← S.hlayout]; exact S.runT
  obtain ⟨x4, bcW, nc, xR, evs, hxs, l4, l10, lR, l219, hpend, hbv⟩ := Tables.vt_inv S.hrowsL hrun
  have lR' : xR.length = 3 * S.nT := lR
  have hA : S.xsT = x4 ++ (bcW ++ (nc :: (xR ++ evs))) := by rw [hxs]; simp
  have hB : S.xsT = (x4 ++ bcW) ++ (nc :: (xR ++ evs)) := by rw [hxs]; simp
  have hC : S.xsT = (x4 ++ bcW ++ [nc]) ++ (xR ++ evs) := by rw [hxs]; simp
  have hD : S.xsT = (x4 ++ bcW ++ [nc] ++ xR) ++ evs := by rw [hxs]
  have e4 : S.H.xs4 = x4 := by
    show S.xsT.take 4 = x4
    rw [hA, List.take_left' l4]
  have e10 : S.H.bcW = bcW := by
    show (S.xsT.drop 4).take 10 = bcW
    rw [hA, List.drop_left' l4, List.take_left' l10]
  have enc : S.H.nc = nc := by
    show (S.xsT.drop 14).headD 0 = nc
    rw [hB, List.drop_left' (by rw [List.length_append, l4, l10])]; rfl
  have eR : S.H.xsR = xR := by
    show (S.xsT.drop 15).take (3 * S.nT) = xR
    rw [hC, List.drop_left' (by simp [l4, l10]), List.take_left' lR']
  have eE : S.xsT.drop (15 + 3 * S.nT) = evs := by
    rw [hD, List.drop_left' (by simp only [List.length_append, List.length_singleton, l4, l10, lR'])]
  have hr6 : S.H.rows.length = 6 := S.hrowsL
  have hh : (Tables.tableHeightsOf S.rowsN).length = 6 := Tables.vt_tableHeightsOf_length S.hrowsL
  have hfm : S.H.busH.forms.length = 6 := Tables.VtHonest.busH_forms_length hr6
  obtain ⟨hsent, hok, hl6⟩ := Tables.vt_fill S.H.pts.reverse (Tables.tableHeightsOf S.rowsN)
    S.H.busH.forms (tableWeights (Tables.tableHeightsOf S.rowsN) S.H.point S.H.pts.reverse)
    (by omega) (by omega)
    (by rw [LeanVM.Protocol.EndToEnd.Complete.length_tableWeights]; omega) evs l219
  have hev : S.H.evsT = Tables.vtFillRows (indexMle (S.H.pts.reverse.take
      ((Tables.tableHeightsOf S.rowsN).getD 5 0))) evs := by
    show Tables.vtFillRows _ (S.xsT.drop (15 + 3 * S.nT)) = _
    rw [eE]; rfl
  have hrowsT : S.H.rowsT = List.zip tables (List.zip (Tables.tableHeightsOf S.rowsN)
      (List.zip S.H.busH.forms (tableWeights (Tables.tableHeightsOf S.rowsN) S.H.point
        S.H.pts.reverse))) := rfl
  have hsW : S.H.sentW = evs := by
    show (List.zip S.H.rowsT S.H.evsT).flatMap LeanVM.Protocol.EndToEnd.Complete.sentOf = evs
    rw [hrowsT, hev]; exact hsent
  have hcur : S.xsT = S.H.words := by
    show S.xsT = S.H.xs4 ++ S.H.bcW ++ [S.H.nc] ++ S.H.xsR ++ S.H.sentW
    rw [e4, e10, enc, eR, hsW]
    exact hxs
  have h5 : S.s5 = ⟨S.H.S', []⟩ := fs_eta hpend
  refine ⟨⟨?_, by rw [e4, l4], by rw [e10, l10], by rw [eR, lR']; rfl, ?_, ?_, ?_⟩, hcur, h5, ?_⟩
  · show RunsTo _ ⟨S.s4.state, []⟩ S.H.words _ ⟨S.H.S', []⟩
    rw [← h5, ← hcur]
    exact hrun
  · rw [hev, hl6, Tables.VtHonest.rowsT_length S.H hr6]
  · intro p hp
    rw [hrowsT, hev] at hp
    exact hok p hp
  · show Tables.BytecodeAt _ _ (_ ++ Tables.bcSlots (S.H.s0.absorbAll S.H.xs4 dsObserve) S.H.bcW)
      (S.H.bcW.getD 9 0)
    rw [e4, e10]
    exact hbv
  · rw [hxs]
    simp only [List.length_append, l4, l10, lR', l219, List.length_singleton]

/-- **The tables' segment is the honest one**: its bus result and claims (`vt_spec`), and it
ends on `S.H.s3.squeeze.2`. -/
theorem H_spec (hbl : bytecode.length = 2 ^ 23) :
    S.bus = S.H.busH ∧ S.claims = S.H.busH.claims ++ S.H.terms.2 ++ S.H.pclaims ∧
      S.s5 = ⟨S.H.s3.squeeze.2.state, []⟩ := by
  obtain ⟨h, -, h5, -⟩ := S.H_run hbl
  obtain ⟨-, -, -, hb, hc, hS⟩ := Tables.vt_spec h
  exact ⟨hb, hc, h5.trans (by rw [hS])⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
