/-
  LeanVM.Guest.B1.VerifySub.H.Vt

  `verify_tables`' honest data on an honest child (`ChildSegs.H`): the specification accepts it
  (`VtHonest.Ok`), and the tables' segment ends where the honest run does.

  An accepting run of `tablesSeg` on a claimed evaluator, read back: the words it reads, phase by
  phase, the claim at the bytecode's point and value, and the sponge it ends on.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.B1.VerifySub.H.VtH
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
waiting, over the layout of six row counts, reads five framework words, the bytecode's value, the
table sumcheck's `3 n` and the tables' evaluations; the claim is the slot point's bytecode point
and the value (`BytecodeAt`), and the run ends on a squeeze, nothing waiting.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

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
    a = b ∧ t.Sim u ∧ g = none := by
  obtain ⟨e1, e2, e3, -⟩ := RunsG.det h (RunsTo.toG h') hc (r1 := []) (r2 := []) rfl
  exact ⟨e1, e2, e3⟩

theorem runsG_readE_inv {s t : Fs} {g : Option E} {xs : List E} {a : E}
    (h : RunsG VerifierProgram.readScalar s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = [a] ∧ t.Sim (s.absorb a dsObserve) ∧ g = none := by
  obtain ⟨hl, -⟩ := runsG_total h hc (k := 1) fun ys hy ↦ by
    match ys, hy with
    | [y], _ => exact ⟨y, _, runsTo_readE s y⟩
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hl
  obtain ⟨rfl, et, rfl⟩ := runsG_on h (runsTo_readE s y) hc
  exact ⟨rfl, et, rfl⟩

theorem runsG_readN_inv {n : ℕ} {s t : Fs} {g : Option E} {xs a : List E}
    (h : RunsG (VerifierProgram.readScalars n) s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = a ∧ a.length = n ∧ t.Sim (s.absorbAll a dsObserve) ∧ g = none := by
  obtain ⟨hl, -⟩ := runsG_total h hc (k := n) fun ys hy ↦ ⟨ys, _, hy ▸ runsTo_readN s ys⟩
  have hr := runsTo_readN s xs
  rw [hl] at hr
  obtain ⟨rfl, et, rfl⟩ := runsG_on h hr hc
  exact ⟨rfl, hl, et, rfl⟩

theorem runsG_require_inv' {c : Prop} [Decidable c] {s t : Fs} {g : Option E} {xs : List E}
    {u : Unit} (h : RunsG (VerifierProgram.require c) s none xs u t g) (hc : ∃ sp, s.Carries sp) :
    c ∧ xs = [] ∧ t.Sim s ∧ g = none := by
  have hr := RunsG.require_inv h hc
  obtain ⟨-, et, eg, ex⟩ := RunsG.det h (RunsTo.toG (tb_runsTo_require hr s)) hc (r1 := [])
    (r2 := xs) (by simp)
  exact ⟨hr, by simpa using ex.symm, et, eg⟩

theorem runsG_sample_inv {s t : Fs} {g : Option E} {xs : List E} {a : E}
    (h : RunsG VerifierProgram.sampleChallenge s none xs a t g) (hc : ∃ sp, s.Carries sp) :
    xs = [] ∧ a = s.squeeze.1 ∧ t.Sim s.squeeze.2 ∧ g = none := by
  obtain ⟨ea, et, eg, ex⟩ := RunsG.det h (RunsTo.toG (runsTo_sampleE s)) hc (r1 := [])
    (r2 := xs) (by simp)
  exact ⟨by simpa using ex.symm, ea, et, eg⟩

/-! ## The table loop on every evaluations' words -/

/-- The evaluations' count: every table's width. -/
abbrev vtNW : ℕ := (tables.map (·.width)).sum

/-- **Words cut at the rows' tables' widths**: each piece its table's width, all of them the words. -/
theorem zip_chunks {α : Type} : ∀ (rows : List (Table × α)) (ys : List E),
    ys.length = (rows.map (·.1.width)).sum →
    (∀ p ∈ List.zip rows (chunks (rows.map (·.1.width)) ys), p.2.length = p.1.1.width) ∧
      (List.zip rows (chunks (rows.map (·.1.width)) ys)).flatMap (·.2) = ys ∧
      (List.zip rows (chunks (rows.map (·.1.width)) ys)).map (·.1) = rows
  | [], ys, h => by
    rw [List.map_nil, List.sum_nil, List.length_eq_zero_iff] at h
    subst h; simp [chunks]
  | r :: rows, ys, h => by
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨ih1, ih2, ih3⟩ := zip_chunks rows (ys.drop r.1.width) (by rw [List.length_drop]; omega)
    refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
    · simp only [List.map_cons, chunks, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · show (ys.take r.1.width).length = r.1.width
        rw [List.length_take]; omega
      · exact ih1 p hp
    · simp only [List.map_cons, chunks, List.zip_cons_cons, List.flatMap_cons, ih2, List.take_append_drop]
    · simp only [List.map_cons, chunks, List.zip_cons_cons, ih3]

/-- **The table loop runs on every evaluations' words.** -/
theorem tableTerms_any (fp point : List E) (hs : List ℕ) (fs : List (List Form)) (ws : List E)
    (h1 : 6 ≤ hs.length) (h2 : 6 ≤ fs.length) (h3 : 6 ≤ ws.length) (u : Fs) (ys : List E)
    (hy : ys.length = vtNW) :
    ∃ (b : E × List ColumnClaim) (v : Fs),
      RunsTo (tableTermsClaims fp point (List.zip tables (List.zip hs (List.zip fs ws))) 0 [])
        u ys b v := by
  have hr : (List.zip tables (List.zip hs (List.zip fs ws))).map (·.1) = tables :=
    List.map_fst_zip (by simp only [List.length_zip]; show 6 ≤ min _ _; omega)
  have hw : (List.zip tables (List.zip hs (List.zip fs ws))).map (·.1.width) = tables.map (·.width) := by
    conv_rhs => rw [← hr, List.map_map]
    rfl
  obtain ⟨hl, hf, hm⟩ := zip_chunks (List.zip tables (List.zip hs (List.zip fs ws))) ys (by rw [hw]; exact hy)
  have h := vt_runsTo_tableTerms fp point _ 0 [] u hl
  rw [hm, hf] at h
  exact ⟨_, _, h⟩

/-! ## `tablesSeg` -/

theorem bytecodeAt_claimed' (bytecode : List K) (cl : BytecodeClaim) (pt : List E) (v : E)
    (h : pt = cl.bytecodePoint ∧ v = cl.bytecodeValue) :
    BytecodeAt (claimedBytecodeValue cl) bytecode pt v := by
  intro s
  simp [claimedBytecodeValue, tbRun, VerifierProgram.require, h, runTyped]
  rfl

/-- **An accepting run of `tablesSeg` on a claimed evaluator, read back.** -/
theorem vt_inv {cl : BytecodeClaim} {bc : List K} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    {pi : Digest256} {slots point values : List E} {beta : E} {S0 : KeccakState} {xs : List E}
    {res : BusResult × List ColumnClaim} {s' : Fs}
    (h : RunsTo (tablesSeg (claimedBytecodeValue cl) (layoutOf bc lm rows) pi slots beta point
      values) ⟨S0, []⟩ xs res s') :
    ∃ (x5 : List E) (bv : E) (xR evs : List E), xs = x5 ++ [bv] ++ xR ++ evs ∧
      x5.length = 5 ∧ xR.length = 3 * (tableHeightsOf rows).foldl max 0 ∧
      evs.length = vtNW ∧ s'.pend = [] ∧
      BytecodeAt (claimedBytecodeValue cl) (layoutOf bc lm rows).bytecode
        (point.take (layoutOf bc lm rows).logBytecode ++ slots) bv := by
  generalize hL : layoutOf bc lm rows = L at h ⊢
  have hhL : L.tableLogHeights = tableHeightsOf rows := by rw [← hL]; rfl
  set s0 : Fs := ⟨S0, []⟩ with hs0
  unfold tablesSeg at h
  obtain ⟨a1, xA, xB, t1, g1, hxs, rA, kA⟩ := RunsG.unbind (RunsTo.toG h) (tcar_self _ _)
  have rA0 := rA
  unfold busRest at rA
  dsimp only at rA
  -- the framework words
  obtain ⟨m, xm, xA1, u1, gu1, hA1, r1, k1⟩ := RunsG.unbind rA (tcar_self _ _)
  obtain ⟨rfl, lm2, e1, rfl⟩ := runsG_readN_inv r1 (tcar_self _ _)
  replace k1 := RunsG.sim k1 e1.symm (Fs.Sim.refl _)
  obtain ⟨mf, xmf, xA2, u2, gu2, hA2, r2, k2⟩ := RunsG.unbind k1 (tcar_self _ _)
  obtain ⟨rfl, e2, rfl⟩ := runsG_readE_inv r2 (tcar_self _ _)
  replace k2 := RunsG.sim k2 e2.symm (Fs.Sim.refl _)
  obtain ⟨bf, xbf, xA3, u3, gu3, hA3, r3, k3⟩ := RunsG.unbind k2 (tcar_self _ _)
  obtain ⟨rfl, e3, rfl⟩ := runsG_readE_inv r3 (tcar_self _ _)
  replace k3 := RunsG.sim k3 e3.symm (Fs.Sim.refl _)
  -- the bytecode's value
  obtain ⟨val, xv, xA4, u4, gu4, hA4, r4, k4⟩ := RunsG.unbind k3 (tcar_self _ _)
  obtain ⟨rfl, e4, rfl⟩ := runsG_readE_inv r4 (tcar_self _ _)
  replace k4 := RunsG.sim k4 e4.symm (Fs.Sim.refl _)
  -- the claimed evaluator
  obtain ⟨u5, xe, xA5, u6, gu6, hA5, r5, k5⟩ := RunsG.unbind k4 (tcar_self _ _)
  unfold claimedBytecodeValue at r5
  obtain ⟨hcl, rfl, -, rfl⟩ := runsG_require_inv' r5 (tcar_self _ _)
  -- the bus, as a whole
  have hbv : BytecodeAt (claimedBytecodeValue cl) L.bytecode (point.take L.logBytecode ++ slots) val :=
    bytecodeAt_claimed' _ _ _ _ hcl
  have hfw := vt_busRest_run (claimedBytecodeValue cl) L slots beta point values xm lm2 mf bf val s0 hbv
  obtain ⟨ea1, -, eg1, ex5⟩ := RunsG.det rA0 (RunsTo.toG hfw) (tcar_self _ _) (r1 := xB) (r2 := xA5 ++ xB)
    (by rw [hA1, hA2, hA3, hA4, hA5]; simp)
  have hx5 : xA5 = [] := by simpa using ex5
  subst hx5 eg1 ea1
  -- the table phase
  obtain ⟨a2, xC, xD, t2, g2, hxB, rT, kT⟩ := RunsG.unbind kA (tcar_self _ _)
  unfold tablePhaseClaims at rT
  dsimp only at rT
  obtain ⟨xi, ys2, ys3, w1, h1, hy1, p1, p1k⟩ := RunsG.unbind rT (tcar_self _ _)
  obtain ⟨rfl, -, f5, rfl⟩ := runsG_sample_inv p1 (tcar_self _ _)
  replace p1k := RunsG.sim p1k f5.symm (Fs.Sim.refl _)
  obtain ⟨tc, zs1, zs2, w2, h2, hz, p2, p2k⟩ := RunsG.unbind p1k (tcar_self _ _)
  obtain ⟨-, -, rfl, rfl⟩ := RunsG.ret_inv p2k (tcar_self _ _)
  unfold tableSumcheckClaims at p2
  dsimp only at p2
  obtain ⟨⟨ch, cl'⟩, v1s, v2s, w3, h3, hv, m1, m2⟩ := RunsG.unbind p2 (tcar_self _ _)
  rw [hhL] at m1
  obtain ⟨l3, -⟩ := runsG_total m1 (tcar_self _ _) (k := 3 * (tableHeightsOf rows).foldl max 0) fun ys hy ↦
    ⟨_, _, zc_run _ _ hy⟩
  obtain ⟨-, -, rfl⟩ := runsG_on m1 (zc_run _ _ l3) (tcar_self _ _)
  dsimp only at m2
  obtain ⟨⟨fin, cls⟩, x1, x2, w4, h4, hx, n1, n2⟩ := RunsG.unbind m2 (tcar_self _ _)
  have hf : (vtBus L (eqKernel slots) beta point values xm mf bf slots val).forms.length = 6 := by
    rw [← hL]
    exact (vt_forms3_shape bc lm hr (eqKernel slots) beta point xm mf bf val (values.getD 0 0)
      (values.getD 1 0) (values.getD 2 0)).1
  have h6 : L.tableLogHeights.length = 6 := by rw [hhL]; exact vt_tableHeightsOf_length hr
  obtain ⟨l219, -⟩ := runsG_total n1 (tcar_self _ _) (k := vtNW) fun ys hy ↦ tableTerms_any _ _ _ _ _
    (by rw [h6]) (by rw [hf]) (by rw [LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, h6])
    _ ys hy
  obtain ⟨-, -, eg4⟩ := runsG_on n1 (tableTerms_any _ _ _ _ _
    (by rw [h6]) (by rw [hf]) (by rw [LeanVM.Protocol.EndToEnd.Complete.length_tableWeights, h6])
    _ x1 l219).choose_spec.choose_spec (tcar_self _ _)
  subst eg4
  obtain ⟨u7, y1s, y2s, w5, h5, hy', o1, o2⟩ := RunsG.unbind n2 (tcar_self _ _)
  obtain ⟨-, rfl, -, rfl⟩ := runsG_require_inv' o1 (tcar_self _ _)
  obtain ⟨-, -, rfl, rfl⟩ := RunsG.ret_inv o2 (tcar_self _ _)
  -- the public input
  obtain ⟨pc, p1s, p2s, w6, h6', hp, o3, o4⟩ := RunsG.unbind kT (tcar_self _ _)
  obtain ⟨-, et8, rfl, ep⟩ := RunsG.det o3 (RunsTo.toG (vt_publicInputPhase_run L pi _))
    (tcar_self _ _) (r1 := p2s) (r2 := p1s ++ p2s) (by simp)
  have ep' : p1s = [] := by simpa using ep
  subst ep'
  obtain ⟨-, et9, -, rfl⟩ := RunsG.ret_inv o4 (tcar_self _ _)
  refine ⟨xm ++ [mf, bf], val, v1s, x1, ?_, by simp [lm2], l3, l219, ?_, hbv⟩
  · rw [hxs, hA1, hA2, hA3, hA4, hA5, hxB, hy1, hz, hv, hx, hy', hp]
    simp
  · rw [et9.2, et8.2]; rfl

end

end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace VtHonest

theorem busH_forms_length {H : VtHonest} (hr : H.rows.length = 6) : H.busH.forms.length = 6 :=
  (vt_forms3_shape H.bc H.lm hr H.weights H.beta H.point (H.xs5.take 3) (H.xs5.getD 3 0)
    (H.xs5.getD 4 0) H.bv (H.values.getD 0 0) (H.values.getD 1 0) (H.values.getD 2 0)).1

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

/-- **An accepting run on the honest data ends on the honest state's capacity**, whatever state it ends on
(`vt_specR`'s last part). -/
theorem cap_of_run (H : VtHonest) {s : KeccakState}
    (hrun : RunsTo (tablesSeg H.ev H.L H.pi H.slots H.beta H.point H.values) H.s0 H.words
      (H.bus, H.claims) ⟨s, []⟩)
    (hx5 : H.xs5.length = 5) (hxR : H.xsR.length = 3 * H.n)
    (hevl : H.evsT.length = H.rowsT.length) (hevw : ∀ p ∈ List.zip H.rowsT H.evsT, p.2.length = p.1.1.width)
    (hbv : BytecodeAt H.ev H.L.bytecode (H.point.take H.L.logBytecode ++ H.slots) H.bv) :
    capOf s = capOf H.s3.squeeze.2.state :=
  (vt_specR (H := { H with S' := s }) ⟨hrun, hx5, hxR, hevl, hevw, hbv⟩).2.2.2

end VtHonest

end
end LeanVM.Guest.B1.Tables

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_tables`' honest data is accepted**, the GKR ending with nothing waiting: `S.H` is `Ok`, the
tables' words are its words, and the segment ends, nothing waiting, on a sponge of `S.H.S'`'s capacity. -/
theorem H_run (h4 : S.s4.pend = []) :
    S.H.Ok ∧ S.xsT = S.H.words ∧ S.s5.Sim ⟨S.H.S', []⟩ ∧ S.xsT.length = 6 + 3 * S.nT + Tables.vtNW := by
  replace h4 : S.s4 = ⟨S.s4.state, []⟩ := by rw [← h4]
  have hrun : RunsTo (Tables.tablesSeg (claimedBytecodeValue c.freshClaim)
      (Tables.layoutOf bytecode S.logMem S.rowsN) (Node.statementDigest iv c.statement) S.wb.1
      S.wb.2 S.rG.2.1 S.rG.2.2) ⟨S.s4.state, []⟩ S.xsT (S.bus, S.claims) S.s5 := by
    rw [← h4, ← S.hlayout]; exact S.runT
  obtain ⟨x5, bv, xR, evs, hxs, l5, lR, lW, hpend, hbv⟩ := Tables.vt_inv S.hrowsL hrun
  have lR' : xR.length = 3 * S.nT := lR
  have hA : S.xsT = x5 ++ ([bv] ++ (xR ++ evs)) := by rw [hxs]; simp
  have hC : S.xsT = (x5 ++ [bv]) ++ (xR ++ evs) := by rw [hxs]; simp
  have hD : S.xsT = (x5 ++ [bv] ++ xR) ++ evs := by rw [hxs]
  have e5 : S.H.xs5 = x5 := by
    show S.xsT.take 5 = x5
    rw [hA, List.take_left' l5]
  have ev : S.H.bv = bv := by
    show S.xsT.getD 5 0 = bv
    rw [hA, List.getD_append_right _ _ _ _ (by omega), l5]
    rfl
  have eR : S.H.xsR = xR := by
    show (S.xsT.drop 6).take (3 * S.nT) = xR
    rw [hC, List.drop_left' (by simp [l5]), List.take_left' lR']
  have eE : S.xsT.drop (6 + 3 * S.nT) = evs := by
    rw [hD, List.drop_left' (by simp only [List.length_append, List.length_singleton, l5, lR'])]
  have hr6 : S.H.rows.length = 6 := S.hrowsL
  have hwid : S.H.rowsT.map (·.1.width) = tables.map (·.width) := by
    rw [← Tables.VtHonest.rowsT_fst S.H hr6, List.map_map]; rfl
  have hev : S.H.evsT = Tables.chunks (S.H.rowsT.map (·.1.width)) evs := by
    show Tables.chunks _ (S.xsT.drop (6 + 3 * S.nT)) = _
    rw [eE, hwid]
  obtain ⟨hw, hf, -⟩ := Tables.zip_chunks S.H.rowsT evs (by rw [hwid]; exact lW)
  have hsW : S.H.sentW = evs := by
    show (List.zip S.H.rowsT S.H.evsT).flatMap (·.2) = evs
    rw [hev]; exact hf
  have hcur : S.xsT = S.H.words := by
    show S.xsT = S.H.xs5 ++ [S.H.bv] ++ S.H.xsR ++ S.H.sentW
    rw [e5, ev, eR, hsW]
    exact hxs
  have hevl : S.H.evsT.length = S.H.rowsT.length := by
    rw [hev, Tables.chunks_length, List.length_map]
  have hevw : ∀ p ∈ List.zip S.H.rowsT S.H.evsT, p.2.length = p.1.1.width := by
    rw [hev]; exact hw
  have hbv' : Tables.BytecodeAt S.H.ev S.H.L.bytecode (S.H.point.take S.H.L.logBytecode ++ S.H.slots) S.H.bv := by
    rw [ev]
    exact hbv
  have hrunH : RunsTo (Tables.tablesSeg S.H.ev S.H.L S.H.pi S.H.slots S.H.beta S.H.point S.H.values) S.H.s0
      S.H.words (S.H.bus, S.H.claims) S.s5 := by
    rw [← hcur]; exact hrun
  have hx5 : S.H.xs5.length = 5 := by rw [e5, l5]
  have hxR : S.H.xsR.length = 3 * S.H.n := by rw [eR, lR']; rfl
  have hrun5 := hrunH
  rw [show S.s5 = ⟨S.s5.state, []⟩ by rw [← hpend]] at hrun5
  have hcap := Tables.VtHonest.cap_of_run S.H hrun5 hx5 hxR hevl hevw hbv'
  have hsim : S.s5.Sim ⟨S.H.S', []⟩ := ⟨by rw [S.H_S']; exact hcap, hpend⟩
  refine ⟨⟨RunsTo.congr_end hrunH hsim.1 hsim.2, hx5, hxR, hevl, hevw, hbv', S.H_S'⟩, hcur, hsim, ?_⟩
  rw [hxs]
  simp only [List.length_append, List.length_singleton, l5, lR', lW]

/-- **The tables' segment is the honest one**: its bus result and claims (`vt_spec`). -/
theorem H_spec (h4 : S.s4.pend = []) :
    S.bus = S.H.busH ∧ S.claims = S.H.busH.claims ++ S.H.terms.2 ++ S.H.pclaims := by
  obtain ⟨h, -, -, -⟩ := S.H_run h4
  obtain ⟨-, hb, hc, -⟩ := Tables.vt_spec h
  exact ⟨hb, hc⟩

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
