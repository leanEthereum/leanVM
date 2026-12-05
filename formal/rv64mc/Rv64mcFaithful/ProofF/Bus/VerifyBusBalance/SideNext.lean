/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideNext

  **Part B37's Model step and its local state** (wave B2): side `k` done in the Model (`sidesTo (k + 1)`, its total
  `tot`) and not failing (`sides_ok` through `k`), from `Sum`'s Model facts; the state `Tl` of labels 3340 to 3394,
  after `E::sum`, with what part B37 keeps of `Sum`, the totals so far and the blocks left to free.

  ## Main definitions

  * `sideTot`: side `k`'s total, as `sideRust` returns it
  * `Tl`: the state of labels 3340 to 3394

  ## Main results

  * `side_next`: `SidesModel (k + 1)` and `sides_ok` through `k`, from `Sum`'s
  * `eSum_limbs`: `E::sum`'s limbs are the fold's
  * `Vx.tl_keep`: `Tl` across a step's writes and frame stores off `Wk`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideAcc
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailG

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.ProofF.Bytecode.Evaluate (EvaluateFail)

/-- **Side `k`'s total**: `tree_values[k] + known + (Σ selectors + 1) + pr`, as `sideRust` returns it. -/
def sideTot (tv : List E) (k : Nat) (S : SideVals) (pr : E) : E :=
  tv.getD k 0 + S.known + ((S.fsel ++ S.tsel).foldl (· + ·) 0 + 1) + pr

theorem mapM_some_ne {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ x ∈ xs, f x ≠ none
  | [], _, _, x, hx, _ => by simp at hx
  | a :: xs, ys, h, x, hx, hn => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys', h', -⟩ := Option.bind_eq_some_iff.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [hn] at hy; cases hy
    · exact mapM_some_ne f h' x hx hn

/-- **Side `k` done and not failing**: `sidesTo (k + 1)` adds the side's forms and total, and no side through `k`
fails (its head by `sideVals`, its blocks by `blocks_ok`, `tree_values[k]` by `k < |tree_values|`). -/
theorem side_next {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {fn : List (List Form)}
    {pr : E} (hm : BlocksModel l bc t B tb fp0 fp1 k fs ts S (min S.tsel.length (sideBlocks l k).length) fn pr)
    (hsok : ∀ s ∈ List.range k, ¬ ∃ f ts',
      sidesTo l B.mid.pt B.mid.tv B.mid.w B.mid.b fp0 fp1 s = some (f, ts') ∧
        sideFail l.tables B.mid.pt B.mid.tv f s (sideArgs l B.mid.w B.mid.b fp0 fp1 s).1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.2.2)
    (hbok : ∀ b' ∈ (sideBlocks l k).take (min S.tsel.length (sideBlocks l k).length),
      ¬ (fs.length ≤ b'.owner ∨ (fs.getD b'.owner []).length ≤ k ∨
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1.length < b'.coordinates.length ∨ l.tables.length ≤ b'.owner ∨
      B.mid.pt.length < b'.logRows ∨ FormFail (Model.blockFormRust b' (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b'.owner default).padding))
    (htv : k < B.mid.tv.length) :
    SidesModel l bc t B tb fp0 fp1 (k + 1) fn (ts ++ [sideTot B.mid.tv k S pr]) ∧
      ∀ s ∈ List.range (k + 1), ¬ ∃ f ts',
        sidesTo l B.mid.pt B.mid.tv B.mid.w B.mid.b fp0 fp1 s = some (f, ts') ∧
          sideFail l.tables B.mid.pt B.mid.tv f s (sideArgs l B.mid.w B.mid.b fp0 fp1 s).1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.1
          (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 s).2.2.2.2 := by
  obtain ⟨⟨hc, h0, h1, hs⟩, -, -, -⟩ := id hm
  have hv : sideVals B.mid.pt (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.1 (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 = some S := hm.2.2.1
  have hb : blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideArgs l B.mid.w B.mid.b fp0 fp1 k).1 fs
      (min S.tsel.length (sideBlocks l k).length) = (fn, pr) := hm.2.2.2
  rw [sideArgs_blocks] at hb
  refine ⟨⟨hc, h0, h1, sidesTo_succ hs hv hb⟩, fun s hs' => ?_⟩
  rcases (by rw [List.mem_range] at hs'; omega : s < k ∨ s = k) with hlt | rfl
  · exact hsok s (List.mem_range.2 hlt)
  rintro ⟨f, ts', hf, hfail⟩
  rw [hs] at hf
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hf)
  rw [sideFail_iff] at hfail
  unfold sideVals at hv
  obtain ⟨fsel, e1, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨tsel, e2, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨known, e3, hv⟩ := Option.bind_eq_some_iff.1 hv
  simp only [Option.pure_def, Option.some.injEq] at hv
  subst hv
  rcases hfail with (⟨p, hp, hn⟩ | ⟨p, hp, hn⟩ | ⟨fsel', e1', hn⟩) | ⟨b', hb1, hbf⟩ | htl
  · exact mapM_some_ne _ e1 p hp hn
  · exact mapM_some_ne _ e2 p hp hn
  · rw [e1] at e1'
    cases e1'
    rw [e3] at hn
    cases hn
  · refine hbok b' ?_ hbf
    rw [sideArgs_blocks, ← mapM_len _ e2, List.take_eq_take_min] at hb1
    exact hb1
  · omega

/-- **`E::sum`'s limbs**: the fold of the limbs is the limbs of the fold. -/
theorem eSum_limbs (xs : List E) : Model.eSum (xs.map Model.limbs) = Model.limbs (xs.foldl (· + ·) 0) := by
  unfold Model.eSum
  suffices H : ∀ (a : E) (ys : List E), (ys.map Model.limbs).foldl Model.eAdd (Model.limbs a) =
      Model.limbs (ys.foldl (· + ·) a) by
    rw [← Model.limbs_zero]; exact H 0 xs
  intro a ys
  induction ys generalizing a with
  | nil => rfl
  | cons y ys ih => simp only [List.map_cons, List.foldl_cons, Model.eAdd_eq, ih]

variable (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
  (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState)

/-- **`Tl`, labels 3340 to 3394**: side `k`'s selectors summed and freed, its total `sideTot` still to push or
pushed (the totals `ts'` owning `bt'`), the blocks `own` still to free (record `k`'s buffer at `sp + 0xd8`,
`sp + 0xe0` and the shifted fingerprints at `sp + 0xd0`, `sp + 0x508`), with what part B37 keeps of `Sum`: the frame,
the side loop's head, `known + pr`, the records from `k + 1`, the layouts, `Rest`, the forms, the transcript, and the
Model through side `k`. -/
structure Tl (bc : Model.BytecodeRust) (bL wb bp bm bk bb : List Hole) (bfs : List (List Hole)) (bfm : List Hole)
    (V : Bcv) (tb : Model.TState) (fp0 fp1 : List E) (k : Nat) (fn : List (List Form)) (ts' : List E)
    (bt' own : List Hole) (spent : Nat) (S : SideVals) (pr : E) (tsN : List E) : Prop where
  fr : Fr env live0 R0 m0 regs m
  sd : SideHd env R0 m0 regs m l
  side : regs .x24 = BitVec.ofNat 64 k
  acc : (m.getMem (spOf R0 + 0x108#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs (S.known + pr)
  k16 : m.getMem (spOf R0 + 0x170#64) = BitVec.ofNat 64 (16 * k)
  fp : m.getMem (spOf R0 + 0xd8#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) ∧
    m.getMem (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k))
  records : RecordsAt env l R0 m0 m V.mid.w V.mid.b fp0 fp1 (k + 1) bfs
  layouts : LayoutsAt l (spOf R0) m bL
  rest : Rest l R0 live m wb bp bm bk bb V
  forms : FormsAt l R0 live m fn (fcAt l (k + 1)).2 bfm
  totals : TotalsAt R0 m ts' bt'
  heap : HeapAt env live0 τ0 live m (sideOwn bL wb bp bm bk bb bfs bfm bt' R0 m ++ own) spent
  transcript : TranscriptAtH env m (R0 .x12) tb bs
  model : SidesModel l bc t V tb fp0 fp1 (k + 1) fn (tsN ++ [sideTot V.mid.tv k S pr]) ∧ k < 3 ∧ tsN.length = k
  early : ¬ (V.mid.pt.length < l.logMemory ∨ V.mid.pt.length < l.logBytecode ∨ V.mid.mem.length < 2 ∨
    (tb.checked = true ∧ EvaluateFail bc (V.bpoint l)))
  sides_ok : ∀ s ∈ List.range (k + 1), ¬ ∃ f ts',
    sidesTo l V.mid.pt V.mid.tv V.mid.w V.mid.b fp0 fp1 s = some (f, ts') ∧
      sideFail l.tables V.mid.pt V.mid.tv f s (sideArgs l V.mid.w V.mid.b fp0 fp1 s).1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.1 (sideArgs l V.mid.w V.mid.b fp0 fp1 s).2.2.2.2

variable {env l t bs live0 R0 m0 τ0 live regs m}

theorem stepW_sub {lv lv' : List Hole} {sp y : Word} (h : ∀ b ∈ lv', b ∈ lv) (hs : StepW env lv sp y) :
    StepW env lv' sp y := by
  rcases hs with h1 | h1 | h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hn, hm⟩ => h3 ⟨b, h b hb, hn, hm⟩⟩))
variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bc : Model.BytecodeRust} {bl bbs : List Hole}

/-- **`Tl` across a run** whose writes are a step's over `lv` (holding the kept blocks and the entry's) and frame
words of `wr ⊆ Wk`, given the new totals and heap. -/
theorem Vx.tl_keep (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts' : List E} {bt' own : List Hole} {spent : Nat}
    {S : SideVals} {pr : E} {tsN : List E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts' bt' own spent S
      pr tsN)
    {lv : List Hole} (hlv : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm bt' R0 m, x ∈ lv) (h0 : ∀ x ∈ live0, x ∈ lv)
    (hsub : ∀ x ∈ lv, x ∈ live) {wr : Nat → Prop} (hw : ∀ c, wr c → Wk c)
    {M' : MachineState} (hf : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 wr x) m M')
    {live' : List Hole} (hlv' : ∀ x ∈ lv, x ∈ live') {regs' : Reg → Word} {ts'' : List E} {bt'' own' : List Hole}
    {spent' : Nat} (hT : TotalsAt R0 M' ts'' bt'')
    (hH : HeapAt env live0 τ0 live' M' (sideOwn bL wb bp bm bk bb bfs bfm bt'' R0 M' ++ own') spent')
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) (h108 : ¬ wr 0x108) (h100 : ¬ wr 0x100) :
    Tl env l t bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts'' bt'' own' spent' S
      pr tsN := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.heap.budget
  have ag : Agr R0 lv wr m M' := Vx.blk_agr V hA hsub (Nat.le_refl _) hf
  have w : ∀ c, c < 0x5d0 → ¬ Wk c → M'.getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 => agr_wk ag hw h1 h2
  have hP := sideOwn_parts (bL := bL) (wb := wb) (bp := bp) (bm := bm) (bk := bk) (bb := bb) (bfs := bfs) (bfm := bfm)
    (bt := bt') (R0 := R0) (m := m)
  have hmod := h.model.1
  have hk3 := h.model.2.1
  have hW : ∀ x, (StepW env lv (spOf R0) x ∨ FSb R0 wr x) → StepW env lv (spOf R0) x ∨
      ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) := fun x hx => by
    rcases hx with hx | ⟨c, -, hc, he⟩
    · exact .inl hx
    · exact .inr ⟨by omega, by omega⟩
  have fr' := V.fr_keep h.fr hf (fun x hx => (hW x hx).imp_right .inl) h0 (Nat.le_refl _) r2
  have hst := V.static fr'.frame
  have hR := h.rest.keep hA (by rw [(chkd_lens hmod.1).1]) (by rw [(chkd_lens hmod.1).2.1]) ag
    (fun c hc hwc => by have := hw c hwc; unfold Wk at this; simp [restOffs] at hc; omega)
    (fun b hb => hlv b (hP.1 b hb))
  have hsh := shp_caps (shp_sidesTo hmod.2.2.2).1 (shp_fcAt l (k + 1)).2
  have r8 : M'.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) =
      m.getMem (spOf R0 + BitVec.ofNat 64 (0x3d0 + 80 * k) + 8#64) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ofNat_add2]; exact w _ (by omega) (by unfold Wk; omega)
  have hF := forms_keep2 h.forms ag hw (fun x hx => hlv x (hP.2.2.2.1 x hx)) hsh.1 hsh.2
  refine ⟨fr', sd_keep h.sd ag hw r26 r27, r24.trans h.side, ?_, (w 0x170 (by decide) (by decide)).trans h.k16,
    ⟨?_, ?_⟩,
    recs_keep3 h.records ag hw (fun x hx => hlv x (hP.2.2.1 x hx)) (rest_mono hR.1 hlv') hst,
    Vx.layouts_keep2 V h.layouts ag hw (fun x hx => hlv x (hP.2.1 x hx)), rest_mono hR.1 hlv',
    ⟨⟨hF.forms.1, fun x hx => hlv' x (hF.forms.2.1 x hx), hF.forms.2.2⟩, hF.caps⟩, hT, hH,
    Vx.tr_keep' V h.transcript h.fr.proof hA hf (fun x hx => (hW x hx).imp_left fun hs' =>
      stepW_sub h0 hs') (fun x hx => hsub x (h0 x hx)) (Nat.le_refl _), h.model, h.early, h.sides_ok⟩
  · rw [ag.word (by decide) h108, ag.word (by decide) h100]; exact h.acc
  · rw [w 0xd8 (by decide) (by decide), r8]; exact h.fp.1
  · rw [w 0xe0 (by decide) (by decide), w _ (by omega) (by unfold Wk; omega)]; exact h.fp.2

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
