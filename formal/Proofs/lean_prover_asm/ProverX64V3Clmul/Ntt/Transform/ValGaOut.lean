module

public import ProverX64V3Clmul.Ntt.Transform.ValGaJob
public import ProverX64V3Clmul.Ntt.Transform.ValGa
public import ProverX64V3Clmul.Ntt.Transform.ValTpSeg

/-!
# A gathered pass's dispatch: its end

`Call.ga_out`: across a gathered pass's dispatch, whose claims are the pass's (`gaEff`), the window goes from the
passes before the pass's layer `L` to those before `L + g` (`Call.GPh`), the message kept. The model's pass on the
window is the claims' on the window as the model's buffer (`gatheredPass_site`), and the claims of `gaEff` are those
of `GatheredRunSpec`'s `gatheredEff` where the window is mapped (`gatheredEff_eq`).

Besides: the plan's passes (`Plan.mem_gatheredFrom`), the source of each (`Call.gst_src`), and the passes'
blocks whole on the window (`Pre.blk_dvd`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## The plan's passes -/

/-- **A pass of the plan's** from layer `layer` on: before `deep_start`, of `min(deep_start - L, max_g)` layers. -/
theorem Plan.mem_gatheredFrom (p : Plan) :
    ∀ fuel layer, ∀ x ∈ p.gatheredFrom fuel layer,
      layer ≤ x.1 ∧ x.1 < p.deepStart ∧ x.2 = min (p.deepStart - x.1) p.maxG
  | 0, _, x, hx => by simp [Plan.gatheredFrom] at hx
  | fuel + 1, layer, x, hx => by
    simp only [Plan.gatheredFrom] at hx
    split at hx
    · next h =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨Nat.le_refl _, h, rfl⟩
      · obtain ⟨h1, h2, h3⟩ := Plan.mem_gatheredFrom p fuel _ x hx
        exact ⟨by omega, h2, h3⟩
    · simp at hx

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- A pass of the plan's: from `start` on, before `deep_start`, of `min(deep_start - L, max_g)` layers. -/
theorem Call.mem_gathered {L g : Nat} (h : (L, g) ∈ c.plan.gathered) :
    c.a.start ≤ L ∧ L < c.plan.deepStart ∧ g = min (c.plan.deepStart - L) c.plan.maxG :=
  Plan.mem_gatheredFrom c.plan _ _ _ h

omit [Kraken.Labels] in
/-- A pass after `start`'s: a pass before it ran. -/
theorem Call.gpre_ne {L g : Nat} (h : (L, g) ∈ c.plan.gathered) (hL : L ≠ c.a.start) : c.gpre L ≠ [] := by
  obtain ⟨h1, h2, -⟩ := c.mem_gathered h
  have hds : 0 < c.plan.deepStart - c.a.start := by omega
  have e : c.plan.gathered = (c.a.start, min (c.plan.deepStart - c.a.start) c.plan.maxG) ::
      c.plan.gatheredFrom (c.plan.deepStart - c.a.start - 1)
        (c.a.start + min (c.plan.deepStart - c.a.start) c.plan.maxG) := by
    show c.plan.gatheredFrom (c.plan.deepStart - c.a.start) c.a.start = _
    obtain ⟨n, hn⟩ : ∃ n, c.plan.deepStart - c.a.start = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hds).symm⟩
    rw [hn]
    simp only [Plan.gatheredFrom, show c.a.start < c.plan.deepStart by omega, ↓reduceIte]
    rw [show n = c.plan.deepStart - c.a.start - 1 by omega,
      show c.plan.deepStart - c.a.start - 1 + 1 = c.plan.deepStart - c.a.start by omega]
  unfold Call.gpre
  rw [e, List.filter_cons_of_pos (by simp; omega)]
  exact List.cons_ne_nil _ _

/-- The source of the model's pass from `L`: `Call.gsrc L`'s. -/
theorem Call.gst_src {L g : Nat} (h : (L, g) ∈ c.plan.gathered) (pool : Pool) (f z : Buf) :
    (c.gst pool L f z).1 = (c.gsrc L).model c.a.msg.toArray := by
  unfold Call.gst Call.gsrc
  rw [gatheredPasses_fst]
  by_cases hL : L = c.a.start
  · rw [ite_eq_left (by subst hL; exact Call.gpre_start (Nat.le_refl _)), ite_eq_left hL]
    show (prepSource c.plan c.msrc c.a.firstRow f).1 = _
    unfold prepSource
    cases c.plan.readsLanes <;> rfl
  · rw [ite_eq_right (c.gpre_ne h hL), ite_eq_right hL]
    rfl

/-- **The model's passes from `L` to `L + g`**: the pass `(L, g)` on the passes before `L`. -/
theorem Call.gst_step {L g : Nat} (h : (L, g) ∈ c.plan.gathered) (pool : Pool) (f z : Buf) :
    c.gst pool (L + g) f z = (.replicas, gatheredPass (AdditiveNtt.standard c.a.N) (c.gpOf L g)
      (c.gst pool L f z).1 (pool.chunks ((c.gst pool L f z).1.tasks (c.gpOf L g).step)) (c.gst pool L f z).2) := by
  unfold Call.gst
  rw [Call.gpre_step h, gatheredPasses_append]
  rfl

end

/-! ## The passes' blocks on the window -/

section
variable [Host] {c : Call}

/-- **A pass's blocks are whole on the window**: `2^(N - L)` divides the window's first row and its rows, for a layer
from `start` on (`start ≥ 1`, the window the domain or half of it). -/
theorem Pre.blk_dvd (h : Pre c) {L : Nat} (hL : c.a.start ≤ L) :
    2 ^ (c.a.N - L) ∣ c.a.firstRow ∧ 2 ^ (c.a.N - L) ∣ c.a.windowRows := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, h1, -, -, hrows, hfr, -⟩ := h.pre
  have hw : 2 ^ (c.a.N - L) ∣ c.a.windowRows := by
    rcases hrows with he | ⟨he, -⟩ <;> rw [he] <;> exact Nat.pow_dvd_pow 2 (by omega)
  exact ⟨hw.trans (Nat.dvd_of_mod_eq_zero hfr), hw⟩

/-- **A pass of the plan's is whole blocks on the window** (`Gathered.Ok`). -/
theorem Pre.gpOk (h : Pre c) {L g : Nat} (hm : (L, g) ∈ c.plan.gathered) : (c.gpOf L g).Ok := by
  obtain ⟨h1, h2, h3⟩ := c.mem_gathered hm
  obtain ⟨-, -, -, -, -, -, -, hsN, -⟩ := h.args
  have hds : c.plan.deepStart ≤ c.a.N := Plan.deepStart_le c.T c.a.N c.a.numNtts c.a.start hsN
  obtain ⟨hf, hw⟩ := h.blk_dvd h1
  have hg : g ≤ c.plan.deepStart - L := h3 ▸ Nat.min_le_left _ _
  exact ⟨by show L + g ≤ c.a.N; omega, hf, hw⟩

end

/-! ## The claims on the window -/

section
variable {gp : Gathered} {src : Source} {batch : Nat} {w : BitVec 64}

/-- `gatheredEff` keeps mapped memory mapped. -/
theorem kept_gatheredEff (cl : Claim) (d : DataMem) : Kept d (gatheredEff gp src batch w cl d) :=
  kept_writeBytes _ _ _ _

/-- **The claims of `gaEff` are `gatheredEff`'s** on memory that maps the window. -/
theorem runClaims_gaEff (hok : gp.Ok) (hN : gaN gp ≤ 2 ^ 64) :
    ∀ (cs : List Claim) (d : DataMem), Mapped d w (gaN gp) →
      runClaims (gaEff gp src batch w) cs d = runClaims (gatheredEff gp src batch w) cs d
  | [], _, _ => rfl
  | cl :: cs, d, hm => by
    show runClaims _ cs (gaEff gp src batch w cl d) = runClaims _ cs (gatheredEff gp src batch w cl d)
    rw [← gatheredEff_eq src hok hN hm cl]
    exact runClaims_gaEff hok hN cs _ fun i hi ↦ kept_gatheredEff cl d _ (hm i hi)

end

section
variable [Host] {c : Call} {K : DispSite} {k : Nat} {kc : DispCtx} {σc σ' : RtState}
  {lines lines' : Nat → BitVec 64 × Nat} {d0 : MachineData}

/-- **Across a gathered pass's dispatch**: from the head, between two dispatches with the window holding the
model's passes before `L` and the message in memory, to the end of a dispatch of the job whose claims are the pass's
(`JobVal` of `gaEff`, its output the window's words): between two dispatches, the window holding the passes before
`L + g`, the message kept. -/
theorem Call.ga_out (h : Pre c) {L g : Nat} (hm : (L, g) ∈ c.plan.gathered) {pool : Pool} {f z : Buf}
    {H : DataMem → List (BitVec 64 × Nat)} {Keep : Prop} {stt : MachineState} {n : Nat}
    (hn : n = (c.gpOf L g).step / gaBatch (c.gsrc L))
    (hsg : (c.gsrc L).staged = true → 3 ≤ (c.gpOf L g).logStep ∧ c.a.numNtts % 8 = 0)
    (hkc : c.KitCtx kc) (hd : c.DoneAt [] σc lines d0) (hJH : c.HeapAt σc lines d0)
    (hw : c.WinAt (c.gst pool L f z).2.1 d0.dmem) (hmsg : c.MsgAt d0.dmem) (hro : c.RoAt d0.dmem)
    (hI : HeadInv K kc σc lines d0)
    (hA : AtDoneK K k kc σc lines
      (fun q ↦ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ ScratchCellByte (c.sc.tbs 0) c.sc.off q)
      (JobVal c.T n (gaEff (c.gpOf L g) ((c.gsrc L).model c.a.msg.toArray) (gaBatch (c.gsrc L)) c.a.w)
        (CellSame (c.sc.tbs 0) c.sc.off)
        (fun q ↦ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ ScratchCellByte (c.sc.tbs 0) c.sc.off q)
        (fun _ ↦ False) c.sc.tbs c.sc.off H Keep)
      d0 σ' lines' stt)
    (hKeep : Keep) (hStk : c.KitStk K kc d0) :
    c.Mid (c.gst pool (L + g) f z).2.1 stt.data ∧ c.MsgAt stt.data.dmem := by
  have hok := h.gpOk hm
  have hnw := h.win_noWrap
  have hN : gaN (c.gpOf L g) ≤ 2 ^ 64 := by unfold NoWrap at hnw; show 8 * (c.a.windowRows * c.a.numNtts) ≤ _; omega
  obtain ⟨hD', hH'⟩ := Call.DoneAt.kitJob h hkc hd hJH hI hA hKeep hStk fun q hq ↦
    hq.elim (fun hw ↦ .inl (.inr (.inl hw))) fun hc ↦ .inr ⟨0, h.T_pos, hc⟩
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨⟨cs, e, ht, hsame, hval⟩, -, -⟩ := hv
  have hTk : kc.X.T = c.T := hkc.2.1
  have kept : ∀ q, c.ArgSafe q → stt.data.dmem.get? q = m'.dmem.get? q ∧ m.dmem.get? q = d0.dmem.get? q :=
    fun q hs ↦ ⟨hE.s3 q (hs.kit hkc hd hI hStk hE.k1).1, hE.s1 q (hs.kit hkc hd hI hStk hE.k1).1⟩
  have notCell : ∀ q, c.ArgSafe q → ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off q := fun q hs hcl ↦
    hs.scr ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h.T_pos, List.mem_cons_self⟩, hcl⟩
  have offBf : ∀ q, c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      m'.dmem.get? q = m.dmem.get? q := by
    intro q hs hb
    refine hE.s2 q fun h1 ↦ ?_
    rcases h1 with h1 | h1 | h1 | h1 | h1
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inl h1)
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inl h1))
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inl h1)))
    · exact h1.elim hb (notCell q hs)
    · exact (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inr h1)))
  have winSafe : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → c.ArgSafe q :=
    fun q hq ↦ h.argSafe (.inl hq)
  have msgSafe : ∀ q, InRange c.a.msgPtr (8 * c.a.msg.length) q → c.ArgSafe q :=
    fun q hq ↦ h.argSafe (.inr hq)
  -- the window at the call's entry, mapped
  have hwm : c.WinAt (c.gst pool L f z).2.1 m.dmem := hw.congr fun q hq ↦ (kept q (winSafe q hq)).2
  have hmap : Mapped m.dmem c.a.w (gaN (c.gpOf L g)) := fun i hi ↦ by
    have hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) (c.a.w + BitVec.ofNat 64 i) :=
      ProverAsm.Commit.X64.inRange_add _ hi
    have := (winSafe _ hq).mapped
    rw [(kept _ (winSafe _ hq)).2]
    exact hd.choose_spec.2.2.2 _ this
  -- the claims on the window: the model's claims on its buffer
  have hrun := runClaims_gaEff (src := (c.gsrc L).model c.a.msg.toArray) (batch := gaBatch (c.gsrc L)) hok hN cs _ hmap
  have hwc := Call.winAt_gathered (c := c) hok rfl rfl rfl hnw ((c.gsrc L).model c.a.msg.toArray)
    (gaBatch (c.gsrc L)) cs hwm
  -- the window's bytes: the claims'
  have hout : ∀ q, InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q →
      stt.data.dmem.get? q = (runClaims (gatheredEff (c.gpOf L g) ((c.gsrc L).model c.a.msg.toArray)
        (gaBatch (c.gsrc L)) c.a.w) cs m.dmem).get? q := by
    intro q hq
    have hs := winSafe q hq
    rw [(kept q hs).1, hval q (.inl hq) id (fun hr ↦ (hs.kit hkc hd hI hStk hE.k1).2 (.inr (.inr (.inr
      (hTk ▸ hr))))), ← hsame q (notCell q hs), hrun]
  -- the model's pass
  have hstep := c.gst_step hm pool f z
  have hsrc := c.gst_src hm pool f z
  have hlanes : ∀ msg nl, (c.gst pool L f z).1 = .lanes msg nl →
      3 ≤ (c.gpOf L g).logStep ∧ (c.gpOf L g).numNtts % 8 = 0 := fun msg nl he ↦ by
    rw [hsrc] at he
    cases hg : c.gsrc L with
    | lanes a b d => exact hsg (by rw [hg]; rfl)
    | _ => rw [hg] at he; cases he
  have hbatch : gaBatch (c.gsrc L) ∣ (c.gpOf L g).step := by
    unfold gaBatch
    split
    · next hs => exact (Nat.pow_dvd_pow 2 (hsg hs).1 : 2 ^ 3 ∣ _)
    · exact Nat.one_dvd _
  have heq : c.WinEq (runClaims (loopEff (ownEff (gatheredOwnOf (c.gpOf L g) (gaBatch (c.gsrc L)))
      fun f p ↦ gatheredG (c.gpOf L g) ((c.gsrc L).model c.a.msg.toArray) f p)) cs (c.gst pool L f z).2.1)
      (c.gst pool (L + g) f z).2.1 := by
    intro r hr l hl
    rw [hstep]
    have e := gatheredPass_site (c.gpOf L g) hok ((c.gst pool L f z).1) hbatch (Nat.le_of_eq hn.symm) ht
      (Reorder.refl cs) _ (pool.ok _) hlanes (c.gst pool L f z).2 (c.a.firstRow + r) (Nat.le_add_right _ _)
      (by show _ < c.a.firstRow + c.a.windowRows; omega) l fun _ _ _ ↦ hl
    rw [← hsrc]
    exact e
  refine ⟨⟨σ', lines', hD', hH', ?_, ((hwc.congr fun q hq ↦ hout q hq)).of_eq heq, fun q hq ↦ ?_⟩, ?_⟩
  · refine wordAt_one_of_get ?_
    show stt.data.dmem.get? (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) = some 0
    rw [← hkc.2.2.2.2.1]
    exact hE.it
  · obtain ⟨hs, hnw'⟩ := h.argSafe_ro hq
    rw [(kept q hs).1, offBf q hs hnw', (kept q hs).2]
    exact hro q hq
  · refine hmsg.congr (fun q hq ↦ ?_) fun q hs hw _ ↦ ?_
    · have hs := msgSafe q hq
      rw [(kept q hs).1, offBf q hs fun hw' ↦ h.msg_win hq hw', (kept q hs).2]
    · rw [(kept q hs).1, offBf q hs hw, (kept q hs).2]

end

end

end ProverX64V3Clmul.Ntt.Transform
