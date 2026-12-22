module

public import ProverAsm.Runtime.Sites.Commit.Ntt
public import ProverAsm.Model.Ntt.Drivers.Rebuild

/-!
# The NTT drivers' passes are the C4 sites' tasks

`ProverAsm.Model.Ntt`'s drivers (`Drivers/`) run each pass of an encode as a serial fold over its
tasks. Each pass is the task model of its dispatch site in `Sites/Commit/Ntt.lean`, so the site's
determinism lemma concludes about the driver's function, for every tiling and order of the tasks:

- `Plan`: the sites' plan (`ProverAsm.Model.Merkle.Plan`: `deepStart`, `logTask`) is the drivers'
  `Plan.new` (`deepStart_model`, `logTask_model`).
- `DeepPass::in_place`: each task writes `ownEff (deepOwn lt first)` of the layers from `deep_start`,
  and every tiling leaves the window's rows as `deepInPlace` does (`deepInPlace_site`).
- `GatheredPass::run`: each task writes `ownEff (gatheredOwn ..)` of the layers `layer .. layer + g`
  on the source's replicas (`Source.buf`), and every tiling leaves the window's rows as
  `gatheredPass` does (`gatheredPass_site`).
- `source::replicate`: every tiling leaves the window's words as `replicate` does
  (`replicate_site`), words being a row's lanes in order (`flatWords`).
- `Rebuild::run`: every tiling leaves each queried sub-block's rows as `rebuildRun` does
  (`rebuildRun_site`).
- `transpose_lane_major`: every tiling leaves the window's words as `transposeLaneMajor` does
  (`transposeLaneMajor_site`).
-/

namespace ProverAsm.Runtime

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

@[expose] public section

/-! ## The plan -/

/-- The sites' `deep_start` is the drivers' plan's. -/
theorem deepStart_model (threads logD numNtts start : Nat) :
    ProverAsm.Model.Merkle.Plan.deepStart threads logD numNtts start =
      (Plan.new threads logD numNtts start).deepStart := rfl

/-- The sites' `log_task` is the drivers' plan's. -/
theorem logTask_model (threads logD numNtts start : Nat) :
    ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start =
      (Plan.new threads logD numNtts start).logTask threads := rfl

/-- A window of whole blocks of `B` rows is the blocks from its first one. -/
theorem blockWin {B firstRow held p : Nat} (hB : 0 < B) (hf : B ∣ firstRow) (hh : B ∣ held) :
    (firstRow / B ≤ p / B ∧ p / B < firstRow / B + held / B) ↔ firstRow ≤ p ∧ p < firstRow + held := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨c, rfl⟩ := hh
  rw [Nat.mul_div_cancel_left _ hB, Nat.mul_div_cancel_left _ hB, Nat.le_div_iff_mul_le hB,
    Nat.div_lt_iff_lt_mul hB, show (a + c) * B = B * a + B * c by
      rw [Nat.add_mul, Nat.mul_comm a B, Nat.mul_comm c B], Nat.mul_comm a B]

/-! ## The deep pass -/

/-- **Every tiling of `DeepPass::in_place`'s tasks leaves the window's rows as `deepInPlace` does**
(not deferred, with or without the sink), for every pool size. -/
theorem deepInPlace_site (threads logD numNtts start firstRow held : Nat) (hs : start ≤ logD)
    (sink : Bool)
    (hfirst : 2 ^ ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start ∣ firstRow)
    (hheld : 2 ^ ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start ∣ held)
    {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (held / 2 ^ ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start) cs)
    (hr : Reorder cs π) (st : DeepState) (q l : Nat) (h1 : firstRow ≤ q) (h2 : q < firstRow + held) :
    runClaims (loopEff (ownEff
        (deepOwn (ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start)
          (firstRow / 2 ^ ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start))
        (layers (AdditiveNtt.standard logD).twiddle logD
          (ProverAsm.Model.Merkle.Plan.deepStart threads logD numNtts start)
          (logD - ProverAsm.Model.Merkle.Plan.deepStart threads logD numNtts start)))) π st.1 q l =
      (deepInPlace (AdditiveNtt.standard logD) (Plan.new threads logD numNtts start)
        (ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start) firstRow held sink false st).1
        q l := by
  have hds : (Plan.new threads logD numNtts start).deepStart ≤ logD := Plan.deepStart_le _ _ _ _ hs
  have hlt : (Plan.new threads logD numNtts start).logTask threads ≤ logD :=
    Plan.logTask_le _ _ hds
  have hm := (deepInPlace_eq (Plan.new threads logD numNtts start)
    (ProverAsm.Model.Merkle.Plan.logTask threads logD numNtts start) firstRow held sink false
    (Plan.logSub_le_logTask threads _) hlt hds hfirst hheld st).1 q l h1 h2
  rw [deepInPlace_deterministic _ (logSub_le_logTask threads logD numNtts start) ht hr st.1]
  have hw := (blockWin (Nat.two_pow_pos _) hfirst hheld).2 ⟨h1, h2⟩
  simp only [hw, and_self, ite_true]
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  exact hm.symm

/-! ## The gathered passes -/

/-- A gathered pass's source, read at a row, is in the row's task. -/
theorem source_reads (gp : Gathered) (hok : gp.Ok) (src : Source) (batch : Nat)
    (hb : gp.logStep ≤ gp.D - gp.layer) :
    Reads (gatheredOwn (gp.D - gp.layer) gp.logStep batch gp.firstBlock (gp.held / gp.B))
      (src.buf gp.B gp.firstRow gp.numNtts) := by
  have hB : gp.firstBlock * 2 ^ (gp.D - gp.layer) = gp.firstRow := Nat.div_mul_cancel hok.first
  cases src with
  | replicas => exact (ReadsKey.id (β := Nat → K) (fun p ↦ p)).reads (fun p q h ↦ by rw [h])
  | inPlace =>
    have := inPlaceSrc_reads (blockLog := gp.D - gp.layer) (stepLog := gp.logStep) (batch := batch)
      (firstBlock := gp.firstBlock) (nBlocks := gp.held / gp.B) hb
    rw [hB] at this
    exact this
  | rows m => exact Reads.const _ (fun p l ↦ m (p % gp.B) l)
  | lanes msg n => exact Reads.const _ (fun p l ↦ laneWord msg n gp.B gp.numNtts (p % gp.B) l)

/-- **Every tiling of `GatheredPass::run`'s tasks leaves the window's rows as `gatheredPass` does**:
`n` tasks, each owning `batch` residues modulo `step` (`batch` dividing `step`, the tasks covering
all of it); the model's chunking `cs` of its own tasks is any. -/
theorem gatheredPass_site (gp : Gathered) (hok : gp.Ok) (src : Source) {batch n : Nat}
    (hbatch : batch ∣ gp.step) (hn : gp.step / batch ≤ n) {T : Nat} {cs' π : List Claim}
    (ht : Tiles T 0 n cs') (hr : Reorder cs' π) (cs : List (Nat × Nat))
    (hcs : IsChunking (src.tasks gp.step) cs)
    (hlanes : ∀ msg n, src = .lanes msg n → 3 ≤ gp.logStep ∧ gp.numNtts % 8 = 0)
    (st : Buf × Buf) (p : Nat) (h1 : gp.firstRow ≤ p) (h2 : p < gp.firstRow + gp.held) (l : Nat)
    (hl : ∀ msg n, src = .lanes msg n → l < gp.numNtts) :
    runClaims (loopEff (ownEff
        (gatheredOwn (gp.D - gp.layer) gp.logStep batch gp.firstBlock (gp.held / gp.B))
        fun f ↦ layers (AdditiveNtt.standard gp.D).twiddle gp.D gp.layer gp.g
          (src.buf gp.B gp.firstRow gp.numNtts f))) π st.1 p l =
      (gatheredPass (AdditiveNtt.standard gp.D) gp src cs st).1 p l := by
  have hlog : gp.logStep ≤ gp.D - gp.layer := by
    have := hok.layer_g
    unfold Gathered.logStep
    omega
  have hg : gp.layer + gp.g ≤ gp.D := hok.layer_g
  have hd := gathered_deterministic (AdditiveNtt.standard gp.D).twiddle (layer := gp.layer) (g := gp.g)
    (logD := gp.D) (batch := batch) (firstBlock := gp.firstBlock) (nBlocks := gp.held / gp.B) hg
    (src.buf gp.B gp.firstRow gp.numNtts) (source_reads gp hok src batch hlog) ht hr st.1
  refine (congrFun (congrFun hd p) l).trans ?_
  rw [gatheredPass_eq gp hok src cs hcs hlanes st p h1 h2 l hl]
  have hw : gp.firstBlock ≤ p / 2 ^ (gp.D - gp.layer) ∧
      p / 2 ^ (gp.D - gp.layer) < gp.firstBlock + gp.held / gp.B :=
    (blockWin (Nat.two_pow_pos _) hok.first hok.held).2 ⟨h1, h2⟩
  have hres : p % 2 ^ (gp.D - gp.layer - gp.g) / batch < n :=
    Nat.lt_of_lt_of_le (residue_covered hbatch p) hn
  simp only [hw, hres, and_self, ite_true]

/-! ## The copies -/

/-- A buffer's words from row `firstRow` on, a row's lanes in order (`numNtts` a row). -/
def flatWords (numNtts firstRow : Nat) (f : Buf) : Nat → K :=
  fun j ↦ f (firstRow + j / numNtts) (j % numNtts)

/-- **Every tiling of `replicate`'s tasks leaves the window's words as `replicate` does**, the message
held apart (`some`) or in the window's first replica (`none`, replica `0` left in place). -/
theorem replicate_site (msg : Option Buf) {numNtts msgRows firstRow held : Nat} (hn : 0 < numNtts)
    (hm : 0 < msgRows) (hheld : msgRows ∣ held) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((msgRows * numNtts + chunkWords - 1) / chunkWords * (held / msgRows)) cs)
    (hr : Reorder cs π) (f : Buf) (p l : Nat) (h1 : firstRow ≤ p) (h2 : p < firstRow + held)
    (hl : l < numNtts) :
    runClaims (loopEff (ownEff (replicateOwn (msgRows * numNtts) chunkWords (held / msgRows) msg.isNone)
        fun _ j ↦ msgWord msg f numNtts firstRow (j % (msgRows * numNtts)))) π
        (flatWords numNtts firstRow f) ((p - firstRow) * numNtts + l) =
      replicate msg numNtts msgRows firstRow held f p l := by
  obtain ⟨reps, rfl⟩ := hheld
  have hcw : 0 < chunkWords := Nat.two_pow_pos _
  have hreps : msgRows * reps / msgRows = reps := Nat.mul_div_cancel_left _ hm
  rw [hreps] at ht ⊢
  refine (congrFun (replicate_deterministic hcw msg.isNone (fun j ↦ msgWord msg f numNtts firstRow j)
    ht hr (flatWords numNtts firstRow f) (fun hnone j hj ↦ by
      cases msg with
      | some m => simp at hnone
      | none => simp [flatWords, msgWord])) _).trans ?_
  rw [replicate_eq msg numNtts msgRows firstRow (msgRows * reps) hn hm (Dvd.intro _ rfl) f p l h1 h2 hl]
  have hlt2 : (p - firstRow) % msgRows * numNtts + l < msgRows * numNtts := by
    have h3 : ((p - firstRow) % msgRows + 1) * numNtts ≤ msgRows * numNtts :=
      Nat.mul_le_mul_right _ (Nat.mod_lt _ hm)
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  have hlt : (p - firstRow) * numNtts + l < reps * (msgRows * numNtts) := by
    have h3 : ((p - firstRow) + 1) * numNtts ≤ msgRows * reps * numNtts :=
      Nat.mul_le_mul_right _ (by omega)
    have e1 : reps * (msgRows * numNtts) = msgRows * reps * numNtts := by ring
    rw [Nat.add_mul, Nat.one_mul] at h3
    rw [e1]
    omega
  have e : (p - firstRow) * numNtts + l =
      ((p - firstRow) % msgRows * numNtts + l) + (msgRows * numNtts) * ((p - firstRow) / msgRows) := by
    conv_lhs => rw [← Nat.div_add_mod (p - firstRow) msgRows]
    ring
  rw [ite_eq_left hlt]
  show msgWord msg f numNtts firstRow (((p - firstRow) * numNtts + l) % (msgRows * numNtts)) = _
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]

/-! ## The rebuild -/

/-- **Every tiling of `Rebuild::run`'s tasks leaves each queried sub-block's rows as `rebuildRun`
does**: task `t` writes the rows `[8t, 8t + 8)` of every sub-block of `built`, as the gathered
pass's rows (`rebuildT`). -/
theorem rebuildRun_site (p : Plan) (hds : p.deepStart ≤ p.logD) (hs : p.start ≤ p.deepStart)
    (h8 : 3 ≤ p.logSub) (hn8 : p.numNtts % 8 = 0) (msg : Array K) (n : Nat) (subs : List Nat)
    (chunks : List (Nat × Nat)) (hcs : IsChunking (2 ^ p.logSub / 8) chunks) {T : Nat}
    {cs' π : List Claim} (ht : Tiles T 0 (2 ^ p.logSub / 8) cs') (hr : Reorder cs' π)
    (st : Buf × Buf) (c l : Nat) (hc : c / 2 ^ p.logSub < subs.length) (hl : l < p.numNtts) :
    runClaims (loopEff (ownEff (gatheredOwn p.logSub p.logSub 8 0 subs.length)
        fun _ ↦ rebuildT p msg n subs)) π st.1 c l =
      (rebuildRun p msg n subs chunks st).1 c l := by
  rw [rebuild_deterministic (rebuildT p msg n subs) ht hr st.1,
    rebuildRun_eq p hds hs h8 hn8 msg n subs chunks hcs st c l hc hl]
  have h8' : 8 ∣ 2 ^ p.logSub := by
    have := Nat.pow_dvd_pow 2 h8
    simpa using this
  simp only [hc, residue_covered h8' c, and_self, ite_true]

/-! ## The transpose -/

/-- **Every tiling of `transpose_lane_major`'s tiles leaves the window's words as
`transposeLaneMajor` does.** -/
theorem transposeLaneMajor_site (msg : Array K) {nLanes rowWords logRows firstRow : Nat}
    (hw : 0 < rowWords) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 ((rowWords * 2 ^ logRows + tileRows rowWords (2 ^ logRows) * rowWords - 1) /
      (tileRows rowWords (2 ^ logRows) * rowWords)) cs)
    (hr : Reorder cs π) (f : Buf) (p l : Nat) (h1 : firstRow ≤ p) (h2 : p < firstRow + 2 ^ logRows)
    (hl : l < rowWords) :
    runClaims (loopEff (mapRange (chunkLo (tileRows rowWords (2 ^ logRows) * rowWords))
        (chunkHi (tileRows rowWords (2 ^ logRows) * rowWords) (rowWords * 2 ^ logRows))
        fun j _ ↦ transposeWord (fun k ↦ msg.getD k 0) 0 nLanes rowWords (2 ^ logRows) j)) π
        (flatWords rowWords firstRow f) ((p - firstRow) * rowWords + l) =
      transposeLaneMajor msg nLanes rowWords logRows firstRow f p l := by
  have hpos : 0 < tileRows rowWords (2 ^ logRows) * rowWords :=
    Nat.mul_pos (tileRows_dvd rowWords logRows).1 hw
  rw [transposeLaneMajor_deterministic (fun k ↦ msg.getD k 0) 0 hpos ht hr,
    transposeLaneMajor_eq msg nLanes rowWords logRows firstRow f p l h1 h2 hl]
  have hlt : (p - firstRow) * rowWords + l < rowWords * 2 ^ logRows := by
    have h3 : ((p - firstRow) + 1) * rowWords ≤ 2 ^ logRows * rowWords :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ logRows)] at h3
    omega
  have hm : ((p - firstRow) * rowWords + l) % rowWords = l := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  have hd : ((p - firstRow) * rowWords + l) / rowWords = p - firstRow := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hl, Nat.zero_add]
  beta_reduce
  rw [ite_eq_left hlt]
  simp only [transposeWord, laneWord, hm, hd]

end

end ProverAsm.Runtime
