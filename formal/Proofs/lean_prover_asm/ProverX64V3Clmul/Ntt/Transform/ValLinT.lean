module

public import ProverAsm.Contract.Commit.TransformJobs

/-!
# From the sink's admissibility to the hand-over's job (item T of the linearizable route)

The pool's linearizable contract (`DrainSpecLinearizable`) takes the job's trampoline contract
(`JobSpecInLive`) with the same effect as the claims' steps. `HandOverSpec` states the hand-over's effect
with each block's rows read from the window in memory; `TransformPre`'s `SinkAdmissible` states the claims'
effect with the model's rows (`claimEff (a.blockEff j k)`). The two agree on a memory whose window holds the
model's rows and whose heap is off the window: the sink's calls write only its bytes `J` and its heap's
blocks, which are old or `Fresh` (`SinkJob.Composes`), and neither holds a byte of the window.

- `JobSpecInLive.weaken`: the trampoline's contract for a stronger invariant and readiness, with an
  effect equal to the job's where both hold.
- `sinkFold_eq`: a run of the sink's calls on rows read from bytes `Win` is the run on fixed rows, when
  the rows read are those, and neither `J`, the heap nor `Fresh` holds a byte of `Win`.
- `winBuf_congr`: the window's rows depend only on the window's bytes.
- `hoEff_eq`: the hand-over's effect is the run on the model's rows.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-- **The trampoline's contract, for a stronger invariant and readiness**: from `JobSpecInLive` with
`Inv`, `Ready` and the effect `eff`, the same with `Inv'` and `Ready'` that imply them and an effect `eff'`
equal to `eff` on every claim of the dispatch from a memory with `Inv'` and the claim's `Ready'`. -/
theorem JobSpecInLive.weaken [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv Inv' : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready Ready' : Claim → DataMem → Prop} {eff eff' : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop}
    {Live : LiveBound} (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live)
    (hI : ∀ d, Inv' d → Inv d) (hR : ∀ c d, Inv' d → Ready' c d → Ready c d)
    (he : ∀ c d, ClaimOf T job.tasks c → Inv' d → Ready' c d → eff c d = eff' c d) :
    JobSpecInLive rt S T tbs off job cell Inv' J Ready' eff' Same H Fresh Live := by
  intro c hc σ lines m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, hinv, hrdy, hdf⟩, hhp, hrt, htls, hoff⟩, hfr⟩
  have heq := he c m.dmem hc hinv hrdy
  refine (h c hc σ lines m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, hI _ hinv, hR c _ hinv hrdy, hdf⟩, hhp, hrt, htls,
    hoff⟩, hfr⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hrest⟩, hpost⟩
  exact ⟨hpc, hsp, σ', lines', ⟨⟨d, heq ▸ hs, hso⟩, hrest⟩, hpost⟩

/-- **The trampoline's contract for an invariant and readiness that together imply the job's**: `JobSpecInLive.weaken`
with part of the job's invariant carried in the readiness (the heap off the job's regions, which `InvFrameB` cannot
frame and a run invariant can), on the dispatch's claims (`ClaimOf`, nonempty). It adapts the claim's entry and
effect only: the dispatch's final separation is not its. -/
theorem JobSpecInLive.weaken2 [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv Inv' : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready Ready' : Claim → DataMem → Prop} {eff eff' : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh : BitVec 64 → Prop}
    {Live : LiveBound} (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live)
    (hIR : ∀ c d, ClaimOf T job.tasks c → Inv' d → Ready' c d → Inv d ∧ Ready c d)
    (he : ∀ c d, ClaimOf T job.tasks c → Inv' d → Ready' c d → eff c d = eff' c d) :
    JobSpecInLive rt S T tbs off job cell Inv' J Ready' eff' Same H Fresh Live := by
  intro c hc σ lines m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, hinv, hrdy, hdf⟩, hhp, hrt, htls, hoff⟩, hfr⟩
  have heq := he c m.dmem hc hinv hrdy
  obtain ⟨hI, hR⟩ := hIR c m.dmem hc hinv hrdy
  refine (h c hc σ lines m ⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, hI, hR, hdf⟩, hhp, hrt, htls, hoff⟩, hfr⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hrest⟩, hpost⟩
  exact ⟨hpc, hsp, σ', lines', ⟨⟨d, heq ▸ hs, hso⟩, hrest⟩, hpost⟩

/-- **The trampoline's contract with `Same` the job's `base`**, from one whose `Same` also lets bytes `C` change
(`∃ d', SameOutside d d' C ∧ base d' e`, as `SameAfterCell` for a claim's `SCRATCH` cell): when, on every claim of
the dispatch from memory with `Inv` and the claim's `Ready`, `base` to the claim's effect absorbs a change on `C`
(the conversion holds at the actual claims' results, not as a law of `base`). -/
theorem JobSpecInLive.of_outside [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
    {base : DataMem → DataMem → Prop} {C : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    {Fresh : BitVec 64 → Prop} {Live : LiveBound}
    (h : JobSpecInLive rt S T tbs off job cell Inv J Ready eff (fun d e ↦ ∃ d', SameOutside d d' C ∧ base d' e) H
      Fresh Live)
    (hconv : ∀ c d0, ClaimOf T job.tasks c → Inv d0 → Ready c d0 → ∀ d d', SameOutside d d' C →
      base d' (eff c d0) → base d (eff c d0)) :
    JobSpecInLive rt S T tbs off job cell Inv J Ready eff base H Fresh Live := by
  intro c hc σ lines m hpre
  have hinv := hpre.1.1.2.2.2.2.2.2.2.1
  have hrdy := hpre.1.1.2.2.2.2.2.2.2.2.1
  refine (h c hc σ lines m hpre).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, ⟨d', hdd, hb⟩, hso⟩, hrest⟩, hpost⟩
  exact ⟨hpc, hsp, σ', lines', ⟨⟨d, hconv c m.dmem hc hinv hrdy d d' hdd hb, hso⟩, hrest⟩, hpost⟩

/-- **A property every task keeps holds after a claim's loop** (`loopEff`). -/
theorem loopEff_keep {σ : Type} {G : σ → Prop} {body : Nat → σ → σ} (hb : ∀ i d, G d → G (body i d))
    (c : Claim) (d : σ) (hd : G d) : G (loopEff body c d) := by
  unfold loopEff
  generalize List.range' c.start (c.stop - c.start) = is
  induction is generalizing d with
  | nil => exact hd
  | cons i is ih => exact ih _ (hb i d hd)

/-- **A property every claim keeps holds after the claims in any order** (`runClaims`): the final memory's, with no
claim's readiness, the empty dispatch included. -/
theorem runClaims_keep {σ : Type} {G : σ → Prop} {eff : Claim → σ → σ} (he : ∀ c d, G d → G (eff c d)) :
    ∀ (cs : List Claim) (d : σ), G d → G (runClaims eff cs d)
  | [], _, hd => hd
  | c :: cs, d, hd => runClaims_keep he cs _ (he c d hd)

/-- **The window's write keeps every byte off the window** (the deep pass's write, unless deferred: the sink's
header, its heap, the job's regions off the window keep their bytes). -/
theorem writeWin_get_off {d : DataMem} {w : BitVec 64} {numNtts firstRow held : Nat} {f : ProverAsm.Model.Ntt.Buf}
    (hnw : 8 * (held * numNtts) ≤ 2 ^ 64) {q : BitVec 64} (hq : ¬ InRange w (8 * (held * numNtts)) q) :
    (writeWin d w numNtts firstRow held f).get? q = d.get? q := by
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hnw]
  simp only [show ¬ ((q - w).toNat < 8 * (held * numNtts)) from hq, ↓reduceIte]

section
variable {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **A run of the sink's calls on rows read from memory is the run on fixed rows**: for calls on rows
`rows i d` that read only the bytes `Win` (`rows i d = rows' i` while `d` holds `d0`'s bytes there),
`Win` off the sink's bytes `J` and its `Fresh`, from a memory with `d0`'s bytes on `Win` and the heap off
`Win`. The calls keep `Win` (`SinkJob.Composes`: they write only `J` and the heap's blocks, which are
old or `Fresh`). -/
theorem sinkFold_eq (hc : j.Composes J H) {Win : BitVec 64 → Prop} (hWJ : ∀ p, Win p → ¬ J p)
    (hWF : ∀ p, Win p → ¬ j.Fresh p) (f : Nat → Nat) (rows : Nat → DataMem → List K)
    (rows' : Nat → List K) (d0 : DataMem) :
    ∀ (is : List Nat), (∀ i ∈ is, ∀ d, (∀ p, Win p → d.get? p = d0.get? p) → rows i d = rows' i) →
      ∀ d, (∀ p, Win p → d.get? p = d0.get? p) → (∀ p, Win p → ¬ HeapAt H d p) →
      is.foldl (fun d i ↦ j.eff (f i) (rows i d) d) d = is.foldl (fun d i ↦ j.eff (f i) (rows' i) d) d
  | [], _, _, _, _ => rfl
  | i :: is, hr, d, hd, hh => by
    rw [List.foldl_cons, List.foldl_cons, hr i List.mem_cons_self d hd]
    have hkeep : ∀ p, Win p → ¬ HeapAt H (j.eff (f i) (rows' i) d) p := fun p hw hh' ↦
      (hc.heap _ _ _ p hh').elim (hh p hw) (hWF p hw)
    exact sinkFold_eq hc hWJ hWF f rows rows' d0 is (fun i' hi' ↦ hr i' (List.mem_cons_of_mem _ hi')) _
      (fun p hw ↦ (hc.writes _ _ d p fun h ↦ h.elim (hWJ p hw) (hkeep p hw)).trans (hd p hw)) hkeep

end

/-- **The window's rows read only the window's bytes**: memories that agree on the window's words
(`8 * (held * numNtts)` bytes at `w`) have the same rows `firstRow + r` for `r < held`, words `l < numNtts`. -/
theorem winBuf_congr {d d' : DataMem} {w : BitVec 64} {numNtts firstRow held : Nat}
    (h : ∀ p, InRange w (8 * (held * numNtts)) p → d.get? p = d'.get? p) {r l : Nat} (hr : r < held)
    (hl : l < numNtts) : winBuf d w numNtts firstRow (firstRow + r) l = winBuf d' w numNtts firstRow (firstRow + r) l := by
  unfold winBuf
  rw [ProverAsm.Runtime.wordOf_congr (d' := d') fun i hi ↦ h _ ?_]
  have hrow : (r + 1) * numNtts ≤ held * numNtts := Nat.mul_le_mul_right _ hr
  have hlt : 8 * (r * numNtts + l) + i < 8 * (held * numNtts) := by rw [Nat.succ_mul] at hrow; omega
  unfold InRange winAddr off
  rw [Nat.add_sub_cancel_left, BitVec.add_assoc, BitVec.add_comm w, BitVec.add_sub_cancel,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

/-- **A block's rows of the window are the buffer's**: on a memory whose window holds the buffer `M`'s
rows, block `i < held / 2^lr`'s rows read from the window are `M`'s. -/
theorem handRows_winBuf {d : DataMem} {w : BitVec 64} {numNtts firstRow held lr : Nat} {M : ProverAsm.Model.Ntt.Buf}
    (hwin : ∀ r < held, ∀ l < numNtts, winBuf d w numNtts firstRow (firstRow + r) l = M (firstRow + r) l)
    {i : Nat} (hi : i < held / 2 ^ lr) :
    handRows numNtts firstRow lr i (winBuf d w numNtts firstRow) = handRows numNtts firstRow lr i M := by
  unfold handRows
  refine List.map_congr_left fun x hx ↦ ?_
  have hx' : x < 2 ^ lr * numNtts := List.mem_range.mp hx
  have hn : 0 < numNtts := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hx'
  have hq : x / numNtts < 2 ^ lr := (Nat.div_lt_iff_lt_mul hn).mpr hx'
  have hb : (i + 1) * 2 ^ lr ≤ held := (Nat.le_div_iff_mul_le (Nat.two_pow_pos lr)).mp hi
  have := hwin (i * 2 ^ lr + x / numNtts) (by rw [Nat.succ_mul] at hb; omega) (x % numNtts) (Nat.mod_lt _ hn)
  rwa [← Nat.add_assoc] at this

/-- **The hand-over's effect is the run on the buffer's rows** (`HandOverSpec`'s effect, rows read from the
window): on a memory whose window holds the buffer `M`'s rows and whose heap is off the window, for a claim
on blocks below `held / 2^lr`, with the window off the sink's bytes and its `Fresh`. -/
theorem hoEff_eq {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hc : j.Composes J H) {w : BitVec 64} {numNtts firstRow held lr : Nat} {M : ProverAsm.Model.Ntt.Buf}
    (hWJ : ∀ p, InRange w (8 * (held * numNtts)) p → ¬ J p)
    (hWF : ∀ p, InRange w (8 * (held * numNtts)) p → ¬ j.Fresh p) {c : Claim} (hcs : c.stop ≤ held / 2 ^ lr)
    {d : DataMem}
    (hwin : ∀ r < held, ∀ l < numNtts, winBuf d w numNtts firstRow (firstRow + r) l = M (firstRow + r) l)
    (hh : ∀ p, InRange w (8 * (held * numNtts)) p → ¬ HeapAt H d p) :
    loopEff (fun i d ↦ j.eff (firstRow + i * 2 ^ lr)
        (handRows numNtts firstRow lr i (winBuf d w numNtts firstRow)) d) c d =
      loopEff (fun i d ↦ j.eff (firstRow + i * 2 ^ lr) (handRows numNtts firstRow lr i M) d) c d := by
  unfold loopEff
  refine sinkFold_eq hc hWJ hWF _ _ _ d _ (fun i hi d' hd' ↦ ?_) d (fun _ _ ↦ rfl) hh
  have hi' : i < held / 2 ^ lr := by have := List.mem_range'_1.mp hi; omega
  exact handRows_winBuf (fun r hr l hl ↦ (winBuf_congr (fun p hp ↦ hd' p hp) hr hl).trans (hwin r hr l hl)) hi'

end

end ProverX64V3Clmul.Ntt.Transform
