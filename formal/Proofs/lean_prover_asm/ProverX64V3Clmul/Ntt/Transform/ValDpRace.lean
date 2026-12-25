module

public import ProverX64V3Clmul.Ntt.Transform.ValGaJob
public import ProverX64V3Clmul.Ntt.Transform.ValLinT

/-!
# The deep pass's job with no sink: its claims are race-free

With no sink (`fuses_rows` false: no sink, not deferred), `DeepInPlaceSpec` states a task's effect as `deepTaskEff`:
the window read as the model's buffer and written back whole (`writeWin`). Written back whole, a task also writes the
rows of the other tasks (and, where the window is not mapped, maps them), so the pool's race-free contract
(`Confined`: every memory) does not apply to it as it is. As for the gathered passes (`ValGaJob`), a claim is stated
instead as `Call.dpEffS`: the bytes of its own tasks' rows written (`writeSel`), the others left. It reads and writes
only its tasks' rows, on any memory, mapped or not, from a nonzero `first_row` (`Call.dpEffS_agree`,
`Call.dpEffS_same`), so concurrent claims commute (`Call.dp_race`); the window stays mapped
(`Call.dpEffS_mapped`).

The deep layers read, at a row and a lane, only that lane of the row's block of `2^log_task` rows
(`Call.dpG_readsKeyL`, from `log_d - deep_start ≤ log_task`); a block of a row of the window is in the window
(`2^log_task` divides `first_row` and the window's rows).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Statement ProverX64V3Clmul.DispKit

@[expose] public section

namespace Call
variable (c : Call)

/-- The deep job's `log_task` (as `Call.dpLt`). -/
abbrev dpL : Nat := c.plan.logTask c.T

/-- The window's first task. -/
abbrev dpK0 : Nat := c.a.firstRow / 2 ^ c.dpL

/-- The deep layers (`deepTaskEff`'s). -/
abbrev dpG : Buf → Buf :=
  layers (AdditiveNtt.standard c.plan.logD).twiddle c.plan.logD c.plan.deepStart (c.plan.logD - c.plan.deepStart)

/-- The window's bytes. -/
abbrev dpNB : Nat := 8 * (c.a.windowRows * c.a.numNtts)

/-- The claim `cl` takes the window's byte `b`: a task of its own owns the byte's row. -/
def dpSel (cl : Claim) (b : Nat) : Bool :=
  (deepOwn c.dpL c.dpK0 (c.a.firstRow + b / 8 / c.a.numNtts)).any fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)

/-- The model's buffer a claim leaves, on the window read from `d`. -/
abbrev dpV (cl : Claim) (d : DataMem) : Buf :=
  loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG) cl (winBuf d c.a.w c.a.numNtts c.a.firstRow)

/-- **A deep claim with no sink**, writing only its tasks' rows. -/
def dpEffS (cl : Claim) (d : DataMem) : DataMem :=
  writeSel d c.a.w
    (fun b ↦ (c.dpV cl d (c.a.firstRow + b / 8 / c.a.numNtts) (b / 8 % c.a.numNtts)).toBytes.getD (b % 8) 0)
    (c.dpSel cl) c.dpNB

/-- **The bytes a claim writes**: its tasks' rows'. -/
def dpWr (cl : Claim) (p : BitVec 64) : Prop :=
  (p - c.a.w).toNat < c.dpNB ∧ c.dpSel cl (p - c.a.w).toNat = true

end Call

section
variable {c : Call}

/-- `log_d - deep_start ≤ log_task` (`Plan.logTask`'s first arm). -/
theorem Call.dp_logSub_le : c.plan.logD - c.plan.deepStart ≤ c.dpL := Nat.le_max_left _ _

/-- **The deep layers read, at a row and a lane, only that lane of the row's block of `2^log_task` rows.** -/
theorem Call.dpG_readsKeyL : ReadsKeyL (fun p ↦ p / 2 ^ c.dpL) c.dpG :=
  layers_readsKeyL _ _ _ _ _ fun _ h1 h2 ↦ partner_block (by omega) (by have := c.dp_logSub_le; omega)

/-- The deep layers at a row a task owns read only that lane of the task's rows. -/
theorem Call.dpG_readsOwnL : ReadsOwnL (deepOwn c.dpL c.dpK0) c.dpG := fun f f' p l _ h ↦
  c.dpG_readsKeyL f f' p l fun q hq ↦ h q (by
    unfold deepOwn
    rw [show q / 2 ^ c.dpL = p / 2 ^ c.dpL from hq])

/-- A row in a window row's block is in the window. -/
theorem Call.dp_block_win (hfr : 2 ^ c.dpL ∣ c.a.firstRow) (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {p q : Nat}
    (hp : c.a.firstRow ≤ p ∧ p < c.a.firstRow + c.a.windowRows) (hq : q / 2 ^ c.dpL = p / 2 ^ c.dpL) :
    c.a.firstRow ≤ q ∧ q < c.a.firstRow + c.a.windowRows := by
  have h := (blockWin (Nat.two_pow_pos _) hfr hheld).mpr hp
  rw [← hq] at h
  exact (blockWin (Nat.two_pow_pos _) hfr hheld).mp h

/-- A row a task owns: the task is the row's block less the window's first. -/
theorem Call.dpOwn_some {q t : Nat} (h : deepOwn c.dpL c.dpK0 q = some t) :
    c.dpK0 ≤ q / 2 ^ c.dpL ∧ t = q / 2 ^ c.dpL - c.dpK0 := by
  unfold deepOwn at h
  by_cases hk : c.dpK0 ≤ q / 2 ^ c.dpL
  · rw [ite_eq_left hk] at h
    exact ⟨hk, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hk] at h; cases h

/-- Two rows of one task are in one block. -/
theorem Call.dpOwn_block {q q' t : Nat} (h : deepOwn c.dpL c.dpK0 q = some t)
    (h' : deepOwn c.dpL c.dpK0 q' = some t) : q / 2 ^ c.dpL = q' / 2 ^ c.dpL := by
  obtain ⟨hk, e⟩ := c.dpOwn_some h
  obtain ⟨hk', e'⟩ := c.dpOwn_some h'
  generalize q / 2 ^ c.dpL = x at hk e ⊢
  generalize q' / 2 ^ c.dpL = y at hk' e' ⊢
  omega

/-- **A byte of a window row of one of the claim's tasks is the claim's.** -/
theorem Call.dpWr_word (hN : c.dpNB ≤ 2 ^ 64) {cl : Claim} {q t l i : Nat}
    (hw : c.a.firstRow ≤ q ∧ q < c.a.firstRow + c.a.windowRows)
    (hq : deepOwn c.dpL c.dpK0 q = some t) (ht : cl.start ≤ t ∧ t < cl.stop) (hl : l < c.a.numNtts)
    (hi : i < 8) : c.dpWr cl (winAddr c.a.w c.a.numNtts c.a.firstRow q l + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨k, rfl⟩ : ∃ k, q = c.a.firstRow + k := ⟨q - c.a.firstRow, by omega⟩
  have hk : k < c.a.windowRows := by omega
  have hrow : (k + 1) * c.a.numNtts ≤ c.a.windowRows * c.a.numNtts := Nat.mul_le_mul_right _ hk
  have hb : 8 * (k * c.a.numNtts + l) + i < c.dpNB := by
    unfold Call.dpNB; rw [Nat.succ_mul] at hrow; omega
  rw [winAddr_add]
  unfold Call.dpWr
  rw [sub_ofNat_toNat (Nat.lt_of_lt_of_le hb hN)]
  refine ⟨hb, ?_⟩
  unfold Call.dpSel
  rw [(winByte_div hl hi).1, hq]
  simp [ht]

/-- The model's buffer a claim leaves, at a row of one of its tasks: the layers on the window. -/
theorem Call.dpV_own {cl : Claim} {d : DataMem} {p t : Nat} (hp : deepOwn c.dpL c.dpK0 p = some t)
    (ht : cl.start ≤ t ∧ t < cl.stop) :
    c.dpV cl d p = c.dpG (winBuf d c.a.w c.a.numNtts c.a.firstRow) p := by
  unfold Call.dpV loopEff
  rw [foldl_ownEff c.dpG_readsOwnL.reads _ List.nodup_range', hp]
  simp only [Option.any_some, List.mem_range'_1, decide_eq_true_eq]
  rw [ite_eq_left ⟨ht.1, by omega⟩]

/-- The model's buffer a claim leaves, at a row of no task of its own: the window. -/
theorem Call.dpV_not {cl : Claim} {d : DataMem} {p : Nat}
    (hp : ¬ (deepOwn c.dpL c.dpK0 p).any (fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)) = true) :
    c.dpV cl d p = winBuf d c.a.w c.a.numNtts c.a.firstRow p := by
  unfold Call.dpV loopEff
  rw [foldl_ownEff c.dpG_readsOwnL.reads _ List.nodup_range']
  refine ite_eq_right fun h ↦ hp ?_
  cases ho : deepOwn c.dpL c.dpK0 p with
  | none => rw [ho] at h; cases h
  | some t =>
    rw [ho] at h
    simp only [Option.any_some, List.mem_range'_1, decide_eq_true_eq] at h ⊢
    omega

/-- A byte of the window: its row is in the window. -/
theorem Call.dp_row_win {b : Nat} (hb : b < c.dpNB) :
    c.a.firstRow ≤ c.a.firstRow + b / 8 / c.a.numNtts ∧
      c.a.firstRow + b / 8 / c.a.numNtts < c.a.firstRow + c.a.windowRows := by
  refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ?_ _⟩
  have hn : 0 < c.a.numNtts := by
    rcases Nat.eq_zero_or_pos c.a.numNtts with h0 | h0
    · unfold Call.dpNB at hb; rw [h0, Nat.mul_zero, Nat.mul_zero] at hb; omega
    · exact h0
  rw [Nat.div_lt_iff_lt_mul hn]
  unfold Call.dpNB at hb
  omega

/-- **What a claim writes depends only on its bytes**, on any memory: the claim's rows are read word by word
(`winBuf`'s 8-byte words) from bytes of its own tasks' rows. -/
theorem Call.dpEffS_agree (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {cl : Claim} {d d' : DataMem}
    (h : ∀ p, c.dpWr cl p → d.get? p = d'.get? p) :
    ∀ p, c.dpWr cl p → (c.dpEffS cl d).get? p = (c.dpEffS cl d').get? p := by
  intro p hp
  unfold Call.dpEffS
  have hp' : (p - c.a.w).toNat < c.dpNB ∧ c.dpSel cl (p - c.a.w).toNat = true := hp
  rw [get?_writeSel _ _ _ _ _ _ hN, get?_writeSel _ _ _ _ _ _ hN, ite_eq_left hp', ite_eq_left hp']
  have hsel := hp.2
  unfold Call.dpSel at hsel
  obtain ⟨t, ho, ht⟩ : ∃ t, deepOwn c.dpL c.dpK0 (c.a.firstRow + (p - c.a.w).toNat / 8 / c.a.numNtts) = some t ∧
      cl.start ≤ t ∧ t < cl.stop := by
    cases ho : deepOwn c.dpL c.dpK0 (c.a.firstRow + (p - c.a.w).toNat / 8 / c.a.numNtts) with
    | none => rw [ho] at hsel; cases hsel
    | some t => rw [ho] at hsel; simp only [Option.any_some, decide_eq_true_eq] at hsel; exact ⟨t, rfl, hsel⟩
  have hn : 0 < c.a.numNtts := by
    rcases Nat.eq_zero_or_pos c.a.numNtts with h0 | h0
    · have := hp.1; unfold Call.dpNB at this; rw [h0, Nat.mul_zero, Nat.mul_zero] at this; omega
    · exact h0
  have hrw := c.dp_row_win hp.1
  rw [c.dpV_own ho ht, c.dpV_own ho ht]
  congr 3
  refine c.dpG_readsOwnL _ _ _ _ (by rw [ho]; exact Option.some_ne_none _) fun q hq ↦ ?_
  have hqw : c.a.firstRow ≤ q ∧ q < c.a.firstRow + c.a.windowRows :=
    c.dp_block_win hfr hheld hrw (c.dpOwn_block (hq.trans ho) ho)
  unfold winBuf
  congr 2
  exact wordOf_congr fun i hi ↦ h _ (c.dpWr_word hN hqw (hq.trans ho) ht (Nat.mod_lt _ hn) hi)

/-- **A claim writes only its bytes.** -/
theorem Call.dpEffS_same (hN : c.dpNB ≤ 2 ^ 64) (cl : Claim) (d : DataMem) :
    SameOutside d (c.dpEffS cl d) (c.dpWr cl) := fun p hp ↦ by
  have hp' : ¬ ((p - c.a.w).toNat < c.dpNB ∧ c.dpSel cl (p - c.a.w).toNat = true) := hp
  unfold Call.dpEffS
  rw [get?_writeSel _ _ _ _ _ _ hN, ite_eq_right hp']

/-- Concurrent claims write apart bytes. -/
theorem Call.dpWr_disj {cl cl' : Claim} (hc : cl.stop ≤ cl'.start ∨ cl'.stop ≤ cl.start) {p : BitVec 64}
    (h : c.dpWr cl p) (h' : c.dpWr cl' p) : False := by
  have hs := h.2
  have hs' := h'.2
  unfold Call.dpSel at hs hs'
  cases ho : deepOwn c.dpL c.dpK0 (c.a.firstRow + (p - c.a.w).toNat / 8 / c.a.numNtts) with
  | none => rw [ho] at hs; cases hs
  | some t =>
    rw [ho] at hs hs'
    simp only [Option.any_some, decide_eq_true_eq] at hs hs'
    omega

/-- **A deep claim with no sink is race-free**: it writes its tasks' rows from those rows, apart for concurrent
claims, which commute, and none of the `WORKER_ID` cell's bytes. -/
theorem Call.dp_race (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {cell : BitVec 64}
    (hwc : ∀ i < 8, ¬ InRange c.a.w c.dpNB (cell + BitVec.ofNat 64 i)) :
    Confined c.dpEffS c.dpWr c.dpWr cell ∧ RaceFree c.dpWr c.dpWr (fun _ ↦ False) ∧
      CommuteUpTo Eq c.dpEffS := by
  refine ⟨⟨fun cl d ↦ c.dpEffS_same hN cl d,
    fun cl d d' h ↦ c.dpEffS_agree hN hfr hheld fun p hp ↦ h p (.inr hp),
    fun cl i hi ↦ ⟨fun h ↦ hwc i hi h.1, fun h ↦ hwc i hi h.1⟩⟩,
    fun cl cl' hc p hw hr ↦ hr.elim (c.dpWr_disj hc.2 hw) (c.dpWr_disj hc.2 hw), fun cl cl' hc d ↦ ?_⟩
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  by_cases h1 : c.dpWr cl p
  · have h2 : ¬ c.dpWr cl' p := c.dpWr_disj hc.2 h1
    rw [c.dpEffS_same hN cl' _ p h2]
    refine c.dpEffS_agree hN hfr hheld (fun q hq ↦ ?_) p h1
    exact (c.dpEffS_same hN cl' d q fun h' ↦ c.dpWr_disj hc.2 hq h').symm
  · rw [c.dpEffS_same hN cl _ p h1]
    by_cases h2 : c.dpWr cl' p
    · refine c.dpEffS_agree hN hfr hheld (fun q hq ↦ ?_) p h2
      exact c.dpEffS_same hN cl d q fun h' ↦ c.dpWr_disj hc.2 h' hq
    · rw [c.dpEffS_same hN cl' _ p h2, c.dpEffS_same hN cl d p h1, c.dpEffS_same hN cl' d p h2]

/-- **A deep claim with no sink respects `CellSame`**: equal but on worker `0`'s `SCRATCH` cell, the window's words
apart from the cell. -/
theorem Call.dp_upTo (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {tb : BitVec 64} {off : Nat}
    (hwcell : ∀ p, InRange c.a.w c.dpNB p → ¬ ScratchCellByte tb off p) :
    UpToBlocks c.dpEffS (CellSame tb off) (fun _ _ ↦ False) (ScratchCellByte tb off) where
  refl _ _ _ := rfl
  symm _ _ h p hp := (h p hp).symm
  trans _ _ _ h1 h2 p hp := (h2 p hp).trans (h1 p hp)
  congr cl d d' h p hp := by
    by_cases hw : c.dpWr cl p
    · exact (c.dpEffS_agree hN hfr hheld (fun q hq ↦ (h q (hwcell q hq.1)).symm) p hw).symm
    · rw [c.dpEffS_same hN cl d' p hw, c.dpEffS_same hN cl d p hw]
      exact h p hp
  agree _ _ h p _ _ hp := (h p hp).symm

/-- **A claim keeps the window mapped.** -/
theorem Call.dpEffS_mapped (hN : c.dpNB ≤ 2 ^ 64) {d : DataMem} (hm : Mapped d c.a.w c.dpNB) (cl : Claim) :
    Mapped (c.dpEffS cl d) c.a.w c.dpNB := fun i hi ↦ by
  by_cases hw : c.dpWr cl (c.a.w + BitVec.ofNat 64 i)
  · unfold Call.dpEffS
    have hw' : ((c.a.w + BitVec.ofNat 64 i) - c.a.w).toNat < c.dpNB ∧
        c.dpSel cl ((c.a.w + BitVec.ofNat 64 i) - c.a.w).toNat = true := hw
    rw [get?_writeSel _ _ _ _ _ _ hN, ite_eq_left hw']
    rfl
  · rw [c.dpEffS_same hN cl d _ hw]
    exact hm i hi

/-! ## `DeepInPlaceSpec`'s claims are these, where the window is mapped -/

/-- The window's byte `b` is byte `b % 8` of its word. -/
theorem Call.dp_winAddr_byte (b : Nat) :
    winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + b / 8 / c.a.numNtts) (b / 8 % c.a.numNtts) +
      BitVec.ofNat 64 (b % 8) = c.a.w + BitVec.ofNat 64 b := by
  rw [winAddr_add]
  congr 2
  have h1 : c.a.numNtts * (b / 8 / c.a.numNtts) + b / 8 % c.a.numNtts = b / 8 := Nat.div_add_mod _ _
  rw [Nat.mul_comm (b / 8 / c.a.numNtts) c.a.numNtts]
  omega

/-- The window written twice holds the second write. -/
theorem Call.dp_writeWin_writeWin (hN : c.dpNB ≤ 2 ^ 64) (d : DataMem) (f g : Buf) :
    writeWin (writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows f) c.a.w c.a.numNtts c.a.firstRow
      c.a.windowRows g = writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows g := by
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hN, get?_writeBytes _ _ _ _ _ hN, get?_writeBytes _ _ _ _ _ hN]
  by_cases hb : (p - c.a.w).toNat < 8 * (c.a.windowRows * c.a.numNtts)
  · rw [ite_eq_left hb, ite_eq_left hb]
  · rw [ite_eq_right hb, ite_eq_right hb, ite_eq_right hb]

/-- Bytes written from two functions equal on them. -/
theorem dp_writeBytes_congr {d : DataMem} {a : BitVec 64} {f g : Nat → UInt8} {n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ∀ b < n, f b = g b) : writeBytes d a f n = writeBytes d a g n := by
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?, get?_writeBytes _ _ _ _ _ hn,
    get?_writeBytes _ _ _ _ _ hn]
  by_cases hb : (p - a).toNat < n
  · rw [ite_eq_left hb, ite_eq_left hb, h _ hb]
  · rw [ite_eq_right hb, ite_eq_right hb]

/-- The window's write reads the buffer only on the window. -/
theorem Call.dp_writeWin_congr (hN : c.dpNB ≤ 2 ^ 64) (d : DataMem) {f g : Buf} (he : c.WinEq f g) :
    writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows f =
      writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows g := by
  unfold writeWin
  refine dp_writeBytes_congr hN fun b hb ↦ ?_
  have hn : 0 < c.a.numNtts := by
    rcases Nat.eq_zero_or_pos c.a.numNtts with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.mul_zero] at hb; omega
    · exact h0
  have hr : b / 8 / c.a.numNtts < c.a.windowRows := by
    rw [Nat.div_lt_iff_lt_mul hn]; omega
  rw [he _ hr _ (Nat.mod_lt _ hn)]

/-- **The window written back with its own words**, where it is mapped, is the memory. -/
theorem Call.dp_writeWin_winBuf (hN : c.dpNB ≤ 2 ^ 64) {d : DataMem} (hm : Mapped d c.a.w c.dpNB) :
    writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows (winBuf d c.a.w c.a.numNtts c.a.firstRow) = d := by
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hN]
  by_cases hb : (p - c.a.w).toNat < 8 * (c.a.windowRows * c.a.numNtts)
  · rw [ite_eq_left hb]
    set b := (p - c.a.w).toNat
    have hpe : p = c.a.w + BitVec.ofNat 64 b := ProverAsm.Runtime.eq_add_off.symm
    have hw8 : Mapped d (winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + b / 8 / c.a.numNtts)
        (b / 8 % c.a.numNtts)) 8 := by
      intro i hi
      have hr : b / 8 * 8 + i < c.dpNB := by unfold Call.dpNB; omega
      have := hm _ hr
      rw [← c.dp_winAddr_byte (b / 8 * 8 + i)] at this
      have e1 : (b / 8 * 8 + i) / 8 = b / 8 := by omega
      have e2 : (b / 8 * 8 + i) % 8 = i := by omega
      rwa [e1, e2] at this
    rw [hpe, ← c.dp_winAddr_byte b,
      HandOver.byte_of_wordOf hw8 (Nat.mod_lt _ (by decide)), List.getD_eq_getElem?_getD]
    unfold winBuf
    rw [List.getElem?_eq_getElem (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
    rfl
  · rw [ite_eq_right hb]

/-- The window's write maps the window. -/
theorem Call.dp_writeWin_mapped (hN : c.dpNB ≤ 2 ^ 64) (d : DataMem) (f : Buf) :
    Mapped (writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows f) c.a.w c.dpNB := fun i hi ↦ by
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hN, sub_ofNat_toNat (Nat.lt_of_lt_of_le hi hN),
    ite_eq_left (show i < 8 * (c.a.windowRows * c.a.numNtts) from hi)]
  rfl

/-- The written window read back is the buffer written, on the window. -/
theorem Call.dp_winBuf_writeWin (hN : c.dpNB ≤ 2 ^ 64) (d : DataMem) (f : Buf) :
    c.WinEq (winBuf (writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows f) c.a.w c.a.numNtts
      c.a.firstRow) f := fun r hr l hl ↦ by
  unfold winBuf
  exact ofLane_wordOf (bytesAt_writeWin hN hr hl)

/-- A task keeps two buffers equal on the window equal on it. -/
theorem Call.dp_ownEff_winEq (hfr : 2 ^ c.dpL ∣ c.a.firstRow) (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {f g : Buf}
    (he : c.WinEq f g) (i : Nat) :
    c.WinEq (ownEff (deepOwn c.dpL c.dpK0) c.dpG i f) (ownEff (deepOwn c.dpL c.dpK0) c.dpG i g) :=
  fun r hr l hl ↦ by
  unfold ownEff
  by_cases ho : deepOwn c.dpL c.dpK0 (c.a.firstRow + r) = some i
  · rw [ite_eq_left ho, ite_eq_left ho]
    refine c.dpG_readsKeyL f g _ l fun q hq ↦ ?_
    obtain ⟨h1, h2⟩ := c.dp_block_win hfr hheld ⟨Nat.le_add_right _ _, by omega⟩ hq
    obtain ⟨r', rfl⟩ : ∃ r', q = c.a.firstRow + r' := ⟨q - c.a.firstRow, by omega⟩
    exact he r' (by omega) l hl
  · rw [ite_eq_right ho, ite_eq_right ho]
    exact he r hr l hl

/-- Tasks one after another keep two buffers equal on the window equal on it. -/
theorem Call.dp_foldl_winEq (hfr : 2 ^ c.dpL ∣ c.a.firstRow) (hheld : 2 ^ c.dpL ∣ c.a.windowRows) :
    ∀ (ts : List Nat) {f g : Buf}, c.WinEq f g →
      c.WinEq (ts.foldl (fun f i ↦ ownEff (deepOwn c.dpL c.dpK0) c.dpG i f) f)
        (ts.foldl (fun f i ↦ ownEff (deepOwn c.dpL c.dpK0) c.dpG i f) g)
  | [], _, _, he => he
  | i :: ts, _, _, he => Call.dp_foldl_winEq hfr hheld ts (c.dp_ownEff_winEq hfr hheld he i)

/-- **The deep job's tasks with no sink one after another**, from a memory that maps the window: the window
written back once with the model's tasks on the window read once. -/
theorem Call.dp_tasks_eq (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) :
    ∀ (ts : List Nat) (d : DataMem), Mapped d c.a.w c.dpNB →
      ts.foldl (fun d i ↦ deepTaskEff c.plan c.dpL c.a.firstRow c.a.windowRows c.a.w none false i d) d =
        writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows
          (ts.foldl (fun f i ↦ ownEff (deepOwn c.dpL c.dpK0) c.dpG i f) (winBuf d c.a.w c.a.numNtts c.a.firstRow))
  | [], d, hm => (c.dp_writeWin_winBuf hN hm).symm
  | i :: ts, d, _ => by
    have e : deepTaskEff c.plan c.dpL c.a.firstRow c.a.windowRows c.a.w none false i d =
        writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows
          (ownEff (deepOwn c.dpL c.dpK0) c.dpG i (winBuf d c.a.w c.a.numNtts c.a.firstRow)) := rfl
    simp only [List.foldl_cons]
    rw [e, Call.dp_tasks_eq hN hfr hheld ts _ (c.dp_writeWin_mapped hN _ _), c.dp_writeWin_writeWin hN]
    exact c.dp_writeWin_congr hN d (c.dp_foldl_winEq hfr hheld ts (c.dp_winBuf_writeWin hN _ _))

/-- **`DeepInPlaceSpec`'s claim with no sink is `Call.dpEffS`** on memory that maps the window: `writeWin` writes
the bytes of the rows no task of the claim owns as it reads them. -/
theorem Call.dpEff_eq (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {d : DataMem} (hm : Mapped d c.a.w c.dpNB) (cl : Claim) :
    loopEff (deepTaskEff c.plan c.dpL c.a.firstRow c.a.windowRows c.a.w none false) cl d = c.dpEffS cl d := by
  unfold loopEff
  rw [c.dp_tasks_eq hN hfr hheld _ d hm]
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  unfold writeWin Call.dpEffS
  rw [get?_writeBytes _ _ _ _ _ hN, get?_writeSel _ _ _ _ _ _ hN]
  by_cases hb : (p - c.a.w).toNat < 8 * (c.a.windowRows * c.a.numNtts)
  · rw [ite_eq_left hb]
    by_cases hs : c.dpSel cl (p - c.a.w).toNat = true
    · rw [ite_eq_left ⟨hb, hs⟩]
      rfl
    · rw [ite_eq_right fun h ↦ hs h.2]
      have hsel : ¬ (deepOwn c.dpL c.dpK0 (c.a.firstRow + (p - c.a.w).toNat / 8 / c.a.numNtts)).any
          (fun t ↦ decide (cl.start ≤ t ∧ t < cl.stop)) = true := hs
      rw [show (List.range' cl.start (cl.stop - cl.start)).foldl
          (fun f i ↦ ownEff (deepOwn c.dpL c.dpK0) c.dpG i f) (winBuf d c.a.w c.a.numNtts c.a.firstRow) =
          c.dpV cl d from rfl, c.dpV_not hsel]
      set b := (p - c.a.w).toNat
      have hpe : p = c.a.w + BitVec.ofNat 64 b := ProverAsm.Runtime.eq_add_off.symm
      have hw8 : Mapped d (winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + b / 8 / c.a.numNtts)
          (b / 8 % c.a.numNtts)) 8 := by
        intro i hi
        have hr : b / 8 * 8 + i < c.dpNB := by unfold Call.dpNB; omega
        have := hm _ hr
        rw [← c.dp_winAddr_byte (b / 8 * 8 + i)] at this
        have e1 : (b / 8 * 8 + i) / 8 = b / 8 := by omega
        have e2 : (b / 8 * 8 + i) % 8 = i := by omega
        rwa [e1, e2] at this
      rw [hpe, ← c.dp_winAddr_byte b,
        HandOver.byte_of_wordOf hw8 (Nat.mod_lt _ (by decide)), List.getD_eq_getElem?_getD]
      unfold winBuf
      rw [List.getElem?_eq_getElem (by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]; omega)]
      rfl
  · rw [ite_eq_right hb, ite_eq_right fun h ↦ hb h.1]

/-- `SameAfterCell` with `Eq` after the cell is `CellSame`. -/
theorem sameAfterCell_eq_iff {tb : BitVec 64} {off : Nat} {d e : DataMem} :
    SameAfterCell tb off Eq d e ↔ CellSame tb off d e :=
  ⟨fun ⟨_, h, he⟩ ↦ he ▸ h, fun h ↦ ⟨e, h, rfl⟩⟩

/-- The claims of a run one after another, each keeping the window mapped: the run of equal claims. -/
theorem runClaims_congr_mapped {eff eff' : Claim → DataMem → DataMem} {M : DataMem → Prop}
    (he : ∀ cl d, M d → eff cl d = eff' cl d) (hM : ∀ cl d, M d → M (eff' cl d)) :
    ∀ (cs : List Claim) (d : DataMem), M d → runClaims eff cs d = runClaims eff' cs d
  | [], _, _ => rfl
  | cl :: cs, d, hd => by
    show runClaims eff cs (eff cl d) = runClaims eff' cs (eff' cl d)
    rw [he cl d hd]
    exact runClaims_congr_mapped he hM cs _ (hM cl d hd)

/-- **The deep job's claims with no sink, over a tiling, from a memory that maps the window**: the window written
back once with the model's claims (`loopEff` of `ownEff`, the model's deep pass's tasks) on the window read once.
The empty run (`n = 0`) leaves the memory (`Call.dp_writeWin_winBuf`). With `deepInPlace_site`
(`Runtime.Sites.NttDrivers`), at `π = cs`, the window's rows are `deepInPlace`'s. -/
theorem Call.dp_run_eq (hN : c.dpNB ≤ 2 ^ 64) (hfr : 2 ^ c.dpL ∣ c.a.firstRow)
    (hheld : 2 ^ c.dpL ∣ c.a.windowRows) {T n : Nat} {cs : List Claim} (ht : Tiles T 0 n cs) {d : DataMem}
    (hm : Mapped d c.a.w c.dpNB) :
    runClaims c.dpEffS cs d =
      writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows
        (runClaims (loopEff (ownEff (deepOwn c.dpL c.dpK0) c.dpG)) cs (winBuf d c.a.w c.a.numNtts c.a.firstRow)) := by
  rw [← runClaims_congr_mapped (eff := loopEff (deepTaskEff c.plan c.dpL c.a.firstRow c.a.windowRows c.a.w none false))
      (M := fun d ↦ Mapped d c.a.w c.dpNB) (fun cl d hd ↦ c.dpEff_eq hN hfr hheld hd cl)
      (fun cl d hd ↦ c.dpEffS_mapped hN hd cl) cs d hm,
    ht.runClaims_loop, ht.runClaims_loop]
  exact c.dp_tasks_eq hN hfr hheld _ d hm

end

end

end ProverX64V3Clmul.Ntt.Transform
