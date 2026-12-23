module

public import ProverAsm.Witness.X64.Lanes.LaneHead
import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# The `lanes` closure's word loop body on the machine

From the word loop's head (`gatherAt`) for lane `l` and word `w` (`Call.WordInv`), the closure
transposes the 64 rows of the lane and word (`transpose_spec`) and commits them to the run
`Call.D l w` (`commit_spec`), up to the second `memcpy`'s return (`call2Ret`):

- `Call.Ok.gatherOk`: the word loop's head is the transpose's start;
- `Call.Ok.commitOk`: the transpose's end is the commit's start;
- `Call.Mid`: the state at the second `memcpy`'s return, the run of `l` and `w` written;
- `word_spec`: from `Call.WordInv c l w`, the machine reaches `call2Ret` with `Call.Mid c l w`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1 ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wordAt_of_byteOf load_of_wordAt wordOf_eq_ofBytes wordOf_lt)

@[expose] public section

namespace Call

variable (c : Call)

/-- R13 at the commit of word `w`: the transposed rows' frame offset less `512·w`. -/
def R (w : Nat) : BitVec 64 := c.F + 96#64 - (BitVec.ofNat 64 w <<< 9)

section
variable [Kraken.Labels]

/-- **At the second `memcpy`'s return** for lane `l` and word `w`: the run of `l` and `w` written,
the frame word `88` `w + 1`, the frame's other words, the pushes and the registers as at the word
loop's head. -/
structure Mid (l w : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = c.F
  rbp : d.regs.get64 .rbp = c.rsp0 - 8#64
  r13 : d.regs.get64 .r13 = c.R w
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (4096 * l)
  pRbx : WordAt d.dmem (c.rsp0 - 48#64) 8 (c.m0.regs.get64 .rbx).toNat
  pR12 : WordAt d.dmem (c.rsp0 - 40#64) 8 (c.m0.regs.get64 .r12).toNat
  pR13 : WordAt d.dmem (c.rsp0 - 32#64) 8 (c.m0.regs.get64 .r13).toNat
  pR14 : WordAt d.dmem (c.rsp0 - 24#64) 8 (c.m0.regs.get64 .r14).toNat
  pR15 : WordAt d.dmem (c.rsp0 - 16#64) 8 (c.m0.regs.get64 .r15).toNat
  pRbp : WordAt d.dmem (c.rsp0 - 8#64) 8 (c.m0.regs.get64 .rbp).toNat
  words : c.LaneWords l d
  f24 : WordAt d.dmem (c.F + 24#64) 8 (63#64 + (BitVec.ofNat 64 w <<< 9)).toNat
  f32 : WordAt d.dmem (c.F + 32#64) 8 (BitVec.ofNat 64 (25 * c.mm)).toNat
  f40 : WordAt d.dmem (c.F + 40#64) 8 (BitVec.ofNat 64 (l + 1)).toNat
  f48 : WordAt d.dmem (c.F + 48#64) 8 c.cp.toNat
  f56 : WordAt d.dmem (c.F + 56#64) 8 c.gp.toNat
  f64 : WordAt d.dmem (c.F + 64#64) 8 c.st.toNat
  f72 : WordAt d.dmem (c.F + 72#64) 8 (BitVec.ofNat 64 (c.s l)).toNat
  f88 : WordAt d.dmem (c.F + 88#64) 8 (BitVec.ofNat 64 (w + 1)).toNat
  same : SameOutside c.m0.dmem d.dmem c.Changes
  kept : Kept c.m0.dmem d.dmem
  df : d.df = false
  hl : l < 25
  hw : w < 8
  runs : ∀ l' < 25, ∀ w' < 8, (l' < l ∨ (l' = l ∧ w' ≤ w)) → c.RunOk d.dmem l' w'

/-- What the transpose and the commit of lane `l` and word `w` write: the frame from `88`, the run,
the stack below the frame and the frame's words `80` and `[608, 680)`. -/
def WordW (l w : Nat) (p : BitVec 64) : Prop :=
  (c.F.toNat + 88 ≤ p.toNat ∧ p.toNat < c.F.toNat + 1216) ∨ InRange (c.D l w) 512 p ∨
    InRange (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 8) p ∨ InRange (c.F + 80#64) 8 p ∨
    InRange (c.F + 608#64) 72 p

end

end Call

end

public section

namespace Call.Ok

variable {c : Call} [Kraken.Labels] (h : c.Ok)
include h

theorem n_bound : 512 ≤ c.n ∧ 25 * (c.mm + 1) * 512 ≤ 25 * (c.mm + 1) * c.n ∧
    c.col.toNat + 8 * (25 * (c.mm + 1) * c.n) ≤ 2 ^ 64 := by
  have hgn := h.gn
  have hnw := h.colNW
  unfold NoWrap Call.colSize at hnw
  exact ⟨by omega, Nat.mul_le_mul_left _ (by omega), hnw⟩

theorem s_lt {l : Nat} (hl : l < 25) : c.s l < 2 ^ 52 := by
  obtain ⟨h1, h2, h3⟩ := h.n_bound
  unfold Call.s
  omega

theorem n_lt : c.n < 2 ^ 62 := by
  obtain ⟨h1, h2, h3⟩ := h.n_bound
  have : c.n ≤ 25 * (c.mm + 1) * c.n := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The constants stay where the closure writes only `Changes`. -/
theorem tables_at {d : DataMem} (hs : SameOutside c.m0.dmem d c.Changes) : TablesIn d lanesTables := by
  intro t ht
  obtain ⟨hb, hn, ha⟩ := h.tables t ht
  refine ⟨fun i hi ↦ ?_, hn, ha⟩
  have hn' := hn
  unfold NoWrap at hn'
  rw [hs _ (h.notChanges_tables _ ⟨t, ht, by
    rw [inRange_iff hn', toNat_add_ofNat _ _ (by omega)]; omega⟩)]
  exact hb i hi

omit [Kraken.Labels] h in
/-- The rows of lane `l` and word `w`, as the gather forms their address. -/
theorem rowsOf_eq {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) :
    rowsOf d = c.st + BitVec.ofNat 64 (4096 * l + 8 * w) := by
  unfold rowsOf
  rw [hi.r14, hi.rax, hi.base.rsp, word_of_wordAt hi.base.f64, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
  ring

/-- The frame is apart from the state. -/
theorem frame_apart_st : Apart c.F 1248 c.st 102400 := by
  have := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top
  have hS : c.S = c.S' + 1328 := rfl
  refine apart_of_pointwise (by unfold NoWrap; omega) h.stNW (by decide) (by decide) fun p hp hq ↦ ?_
  rw [inRange_iff (by omega)] at hp
  exact (h.stack p (h.scratchRet_of (by omega) (by omega))).1 hq

/-- **The word loop's head is the transpose's start.** -/
theorem gatherOk {l w : Nat} {d : MachineData} (hi : c.WordInv l w d) : GatherOk d := by
  have hF := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top
  have hS : c.S = c.S' + 1328 := rfl
  have hstnw := h.stNW
  unfold NoWrap at hstnw
  have hl := hi.hl; have hw := hi.hw
  have hoff : 4096 * l + 8 * w + rowsSize ≤ 102400 := by simp only [rowsSize]; omega
  have hrows : (rowsOf d).toNat = c.st.toNat + (4096 * l + 8 * w) := by
    rw [rowsOf_eq hi, toNat_add_ofNat _ _ (by omega)]
  have hap := h.frame_apart_st
  unfold Apart at hap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hi.base.ymm9⟩
  · rw [hi.base.rsp]; exact hF.1
  · rw [hi.base.rsp]; exact h.frame_mapped hi.base
  · rw [hi.base.rsp]; show c.F.toNat + 1248 ≤ 2 ^ 64; omega
  · rw [hi.base.rsp]
    exact ⟨h.tables_at hi.base.same, fun t ht ↦ h.apart_table (by omega) (by
      show c.F.toNat + 1248 ≤ _; omega) (by decide) ht⟩
  · rw [rowsOf_eq hi]
    intro i hi'
    rw [addr_add]
    exact hi.base.kept _ (h.stM _ (by omega))
  · rw [hrows]; omega
  · rw [hrows, hi.base.rsp]; show _ + 1248 ≤ _ ∨ _; omega

/-- **The row word** at the transpose's start is the state's at the entry. -/
theorem row_word {l w b : Nat} {d : MachineData} (hi : c.WordInv l w d) (hb : b < 64) :
    word d.dmem (rowsOf d + BitVec.ofNat 64 (64 * b)) =
      BitVec.ofNat 64 (wordOf c.m0.dmem (c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w))) 8) := by
  have hstnw := h.stNW
  unfold NoWrap at hstnw
  have hl := hi.hl; have hw := hi.hw
  have ea : rowsOf d + BitVec.ofNat 64 (64 * b) = c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w)) := by
    rw [rowsOf_eq hi, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    ring
  rw [ea]
  have hk := keep hi.base.same (a := c.st + BitVec.ofNat 64 (8 * (8 * (64 * l + b) + w))) (n := 8)
    (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp ↦ h.notChanges_st p (by
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at hp
      rw [inRange_iff hstnw]
      omega)
  rw [word_eq (fun i hi' ↦ by rw [hk i hi', addr_add]; exact h.stM _ (by omega)), wordOf_congr hk]

omit [Kraken.Labels] h in
/-- **The run's address**, as the commit forms it. -/
theorem D_eq (l w : Nat) : c.D l w = ((BitVec.ofNat 64 c.g <<< 12) +
    (c.col + BitVec.ofNat 64 c.n * BitVec.ofNat 64 (c.s l) * 8#64)) + (BitVec.ofNat 64 w <<< 9) := by
  unfold Call.D lanesDst Call.s
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, Nat.add_zero]
  rw [show BitVec.twoPow 64 12 = 8#64 * 512#64 by decide, show BitVec.twoPow 64 9 = 8#64 * 64#64 by decide]
  ring

omit [Kraken.Labels] h in
/-- The commit's alignment sum. -/
theorem A_eq (l w : Nat) : BitVec.ofNat 64 (8 * c.s l) * BitVec.ofNat 64 c.n +
    ((BitVec.ofNat 64 c.g <<< 12) + (c.col + (63#64 + (BitVec.ofNat 64 w <<< 9)))) = c.D l w + 63#64 := by
  rw [D_eq]
  simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  ring

/-- Memory at the commit's start, as the entry's outside `Changes`. -/
theorem same_d2 {l w : Nat} {d d2 : MachineData} (hi : c.WordInv l w d)
    (hso : SameOutside d.dmem d2.dmem (FrameRange c.F 88 1216)) :
    SameOutside c.m0.dmem d2.dmem c.Changes := by
  have hF := h.F_facts; have := h.rsp0_ge
  have hS : c.S = c.S' + 1328 := rfl
  refine (hi.base.same.trans hso).mono fun p hp ↦ hp.elim id fun hp ↦ ?_
  simp only [FrameRange] at hp
  exact h.changes_of (by omega) (by omega)

/-- The commit's start: the stack and frame words. -/
theorem commitOk_frame {l w : Nat} {d d2 : MachineData} (hi : c.WordInv l w d)
    (hso : SameOutside d.dmem d2.dmem (FrameRange c.F 88 1216)) (hk : Kept d.dmem d2.dmem) :
    Mapped d2.dmem (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 1256) ∧
    WordAt d2.dmem (c.F + 56#64) 8 c.gp.toNat ∧ WordAt d2.dmem (c.F + 72#64) 8 (c.s l) ∧
    WordAt d2.dmem (c.F + 8#64) 8 (-BitVec.ofNat 64 (8 * c.s l)).toNat ∧
    WordAt d2.dmem (c.F + 16#64) 8 (BitVec.ofNat 64 (8 * c.s l)).toNat ∧
    WordAt d2.dmem (c.F + 24#64) 8 (63#64 + (BitVec.ofNat 64 w <<< 9)).toNat := by
  have hF := h.F_facts; have := h.rsp0_ge; have := h.F_ge
  have hS : c.S = c.S' + 1328 := rfl
  have hfs := toNat_FS (S' := c.S') h.F_ge
  have hkeep : ∀ {o v}, o + 8 ≤ 88 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d2.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun ho hw ↦
    h.frame_keep hso (by omega) (fun p hp ↦ by simp only [FrameRange] at hp; omega) hw
  have hs72 := hkeep (by decide) hi.f72
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.s_lt hi.hl; omega)] at hs72
  refine ⟨fun i hi' ↦ hk _ (hi.base.kept _ (h.mapped_stack (by omega) (by omega) i hi')),
    hkeep (by decide) hi.base.f56, hs72, hkeep (by decide) hi.words.f8,
    hkeep (by decide) hi.words.f16, hkeep (by decide) hi.f24⟩

/-- The commit's start: the column's, the block index's and the GOT's words. -/
theorem commitOk_mem {d2 : MachineData} (hs : SameOutside c.m0.dmem d2.dmem c.Changes) :
    WordAt d2.dmem c.cp 8 c.col.toNat ∧ WordAt d2.dmem (c.cp + 8#64) 8 c.n ∧
    WordAt d2.dmem c.gp 8 c.g ∧ Mapped d2.dmem c.cp 16 ∧ Mapped d2.dmem c.gp 8 := by
  have hcp := h.cpNW; have hgp := h.gpNW
  unfold NoWrap at hcp hgp
  have ncp : ∀ {a : BitVec 64}, c.cp.toNat ≤ a.toNat → a.toNat + 8 ≤ c.cp.toNat + 16 →
      ∀ p, InRange a 8 p → ¬ c.Changes p := fun h1 h2 p hp ↦ h.notChanges_cp p (by
    rw [inRange_iff (by omega)] at hp; rw [inRange_iff hcp]; omega)
  have e8 : (c.cp + 8#64).toNat = c.cp.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have w1 := keepWord hs h.cpW (by unfold NoWrap; omega) (ncp le_rfl (by omega))
  have w2 := keepWord hs h.cpN (by unfold NoWrap; omega) (ncp (by omega) (by omega))
  have w3 := keepWord hs h.gpG hgp (fun p hp ↦ h.notChanges_gp p hp)
  refine ⟨w1, w2, w3, fun i hi ↦ ?_, w3.1⟩
  rcases Nat.lt_or_ge i 8 with hi8 | hi8
  · exact w1.1 i hi8
  · have := w2.1 (i - 8) (by omega)
    rwa [addr_add, show 8 + (i - 8) = i by omega] at this

/-- The run of lane `l` and word `w`: not wrapping, mapped. -/
theorem D_facts {l w : Nat} (hl : l < 25) (hw : w < 8) :
    (c.D l w).toNat = c.col.toNat + 8 * ((25 * c.mm + l) * c.n + 512 * c.g + 64 * w) ∧
    (c.D l w).toNat + 512 ≤ 2 ^ 64 ∧ 8 * ((25 * c.mm + l) * c.n + 512 * c.g + 64 * w) + 512 ≤ c.colSize := by
  obtain ⟨e0, -⟩ := h.toNat_dst hl hw (show 0 < 64 by decide)
  obtain ⟨-, h63⟩ := h.toNat_dst hl hw (show 63 < 64 by decide)
  have hnw := h.colNW
  unfold NoWrap at hnw
  unfold Call.D
  exact ⟨by rw [e0, Nat.add_zero], by rw [e0]; omega, by omega⟩

theorem D_mapped {l w : Nat} (hl : l < 25) (hw : w < 8) {d : DataMem} (hk : Kept c.m0.dmem d) :
    Mapped d (c.D l w) 512 := fun i hi ↦ by
  obtain ⟨-, -, h3⟩ := h.D_facts hl hw
  unfold Call.D lanesDst
  rw [Nat.add_zero, addr_add]
  exact hk _ (h.colM _ (by omega))

/-- The stack range the commit uses, below the frame and the frame. -/
theorem stack_range : c.rsp0.toNat - c.S ≤ (c.F - BitVec.ofNat 64 (c.S' + 8)).toNat ∧
    (c.F - BitVec.ofNat 64 (c.S' + 8)).toNat + (c.S' + 1256) ≤ c.rsp0.toNat + 8 := by
  have hF := h.F_facts; have := h.rsp0_ge
  have hS : c.S = c.S' + 1328 := rfl
  rw [toNat_FS h.F_ge]
  omega

theorem stack_apart {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hn : 0 < n)
    (hst : ∀ p, scratchRet c.m0 c.S p → ¬ InRange a n p) :
    Apart (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 1256) a n := by
  obtain ⟨h1, h2⟩ := h.stack_range
  have := h.rsp0_top
  refine apart_of_pointwise (by unfold NoWrap; omega) hnw (by omega) hn fun p hp hq ↦ ?_
  rw [inRange_iff (by omega)] at hp
  exact hst p (h.scratchRet_of (by omega) (by omega)) hq

omit [Kraken.Labels] h in
theorem D_dsts {l w : Nat} (hl : l < 25) (hw : w < 8) {p : BitVec 64} (hp : InRange (c.D l w) 512 p) :
    LanesDsts c.col c.n c.g c.mm p := ⟨l, hl, w, hw, hp⟩

/-- The commit's start: the run, the column's words, the block index and the stack apart. -/
theorem commitOk_apart {l w : Nat} (hl : l < 25) (hw : w < 8) :
    Apart (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 1256) c.cp 16 ∧
    Apart (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 1256) c.gp 8 ∧
    Apart (c.F - BitVec.ofNat 64 (c.S' + 8)) (c.S' + 1256) (c.D l w) 512 ∧
    Apart (c.D l w) 512 c.cp 16 ∧ Apart (c.D l w) 512 c.gp 8 := by
  obtain ⟨-, hDnw, -⟩ := h.D_facts hl hw
  have hDnw' : NoWrap (c.D l w) 512 := hDnw
  refine ⟨h.stack_apart h.cpNW (by decide) fun p hp ↦ (h.stack p hp).2.1,
    h.stack_apart h.gpNW (by decide) fun p hp ↦ (h.stack p hp).2.2.1,
    h.stack_apart hDnw' (by decide) fun p hp hq ↦ (h.dsts p (D_dsts hl hw hq)).2.2.2.2 hp,
    apart_of_pointwise hDnw' h.cpNW (by decide) (by decide) fun p hp ↦ (h.dsts p (D_dsts hl hw hp)).2.1,
    apart_of_pointwise hDnw' h.gpNW (by decide) (by decide) fun p hp ↦
      (h.dsts p (D_dsts hl hw hp)).2.2.1⟩

/-- **`memcpy`'s GOT slot at the commit's start.** -/
theorem commitOk_got {l w : Nat} (hl : l < 25) (hw : w < 8) {d2 : MachineData}
    (hs : SameOutside c.m0.dmem d2.dmem c.Changes) (hrsp : rspOf d2 = c.F) :
    GotAt d2 (c.S' + 8) [(c.F, 1248), (c.D l w, 512)] ["memcpy"] := by
  obtain ⟨hb, hgnw, hgst, hgar⟩ := h.got.1 "memcpy" (List.mem_singleton_self _)
  have hgc := hgar (c.col, c.colSize) (by simp)
  have hgnw' := hgnw
  unfold NoWrap at hgnw'
  unfold Apart at hgst hgc
  simp only at hgc
  rw [h.toNat_stack] at hgst
  obtain ⟨hD0, hDnw, hD3⟩ := h.D_facts hl hw
  obtain ⟨h1, h2⟩ := h.stack_range
  have hF := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top
  have hS : c.S = c.S' + 1328 := rfl
  have hfs := toNat_FS (S' := c.S') h.F_ge
  refine ⟨fun s hs' ↦ ?_, List.pairwise_singleton _ _⟩
  simp only [List.mem_singleton] at hs'
  subst hs'
  refine ⟨fun i hi ↦ ?_, hgnw, ?_, fun a ha ↦ ?_⟩
  · have hi' := hi
    rw [Int.toBytes_length] at hi'
    rw [hs _ (h.notChanges_got _ (by
      rw [inRange_iff hgnw', toNat_add_ofNat _ _ (by omega)]
      omega))]
    exact hb i hi
  · unfold Apart
    rw [hrsp, hfs]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    unfold Apart
    rcases ha with rfl | rfl
    · simp only; omega
    · simp only; omega

/-- **The transpose's end is the commit's start.** -/
theorem commitOk {l w : Nat} {d d2 : MachineData} (hi : c.WordInv l w d) (hrsp : rspOf d2 = c.F)
    (hrax : d2.regs.get64 .rax = d.regs.get64 .rax) (hr13 : d2.regs.get64 .r13 = d.regs.get64 .r13)
    (hrcx : d2.regs.get64 .rcx = word d.dmem (c.F + BitVec.ofNat 64 48))
    (hso : SameOutside d.dmem d2.dmem (FrameRange c.F 88 1216)) (hk : Kept d.dmem d2.dmem)
    (hdf : d2.df = d.df) :
    CommitOk c.S' d2 c.F c.cp c.gp (c.R w) (c.D l w) c.col (-BitVec.ofNat 64 (8 * c.s l))
      (BitVec.ofNat 64 (8 * c.s l)) (63#64 + (BitVec.ofNat 64 w <<< 9)) c.n (c.s l) c.g w := by
  have hF := h.F_facts; have := h.rsp0_top
  have hs2 := h.same_d2 hi hso
  have hk2 : Kept c.m0.dmem d2.dmem := fun p hp ↦ hk p (hi.base.kept p hp)
  obtain ⟨hfr, f56, f72, f8, f16, f24⟩ := h.commitOk_frame hi hso hk
  obtain ⟨cpW, cpN, gpG, cpM, gpM⟩ := h.commitOk_mem hs2
  obtain ⟨-, hDnw, -⟩ := h.D_facts hi.hl hi.hw
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.commitOk_apart (l := l) (w := w) hi.hl hi.hw
  have hcp := h.cpNW; have hgp := h.gpNW
  unfold NoWrap at hcp hgp
  exact ⟨hrsp, h.F_ge, by omega, hfr, hrax.trans hi.rax, hr13.trans hi.r13,
    by rw [hrcx, word_of_wordAt hi.base.f48, BitVec.ofNat_toNat, BitVec.setWidth_eq], cpW, cpN, gpG,
    f56, f72, f8, f16, f24, D_eq l w, A_eq l w, by ring, rfl, rfl, h.D_mapped hi.hl hi.hw hk2, hDnw,
    cpM, hcp, gpM, hgp, a1, a2, a3, a4, a5, h.commitOk_got hi.hl hi.hw hs2 hrsp,
    hdf.trans hi.base.df⟩

/-- Where the transpose and the commit write: the run, or the stack below the frame, or the frame
from `80`. -/
theorem wordW_cases {l w : Nat} {p : BitVec 64} (hp : c.WordW l w p) :
    InRange (c.D l w) 512 p ∨ (c.F.toNat - (c.S' + 8) ≤ p.toNat ∧ p.toNat < c.F.toNat) ∨
      (c.F.toNat + 80 ≤ p.toNat ∧ p.toNat < c.F.toNat + 1216) := by
  have hF := h.F_facts; have := h.rsp0_top; have hg := h.F_ge
  rcases hp with hp | hp | hp | hp | hp
  · exact .inr (.inr ⟨by omega, hp.2⟩)
  · exact .inl hp
  · rw [inRange_iff (by rw [toNat_FS hg]; omega), toNat_FS hg] at hp
    exact .inr (.inl ⟨hp.1, by omega⟩)
  · rw [inRange_iff (by rw [h.toNat_F_add (by decide)]; omega), h.toNat_F_add (by decide)] at hp
    exact .inr (.inr ⟨hp.1, by omega⟩)
  · rw [inRange_iff (by rw [h.toNat_F_add (by decide)]; omega), h.toNat_F_add (by decide)] at hp
    exact .inr (.inr ⟨by omega, by omega⟩)

theorem wordW_changes {l w : Nat} (hl : l < 25) (hw : w < 8) {p : BitVec 64} (hp : c.WordW l w p) :
    c.Changes p := by
  have hF := h.F_facts; have := h.rsp0_ge; have := h.F_ge
  have hS : c.S = c.S' + 1328 := rfl
  rcases h.wordW_cases hp with hp | hp | hp
  · exact .inl (D_dsts hl hw hp)
  · exact h.changes_of (by omega) (by omega)
  · exact h.changes_of (by omega) (by omega)

/-- A word of the stack, outside the frame from `80`, avoids the transpose's and the commit's
writes. -/
theorem wordW_avoid {l w : Nat} (hl : l < 25) (hw : w < 8) {a : BitVec 64}
    (h1 : c.rsp0.toNat - c.S ≤ a.toNat) (h2 : a.toNat + 8 ≤ c.rsp0.toNat + 8)
    (h3 : a.toNat + 8 ≤ c.F.toNat - (c.S' + 8) ∨ (c.F.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ c.F.toNat + 80) ∨
      c.F.toNat + 1216 ≤ a.toNat) :
    ∀ p, c.WordW l w p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat := by
  intro p hp
  rcases h.wordW_cases hp with hp | hp | hp
  · have := h.dst_not_stack (D_dsts hl hw hp)
    omega
  · omega
  · omega

omit [Kraken.Labels] h in
/-- A word of mapped memory holds its `word`. -/
theorem wordAt_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) : WordAt d a 8 (word d a).toNat := by
  refine ⟨hm, ?_⟩
  rw [word_eq hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt _ _)]

/-- **The run written**: the commit's copy of the transposed rows. -/
theorem run_new {l w : Nat} {d : MachineData} {d2 d3 : DataMem} (hi : c.WordInv l w d)
    (hbits : ∀ z < 64, ∀ b < 64, (word d2 (c.F + BitVec.ofNat 64 (96 + 8 * z))).getLsbD b =
      (word d.dmem (rowsOf d + BitVec.ofNat 64 (64 * b))).getLsbD z)
    (hmap : Mapped d2 c.F 1248)
    (hbytes : ∀ i < 512, d3.get? (c.D l w + BitVec.ofNat 64 i) = d2.get? (c.F + 96#64 + BitVec.ofNat 64 i)) :
    c.RunOk d3 l w := by
  intro z hz
  refine ⟨word d2 (c.F + BitVec.ofNat 64 (96 + 8 * z)), ?_, fun b hb ↦ (hbits z hz b hb).trans
    (by rw [h.row_word hi hb])⟩
  have hm : Mapped d2 (c.F + BitVec.ofNat 64 (96 + 8 * z)) 8 := fun i hi' ↦ by
    rw [addr_add]; exact hmap _ (by omega)
  have ea : lanesDst c.col c.n c.g c.mm l w z = c.D l w + BitVec.ofNat 64 (8 * z) := by
    unfold Call.D lanesDst
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    ring
  have hb' : ∀ i < 8, d3.get? (lanesDst c.col c.n c.g c.mm l w z + BitVec.ofNat 64 i) =
      d2.get? (c.F + BitVec.ofNat 64 (96 + 8 * z) + BitVec.ofNat 64 i) := fun i hi' ↦ by
    rw [ea, addr_add, hbytes _ (by omega), addr_add, addr_add, Nat.add_assoc]
  have hw := wordAt_word hm
  refine ⟨fun i hi' ↦ by rw [hb' i hi']; exact hm i hi', ?_⟩
  rw [← hw.2, wordOf_eq_ofBytes, wordOf_eq_ofBytes]
  congr 1
  exact List.map_congr_left fun i hi' ↦ by rw [hb' i (List.mem_range.mp hi')]

/-- **An earlier run stays** under the transpose's and the commit's writes. -/
theorem run_keep {l w l' w' : Nat} (hl : l < 25) (hw : w < 8) (hl' : l' < 25) (hw' : w' < 8)
    (hne : (l', w') ≠ (l, w)) {d d' : DataMem} (hs : SameOutside d d' (c.WordW l w))
    (hr : c.RunOk d l' w') : c.RunOk d' l' w' := by
  refine hr.of_agree fun z hz i hi ↦ hs _ fun hp ↦ ?_
  have hdst := h.dst_word hl' hw' hz hi
  obtain ⟨e, hle⟩ := h.toNat_dst hl' hw' hz
  have hap := h.runs_apart hl' hw' hl hw hne
  obtain ⟨e', -, -⟩ := h.D_facts hl' hw'
  obtain ⟨eD, hDnw, -⟩ := h.D_facts hl hw
  have hnw := h.colNW
  unfold NoWrap Call.colSize at hnw
  unfold Call.colSize at hle
  have ea : (lanesDst c.col c.n c.g c.mm l' w' z + BitVec.ofNat 64 i).toNat =
      (c.D l' w').toNat + (8 * z + i) := by
    rw [toNat_add_ofNat _ _ (by rw [e]; omega), e, e']
    ring
  rcases h.wordW_cases hp with hp | hp | hp
  · rw [inRange_iff hDnw, ea] at hp
    unfold Apart at hap
    omega
  · have := h.dst_not_stack hdst
    have := h.F_facts; have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
    omega
  · have := h.dst_not_stack hdst
    have := h.F_facts; have := h.rsp0_ge; have : c.S = c.S' + 1328 := rfl
    omega

/-- **The commit's end**: from the word loop's head, through the transpose (`d2`) and the commit
(`d3`). -/
theorem mid {l w : Nat} {d d2 d3 : MachineData} (hi : c.WordInv l w d)
    (hbits : ∀ z < 64, ∀ b < 64, (word d2.dmem (c.F + BitVec.ofNat 64 (96 + 8 * z))).getLsbD b =
      (word d.dmem (rowsOf d + BitVec.ofNat 64 (64 * b))).getLsbD z)
    (hregs : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], d2.regs.get64 r = d.regs.get64 r)
    (h88 : word d2.dmem (c.F + BitVec.ofNat 64 88) = d.regs.get64 .rax + 1#64)
    (hso : SameOutside d.dmem d2.dmem (FrameRange c.F 88 1216)) (hk : Kept d.dmem d2.dmem)
    (hcd : CommitDone c.S' d2 d3 c.F (c.R w) (c.D l w)) : c.Mid l w d3 := by
  have hF := h.F_facts; have := h.rsp0_ge; have := h.rsp0_top; have hg := h.F_ge
  have hS : c.S = c.S' + 1328 := rfl
  have hl := hi.hl; have hw := hi.hw
  have hk2 : Kept c.m0.dmem d2.dmem := fun p hp ↦ hk p (hi.base.kept p hp)
  have hmap2 : Mapped d2.dmem c.F 1248 := fun i hi' ↦
    hk2 _ (h.mapped_stack (a := c.F) (k := 1248) (by omega) (by omega) i hi')
  have hall : SameOutside d.dmem d3.dmem (c.WordW l w) := (hso.trans hcd.same).mono fun p hp ↦ hp
  have keepF : ∀ {o v}, o + 8 ≤ 80 → WordAt d.dmem (c.F + BitVec.ofNat 64 o) 8 v →
      WordAt d3.dmem (c.F + BitVec.ofNat 64 o) 8 v := fun ho hw' ↦
    wordAt_keep hall (by rw [h.toNat_F_add (by omega)]; omega)
      (h.wordW_avoid hl hw (by rw [h.toNat_F_add (by omega)]; omega)
        (by rw [h.toNat_F_add (by omega)]; omega) (by rw [h.toNat_F_add (by omega)]; omega)) hw'
  have keepP : ∀ {o v}, 8 ≤ o → o ≤ 48 → WordAt d.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v →
      WordAt d3.dmem (c.rsp0 - BitVec.ofNat 64 o) 8 v := fun h1 h2 hw' ↦
    wordAt_keep hall (by rw [h.toNat_rsp0_sub h2]; omega)
      (h.wordW_avoid hl hw (by rw [h.toNat_rsp0_sub h2]; omega)
        (by rw [h.toNat_rsp0_sub h2]; omega) (by rw [h.toNat_rsp0_sub h2]; omega)) hw'
  -- The frame word `88`: `w + 1`, from the fix, kept by the commit.
  have w88 : WordAt d2.dmem (c.F + 88#64) 8 (BitVec.ofNat 64 (w + 1)).toNat := by
    have := wordAt_word (d := d2.dmem) (a := c.F + 88#64) fun i hi' ↦ by
      rw [addr_add]; exact hmap2 _ (by omega)
    rwa [show word d2.dmem (c.F + 88#64) = BitVec.ofNat 64 (w + 1) by
      rw [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, h88, hi.rax, BitVec.ofNat_add]]
      at this
  have f88 : WordAt d3.dmem (c.F + 88#64) 8 (BitVec.ofNat 64 (w + 1)).toNat := by
    refine wordAt_keep hcd.same (by rw [h.toNat_F_add (by decide)]; omega) (fun p hp ↦ ?_) w88
    have := h.wordW_cases (l := l) (w := w) (p := p) (.inr hp)
    rcases hp with hp | hp | hp | hp
    · have := h.dst_not_stack (D_dsts hl hw hp)
      rw [h.toNat_F_add (by decide)]; omega
    · rw [inRange_iff (by rw [toNat_FS hg]; omega), toNat_FS hg] at hp
      rw [h.toNat_F_add (by decide)]; omega
    · rw [inRange_iff (by rw [h.toNat_F_add (by decide)]; omega), h.toNat_F_add (by decide)] at hp
      rw [h.toNat_F_add (by decide)]; omega
    · rw [inRange_iff (by rw [h.toNat_F_add (by decide)]; omega), h.toNat_F_add (by decide)] at hp
      rw [h.toNat_F_add (by decide)]; omega
  refine ⟨hcd.rsp, ?_, hcd.r13, ?_, keepP (by decide) (by decide) hi.base.pRbx,
    keepP (by decide) (by decide) hi.base.pR12, keepP (by decide) (by decide) hi.base.pR13,
    keepP (by decide) (by decide) hi.base.pR14, keepP (by decide) (by decide) hi.base.pR15,
    keepP (by decide) (by decide) hi.base.pRbp,
    ⟨keepF (by decide) hi.words.f8, keepF (by decide) hi.words.f16⟩, keepF (by decide) hi.f24,
    keepF (by decide) hi.base.f32, keepF (by decide) hi.f40, keepF (by decide) hi.base.f48,
    keepF (by decide) hi.base.f56, keepF (by decide) hi.base.f64, keepF (by decide) hi.f72, f88,
    (hi.base.same.trans hall).mono fun p hp ↦ hp.elim id (h.wordW_changes hl hw),
    fun p hp ↦ hcd.kept p (hk2 p hp), hcd.df, hl, hw, fun l' hl' w' hw' hlw ↦ ?_⟩
  · rw [hcd.rbp, hregs .rbp (by simp)]; exact hi.base.rbp
  · rw [hcd.r14, hregs .r14 (by simp)]; exact hi.r14
  · by_cases heq : (l', w') = (l, w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact h.run_new hi hbits hmap2 hcd.bytes
    · exact h.run_keep hl hw hl' hw' heq hall (hi.runs l' hl' w' hw' (by
        rcases hlw with h1 | ⟨rfl, h2⟩
        · exact .inl h1
        · exact .inr ⟨rfl, by
            rcases Nat.lt_or_ge w' w with h3 | h3
            · exact h3
            · exact absurd (by rw [show w' = w by omega]) heq⟩))

end Call.Ok

section
variable [Host] {c : Call}

/-- **The word loop's body**: from the word loop's head for lane `l` and word `w`, the machine
reaches the second `memcpy`'s return with the run of `l` and `w` written. -/
theorem word_spec {k : Nat} (hp : Placed code k) (hcpy : MemcpySpec c.S') (h : c.Ok) {l w : Nat}
    {d : MachineData} (hi : c.WordInv l w d) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + call2Ret) ∧ c.Mid l w st.data)
      ⟨d, Host.addrOf (k + gatherAt)⟩ := by
  refine (transpose_spec hp (h.gatherOk hi)).bind fun st2 hst2 ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  obtain ⟨hpc2, hrsp2, hbits, hregs, hrcx, h88, hso, hk, hdf⟩ := hst2
  simp only at hpc2 hrsp2 hbits hregs hrcx h88 hso hk hdf
  subst hpc2
  rw [hi.base.rsp] at hrsp2 hbits hrcx h88 hso
  have hco := h.commitOk hi hrsp2 (hregs .rax (by simp)) (hregs .r13 (by simp)) hrcx hso hk hdf
  exact (commit_spec hp hcpy hco).mono fun st ⟨hpc, hcd⟩ ↦
    ⟨hpc, h.mid hi hbits hregs h88 hso hk hcd⟩

end

end

end ProverAsm.Witness.X64.Lanes
