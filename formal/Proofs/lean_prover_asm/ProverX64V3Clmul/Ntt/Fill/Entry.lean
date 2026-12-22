module

public import ProverX64V3Clmul.Ntt.Fill.EntryEval
public import ProverX64V3Clmul.Ntt.Fill.Loop

/-!
# `Stage::fill`'s entry: to the loops' heads

The entry's environment is well formed (`wf0`) and the machine at the entry is `entryS`'s
(`match0`). After the entry's path, the frame's words are as `frameOk` says (`frameWord_at`), memory
is as before any row (`memInv0`), and the machine is at a loop's head at row 0: `head_pad` (after
`entP` or `ent8`), `head_unpad` (after `ent0`).
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverX64V3Clmul.Ntt.StageFill

namespace Run

variable {R : Run}

public section

variable (h : R.Pre)
include h

/-- `Stage`'s 48 bytes are mapped. -/
theorem stage_mapped : Mapped R.m0.dmem (reg R.m0 .rdi) 48 := by
  have hS := stageAt h
  have hw : ∀ q < 6, ∃ v, KeccakF.WordAt R.m0.dmem (reg R.m0 .rdi + BitVec.ofNat 64 (8 * q)) v := by
    intro q hq
    match q, hq with
    | 0, _ => exact ⟨_, by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact hS.1⟩
    | 1, _ => exact ⟨_, hS.2.1⟩
    | 2, _ => exact ⟨_, hS.2.2.1⟩
    | 3, _ => exact ⟨_, hS.2.2.2.1⟩
    | 4, _ => exact ⟨_, hS.2.2.2.2.1⟩
    | 5, _ => exact ⟨_, hS.2.2.2.2.2.1⟩
  intro t ht
  obtain ⟨v, hv⟩ := hw (t / 8) (by omega)
  have := hv (t % 8) (by simp; omega)
  rw [addr_add, show 8 * (t / 8) + t % 8 = t by omega] at this
  rw [this]
  rfl

/-- **The entry's environment is well formed.** -/
theorem wf0 : R.env0.WF := by
  have hp := h.2.2.2.2.2.2.2.2.2
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.not_mem_nil] at hp
  exact Env.wf_of ⟨⟨fun t ht ↦ h.1.2.2 t ht, frame_noWrap' h⟩, ⟨stage_mapped h, h.2.2.2.2.2.2.1⟩, trivial⟩
    (List.pairwise_pair.mpr hp.1.1)

variable [Kraken.Labels]

omit h in
/-- **The machine at the entry** is `entryS`'s. -/
theorem match0 : Match R.env0 entryS R.m0 :=
  match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((frame_rsp (m := R.m0) fillStack 0).trans (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩
    trivial trivial trivial

omit h in
/-- **A frame word the entry writes.** -/
theorem frameWord_at {S : SState} {d : MachineData} (hm : Match R.env0 S d) {o : Nat} (ho : o + 8 ≤ 192)
    {v : Sym} (hw : frameWordB S o v = true) :
    KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 o) (v.eval R.env0) :=
  Match.bytesAt_write hm (r := 0) (b := R.F) (sz := 192) rfl ho fun t ht ↦ by
    simp only [frameWordB, List.all_eq_true, List.mem_range, beq_iff_eq] at hw
    exact hw t ht

/-- **Memory after the entry**: no row written, the frame's pushed registers. -/
theorem memInv0 {S : SState} {d : MachineData} (hm : Match R.env0 S d) (hok : frameOk S = true) :
    R.MemInv 0 d.dmem := by
  simp only [frameOk, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨-, hpush⟩, hmem⟩ := hok
  have hwf := wf0 h
  have hsame := KeccakF.same_region hm hwf (r := 0) (b := R.F) (sz := 192) (lim := 184) rfl
    (fun w hw ↦ hmem w hw) (by decide)
  refine ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun a ha ↦ hsame a fun hin ↦ ha (.inr hin),
    Match.kept hm hwf, fun q hq ↦ frameWord_at hm ?_ (hpush q hq)⟩
  simp only [pushedSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

omit h in
theorem eval_rsp0 {S : SState} {d : MachineData} (hm : Match R.env0 S d) (hs : S.reg .rsp = some (.ptr 0 0)) :
    reg d .rsp = R.F :=
  (hm.regs .rsp _ hs).trans (by
    show R.F + BitVec.ofInt 64 0 = R.F
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])

omit h in
theorem eval_rsi0 {S : SState} {d : MachineData} (hm : Match R.env0 S d)
    (hs : S.reg .rsi = some (.bin .add .W64 (.lit 480) (.reg .rsi))) : reg d .rsi = R.rowAddr 0 + 480#64 :=
  (hm.regs .rsi _ hs).trans (by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, rowAddr]
    rw [show BitVec.ofNat 64 (512 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_comm]
    rfl)

/-- **The head of the loop with padding at row 0**, after the entry's path into it. -/
theorem head_pad {S : SState} {d : MachineData} (hm : Match R.env0 S d) (hok : padRegsOk S = true)
    (hlanes : ∀ k, R.p ≤ k → k < 8 → R.LaneHold d k (R.base k)) : R.Head 0 d := by
  simp only [padRegsOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨hrax, hrbp, hrsp, hrsi, hr10, hrdx, hr11, hrcx, hr15, hr9, hfr⟩ := hok
  have hfr' := hfr
  simp only [frameOk, Bool.and_eq_true] at hfr'
  have hreg : ∀ (r : Reg64) (v : Sym), S.reg r = some v → reg d r = v.eval R.env0 := hm.regs
  have hls := frameWord_at hm (o := 56) (by decide) hfr'.1.1
  rw [eval_logStepS h] at hls
  refine ⟨?_, ?_, eval_rsp0 hm hrsp, eval_rsi0 hm hrsi, ?_, ?_, ?_, ?_, ?_, ?_, hls, hlanes, memInv0 h hm hfr,
    hm.df⟩
  · exact hreg _ _ hrax
  · rw [hreg _ _ hrbp, eval_rows]
  · rw [hreg _ _ hr10, eval_octS (by decide), Nat.add_zero]
  · rw [hreg _ _ hrdx, eval_padS h]
  · rw [hreg _ _ hr11, eval_octS (by decide)]
  · rw [hreg _ _ hrcx, eval_octS (by decide)]
  · rw [hreg _ _ hr15, eval_octS (by decide)]
  · rw [hreg _ _ hr9, eval_octS (by decide)]

/-- **The lanes' bases after the entry's path into the loop with padding.** -/
theorem lanes_pad {S : SState} {d : MachineData} (hm : Match R.env0 S d) {x : Exit} (hok : padOk S x = true) :
    ∀ k, R.p ≤ k → k < 8 → R.LaneHold d k (R.base k) := by
  simp only [padOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨-, -, h0, h1, h2, h3, h4, h5, h6, h7⟩ := hok
  intro k _ hk
  have hw : ∀ {o : Nat} (ho : o + 8 ≤ 192) {j : Nat} (hj : j < 8), frameWordB S o (baseS j) = true →
      KeccakF.WordAt d.dmem (R.F + BitVec.ofNat 64 o) (R.base j) := fun ho _ hj hb ↦ by
    have := frameWord_at hm ho hb
    rwa [eval_baseS h hj] at this
  have hr : ∀ {r : Reg64} {j : Nat} (hj : j < 8), S.reg r = some (baseS j) → reg d r = R.base j :=
    fun hj hs ↦ (hm.regs _ _ hs).trans (eval_baseS h hj)
  match k, hk with
  | 0, _ => exact hw (by decide) (by decide) h0
  | 1, _ => exact hw (by decide) (by decide) h1
  | 2, _ => exact hw (by decide) (by decide) h2
  | 3, _ => exact hw (by decide) (by decide) h3
  | 4, _ => exact hr (by decide) h4
  | 5, _ => exact hr (by decide) h5
  | 6, _ => exact hr (by decide) h6
  | 7, _ => exact hr (by decide) h7

/-- **The head of the loop without padding at row 0**, after the entry's path into it. -/
theorem head_unpad (hp0 : R.p = 0) {S : SState} {d : MachineData} (hm : Match R.env0 S d) {x : Exit}
    (hok : unpadOk S x = true) : R.HeadU 0 d := by
  simp only [unpadOk, Bool.and_eq_true, beq_iff_eq, and_assoc] at hok
  obtain ⟨-, hrcx, hr8, hrsp, hrsi, hfr, l0, l1, l2, l3, l4, l5, l6, l7⟩ := hok
  have hfr' := hfr
  simp only [frameOk, Bool.and_eq_true] at hfr'
  have hls := frameWord_at hm (o := 56) (by decide) hfr'.1.1
  rw [eval_logStepS h] at hls
  have hc : ∀ {r : Reg64} {j : Nat} (hj : j < 8), S.reg r = some (cbaseS j) → reg d r = R.base j :=
    fun hj hs ↦ (hm.regs _ _ hs).trans (by simp only [eval_cbaseS h hj, hp0, Nat.not_lt_zero, ↓reduceIte])
  have hb : ∀ {r : Reg64} {j : Nat} (hj : j < 8), S.reg r = some (baseS j) → reg d r = R.base j :=
    fun hj hs ↦ (hm.regs _ _ hs).trans (eval_baseS h hj)
  refine ⟨hm.regs _ _ hrcx, (hm.regs _ _ hr8).trans eval_rows, eval_rsp0 hm hrsp, eval_rsi0 hm hrsi, hls,
    fun k hk ↦ ?_, memInv0 h hm hfr, hm.df⟩
  match k, hk with
  | 0, _ => exact hc (by decide) l0
  | 1, _ => exact hc (by decide) l1
  | 2, _ => exact hc (by decide) l2
  | 3, _ => exact hc (by decide) l3
  | 4, _ => exact hc (by decide) l4
  | 5, _ => exact hc (by decide) l5
  | 6, _ => exact hb (by decide) l6
  | 7, _ => exact hb (by decide) l7

end

end Run

end ProverX64V3Clmul.Ntt.Fill
