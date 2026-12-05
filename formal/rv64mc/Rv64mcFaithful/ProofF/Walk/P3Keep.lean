/-
  Rv64mcFaithful.ProofF.Walk.P3Keep

  **The representations parts P3 and P4 carry, kept or moved** by a memory that agrees on their words and blocks:
  a `BusResult` moved with its 120 bytes (the `Ok` of `verify_bus_balance` from the slot at `sp + 0x418` to
  `sp + 0x280`, labels 285 to 297), `table_rows`' buffer and the OOD sample kept by their blocks, and `Hd` (what
  `C3` and `C4` share) kept by a memory that agrees on the frame outside the transcript (`sp + 0xf8` to `0x260`)
  and on the blocks `walk` holds.

  ## Main results

  * `busResult_move`, `elist_keep`, `RowsBuf.keep`, `OodAt.keep`, `Hd.keep`
  * `buf_in`, `sl_toNat'`
-/

import Rv64mcFaithful.ProofF.Walk.Cut
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic
import Rv64mc.Proof.Transcript.SpongeMem

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
  LeanVM.Protocol.Compile
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move formVecs_move columnClaim_move layout_move)
open Rv64mc.ProofF.Layout (InBlocks addN)
open Rv64mc.ProofF.Shared.Contracts (EListAtH)
open Rv64mc.ProofF.Bus.VerifyBusBalance (BusResultAtH)

variable {M M' : MachineState} {p q : Word}

/-- **A `BusResult` moved** by its 120 bytes and its blocks. -/
theorem busResult_move {r : Model.BusResultRust} {bs : List Hole} (h : BusResultAtH M p r bs)
    (hw : WK M M' p q 120) (hb : BK M M' bs) : BusResultAtH M' q r bs := by
  obtain ⟨b1, b2, b3, b4, b5, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨b1, b2, b3, b4, b5, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact vec_move (sz := 48) (El := ColumnClaimAtH)
      (fun _ _ _ _ _ he hp hk hb' => columnClaim_move he (WK.of_rk hk hp) hb') (by decide) h1
      (hw.sub (by decide) (by decide)) hb.left.left.left.left
  · exact evec_move h2 (hw.sub (by decide) (by decide)) hb.left.left.left.right
  · exact evec_move h3 (hw.sub (by decide) (by decide)) hb.left.left.right
  · exact formVecs_move h4 (hw.sub (by decide) (by decide)) hb.left.right
  · exact evec_move h5 (hw.sub (by decide) (by decide)) hb.right

/-- A word of a nonempty buffer lies in its block. -/
theorem buf_in {ptr : Word} {n : Nat} {bs : List Hole} (h : BufH ptr n bs) (hn : 0 < n) {y : Word}
    (h1 : ptr.toNat ≤ y.toNat) (h2 : y.toNat < ptr.toNat + n) : InBlocks bs y := by
  rcases h with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  · have := le_alignSize n
    exact ⟨b, List.mem_singleton_self _, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The limbs of `es` from `ptr` kept** where the buffer of `16 |es|` bytes owning `bs` is. -/
theorem elist_keep {ptr : Word} {es : List (Word × Word)} {bs : List Hole} (h : EListAtH M ptr es)
    (hbuf : BufH ptr (16 * es.length) bs) (hb : BK M M' bs) : EListAtH M' ptr es := by
  refine ⟨h.1, fun k hk => ?_⟩
  have h0 := h.1
  simp only [GenF.Layouts.E.byteSize] at h0 ⊢
  have e : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  exact EAtH.keep (fun y h1 h2 => hb y (buf_in hbuf (by omega) (by omega) (by omega))) (h.2 k hk) (by omega)

/-- **`table_rows`' buffer kept** where its pointer word and its block are. -/
theorem RowsBuf.keep {ptr : Word} {rows : List (BitVec 64)} {bR : List Hole} (h : RowsBuf M ptr rows bR)
    (hb : BK M M' bR) (hn : ptr.toNat + 48 ≤ 2 ^ 64) : RowsBuf M' ptr rows bR := by
  obtain ⟨hl, hbuf, hw⟩ := h
  refine ⟨hl, hbuf, fun k hk => ?_⟩
  have e : (ptr + BitVec.ofNat 64 (8 * k)).toNat = ptr.toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [hb _ (buf_in hbuf (by omega) (by omega) (by omega))]
  exact hw k hk

variable {R0 : Reg → Word}

/-- A frame slot's address, below `2^64`. -/
theorem sl_toNat' (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64) {o : Nat} (ho : o < 0x620) :
    (sl R0 o).toNat = (spOf R0).toNat + o := toNat_add_ofNat (by omega)

/-- **The OOD sample kept** where its frame words and its block are. -/
theorem OodAt.keep {ood : List E × E} {bO : List Hole} (h : OodAt R0 M ood bO)
    (hk : ∀ o ∈ [0x70, 0x78, 0x80, 0x98, 0xa0], M'.getMem (sl R0 o) = M.getMem (sl R0 o)) (hb : BK M M' bO) :
    OodAt R0 M' ood bO := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨k70, k78, k80, k98, ka0⟩ := hk
  unfold OodAt
  rw [k98]
  refine ⟨ka0.trans h1, k70.trans h2, h3, elist_keep h4 (by simpa using h5) hb, h5, k80.trans h6, k78.trans h7⟩

variable {env : EnvH} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {bbs pbs live0 : List Hole}
  {m0 : MachineState} {τ0 : Nat}

/-- **`Hd` kept** by a memory that agrees on the frame below the transcript and from the root to the saves, and on
the blocks held, with the frame and the three registers it names re-established. -/
theorem Hd.keep {regs regs' : Reg → Word} {v : V} {k : Bk}
    (h : Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs M v k)
    (hfr : Fr env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M')
    (hr : regs' .x23 = regs .x23 ∧ regs' .x26 = regs .x26 ∧ regs' .x27 = regs .x27)
    (hsp : (spOf R0).toNat + 0x620 ≤ 2 ^ 64) (hal : (spOf R0).toNat % 8 = 0)
    (hbR : ∀ b ∈ k.bR, b.addr + b.size ≤ 2 ^ 64)
    (hK : ∀ y : Word, ((spOf R0).toNat ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0xf8) ∨
      ((spOf R0).toNat + 0x260 ≤ y.toNat ∧ y.toNat < (spOf R0).toNat + 0x5b8) → M'.getMem y = M.getMem y)
    (hB : BK M M' k.toB) :
    Hd env bc pi pf bbs pbs live0 R0 m0 τ0 regs' M' v k := by
  obtain ⟨-, hslot, ha8, hann, hrows, hrate, hhc, hroot, hood, ⟨hbus, hbc⟩, hlay, hwd⟩ := h
  obtain ⟨r23, r26, r27⟩ := hr
  have kw : ∀ o, (o + 8 ≤ 0xf8 ∨ (0x260 ≤ o ∧ o + 8 ≤ 0x5b8)) → M'.getMem (sl R0 o) = M.getMem (sl R0 o) :=
    fun o ho => hK _ (by rw [sl_toNat' hsp (by omega)]; omega)
  have wk : ∀ o n, 0x260 ≤ o → o + n ≤ 0x5b8 → n % 8 = 0 → WK M M' (sl R0 o) (sl R0 o) n :=
    fun o n h1 h2 h8 o' h3 h4 => by rw [sl, addN]; exact kw _ (.inr ⟨by omega, by omega⟩)
  have hBR : BK M M' k.bR := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBL : BK M M' k.bL := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBO : BK M M' k.bO := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  have hBB : BK M M' k.bB := fun y ⟨b, hb, hm⟩ => hB y ⟨b, by simp [Bk.toB, hb], hm⟩
  refine ⟨hfr, r23.trans hslot, (kw 0xf0 (by omega)).trans ha8, by rw [r26, r27]; exact hann, ?_,
    (kw 0x90 (by omega)).trans hrate, (kw 0xa8 (by omega)).trans hhc, ?_,
    hood.keep (fun o ho => kw o (by simp at ho; omega)) hBO,
    ⟨busResult_move hbus (wk _ _ (by omega) (by omega) (by omega)) hBB, (kw 0x280 (by omega)).trans hbc⟩,
    layout_move hlay (wk _ _ (by omega) (by omega) (by omega)) hBL, ?_⟩
  · rw [kw 0x88 (by omega)]
    refine hrows.keep hBR ?_
    obtain ⟨-, hbuf, -⟩ := hrows
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
    · omega
    · have := hbR b (by rw [hbe]; exact List.mem_singleton_self _)
      have := le_alignSize 48
      omega
  · exact Rv64mc.Proof.Transcript.digest_keep hroot fun y h1 h2 => hK y (.inr (by
      rw [toNat_alignToDword, sl_toNat' hsp (by omega)] at h1
      rw [sl_toNat' hsp (by omega)] at h2
      omega))
  · obtain ⟨w3, w2, w1, w0⟩ := hwd
    exact ⟨(kw 0xc8 (by omega)).trans w3, (kw 0xd0 (by omega)).trans w2, (kw 0xd8 (by omega)).trans w1,
      (kw 0xe0 (by omega)).trans w0⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.Cut.busResult_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.busResult_move

/-- info: 'Rv64mc.ProofF.Walk.Cut.buf_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.buf_in

/-- info: 'Rv64mc.ProofF.Walk.Cut.elist_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.elist_keep

/-- info: 'Rv64mc.ProofF.Walk.Cut.RowsBuf.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RowsBuf.keep

/-- info: 'Rv64mc.ProofF.Walk.Cut.sl_toNat'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.sl_toNat'

/-- info: 'Rv64mc.ProofF.Walk.Cut.OodAt.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.OodAt.keep

/-- info: 'Rv64mc.ProofF.Walk.Cut.Hd.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.Hd.keep

end Rv64mc.ProofF.Walk.Cut
