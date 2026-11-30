module

public import X86.Pilot.LayoutOfMidPreKit

/-!
# `cpu::layout::layout_of`: `table_blocks`' precondition at each call

At a call (`TBc`): `table_blocks`' arguments as the frame and the side's headers (`tbView`), its precondition with
trees of depth at most 8 (`tbPre`), each coordinate it decodes the side's (`tbCoord`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc)

@[expose] public section

variable [XHost] [AllocModel]

/-- **`table_blocks`' arguments at a call**: `out` side `s`'s `Vec<Block>`, `&flushes` its `Vec<Vec<Coord>>`, the
row, the table. -/
theorem tbView {k : Nat} {m : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {st : MachineState}
    (h : TBc k m t d0 s st) :
    TableBlocks.outOf st.data = vo m s ∧ TableBlocks.padP st.data = rowP m st.data.dmem ∧
      TableBlocks.padN st.data = widths.getD t 0 ∧ TableBlocks.flp st.data = hv m s ∧
      TableBlocks.fcap st.data = capAt st.data.dmem (hv m s) ∧ TableBlocks.fptr st.data = ptrAt st.data.dmem (hv m s) ∧
      TableBlocks.fn st.data = (css m t s).length ∧ (reg st.data .rsi).toNat = t := by
  have ht := h.ms.t6
  have hw := (cc_lt_width ht).2.2
  have hfl : TableBlocks.flp st.data = hv m s := by
    unfold TableBlocks.flp
    rw [h.rsp, BitVec.sub_add_cancel]
    exact h.w0
  have hfn : TableBlocks.fn st.data = (css m t s).length := by
    unfold TableBlocks.fn
    rw [hfl]
    exact (h.ms.vv s h.s3 (Nat.le_refl _)).len
  refine ⟨h.rdi, h.r8, by unfold TableBlocks.padN; rw [h.r9]; exact lt64 (by omega), hfl,
    by unfold TableBlocks.fcap; rw [hfl]; rfl, by unfold TableBlocks.fptr; rw [hfl]; rfl, hfn,
    by rw [h.rsi]; exact lt64 (by omega)⟩

omit [XHost] [AllocModel] in
/-- `table_blocks`' decoding of a coordinate: the one there. -/
theorem cOf_eq {md : MachineData} {i j : Nat} {Y : BitVec 64 → Prop} {c : Coord}
    (h : CoordAt md.dmem Y (TableBlocks.cp md i j) c) : TableBlocks.cOf md i j = c := by
  have hex : ∃ c, CoordAt md.dmem (fun _ => True) (TableBlocks.cp md i j) c := ⟨c, h.mono fun _ _ => trivial⟩
  unfold TableBlocks.cOf
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).unique h

/-- **Flush `i`'s coordinates at a call**: the side's `Vec<Coord>` `i`. -/
theorem tbCoord {k : Nat} {m : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {st : MachineState}
    (h : TBc k m t d0 s st) {i : Nat} (hi : i < (css m t s).length) :
    TableBlocks.hd st.data i = ptrAt st.data.dmem (hv m s) + BitVec.ofNat 64 (24 * i) ∧
      TableBlocks.hlen st.data i = ((css m t s)[i]).length ∧
      VCY st.data.dmem (YM m s st.data.dmem) (TableBlocks.hd st.data i) (css m t s)[i] ∧
      ∀ j (hj : j < ((css m t s)[i]).length), TableBlocks.cOf st.data i j = (css m t s)[i][j] := by
  obtain ⟨-, -, -, -, -, hfp, -, -⟩ := tbView h
  have hhd : TableBlocks.hd st.data i = ptrAt st.data.dmem (hv m s) + BitVec.ofNat 64 (24 * i) := by
    unfold TableBlocks.hd; rw [hfp]
  have hv := (h.ms.vv s h.s3 (Nat.le_refl _)).el i hi
  rw [← hhd] at hv
  have hl := hv.l63
  refine ⟨hhd, by unfold TableBlocks.hlen TableBlocks.hlenW; rw [hv.len]; exact lt64 (by omega), hv,
    fun j hj => cOf_eq (Y := YM m s st.data.dmem) (hv.c j hj)⟩

end

end X86.Pilot.LayoutOf
