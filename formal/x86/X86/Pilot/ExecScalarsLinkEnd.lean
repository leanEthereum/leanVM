module

public import X86.Pilot.ExecScalarsLinkSlots

/-!
# `cpu::execute::execute_scalars`: the turn's end

`fin_none`, `fin_some`: the chain's head and tail (`lkE`, `lkF`) as updates. `vslot`: slot `i` of the chains or the
edges at a cut, a region, its pair the model's. `l_next`: after turn 0, turn 1's head (`LT`); `l_out`: after turn
1, `DQ` with `Mem::link`'s memory.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsXorDefs
open X86.Pilot.ExecScalarsDerefDefs

@[expose] public section

theorem upd_self {α : Type} (f : Nat → α) (i : Nat) (x : α) : upd f i x i = x := by simp [upd]

theorem upd_upd {α : Type} (f : Nat → α) (i : Nat) (x y : α) : upd (upd f i x) i y = upd f i y := by
  funext k; unfold upd; split <;> rfl

theorem fin_none {m : MemW} {i e : Nat} (h : (m.chains i).2 = noEdge) :
    lkF (lkE m i e) i e = { m with chains := upd m.chains i (e, e) } := by
  unfold lkE lkF
  simp only [h, ↓reduceIte, upd_self, upd_upd]

theorem fin_some {m : MemW} {i e : Nat} (h : (m.chains i).2 ≠ noEdge) :
    lkF (lkE m i e) i e = { m with
      chains := upd m.chains i ((m.chains i).1, e)
      edges := upd m.edges (m.chains i).2 ((m.edges (m.chains i).2).1, e) } := by
  unfold lkE lkF
  simp only [h, ↓reduceIte]

theorem fin_eq (mw0 : MemW) (a2 a3 j : Nat) :
    lkF (lkE (tD mw0 a2 a3 j) (tI mw0 a2 a3 j) (tC mw0 a2 a3 j).ned) (tI mw0 a2 a3 j) (tC mw0 a2 a3 j).ned =
      (tm mw0 a2 a3 j).link1 (tx a2 a3 j) (ty a2 a3 j) := (link1_eq _ _ _).symm

variable [AllocModel] [XHostV] {S : Sem} {GR : GRep S}

/-- **Slot `i` of the chains (`o = 56`) or the edges (`o = 80`)** at a cut, below their length: data memory, not
wrapping, apart from the frame, in its block, its pair the model's. -/
theorem vslot {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} {st : MachineState}
    (kk : LK GR m s a1 a2 a3 mw g st) {o i : Nat} (ho : o = 56 ∨ o = 80)
    (hi : i < lenAt st.data.dmem (at' (at' (Fr m) 272) o)) :
    let P := ptrAt st.data.dmem (at' (at' (Fr m) 272) o)
    Mapped st.data.dmem (P + BitVec.ofNat 64 (8 * i)) 8 ∧ NoWrap (P + BitVec.ofNat 64 (8 * i)) 8 ∧
      Apart (F8 m) 1752 (P + BitVec.ofNat 64 (8 * i)) 8 ∧
      (P + BitVec.ofNat 64 (8 * i)).toNat = P.toNat + 8 * i ∧
      (∀ q, InRange (P + BitVec.ofNat 64 (8 * i)) 8 q →
        InRange (vblk st.data.dmem (at' (at' (Fr m) 272) o) 8).1 (vblk st.data.dmem (at' (at' (Fr m) 272) o) 8).2 q) ∧
      (u32 st.data.dmem (at' P (8 * i)), u32 st.data.dmem (at' P (8 * i + 4))) =
        pairAt st.data.dmem P (lenAt st.data.dmem (at' (at' (Fr m) 272) o)) i := by
  dsimp only
  have bd := kk.bd
  have hMC := memHd bd
  have hI : MemInv st.data.dmem (at' (Fr m) 272) := hMC.inv
  have hv : VecAt st.data.dmem (at' (at' (Fr m) 272) o) 8 := by
    rcases ho with rfl | rfl
    · exact hI.chains
    · exact hI.edges
  have hbm : vblk st.data.dmem (at' (at' (Fr m) 272) o) 8 ∈ memBlocks st.data.dmem (at' (Fr m) 272) := by
    rcases ho with rfl | rfl
    · exact List.mem_of_getElem? (mb_ch _ _)
    · exact List.mem_of_getElem? (mb_ed _ _)
  have hle := hv.le
  have hc0 : capAt st.data.dmem (at' (at' (Fr m) 272) o) ≠ 0 := by omega
  have hblk : (vblk st.data.dmem (at' (at' (Fr m) 272) o) 8).2 = capAt st.data.dmem (at' (at' (Fr m) 272) o) * 8 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hc0, ↓reduceIte]
  obtain ⟨sM, sN, sF, sE, vN⟩ := slot bd hbm (o := 8 * i) (n := 8) (by rw [hblk]; omega) (by decide)
  simp only [vblk] at sM sN sF sE vN hblk
  refine ⟨sM, sN, sF, sE, fun q hq => ?_, ?_⟩
  · show InRange (ptrAt _ _) (blkAt _ _ _) q
    rw [hblk] at vN ⊢
    have vN' := vN
    unfold NoWrap at vN'
    have sN' := sN
    unfold NoWrap at sN'
    rw [X86.Sym.inRange_iff vN']
    rw [X86.Sym.inRange_iff sN', sE] at hq
    omega
  · unfold pairAt
    simp only [hi, ↓reduceIte]

end

end X86.Pilot.ExecScalarsLink
