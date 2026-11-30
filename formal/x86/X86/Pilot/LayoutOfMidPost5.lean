module

public import X86.Pilot.LayoutOfMidPost4

/-!
# `cpu::layout::layout_of`: the `Vec<Block>`s after a `table_blocks` call

Side `s`'s `Vec<Block>`: its old blocks moved, then the new ones (`sideS`), its buffer owned (`bufS`); another side's
kept (`sideO`, `bufO`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

/-- **Side `s`'s `Vec<Block>`** after the call: the old blocks, then one per flush. -/
theorem sideS {k : Nat} {m : MachineData} (hpre : Pre m) (htp : TPre m) {t : Nat} {d0 : DataMem} {s : Nat}
    {st : MachineState} (h : TBc k m t d0 s st) {d' : DataMem} {ps : Nat → BitVec 64}
    (hx : TBX m st.data t s d' ps) :
    BlocksAt d' (YM m (s + 1) d') (vo m s) (oldB m t s ++ newB m t s) := by
  have hms := h.ms
  have hs := h.s3
  have hb := hms.bl s hs
  rw [show sideB m t s s = oldB m t s by simp [sideB]] at hb
  obtain ⟨hl0, hbk⟩ := hb
  have hel := hx.el
  rw [hl0] at hel
  have hnl : (newB m t s).length = (css m t s).length := by simp [newB]
  refine ⟨by rw [hx.len, hl0, List.length_append, hnl], fun i hi => ?_⟩
  rw [List.length_append, hnl] at hi
  have e1 := elems_get hel hi
  by_cases hio : i < (oldB m t s).length
  · rw [List.getElem_append_left hio]
    refine BlockAt.move (hbk i hio) (fun o ho => ?_) (fun a ha => ym_keep hs hx ha)
      (fun a ha => ym_succ hpre hms hs hx ha)
    rw [List.getElem?_append_left (by simp [elems]; exact hio), elems_get rfl hio] at e1
    have e2 := congrArg (·[o]?) (Option.some.inj e1)
    simp only [elem_get _ _ ho] at e2
    rw [blk_off, blk_off]
    exact (Option.some.inj e2).symm
  · have hj : i - (oldB m t s).length < (css m t s).length := by omega_only [hi, hio]
    rw [List.getElem_append_right (by omega_only [hio])]
    simp only [newB, List.getElem_map]
    refine newBlock hpre htp h hx hj fun o ho => ?_
    have hle : (elems st.data.dmem (ptrAt st.data.dmem (vo m s)) 10 (oldB m t s).length).length =
        (oldB m t s).length := by simp [elems]
    rw [List.getElem?_append_right (by rw [hle]; omega_only [hio]), hle, List.getElem?_map,
      List.getElem?_range hj] at e1
    simp only [Option.map_some] at e1
    rw [blk_off, Option.some.inj e1, elem_get _ _ ho]

end

end X86.Pilot.LayoutOf
