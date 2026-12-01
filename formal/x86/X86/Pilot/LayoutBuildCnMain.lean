module

public import X86.Pilot.LayoutBuildCnJoin
public import X86.Pilot.LayoutBuildCnWalks

/-!
# `cpu::layout::build`: the bytecode counters' dispatch (`CountsOk`)

`cnCols`: through the dispatch, column 3's window `g_pow` at each count, every other word of `q` and `virt` kept.
`countsOk`: `wC0` from `At708` to `dispatch(len, New_call_11, &closure)`, what the dispatch entry knows (`CnD`),
`dispatch`'s contract over `cnF`, and on the join column 3 written: `At127`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit X86.Pilot.LayoutBuildCnWalks
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHostV] {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d d' : MachineData} {B : Bufs}

/-- **The columns with column 3 written**, through the counters' dispatch. -/
theorem cnCols (h : Pre D TP m) (hD : CnD D V m B d) (hc : ColsP (fun c => c < 3 ∨ DoneB 6 c) V m d.dmem B)
    (hj : Joined (cnF D m B) d d')
    (hf : SameOutside d.dmem d'.dmem (fun p => (cnF D m B).out d 0 (nOf d) p ∨ DispatchKit.Win D (cnF D m B) d p))
    (hwin : ∀ p, DispatchKit.Win D (cnF D m B) d p → (m.dmem.get? p).isSome) :
    ColsP (fun c => c < 4 ∨ DoneB 6 c) V m d'.dmem B := by
  have hb := hD.bd
  have nc := h.ck.nc
  have qs := h.ck.qSz
  have hpc := hb.pc
  have qO : Own m d.dmem B.Q (8 * qn m) := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have pO : Own m d.dmem B.P (8 * B.Pc) := hb.own (B.P, 8 * B.Pc) (by simp [Bufs.listF])
  have hw3 := win_in_q h (c := 3) (by rw [nc]; decide) (win3 m)
  rw [← wl3] at hw3
  have hJ := cnJoin hD hj
  have qp : 8 * qn m ≠ 0 → 8 * B.Pc ≠ 0 → Apart B.Q (8 * qn m) B.P (8 * B.Pc) := fun q0 p0 =>
    disj_idx hb.dj (i := 1) (j := 3) (by simp [Bufs.listF]) (by simp [Bufs.listF]) (by decide) q0 p0
  -- A word of `q` outside window 3 is kept.
  have hq : ∀ j < qn m, ¬(wpos0 (nv m) (ncol m) 3 ≤ j ∧ j < wpos0 (nv m) (ncol m) 3 + wl m 3) →
      word d'.dmem (B.Q + BitVec.ofNat 64 (8 * j)) = word d.dmem (B.Q + BitVec.ofNat 64 (8 * j)) := by
    intro j hj hn
    have q0 : 8 * qn m ≠ 0 := by omega
    have qnw := (qO.2 q0).2.2.2.1
    have qnw' := qnw
    unfold NoWrap at qnw'
    refine word_congr fun b hb8 => hf _ fun hx => ?_
    have hp : (B.Q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat = B.Q.toNat + (8 * j + b) := by
      rw [addr_add, toNat_add_ofNat _ _ (by omega)]
    have hinQ : InRange B.Q (8 * qn m) (B.Q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b) := by
      rw [inRange_iff qnw, hp]
      omega
    rcases hx with ho | hw
    · change cnOut m B 0 (nOf d) _ at ho
      unfold cnOut at ho
      have hn0 : 0 < wl m 3 := by unfold InRange at ho; rw [hD.nn] at ho; omega
      rw [hD.nn, wptr3, addr_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega), hp] at ho
      omega
    · have := hwin _ hw
      rw [qO.none hinQ] at this
      exact absurd this (by decide)
  -- `virt`'s words are kept.
  have hv : ∀ x, 8 * x + 8 ≤ 8 * B.Pc →
      word d'.dmem (B.P + BitVec.ofNat 64 (8 * x)) = word d.dmem (B.P + BitVec.ofNat 64 (8 * x)) := by
    intro x hx
    have p0 : 8 * B.Pc ≠ 0 := by omega
    have pnw := (pO.2 p0).2.2.2.1
    refine bufKeep pnw hf (fun a hx hin => ?_) x hx
    rcases hx with ho | hw
    · have hq' := (cn_q h hb (Nat.le_of_eq hD.nn) ho).1
      have q0 : 8 * qn m ≠ 0 := by intro h0; unfold InRange at hq'; omega
      exact apX (qp q0 p0) (qO.2 q0).2.2.2.1 pnw hq' hin
    · have := hwin _ hw
      rw [pO.none hin] at this
      exact absurd this (by decide)
  refine ⟨fun c hc' hd pos n hw i hi => ?_, fun j hj hn' => ?_, fun l hl x hx => ?_⟩
  · by_cases h3 : c = 3
    · subst h3
      rw [win3] at hw
      simp only [Win.q.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      rw [← wl3] at hi
      have := hJ i hi
      rw [wptr3, addr_add, show 8 * wpos0 (nv m) (ncol m) 3 + 8 * i = 8 * (wpos0 (nv m) (ncol m) 3 + i) by omega]
        at this
      rw [this]
      unfold cv colV
      simp
    · have hd' : c < 3 ∨ DoneB 6 c := by
        rcases hd with hd | hd
        · exact .inl (by omega)
        · exact .inr hd
      rw [hq (pos + i) (by have := win_in_q h hc' hw; omega) fun hin => ?_]
      · exact hc.1 c hc' hd' pos n hw i hi
      · have hw3' := win3 m
        rw [← wl3] at hw3'
        exact win_disj (nv := nv m) (by rw [nc]; decide) h.ck.k4 hc' (by rw [nc]; decide) h3 hw hw3'
          (j := pos + i) ⟨by omega, by omega⟩ hin
  · rw [hq j hj fun hin => ?_]
    · exact hc.2.1 j hj fun c hc' hd pos n hw => hn' c hc' (by
        rcases hd with hd | hd
        · exact .inl (by omega)
        · exact .inr hd) pos n hw
    · have hw3' := win3 m
      rw [← wl3] at hw3'
      exact hn' 3 (by rw [nc]; decide) (.inl (by decide)) _ _ hw3' hin
  · have e1 : l * steps m + x < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    rw [show 8 * (l * steps m + x) = 8 * (l * steps m + x) from rfl, hv _ (by omega)]
    have := hc.2.2 l hl x hx
    have ne : ¬outCol + l < 3 := by unfold outCol; omega
    have ne4 : ¬outCol + l < 4 := by unfold outCol; omega
    exact ⟨fun hd => this.1 (hd.resolve_left ne4 |> .inr),
      fun hd => this.2 fun hd' => hd (hd'.resolve_left ne |> .inr)⟩

end

end

end X86.Pilot.LayoutBuild
