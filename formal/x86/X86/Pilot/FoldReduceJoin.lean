module

public import X86.Pilot.FoldReduceSlots

/-!
# `fold_reduce`: `dispatch`'s precondition and the join

`dispatch`'s precondition over `famG` at the call (`preD`): its stack inside the entry's, apart from the inputs and
the buffer; the ranges' slots inside the buffer, apart from the inputs (fresh against the entry's data memory) and from
each other; the tasks from `New_call_29`'s contract. On the join every slot below `blocks` holds its block's first hit
(`slots`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV] {D : Nat} {m d : MachineData} {p : BitVec 64}

/-- The slots of `s..e` within the buffer. -/
theorem slotR_eq (h : Pre D m) (hA : AtCall D m p d) (s e : Nat) :
    slotR d s e = (p + BitVec.ofNat 64 (16 * s), 16 * (e - s)) := by
  unfold slotR
  rw [(vals h hA).out]

/-- A slot's word through a range's agreement. -/
theorem slot_word (h : Pre D m) (hA : AtCall D m p d) {s e i : Nat} (h1 : s ≤ i) (h2 : i < e) (he : e ≤ nb m)
    {dm dm' : DataMem} (hag : ∀ q, famG.out d s e q → dm'.get? q = dm.get? q) {o : Nat} (ho : o + 8 ≤ 16) :
    word dm' (p + BitVec.ofNat 64 (16 * i + o)) = word dm (p + BitVec.ofNat 64 (16 * i + o)) := by
  have hV := vals h hA
  have pnw := hA.own.1
  have a1 : NoWrap (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := pnw.shift (by omega) (by omega)
  have ag : ∀ q, InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q → dm'.get? q = dm.get? q :=
    fun q hq ↦ hag q ⟨by rw [hV.n]; exact he, by rw [slotR_eq h hA]; exact hq⟩
  have w := word_of_agree a1 (o := 16 * (i - s) + o) (by omega) ag
  have e1 : p + BitVec.ofNat 64 (16 * s) + BitVec.ofNat 64 (16 * (i - s) + o) = p + BitVec.ofNat 64 (16 * i + o) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * s + (16 * (i - s) + o) = 16 * i + o by omega]
  rw [e1] at w
  exact w

/-- **Every slot below `blocks`** on the join. -/
theorem slots (h : Pre D m) (hA : AtCall D m p d) {d' : MachineData} (hj : Joined famG d d') :
    ∀ b, b < nb m → Res m p b d'.dmem := by
  have hN := nums h
  have hV := vals h hA
  have each := hj.each (Res := fun b dm ↦ Res m p b dm)
    (fun s e m1 m1' hs he hi ho b h1 h2 ↦ by
      have he' : e ≤ nb m := hV.n ▸ he
      have hS := same h hA hi hs he'
      have hb := ho.1.1 b (by rw [hS.s]; exact h1) (by rw [hS.e]; exact h2)
      exact res_of hN hS (by omega) hb.1 hb.2.1 hb.2.2)
    fun s e i dm dm' h1 h2 he hag hr ↦ by
      have he' : e ≤ nb m := hV.n ▸ he
      have w0 := slot_word h hA h1 h2 he' hag (o := 0) (by decide)
      have w8 := slot_word h hA h1 h2 he' hag (o := 8) (by decide)
      rw [Nat.add_zero] at w0
      have e8 : p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 = p + BitVec.ofNat 64 (16 * i + 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold Res
      rw [e8, w0, w8]
      unfold Res at hr
      rw [e8] at hr
      exact hr
  intro b hb
  exact each b (by rw [hV.n]; exact hb)

/-- **`dispatch`'s precondition** at the call. -/
theorem preD (h : Pre D m) (hA : AtCall D m p d) (hG : Spec (Labels.label taskL) GrindTask.Pre GrindTask.Post)
    (hc : callOf d = Labels.label taskL) : DispatchKit.Pre D famG d := by
  have hN := nums h
  have hV := vals h hA
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  have wnw := h.wNw
  unfold NoWrap at wnw
  unfold Z at zR kN wnw
  have hrsp : (rspOf d).toNat = (rspOf m).toNat - 112 := by rw [hA.rsp, bN]
  have hW : (stackWin (D + 2928) d).toNat = (rspOf m).toNat - 112 - (D + 2928) := by
    unfold stackWin
    rw [toNat_below (by rw [hrsp]; lia), hrsp]
  have pnw := hA.own.1
  unfold NoWrap at pnw
  have wm : Mapped m.dmem (stackWin (D + 2928) d) (D + 2928 + 8) :=
    mapped_sub h.wMap h.wNw (by rw [hW, kN]; lia) (by rw [hW, kN]; unfold Z; lia)
  have inQ : ∀ q, famG.ro d q → ∃ x ∈ frL m ++ insE m, InRange x.1 x.2 q := fun q ⟨x, hx, hq⟩ ↦
    ⟨x, by rw [← insQ_eq hV]; exact hx, hq⟩
  -- A byte of the inputs was data memory at the entry.
  have roM : ∀ q, famG.ro d q → (m.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨x, hx, hq⟩ := inQ q hq
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o, hx1, ho, -, -⟩ := frL_sub hx
      obtain ⟨b0m, -, -, -⟩ := reg0 h
      rw [hx1] at hq
      exact mapped_in (b0m.shift ho) hq
    · exact mapped_in (h.ins x hx).1 hq
  -- A range's slots inside the buffer.
  have outB : ∀ s e q, famG.out d s e q → s < e → InRange p (16 * nb m) q := fun s e q ⟨he, hq⟩ hs ↦ by
    rw [slotR_eq h hA] at hq
    rw [hV.n] at he
    exact hq.widen (by lia) hA.own.1 (by lia)
  have outN : ∀ q, InRange p (16 * nb m) q → ¬ (m.dmem.get? q).isSome := fun q hq hs ↦ by
    rw [fresh_none hA.own hq] at hs
    exact absurd hs (by decide)
  have hstk : StackOk d (D + famG.S) := by
    show StackOk d (D + 2928)
    exact ⟨by rw [hrsp]; lia, by rw [hrsp]; lia, wm.of_kept hA.cf.kept⟩
  refine ⟨hstk, by rw [hrsp]; have := h.al; lia, hA.df, fun q hq hx ↦ ?_, fun s e q hs he hq ↦ ?_,
    fun s1 e1 s2 e2 q h1 hle h2 he2 r1 r2 ↦ ?_, tasks h hA hG hc⟩
  · -- The window misses the inputs and the outputs.
    change InRange (stackWin (D + 2928) d) (D + 2928 + 8) q at hq
    have hq1 := inN (by rw [hW]; lia) hq
    rw [hW] at hq1
    rcases hx with hx | hx
    · obtain ⟨x, hx, hxq⟩ := inQ q hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨o, hx1, ho, hp, ho16⟩ := frL_sub hx
        obtain ⟨-, b0n, -, -⟩ := reg0 h
        have hb0 := b0n
        unfold NoWrap at hb0
        rw [hx1] at hxq
        have := inN (by rw [toNat_add_ofNat _ _ (by lia)]; lia) hxq
        rw [toNat_add_ofNat _ _ (by lia)] at this
        lia
      · obtain ⟨-, xn, xk, -⟩ := h.ins x hx
        unfold NoWrap at xn
        unfold Apart at xk
        unfold Z at xk
        have := inN xn hxq
        rw [kN] at xk
        lia
    · exact outN q (outB 0 (nOf d) q hx (by rw [hV.n]; have := hN.nb1; lia)) (mapped_in wm hq)
  · -- A range's slots inside the buffer, apart from the inputs.
    have hin := outB s e q hq hs
    refine ⟨⟨by rw [hV.n]; lia, ?_⟩, fun hr ↦ outN q hin (roM q hr)⟩
    rw [slotR_eq h hA, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hV.n]
    exact hin
  · -- Two ranges apart.
    obtain ⟨-, q1⟩ := r1
    obtain ⟨-, q2⟩ := r2
    rw [slotR_eq h hA] at q1 q2
    rw [hV.n] at he2
    have m1 : 16 * e1 ≤ 16 * s2 := Nat.mul_le_mul_left _ hle
    have m2 : 16 * e2 ≤ 16 * nb m := Nat.mul_le_mul_left _ he2
    have q1' := inN (by rw [toNat_add_ofNat _ _ (by lia)]; lia) q1
    have q2' := inN (by rw [toNat_add_ofNat _ _ (by lia)]; lia) q2
    rw [toNat_add_ofNat _ _ (by lia)] at q1' q2'
    lia

end

end

end X86.Pilot.FoldReduce
