module

public import X86.Auto.ApMS3
public import X86.Auto.ApMSq
public import X86.Auto.ApMC
public meta import X86.Auto.ApMS3
public meta import X86.Sym

/-!
# `apply_map`: turn 0's square (`try_map`)
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem zOf_eq {d : MachineData} (hsp : rspOf d = W m + 24#64) : ReduceMap.zOf d = W m + BitVec.ofNat 64 8 := by
  unfold ReduceMap.zOf
  rw [hsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

/-- `try_map`'s precondition at a call with RSP at `W + 24`, `out` at `W + 32`, the staged words at `W + 128`. -/
theorem rmPre (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hsp : rspOf d = W m + 24#64)
    (hdi : reg d .rdi = W m + 32#64) (hsi : reg d .rsi = W m + 128#64) : RMap.PreV d := by
  have h := (hpre.sep.kept hk).pieces (ns := [288, 256, 16]) (no := 1) rfl rfl (P := [(0, 32, 16), (0, 8, 24)])
    (Q := [(0, 128, 32)]) (by decide +kernel)
  have ez := zOf_eq hsp
  refine ⟨h.congr ?_ ?_, ?_⟩
  · simp only [pc, ownC, roC, List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]
    rw [show ReduceMap.outOf d = _ from hdi, ez]
  · simp only [pc, ownC, roC, List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.cons_append,
      List.nil_append, List.map_cons, List.map_nil]
    rw [show ReduceMap.inOf d = _ from hsi]
  · have h1 := hpre.sp
    show 16 ≤ (rspOf d).toNat
    rw [hsp, toNat_add_ofNat _ _ (by have := nwW hpre; unfold NoWrap at this; omega)]
    omega

/-- A frame word of the leaf's store, as its term evaluated. -/
theorem s4 (hp : Placed code k) (hpre : PreV m)
    (hrm : Spec (Labels.label X86.Code.F.Try_map_d5110cf3.sym) ReduceMap.Pre ReduceMap.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 280 [] c4 (IM 0 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c5
      (fun g' d => (IM 0 m g' d ∧ IZ m g' d) ∧ g' 21 = g 21) g' st') st := by
  obtain ⟨⟨hK, hW, h21, hj, hacc, hbase⟩, hprod⟩ := id hA.p
  refine At2H.walkA hp hA rfl (halF hpre) w4 (by constructor <;> walk_ret) ?_
  auto_leaves call (
    first
    | (auto_callW hA (RMap.specV hrm) ok45 (fun g' d => (IM 0 m g' d ∧ IZ m g' d) ∧ g' 21 = g 21)
       all_goals
         auto_args hA hm [.rdi, .rsi, .rsp] with (W m)
       · exact rmPre hpre hk hsp hdi hsi
       · have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 24 := hsp
         have hf : SameOutside st1.data.dmem st2.data.dmem (FrP (W m) [(32, 16), (8, 16)]) :=
           hq.post.same.mono fun a ⟨c, hc, hin⟩ => by
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl
             · exact ⟨(32, 16), by simp, by rw [show ReduceMap.outOf st1.data = _ from hdi] at hin; exact hin⟩
             · exact ⟨(8, 16), by simp, by rw [zOf_eq hsp] at hin; exact hin⟩
         exact ⟨At2H.footFr hA rfl hsp' (by decide) hf, hq.post.saved⟩
       · have hsp' : rspOf st1.data = W m + BitVec.ofNat 64 24 := hsp
         have hf : SameOutside st1.data.dmem st2.data.dmem (FrP (W m) [(32, 16), (8, 16)]) :=
           hq.post.same.mono fun a ⟨c, hc, hin⟩ => by
             simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl
             · exact ⟨(32, 16), by simp, by rw [show ReduceMap.outOf st1.data = _ from hdi] at hin; exact hin⟩
             · exact ⟨(8, 16), by simp, by rw [zOf_eq hsp] at hin; exact hin⟩
         have hs1 : Wr m st1.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
         have hW2 : Wr m st2.data.dmem := Wr.fr hpre hs1 (L := [(32, 16), (8, 16)]) (by decide) hf
         have e := ev_stage (c4.envAt k g st.data) (g 24) (g 25) rfl rfl
         have w0 := At2H.frWord hA hm (sz := 288) rfl (o := 128) (by decide) (t := t128) (by decide +kernel)
         have w1 := At2H.frWord hA hm (sz := 288) rfl (o := 136) (by decide) (t := t136) (by decide +kernel)
         have w2 := At2H.frWord hA hm (sz := 288) rfl (o := 144) (by decide) (t := t144) (by decide +kernel)
         have w3 := At2H.frWord hA hm (sz := 288) rfl (o := 152) (by decide) (t := t152) (by decide +kernel)
         have q0 := hq.q0 0 (by decide)
         have q1 := hq.q0 1 (by decide)
         rw [show ReduceMap.outOf st1.data = _ from hdi, show ReduceMap.inOf st1.data = _ from hsi] at q0 q1
         simp only [← add_ofNat_add, Nat.reduceMul, Nat.reduceAdd] at q0 q1
         have w0' : word st1.data.dmem (W m + BitVec.ofNat 64 128) = _ := w0
         have w1' : word st1.data.dmem (W m + BitVec.ofNat 64 136) = _ := w1
         have w2' : word st1.data.dmem (W m + BitVec.ofNat 64 144) = _ := w2
         have w3' : word st1.data.dmem (W m + BitVec.ofNat 64 152) = _ := w3
         refine ⟨⟨⟨⟨hK, hW2, h21, hj, hacc, hbase⟩, hprod⟩, ?_, ?_⟩, rfl⟩
         · show word st2.data.dmem (W m + BitVec.ofNat 64 32) = (sqP (g 24, g 25)).1
           rw [q0, w0', w1', e.1, e.2.1]
           rfl
         · show word st2.data.dmem (W m + BitVec.ofNat 64 40) = (sqP (g 24, g 25)).2
           rw [q1, w2', w3', e.2.2.1, e.2.2.2]
           rfl)
    | (auto_callW hA (RMap.specV hrm) ok45' (fun g' d => (IM 0 m g' d ∧ IZ m g' d) ∧ g' 21 = g 21)
       all_goals exact (flagBad _ hl rfl).elim))

end

end

end X86.Auto.ApM
