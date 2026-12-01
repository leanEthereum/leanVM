module

public import X86.Auto.ApMS6
public import X86.Auto.CallKit
public import X86.Auto.ViewContract
public meta import X86.Auto.ApMS6
public meta import X86.Sym

/-!
# `apply_map`: turn 1's call to `mul`
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

theorem s7 (hp : Placed code k) (hpre : PreV m)
    (hmul : Spec (Labels.label X86.Code.F.Field_mul_34eb0621.sym) FieldMul.Pre FieldMul.Post)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 280 [] c7 (fun g' d => IH 1 m g' d ∧ FlagOK g') g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c8
      (fun g' d => (IM 1 m g' d ∧ FlagOK g') ∧ g' 21 = g 21) g' st') st := by
  obtain ⟨⟨hK, hW, h21, hj, hacc, hbase⟩, hfl⟩ := id hA.p
  refine At2H.walkA hp hA rfl (halF hpre) w7 (by walk_ret) ?_
  auto_leaves call (
    auto_callW hA hmul ok78 (fun g' d => (IM 1 m g' d ∧ FlagOK g') ∧ g' 21 = g 21)
    all_goals
      auto_args hA hm [.rdi, .rsi, .rdx, .rcx, .rsp] with (W m)
    · have hsp' : rspOf st1.data = W m + 24#64 := hsp
      unfold FieldMul.Pre
      pre_c (hpre.sep.kept hk) [hsp']
      all_goals first | exact hpre.tAl | omega
    · exact ⟨fun _ _ => by rw [hq.2.2.1], hq.2.2.2⟩
    · have hs1 : Wr m st1.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))
      have hi : oT 1 + jN m 1 g < 16 := by rw [oT1]; omega
      have l0 := ldEl hpre hA rfl hW hi h21 (o := 0) (by decide)
      have l8 := ldEl hpre hA rfl hW hi h21 (o := 8) (by decide)
      rw [Nat.add_zero] at l0
      have hT : word128 st1.data.dmem FieldMul.tableAddr = EqTableSerial.gSpill := by
        rw [word128_congr (d := m.dmem) (fun j hj => ?_)]
        · exact hpre.tV
        · exact (keep hpre hs1 (j := 2) (c := (T, 16)) rfl (by decide)) _ (in_off _ hj)
      have key : (st2.data.regs.get64 .rax, st2.data.regs.get64 .rdx) =
          mulP (chP m (oT 1 + jN m 1 g)).1 (chP m (oT 1 + jN m 1 g)).2 (g 24) (g 25) := by
        have hp := LMA.prodEq (chP m (oT 1 + jN m 1 g)).1 (chP m (oT 1 + jN m 1 g)).2 (g 24) (g 25)
        show (reg st2.data .rax, reg st2.data .rdx) = _
        rw [show reg st2.data .rax = _ from hq.1, show reg st2.data .rdx = _ from hq.2.1]
        unfold FieldMul.prod FieldMul.a FieldMul.b
        rw [hT, show reg st1.data .rdi = _ from hdi, show reg st1.data .rsi = _ from hsi,
          show reg st1.data .rdx = _ from hdx, show reg st1.data .rcx = _ from hcx, l0, l8]
        exact Prod.ext hp.1 hp.2
      unfold IM IH Keep
      exact ⟨⟨⟨⟨hK, by rw [hq.2.2.1]; exact hs1, h21, hj, hacc, hbase⟩, key⟩, hfl⟩, rfl⟩)

end

end

end X86.Auto.ApM
