module

public import X86.Pilot.FvPOutA

/-!
# `leanvm_fv_prove`: the output step

`outOk` (`FvPCuts.OutOk`): from the encodings' return (1547), the walk `wA` checks the output's capacity and the
claims' length: too small (or the length not a `u32`), the error's tail (`errStart`); else the length and the claims
written (`sB`), the proof copied (`s1631`), the success's tail (`okTail`). The model's answer is `encodeOutput` of the
encodings (`ans_eq`).
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

theorem claims_pos (o : NodeAggModel.Out) : 0 < (claimsBytes o).length := by
  unfold claimsBytes
  simp only [List.length_append, le8n, ByteVecKit.le8, List.length_map, List.length_range]
  omega

theorem proof_pos (o : NodeAggModel.Out) : 0 < (proofBytesO o).length := by
  unfold proofBytesO
  simp only [List.length_append, le8n, ByteVecKit.le8, List.length_map, List.length_range]
  omega

section
variable [XHost] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- A pending `free`'s block: not wrapping, not data memory at the entry. -/
theorem frP_facts {d : MachineData} {p : BitVec 64} (h : PdOk K m d (frP p)) :
    NoWrap p (szOf d.dmem p) ∧ ∀ i < szOf d.dmem p, m.dmem.get? (p + BitVec.ofNat 64 i) = none := by
  have hq := h.q
  have hb := h.blk
  have e1 : reg (vm m d (frP p)) .rdi = p := vm_rdi _ _ _
  have e2 : (vm m d (frP p)).dmem = d.dmem := vm_dmem _ _ _
  refine ⟨?_, fun i hi => hb (p, szOf d.dmem p) ?_ i hi⟩
  · have := hq.2.2.2.2.1
    rw [e1, e2] at this
    exact this
  · show (p, szOf d.dmem p) ∈ freeB (vm m d (frP p))
    unfold freeB
    rw [e1, e2]
    exact List.mem_singleton_self _

omit [XHost] [AllocModel] in
theorem ans_eq {m : MachineData} {c : CompiledV} {i : InputW} {o : NodeAggModel.Out}
    (hc : compiledOf (guestOf m) = some c) (hd : decodeW (inputOf m) = some i)
    (hr : NodeAggModel.run M.F (guestOfC c) (nodeIn (progOf c) i) = some o) :
    ans M m = encodeOutput (claimsBytes o) (proofBytesO o) (oN m) := by
  unfold ans fvModel
  simp only [hc, hd, hr]

/-- **The output step.** -/
theorem outOk {Kc : Nat} : OutOk M k K Kn Kc := by
  intro hp hc m hpre st hA
  obtain ⟨cc, ii, o, hcomp, hdec, hrun, hcE, hpE, hlen, a, n, hw, hbx, h12, hown⟩ := hA.inv
  have hs := specs hc
  have hans := ans_eq hcomp hdec hrun
  have hcpos := claims_pos o
  have hppos := proof_pos o
  generalize claimsBytes o = cb at hcE hlen hans hcpos
  generalize proofBytesO o = pb at hpE hlen hans hppos
  have hk := hA.bd.kept
  -- The point at 1547.
  let pc := word st.data.dmem (fa m 456)
  let pp := word st.data.dmem (fa m 464)
  let ccap := word st.data.dmem (fa m 6384)
  let cp := word st.data.dmem (fa m 6392)
  let ws : List (Nat × BitVec 64) := [(24, a), (40, n), (256, oP m), (264, reg m .r9), (456, pc), (464, pp),
    (472, BitVec.ofNat 64 pb.length), (6384, ccap), (6392, cp), (6400, BitVec.ofNat 64 cb.length)]
  have hws : WsOk ws := by
    intro w hw'
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw'
    unfold frame
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  have hwa : WordsAt st.data.dmem (G m) ws := by
    intro w hw'
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw _ (by simp)
    · exact hw _ (by simp)
    · exact hw _ (by simp)
    · exact hw _ (by simp)
    · rfl
    · rfl
    · exact hpE.len
    · rfl
    · rfl
    · exact hcE.len
  have hL : [frP pp, frP cp] ++ dropsT m a n (reg st.data .rbp) =
      optF pc pp ++ (optF ccap cp ++ dropsT m a n (reg st.data .rbp)) := by
    rw [optF_ne _ _ hpE.cap, optF_ne _ _ hcE.cap]; rfl
  have hT0 : TP k K m 1547 (optF pc pp ++ (optF ccap cp ++ dropsT m a n (reg st.data .rbp))) ws st :=
    ⟨hA.pc, hA.bd, hL ▸ hown, hwa⟩
  -- The encodings' blocks.
  have hOk := hown.ok
  have hfc := frP_facts (hOk (frP cp) (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  have hfp := frP_facts (hOk (frP pp) (List.mem_append_left _ (List.mem_cons_self ..)))
  have hcl' : cb.length ≤ szOf st.data.dmem cp := hcE.le
  have hpl' : pb.length ≤ szOf st.data.dmem pp := hpE.le
  have hcn : NoWrap cp cb.length := hfc.1.mono hcl'
  have hcf : ∀ i < cb.length, m.dmem.get? (cp + BitVec.ofNat 64 i) = none := fun i hi => hfc.2 i (by omega)
  have hpn : NoWrap pp pb.length := hfp.1.mono hpl'
  have hpf : ∀ i < pb.length, m.dmem.get? (pp + BitVec.ofNat 64 i) = none := fun i hi => hfp.2 i (by omega)
  -- The walk.
  have hwf := E_wf hpre hk (0 : BitVec 64)
  have hm : Match (E m st.data 0) SA st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.bd.rsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E_base m st.data 0 16).symm), hbx.trans ((fa_ptr m 6384).symm.trans (E_base m st.data 0 6400).symm),
      h12.trans ((fa_ptr m 456).symm.trans (E_base m st.data 0 472).symm), trivial⟩ trivial trivial trivial
  have l6416 := ld hpre hk hwa (o := 6400) (v := BitVec.ofNat 64 cb.length) (by simp [ws]) (by decide) 0
  have l488 := ld hpre hk hwa (o := 472) (v := BitVec.ofNat 64 pb.length) (by simp [ws]) (by decide) 0
  have l280 := ld hpre hk hwa (o := 264) (v := reg m .r9) (by simp [ws]) (by decide) 0
  have l472 := ld hpre hk hwa (o := 456) (v := pc) (by simp [ws]) (by decide) 0
  have l480 := ld hpre hk hwa (o := 464) (v := pp) (by simp [ws]) (by decide) 0
  have hcap : (reg m .r9).toNat = oN m := rfl
  ok_split fA with a0 m0 b0 r0 s0 a2 m2 b2 x2 d2 r2 s2 t2
  have rx := fA2
  rw [beq_iff_eq] at rx
  have hcl : cb.length < 2 ^ 64 := by omega
  refine walk_then hp wA hwf (by walk_ret) hA.pc hm
    ⟨fun st1 hh => ?_, fun st1 hh => ?_, fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · -- Too small.
    have hc1 : gtS.eval (E m st.data 0) = true := hh.2.1.1
    rw [gt_eval l6416 l488 hlen, l280, hcap, decide_eq_true_eq] at hc1
    have hans' : ans M m = .error .outputTooSmall := by rw [hans]; unfold encodeOutput; simp [hc1]
    obtain ⟨hT1, -⟩ := leafAt hpre hT0 hh rfl a0 m0
    refine Eventually.mono (errStart hp hpre hs hT1 ((hh.1.regs .r13 _ r0).trans l472)
      ((hh.1.regs .r14 _ s0).trans l480) (by simp [ws]) (by simp [ws]) (by simp [ws]) (by simp [ws])
      ((hh.1.regs .rbp _ b0).trans rfl) hws hans') fun _ h => .inr h
  · -- The `ud2`: unreachable.
    have hc2 : le3S.eval (E m st.data 0) = true := hh.2.1.1
    rw [le3_eval l6416 l488 hlen] at hc2
    cases hc2
  · -- Written.
    have hc3 : u32S.eval (E m st.data 0) = true := hh.2.1.1
    have hc1 : gtS.eval (E m st.data 0) = false := hh.2.1.2.2.1
    rw [u32_eval l6416 hcl, decide_eq_true_eq] at hc3
    rw [gt_eval l6416 l488 hlen, l280, hcap, decide_eq_false_iff_not] at hc1
    have hans' : ans M m = .ok (ToBytes.u32le cb.length ++ cb ++ pb) := by
      rw [hans]; unfold encodeOutput; simp [hc1, show ¬2 ^ 32 ≤ cb.length by omega]
    obtain ⟨hT1, hd1⟩ := leafAt hpre hT0 hh rfl a2 m2
    have hrax : reg st1.data .rax = BitVec.ofNat 64 cb.length <<< 32 :=
      (hh.1.regs .rax _ rx).trans (u32X_eval l6416 hc3)
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 cb.length := (hh.1.regs .rdx _ d2).trans l6416
    refine sB hp hpre hc.mc hT1 hws (by simp [ws]) (by simp [ws]) hrax hrdx hc3 (by omega)
      (by rw [hd1]; exact hcE.bytes) hcn hcf hcpos fun st2 hT2 hc2 h12' h32 hob hsc2 => ?_
    have hpb2 : BytesAt st2.data.dmem pp pb := fun i hi => by
      rw [hsc2 _ (fresh_notScr hpre (hpf i hi)), hd1]; exact hpE.bytes i hi
    refine s1631 hp hpre hc.mc hT2 hws (ob := ToBytes.u32le cb.length ++ cb) ?_
      ((hc2 .r14 rfl (by decide)).trans ((hh.1.regs .r14 _ s2).trans l480))
      ((hc2 .r15 rfl (by decide)).trans ((hh.1.regs .r15 _ t2).trans l488)) hob
      (by simp [ToBytes.u32le] <;> omega) hpb2 hpn hpf hppos fun st3 hT3 hc3' hob3 hw3 => ?_
    · rw [h12']; simp [ToBytes.u32le] <;> omega
    have hcs : ∀ r, calleeSaved r = true → r ≠ .r12 → reg st3.data r = reg st1.data r := fun r hr hne =>
      (hc3' r hr).trans (hc2 r hr hne)
    refine Eventually.mono (okTail hp hpre hs hT3 ((hcs .r13 rfl (by decide)).trans ((hh.1.regs .r13 _ r2).trans l472))
      ((hcs .r14 rfl (by decide)).trans ((hh.1.regs .r14 _ s2).trans l480)) (hw3.trans h32) (by simp [ws])
      (by simp [ws]) (by simp [ws]) ((hcs .rbp rfl (by decide)).trans ((hh.1.regs .rbp _ b2).trans rfl)) hws hans' ?_
      hob3 (by simp [ToBytes.u32le] <;> omega)) fun _ h => .inl h
    refine (hcs .rbx rfl (by decide)).trans ((hh.1.regs .rbx _ x2).trans ?_)
    apply BitVec.eq_of_toNat_eq
    rw [tot_eval l6416 l488 hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp [ToBytes.u32le] <;> omega)]
    simp [ToBytes.u32le]
    omega
  · -- Not a `u32`.
    have hc3 : u32S.eval (E m st.data 0) = false := hh.2.1.1
    have hc1 : gtS.eval (E m st.data 0) = false := hh.2.1.2.2.1
    rw [u32_eval l6416 hcl, decide_eq_false_iff_not] at hc3
    rw [gt_eval l6416 l488 hlen, l280, hcap, decide_eq_false_iff_not] at hc1
    have hans' : ans M m = .error .outputTooSmall := by
      rw [hans]; unfold encodeOutput; simp [hc1, show 2 ^ 32 ≤ cb.length by omega]
    obtain ⟨hT1, -⟩ := leafAt hpre hT0 hh rfl a2 m2
    refine Eventually.mono (errStart hp hpre hs hT1 ((hh.1.regs .r13 _ r2).trans l472)
      ((hh.1.regs .r14 _ s2).trans l480) (by simp [ws]) (by simp [ws]) (by simp [ws]) (by simp [ws])
      ((hh.1.regs .rbp _ b2).trans rfl) hws hans') fun _ h => .inr h

end

end

end X86.Pilot.FvPOut
