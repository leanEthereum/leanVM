module

public import X86.Pilot.AHxLcLoop
public import X86.Pilot.AHxTail
public import X86.Pilot.ApplyHintOom

/-!
# `apply_hint`, arm 8: the log and the tail

`step651`: from 651, `w651` (`floor` for a word below 2, else `max(log, floor)`) to 690. `step690`: `w690`: the
`Fault::OutOfMemory` tail (`ApplyHint.oom` against the machine at 690, then `oomM`: a box after the reference memory)
when `dst + fp` passes `MAX_CELLS`; else `g_pow(log)` (its tables those of the reference memory), `w715` and the tail
jump to `put` (`AHx.tailPut` against the machine at the jump, its effect composed with the window's from the reference
memory).
-/

namespace X86.Pilot.AHxLc

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN memEff_trans)
open X86.Pilot.AHxLimb (N fr_win fr_map exit_regsW)
open X86.Pilot.AHxBd (withMem BoxM)
open X86.Pilot.ExecScalarsDerefA (gpL gpT gpowM_eq)
open X86.Pilot.AHxWe (tlo_len thi_len)

@[expose] public section

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- **The `Fault::OutOfMemory` tail's box** from a machine `x` whose memory changed since `e` in the window only: a box
after `e`. -/
theorem oomM {m : MachineData} {e y : DataMem} (hA : MemAt N (withMem m e) (MOf m)) {x d' : MachineData}
    (hfx : SameOutside e x.dmem (WinN N m)) (hkx : Kept e x.dmem) (h : Oom (withMem m y) x d') :
    BoxM m (withMem m e) d' (reg d' .rax) 6 := by
  obtain ⟨h0, h16, hF, hAd, h6, hfr, -⟩ := h
  have hFe : Fresh e d'.dmem (reg d' .rax) 56 := KWordAt.fresh_of hkx hF
  have hl : ∀ q, live x.dmem q = live e q := live_eq hfx (AHxBd.base_notWinN (a := withMem m e) hA rfl)
  refine ⟨⟨h0, h16, hFe, hAd.new, h6⟩, (hfx.trans hfr).mono fun q h => ?_, fun q hq => ?_⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · refine .inr (.inr ?_)
      obtain ⟨i1, i2⟩ := inRange_eq h
      rw [← i2]
      exact hFe.2.1 _ i1
    · exact .inr (.inl h)
    · exact .inl (AHxLimb.win_n (m := withMem m e) hA (w224_win (AHxLimb.mem8 (m := withMem m e) hA) h))
  · have hq' : (e.get? q).isSome := hq
    have hne : q ≠ reg d' .rax := fun he => by
      have h0' := hFe.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at h0'
      rw [h0'] at hq'
      exact absurd hq' (by decide)
    rw [hAd.keep q hne, hl]
    rfl

theorem step651 {k : Nat} (hp : Placed code k) {m : MachineData} {e : DataMem} {K : Nat}
    (hL : LC m e K) {st : MachineState} (hH : H651 k m e K st) : Eventually (stepX) (H690 k m e K) st := by
  have hK := hH.lk
  have mF : Mapped st.data.dmem (R 208 m) 216 ∧ NoWrap (R 208 m) 216 :=
    fr_map (m := withMem m e) hL.mem (fun q _ h => hK.kp q h)
  let E := Env.ofMachine st.data [(R 208 m, 216)] (fun _ => 0) (Host.addrOf (k + 690)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨mF, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w651_ok with bp0 sp0 r120 r130 r140 ww0 rg0 bp1 sp1 r121 r131 r141 ww1 rg1
  have h14 : E.regs .r14 = (wdM m K).1 := hH.r14
  have hbp : E.regs .rbp = (wdM m K).2 := hH.rbp
  have h52 : E.load 0 52 4 = flW m := (load_eqN (r := 0) rfl mF.1 (by decide)).trans hK.w52
  have hlt : ltS.eval E = ltB (wdM m K).1 (wdM m K).2 := lt_eval h14 hbp
  have h128 : (Sym.load 0 128 8).eval E = dsW m := (load_eq (r := 0) rfl mF.1 (by decide)).trans hK.w128
  have h32 : (Sym.load 0 32 4).eval E = BitVec.ofNat 64 (fpOf m) :=
    (load_eqN (r := 0) rfl mF.1 (by decide)).trans hK.w32
  have h24 : (Sym.load 0 24 8).eval E = MOf m := (load_eq (r := 0) rfl mF.1 (by decide)).trans hK.w24
  walk_open hp w651 hwf hH.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `max(log, floor)`
    have hl : ltB (wdM m K).1 (wdM m K).2 = false := by
      have h : (!ltS.eval E) = true := hc1.1
      rw [hlt] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hK1 := hK.keep hf (fun _ h => h.elim) (fun _ _ _ _ h => h) (hm1.kept hwf) hm1.df
    exact .done _ ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), (hm1.regs .r12 _ r120).trans h128,
      (hm1.regs .r13 _ r130).trans (lg_eval h14 hbp h52 hl), (hm1.regs .r14 _ r140).trans h32,
      (hm1.regs .rbp _ bp0).trans h24, hK1.ws, hK1.df, hK1.so, hK1.kp⟩
  · -- `floor`
    have hl : ltB (wdM m K).1 (wdM m K).2 = true := by
      have h : (!ltS.eval E) = false := hc1.1
      rw [hlt] at h
      simpa using h
    have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
    have hK1 := hK.keep hf (fun _ h => h.elim) (fun _ _ _ _ h => h) (hm1.kept hwf) hm1.df
    refine .done _ ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8), (hm1.regs .r12 _ r121).trans h128,
      (hm1.regs .r13 _ r131).trans ?_, (hm1.regs .r14 _ r141).trans h32,
      (hm1.regs .rbp _ bp1).trans h24, hK1.ws, hK1.df, hK1.so, hK1.kp⟩
    show E.load 0 52 4 = logF (wdM m K) (flW m)
    rw [h52]
    unfold logF
    simp only [hl, ↓reduceIte]

end

end X86.Pilot.AHxLc
