module

public import X86.Pilot.AHxInvKit

/-!
# `apply_hint`, arm 14: the inverse put

`invTail`: back from `F128::inv` (directive 45) with the inverse in RDX:RAX, `w45` jumps to `Mem::put` on cell
`c2` (`AHx.tailPut`).
-/

namespace X86.Pilot.AHxInv

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PBits X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages

@[expose] public section

variable [AllocModel] [XHostV]

theorem invTail {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : ApplyHint.Pre m)
    (hb : BP m) (hlt1 : c1 m < 2 ^ 28) (hlt2 : c2 m < 2 ^ 28) (hnz : vE m ≠ (0#64, 0#64)) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 45)) (hsp2 : rspOf st2.data = R 208 m + BitVec.ofNat 64 8)
    (hcf2 : CallFrame m (R 208 m) (ApplyHint.ws m) st2.data) (hbp : reg st2.data .rbp = MOf m)
    (h14 : reg st2.data .r14 = BitVec.ofNat 64 (c2 m))
    (hax : reg st2.data .rax = (F128Inv.invF128 (vE m).1 (vE m).2).1)
    (hdx : reg st2.data .rdx = (F128Inv.invF128 (vE m).1 (vE m).2).2)
    (hf : SameOutside m.dmem st2.data.dmem (Win m)) :
    Eventually (stepX) (fun s => s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧ Q m s.data) st2 := by
  have hs := hpre.stk
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hM := hb.mem
  have hBm2 : Mapped st2.data.dmem (R 208 m) 216 := hBm0.of_kept hcf2.kept
  let E2 := Env.ofMachine st2.data [(R 208 m, 216)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hBm2, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 S45 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w45_ok with di4 si4 dx4 cx4 sp4 pop4 ww4 rg4
  walk_open hp w45 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
  have hfw3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) :=
    (hm3.sameOutside_within hwf2 ww4).mono fun q ⟨p, hp, _⟩ => by simp at hp
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf2
  have hsp3 : rspOf st3.data = rspOf m := (hm3.regs .rsp _ sp4).trans ((eval_ptr rfl 208).trans (r_add 208 m))
  have hdi3 : reg st3.data .rdi = MOf m := (hm3.regs .rdi _ di4).trans hbp
  have hsi3 : reg st3.data .rsi = BitVec.ofNat 64 (c2 m) := by
    refine (hm3.regs .rsi _ si4).trans ?_
    show UnOp.apply .trunc .W32 (reg st2.data .r14) = _
    rw [h14, Store.trunc32, BitVec.toNat_ofNat]
    congr 1
    omega
  have hdx3 : reg st3.data .rdx = (F128Inv.invF128 (vE m).1 (vE m).2).1 := (hm3.regs .rdx _ dx4).trans hax
  have hcx3 : reg st3.data .rcx = (F128Inv.invF128 (vE m).1 (vE m).2).2 := (hm3.regs .rcx _ cx4).trans hdx
  have hxo : xOf m = F128Inv.invF128 (vE m).1 (vE m).2 := by unfold xOf; simp only [hnz, ↓reduceIte]
  have hc2n : (reg st3.data .rsi).toNat = c2 m := by rw [hsi3, BitVec.toNat_ofNat]; omega
  have hv : (reg st3.data .rdx, reg st3.data .rcx) = xOf m := by rw [hdx3, hcx3, hxo]
  have hra : word st3.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have e := hcf2.word_at (o := 208) (v := word m.dmem (rspOf m)) (by simp [ApplyHint.ws])
    rw [r_add 208 m] at e
    exact (hfw3.word fun _ _ h => h).trans e
  refine (AHx.tailPut hput hM hpc3 hsp3 hdi3 (by rw [hc2n]; omega) (exit_saved hm3 rfl hBm2 pop4 hpops hkeep)
    (hm3.df.trans hcf2.df) hra ((hf.trans hfw3).mono fun q h => h.elim id False.elim)
    (hcf2.kept.trans (hm3.kept hwf2)) (by rw [hc2n, hv]; exact hb.fit hlt1 hlt2)).mono
    fun s ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ _ mw hpm => h3 mw (by rw [hc2n, hv]; exact hpm), h4⟩

end

end X86.Pilot.AHxInv
