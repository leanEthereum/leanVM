module

public import X86.Pilot.NC28Steps10
public import X86.Cfg.Tac2

/-! `NC28Steps10.xstep` again, by `X86.Cfg.Tac2` (a validation). -/

namespace X86.Cfg.Tac2CheckXstep

open X86.Sym X86.Pilot X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.NC28Steps2 X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7 X86.Pilot.NC28Steps8
open X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10

@[expose] public section

variable [Host]

theorem xstep {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (hj : j < 7) (st : MachineState) (hX : X194 k m b t q j st) :
    Eventually (step1 Host.exe) (X194 k m b t q (j + 1)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hX.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨c1, -⟩ := chunkB hpre hX.lt
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 194)).toBitVec
  have hwf : E.WF := by env_with [mapG hpre hk, mapSA hpre hk] [g2]
  have hm : Match E (SX j) st.data := by match_with using [SX, fr, F0] [hX.rsp, hB.fx.rbp, hX.r12, hX.r13] [hga]
  obtain ⟨l, heq, hl⟩ := xLeaf hj
  ok_split hl with s0 hc hdi hsi hdx h12 h13 hkp hxs hww hrg
  unfold callOk at hc
  unfold xsOk at hxs
  ok_split hc with hsp hbp
  ok_split hxs with x0 x1
  walk_open hp heq hwf hX.pc hm stops [s0] [] [] as st1 hm1 hc1 hpc1
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by lim_dec)
  have hW1 := ww_keep hpre hf1 (by lim_dec) (by reg_fast [hB.fx.rbp] []) hm1.df (hm1.kept hwf) hW (by lim_dec)
    (by lim_dec)
  have hcl : cAt m t q + (j + 1) < 2 ^ 64 := by
    have := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt; unfold strd at c1; omega
  refine xcall (j := j + 1) hxat hpre hpc1 hW1 hX.lt (by reg_fast [] []) (by reg_fast [hX.r15] [])
    (by reg_fast [hX.rbx] []) (by reg_fast [hX.r14, addN] []) fun st2 hpc2 hsp2 hax hdx2 hW2 hcs2 hf2 => .done _ ?_
  refine ⟨hpc2, hX.lt, by omega, hsp2, hax, hdx2, by reg_fast [hX.rbx] [], by reg_fast [] [], by reg_fast [] [],
    by reg_fast [hX.r14] [], by reg_fast [hX.r15] [], hW2, ac_keep hpre (ac_keep hpre hX.ac hf1 (by lim_dec)) hf2
    (by decide), ch_keep hpre (ch_keep hpre hX.ch hf1 (by lim_dec) (by lim_dec)) hf2 (by decide) (by decide),
    pc_keep hpre (pc_keep hpre hX.pz hf1 (by lim_dec)) hf2 (by decide), fun j' hj' h hh => ?_⟩
  rw [fwL hpre hf2 (lim := [(0, 0, 120)]) (lo := 120) (hi := 3712) (by decide) (by omega) (by omega) (by omega)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj') with hlt | rfl
  · rw [fwL hpre hf1 (lo := 1632 + 16 * j') (hi := 1648 + 16 * j') (by lim_dec) (by omega) (by omega) (by omega)]
    exact hX.xr j' hlt h hh
  · refine (hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl (by omega)).trans ?_
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · rw [show 1632 + 16 * j' + 8 * 0 = 1632 + 16 * j' by omega, x0]; exact hX.rax
    · rw [show 1632 + 16 * j' + 8 * 1 = 1640 + 16 * j' by omega, x1]; exact hX.rdx

end

end X86.Cfg.Tac2CheckXstep
