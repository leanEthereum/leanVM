module

public import X86.Pilot.LeafBalancePass979V

/-!
# `prove_balance`: the views' divisions (979 to 1024)

`chain979`: from `P979`, the walks `wX0`, `wX1`, `wX2` and their three `div`s (by the width `64 chunk`, never zero) to
1024 in `SX3`, in the environment of 979 (`E979`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance

@[expose] public section

/-- The setup's environment at 979: the frame from `b0`, `__rust_alloc`'s return address. -/
def E979 [XHost] (k : Nat) (m : MachineData) (st : MachineState) : Env :=
  Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1071)).toBitVec

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

omit [AllocModel] in
theorem divAt (hp : Placed code k) :
    (divD .W64 .rdi :: code.drop 1024).IsInfixAt Host.prog (k + 1023) :=
  List.IsInfixAt.trans (show (divD .W64 .rdi :: code.drop 1024).IsInfixAt code 1023 from ⟨[], by decide +kernel⟩) hp.1
    (List.cons_ne_nil _ _)

/-- **The three divisions** (979 to 1024). -/
theorem chain979 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st : MachineState} (h : P979 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (fun st' => Match (E979 k m st) SX3 st'.data ∧ st'.pc = Host.addrOf (k + 1024)) st := by
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by obtain ⟨g1, -⟩ := geo hpre; rw [e0]; omega
  let E := E979 k m st
  have hwf : E.WF := by env_with [⟨fM, fN⟩] [] using [E979]
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S0 st.data := by match_with using [S0, E979] [hrsp] [hal]
  have hc1 := (chunkN_le (grps L 3)).1
  have hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (chunkN (grps L 3)) := h.rax
  have hwd : wdS.eval E = BitVec.ofNat 64 (64 * chunkN (grps L 3)) := wdS_eval hax
  have hw0 : (BitVec.ofNat 64 (64 * chunkN (grps L 3))).toNat ≠ 0 := by
    rw [lt64 (by have := (chunkN_le (grps L 3)).2; omega)]; omega
  have hdiv : ∀ {S S' : SState} {d : MachineData}, Match E S d → S.reg .rdx = some (.lit 0) →
      S.reg .rdi = some wdS → divState .W64 .rdi S = some S' →
      Eventually stepX (fun st' => Match E S' st'.data ∧ st'.pc = Host.addrOf (k + 1023 + 1))
        ⟨d, Host.addrOf (k + 1023)⟩ := fun {S S' d} hmS hdx hdi hS =>
    div_ok rfl (divAt hp) hwf hmS hS (by rw [get_low, low_W64, reg_of hmS hdx]; rfl)
      (by rw [get_low, low_W64, reg_of hmS hdi, hwd]; exact hw0)
  have trap : ∀ {P : Prop}, (SBool.cmp .eq .W64 (.bin .and .W64 wdS wdS) (.lit 0)).eval E = true → P := fun e =>
    absurd (zeroS_of e) (by rw [hwd]; exact fun h0 => hw0 (by rw [h0]; rfl))
  ok_split wX0_ok with dx0 di0 ax0
  walk_open hp wX0 hwf h.pc hm [shl6N, hax] [hc1] as st1 hm1 hc hpc1
  · exact trap hc.1
  obtain ⟨d1, pc1⟩ := st1
  dsimp only at hm1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S1', hS1⟩ := Option.isSome_iff_exists.mp wX0_d
  refine (hdiv hm1 dx0 di0 hS1).bind fun st2 ⟨hm2, hpc2⟩ => ?_
  have hst1 : SX1 = S1' := by rw [SX1, lX0, hS1]; rfl
  ok_split wX1_ok with dx1 di1 ax1
  walk_open hp wX1 hwf hpc2 (hst1 ▸ hm2) [shl6N, hax] [hc1] as st3 hm3 hc3 hpc3
  · exact trap hc3.1
  obtain ⟨d3, pc3⟩ := st3
  dsimp only at hm3
  simp only [Stop.Ok] at hpc3
  subst hpc3
  obtain ⟨S2', hS2⟩ := Option.isSome_iff_exists.mp wX1_d
  refine (hdiv hm3 dx1 di1 hS2).bind fun st4 ⟨hm4, hpc4⟩ => ?_
  have hst2 : SX2 = S2' := by rw [SX2, lX1, hS2]; rfl
  ok_split wX2_ok with dx2 di2 ax2
  walk_open hp wX2 hwf hpc4 (hst2 ▸ hm4) [shl6N, hax] [hc1] as st5 hm5 hc5 hpc5
  · exact trap hc5.1
  obtain ⟨d5, pc5⟩ := st5
  dsimp only at hm5
  simp only [Stop.Ok] at hpc5
  subst hpc5
  obtain ⟨S3', hS3⟩ := Option.isSome_iff_exists.mp wX2_d
  refine (hdiv hm5 dx2 di2 hS3).mono fun st6 ⟨hm6, hpc6⟩ => ⟨?_, hpc6⟩
  have hst3 : SX3 = S3' := by rw [SX3, lX2, hS3]; rfl
  exact hst3 ▸ hm6

end

end

end X86.Pilot.LeafBalanceRound
