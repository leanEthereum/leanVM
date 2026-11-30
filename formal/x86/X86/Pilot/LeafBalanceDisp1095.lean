module

public import X86.Pilot.LeafBalanceDispGrp

/-!
# `prove_balance`: the pass's `dispatch` call (1095 to 1096)

Walk `wZ` (the call: the return address below the frame, `Call1095`), `dispatch`'s precondition for `famP`: the stack
(`D + 8200 ≤ K`), alignment and DF here; the window's and outputs' separation (`PassSep`) and the tasks' contracts
(`PassTasks`) taken. `d1095`: `D1095` from them.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K D : Nat)

/-- **The window's and the outputs' separation** at the call: `dispatch`'s `Pre` but the stack and the tasks. -/
def PassSep : Prop := ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st0 d1,
  P1095 C I k K m al be point ls lam j r L chi p st0 → Call1095 m st0.data d1 →
  (∀ q, InRange (stackWin (D + 8192) d1) (D + 8192 + 8) q → ¬(roP d1 q ∨ outP d1 0 (DispatchKit.nOf d1) q)) ∧
  (∀ s e q, s < e → e ≤ DispatchKit.nOf d1 → outP d1 s e q → outP d1 0 (DispatchKit.nOf d1) q ∧ ¬roP d1 q) ∧
  (∀ s1 e1 s2 e2 q, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ DispatchKit.nOf d1 → outP d1 s1 e1 q →
    ¬outP d1 s2 e2 q)

variable {C I k K D} {Kc Kg : Nat} {m : MachineData}

/-- **The call**: walk `wZ`, `dispatch`'s contract. -/
theorem step1095 (hKp : D + 8200 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    (hsep : PassSep C I k K D) (htk : PassTasks C I k K Kc Kg D) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
    {st : MachineState} (h : P1095 C I k K m al be point ls lam j r L chi p st) :
    Eventually stepX (P1096 C I k K D m al be point ls lam j r L chi p) st := by
  have hK : 32 ≤ K := by omega
  have hbd := h.rn.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1096)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S0 st.data := by match_with using [S0] [hrsp] [hal]
  have hreg0 : E.regions[0]? = some (b0 m, 2400) := rfl
  ok_split wZ_ok with k0 sp0 ra0 ww0 rg0
  walk_open hp wZ hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  have hsp1 : rspOf st1.data = B m - 8#64 := by
    refine ((reg_of hm1 sp0).trans (eval_ptr hreg0 24)).trans (BitVec.eq_of_toNat_eq ?_)
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega), e0, hB8]
    omega
  have hcl : Call1095 m st.data st1.data := by
    refine ⟨hsp1, fun r hr => ?_, ?_, hm1.kept hwf, hm1.df⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact reg_all hm1 k0 (by simp)
    · refine (frR hm1 hwf ww0 (r := 0) rfl rfl).mono fun q ⟨w, hw, a1, a2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      rw [X86.Sym.inRange_iff (by rw [hB8]; omega), hB8]
      omega
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by rw [hsp1, hB8]
  have hWn : (stackWin (D + 8192) st1.data).toNat = (B m).toNat - 8 - (D + 8192) := by
    unfold stackWin; rw [toNat_below (by rw [hs1]; omega_only [g1, g2, eB, hKp]), hs1]
  obtain ⟨wM, -⟩ := stack_part hpre hbd (b := stackWin (D + 8192) st1.data) (n := D + 8192 + 8)
    (by rw [hWn, g4]; omega_only [g1, g2, eB, hKp]) (by rw [hWn, g4, g5]; omega_only [g1, g2, eB, hKp])
  obtain ⟨sA, sS, sD⟩ := hsep m hpre al be point ls lam j r L chi p st st1.data h hcl
  have hP : DispatchKit.Pre D famP st1.data :=
    ⟨⟨by show D + 8192 ≤ _; rw [hs1]; omega_only [g1, g2, eB, hKp],
      by have := (B m).isLt; rw [hs1]; omega_only [this, eB], wM.of_kept (hm1.kept hwf)⟩,
      by rw [hs1]; omega_only [g1, eB],
      hm1.df.trans (hbd.df.trans hpre.stk.df), sA, sS, sD, htk hp hc m hpre al be point ls lam j r L chi p st _ h hcl⟩
  refine call_leaf hpc1 (hc.dsp famP) hP fun st2 hpc2 hsp2 hq => ?_
  refine .done _ ⟨hpc2, ?_, ⟨st, st1.data, h, hcl, hq⟩⟩
  rw [hsp2, hsp1]
  apply BitVec.eq_of_toNat_eq
  rw [X86.Sym.toNat_add_ofNat _ _ (by rw [hB8]; omega), hB8]
  omega

/-- **`D1095`** from the separation and the tasks' contracts. -/
theorem d1095 (hKp : D + 8200 ≤ K) (hsep : PassSep C I k K D) (htk : PassTasks C I k K Kc Kg D) :
    D1095 C I k K Kc Kg D :=
  fun hp hc _ hpre _ _ _ _ _ _ _ _ _ _ _ h => step1095 hKp hp hc hpre hsep htk h

end

end

end X86.Pilot.LeafBalanceRound
