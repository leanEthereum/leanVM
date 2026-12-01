module

public import X86.Auto.FRecTail2

/-!
# `fors_recover`: the return and the contract
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Auto.PfF (dmem_eq)
open X86.Code.F.Fors_fors_recover_532f93ae

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

/-- The return address over the erased entry: the hints' cells miss its slot. -/
theorem retE0 (hp : PreV hs m) : X86.retOf (E0 hs m) = X86.retOf m := by
  have hn : (W FRF m).toNat + (stack + 1872 + 8) ≤ 2 ^ 64 := hp.hv.sep.nw (W FRF m, stack + FRF + 8) (by simp [own])
  have h' : stack + 1872 ≤ (rspOf m).toNat := hp.sp
  have hX : ∀ i < 8, ¬ XH hs m (rspOf m + BitVec.ofNat 64 i) := fun i hi h =>
    hp.hv.outX (iH := 1) rfl (.inl ⟨0, rfl, by decide⟩) (c := (W FRF m, stack + FRF + 8))
      (a := rspOf m + BitVec.ofNat 64 i)
      (by
        show InRange (W FRF m) (stack + FRF + 8) _
        have e1 : (W FRF m).toNat = (rspOf m).toNat - (stack + 1872) := toNat_below h'
        have e2 : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := toNat_add_ofNat _ _ (by
          omega_only [hn, e1, h', hi])
        rw [inRange_iff (by show (W FRF m).toNat + (stack + FRF + 8) ≤ 2 ^ 64; exact hn)]
        show (W FRF m).toNat ≤ _ ∧ _ < (W FRF m).toNat + (stack + 1872 + 8)
        omega_only [e1, e2, h', hi]) h
  unfold X86.retOf
  change Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (eraseM m (XH hs m)).dmem (rspOf m) 8).getD 0)) = _
  rw [loadInt_congr (fun i hi => eraseM_out (hX i hi))]

/-- The function's return. -/
def Ret (hs : List Strm) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostV hs m st.data

/-- **The return**. -/
theorem stepRet (hp : Placed code k) (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cK (IK hs m) g st) :
    Eventually (stepX) (Ret hs m) st := by
  refine At2H.walk hp hA vK (by walk_ret) ?_
  auto_leaves ret
    (auto_retW hA [1]
     have hd : st'.data.dmem = st.data.dmem := dmem_eq hm hA.wf (by decide +kernel)
     obtain ⟨hdg, hV, hM⟩ := id hA.p
     refine ⟨h1.trans (retE0 hpre), h2, ?_, ?_, fun r hr => h3.1 r hr, h3.2.2⟩
     · rw [hd]; exact hdg
     · rw [hd]; exact HintsEff.ofV hV hM)

/-- **The contract**: the entry, then 24 trees (the leaf's carve, `th`, `path_fold`, the tree's end), the key's `th`,
the return. -/
theorem spec (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post)
    (hpf : ∀ hs' : List Strm, Spec (Labels.label X86.Code.F.Keccak256_path_fold_ec9af614.sym) (PfF.PreV hs')
      (PfF.PostV hs')) (hs : List Strm) : Spec (Host.addrOf k) (PreV hs) (PostV hs) := fun m hpre =>
  (entry hp hpre).bind fun _ ⟨J, hJ, g, hH⟩ =>
  Sym.loop (Q := Ret hs m) (fun n st => ∃ J, J1 (E0 hs m) J ∧ ∃ g, n = 24 - (g 18).toNat ∧
      At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cH (InvH hs m) g st)
    (fun _ _ ⟨J0, hJ0, g0, hn, hH0⟩ =>
      (toS hp hpre hH0).bind fun _ ⟨g1, hS, e1⟩ =>
      let ⟨g2, hC, e2⟩ := carveL hS
      (stepTh1 hp hpre hth hJ0 hC).bind fun _ ⟨J1, hJ1, g3, hL, e3⟩ =>
      (stepPf hp hpre hpf hJ1 hL).bind fun _ ⟨J2, hJ2, g4, hP, e4⟩ =>
      (stepTail hp hpre hth hJ2 hP).bind fun _ ⟨J3, hJ3, h⟩ =>
      h.elim (fun ⟨g5, hH5, e5⟩ => .done _ (.inr ⟨24 - (g5 18).toNat, by
          have h0 := hH0.p.1
          have h1 : g4 18 = g0 18 := by rw [e4, e3, e2, e1]
          rw [h1] at e5
          omega_only [h0, e5, hn], J3, hJ3, g5, rfl, hH5⟩))
        (fun ⟨g5, hK⟩ => (stepRet hp hpre hK).mono fun _ r => .inl r))
    ⟨_, hJ, g, rfl, hH⟩

end

end

end X86.Auto.FRec
