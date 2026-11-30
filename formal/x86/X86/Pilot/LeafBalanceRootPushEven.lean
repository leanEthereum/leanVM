module

public import X86.Pilot.LeafBalanceRootPushKit

/-!
# `prove_balance`: the push with `mu` even and no values' block (718 to 745)

`popLv_even`: with `mu` even the levels left by the pop are the stacked ones. `pushEven0`: the store's cut from the
product's end when the top's values have no block (nothing written, the empty block dropped from the owned ones).
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem popLv_even {I : In} {al : List V} {be : V} (h : muP I al be % 2 = 0) (t t' : Nat) :
    popLv I al be t t' = pushLv I al be t t' := by
  have hs : ∀ ls, stackOf (muP I al be) ls = ls.dropLast := fun ls => by
    simp only [stackOf, h, Nat.zero_ne_one, ↓reduceIte]
  unfold popLv pushLv
  by_cases h1 : t' < t
  · simp only [h1, ↓reduceIte, show t' ≤ t by omega]
  · by_cases h2 : t' = t
    · subst h2; simp only [h1, ↓reduceIte, Nat.le_refl, hs]
    · simp only [h1, h2, ↓reduceIte, show ¬t' ≤ t by omega]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **The push with `mu` even and no values' block**: nothing written. -/
theorem pushEven0 (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st st1 : MachineState}
    (h : P718 C I k K m al be t st) (hev : muP I al be % 2 = 0) (hcap : word st.data.dmem (fa m 16) = 0#64)
    (hpc : st1.pc = Host.addrOf (k + 745)) (hf : SameOutside st.data.dmem st1.data.dmem (FW m []))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m)
    (hrbp : reg st1.data .rbp = reg st.data .rbp) (hdf : st1.data.df = st.data.df)
    (hrbx : reg st1.data .rbx = fa m (400 + 8 * t)) (hr13 : reg st1.data .r13 = BitVec.ofNat 64 t)
    (hr15 : reg st1.data .r15 = reg st.data .r15) (hr12 : reg st1.data .r12 = reg st.data .r12) :
    R745 C I k K m al be t st1 := by
  have hpop := h.pop
  have hno : ∀ q, ¬FW m [] q := fun q ⟨p, hp, _⟩ => absurd hp (by simp)
  have hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++
      [blkR st.data.dmem (topE st.data.dmem m t) 16]) := hpop.own
  obtain ⟨hb1, hL1, hT1, hO1, -, hps1⟩ := levKeep hpre hpop.bd hpop.lvs hpop.tr hown (W := FW m [])
    (fun q hq => absurd hq (hno q)) (fun _ _ _ _ hx => hno _ hx) (fun _ _ _ _ hx => hno _ hx)
    (fun q hq => absurd hq (hno q)) hf hk hrsp hrbp hdf
  have fw : ∀ o, word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o =>
    hf.word fun _ _ hx => hno _ hx
  have hc0 : capAt st.data.dmem (topE st.data.dmem m t) = 0 := by
    have h16 : word st.data.dmem (fa m 16) = word st.data.dmem (topE st.data.dmem m t) :=
      hpop.ws (16, word st.data.dmem (topE st.data.dmem m t)) (by simp)
    unfold capAt; rw [← h16, hcap]; rfl
  have hz : nz [blkR st.data.dmem (topE st.data.dmem m t) 16] = [] :=
    LeafBalanceLayer.nz_zero (by simp only [blkR, blkAt, hc0]; rfl)
  refine ⟨hpc, hb1, hpop.lt, hrbx, hr13, hr15.trans h.r15, hr12.trans h.r12, fun p hp => ?_, hT1,
    fun t' ht' => by rw [← popLv_even hev]; exact hL1 t' ht', fun t' ht' => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (fw 80).trans (hpop.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · exact (fw 400).trans (hpop.ws (400, fa m 1728) (by simp))
    · exact (fw 408).trans (hpop.ws (408, fa m 1752) (by simp))
    · exact (fw 416).trans (hpop.ws (416, fa m 1776) (by simp))
  · rw [fw, fw]; exact hpop.roots t' ht'
  · refine Own.perm hO1 (List.Perm.of_eq ?_)
    rw [nz_append, hz, List.append_nil]
    rfl
  · unfold CT0; rw [hps1]; exact hpop.cont

end

end

end X86.Pilot.LeafBalanceRoot
