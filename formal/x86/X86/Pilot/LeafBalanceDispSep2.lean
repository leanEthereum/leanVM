module

public import X86.Pilot.LeafBalanceDispSep

/-!
# `prove_balance`: the pass's `dispatch`, its separation (`passSep`)

`dispatch`'s window lies in the stack below the frame, so it misses the frame, the owned blocks and the table. An
output is no input: the partials' and the spare buffers' blocks are apart from the frame, the table and the other owned
blocks. Ranges of blocks write apart: their partials by offset, their groups by tree (the spare buffers' blocks apart)
or by task (a later block's tasks start where an earlier's end).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model (env0 rowsP rowsN onesP onesN eqS eqW outB Grp grA sOf eOf bLo bHi)
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K D : Nat}

/-- **The pass's `dispatch`: its window and outputs apart.** -/
theorem passSep (hKp : D + 8200 ≤ K) : PassSep C I k K D := by
  intro m hpre al be point ls lam j r L chi p st0 d1 h hcl
  have hK : 32 ≤ K := by omega
  have hv := dvOf hK hpre h hcl
  have hown := h.own
  have hn : DispatchKit.nOf d1 = blkN L := hv.n
  have hbl : blkN L ≤ 128 := by unfold blkN; omega
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨-, eB⟩ := b0_toNat hpre hK
  -- the blocks' memberships in the owned list
  have mS : ∀ x, x ∈ spBlks st0.data.dmem m ∨ x ∈ parB L p → x ∈ rcBlks st0.data.dmem m ++
      (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p) := fun x hx => by
    rcases hx with hx | hx <;> simp [hx]
  have mR : ∀ x, x ∈ rcBlks st0.data.dmem m ∨ x ∈ eqBlks st0.data.dmem m (eqOf point j) →
      x ∈ rcBlks st0.data.dmem m ++
        (spBlks st0.data.dmem m ++ eqBlks st0.data.dmem m (eqOf point j) ++ parB L p) := fun x hx => by
    rcases hx with hx | hx <;> simp [hx]
  -- where the outputs lie
  have outIn : ∀ s e q, e ≤ blkN L → outP d1 s e q →
      ∃ x, (x ∈ spBlks st0.data.dmem m ∨ x ∈ parB L p) ∧ InRange x.1 x.2 q := by
    intro s e q he hq
    rcases hq with hq | ⟨b, task, t, j', -, -, hg, hq⟩
    · have hs : s < e := by
        have := hq; unfold InRange at this
        rcases Nat.lt_or_ge s e with h' | h'
        · exact h'
        · rw [Nat.sub_eq_zero_of_le h'] at this; omega
      obtain ⟨hm, hin, -⟩ := parIn hv hs he hq
      exact ⟨_, .inr hm, hin⟩
    · obtain ⟨ht, -, -, -, hin, -⟩ := grpIn h hv hg hq
      exact ⟨_, .inl (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩), hin⟩
  -- an output is no input
  have noRO : ∀ q, roP d1 q → (∃ x, (x ∈ spBlks st0.data.dmem m ∨ x ∈ parB L p) ∧ InRange x.1 x.2 q) → False := by
    intro q hro ⟨x, hx, hq⟩
    rcases roIn hpre h hv hro with hf | ⟨y, hy, hq'⟩ | hT
    · exact own_stack hpre hown (mS x hx) hq (fr_stack hpre hf.1 hf.2)
    · exact sep_no (sepRO hown hy hx) (own_nw hown (mR y hy) hq') (own_nw hown (mS x hx) hq) hq' hq
    · exact own_rd hown (mS x hx) hq (t_rd hpre hT)
  -- the window: in the stack, below the frame
  have hB8 : (B m - 8#64).toNat = (B m).toNat - 8 := toNat_below (by omega)
  have hs1 : (rspOf d1).toNat = (B m).toNat - 8 := by rw [hcl.rsp, hB8]
  have hWn : (stackWin (D + 8192) d1).toNat = (B m).toNat - 8 - (D + 8192) := by
    unfold stackWin; rw [toNat_below (by rw [hs1]; omega_only [g1, g2, eB, hKp]), hs1]
  have inW : ∀ q, InRange (stackWin (D + 8192) d1) (D + 8192 + 8) q →
      InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat := by
    intro q hq
    rw [X86.Sym.inRange_iff (by rw [hWn]; omega_only [g1, g2, eB, hKp]), hWn] at hq
    refine ⟨?_, by omega_only [g1, g2, eB, hKp, hq]⟩
    rw [inStack_iff hpre]
    omega_only [g1, g2, g3, g4, g5, eB, hKp, hq]
  refine ⟨fun q hq hx => ?_, fun s e q hs he hq => ⟨?_, fun hro => noRO q hro (outIn s e q (hn ▸ he) hq)⟩,
    fun s1 e1 s2 e2 q h1 hle h2 he hq1 hq2 => ?_⟩
  · -- the window misses the inputs and the outputs
    obtain ⟨hS, hB⟩ := inW q hq
    rcases hx with hro | hout
    · rcases roIn hpre h hv hro with hf | ⟨y, hy, hq'⟩ | hT
      · omega
      · exact own_stack hpre hown (mR y hy) hq' hS
      · exact (t_rd hpre hT).2.1 hS
    · obtain ⟨x, hx, hq'⟩ := outIn 0 (DispatchKit.nOf d1) q (Nat.le_of_eq hn) hout
      exact own_stack hpre hown (mS x hx) hq' hS
  · -- a range's outputs are the whole's
    rcases hq with hq | ⟨b, task, t, j', -, hb, hg, hq⟩
    · refine .inl ?_
      simp only [Nat.mul_zero, Nat.sub_zero]
      rw [BitVec.add_zero]
      exact StackOpenPs.inR_shift hq (by omega)
    · exact .inr ⟨b, task, t, j', Nat.zero_le _, by omega, hg, hq⟩
  · -- ranges apart
    rw [hn] at he
    have hown' := sepOut hown
    rcases hq1 with hq1 | ⟨b1, task1, t1, j1, -, hb1, hg1, hq1⟩ <;>
      rcases hq2 with hq2 | ⟨b2, task2, t2, j2, hb2, -, hg2, hq2⟩
    · obtain ⟨-, -, o1, -⟩ := parIn hv h1 (by omega) hq1
      obtain ⟨-, -, -, o2⟩ := parIn hv h2 he hq2
      obtain ⟨-, -, -, o1'⟩ := parIn hv h1 (by omega) hq1
      obtain ⟨-, -, o2', -⟩ := parIn hv h2 he hq2
      omega
    · obtain ⟨hm, hin, -⟩ := parIn hv h1 (by omega) hq1
      obtain ⟨ht, -, -, -, hin', -⟩ := grpIn h hv hg2 hq2
      exact sep_no (hown'.2 t2 ht _ hm) (own_nw hown (mS _ (.inl (List.mem_map.mpr
        ⟨t2, List.mem_range.mpr ht, rfl⟩))) hin') (own_nw hown (mS _ (.inr hm)) hin) hin' hin
    · obtain ⟨hm, hin, -⟩ := parIn hv h2 he hq2
      obtain ⟨ht, -, -, -, hin', -⟩ := grpIn h hv hg1 hq1
      exact sep_no (hown'.2 t1 ht _ hm) (own_nw hown (mS _ (.inl (List.mem_map.mpr
        ⟨t1, List.mem_range.mpr ht, rfl⟩))) hin') (own_nw hown (mS _ (.inr hm)) hin) hin' hin
    · obtain ⟨ht1, hbb1, -, hw1, hin1, ho1⟩ := grpIn h hv hg1 hq1
      obtain ⟨ht2, hbb2, -, hw2, hin2, ho2⟩ := grpIn h hv hg2 hq2
      by_cases htt : t1 = t2
      · subst htt
        -- a later block's tasks start where an earlier's end
        have hn' : ∀ t < 3, spLen L t < 2 ^ 58 + 128 := fun t ht => spLen_lt95 h ht
        have hT1 : task1 < bHi (dv d1) b1 := hg1.2.2.2.1
        have hT2 : bLo (dv d1) b2 ≤ task2 := hg2.2.2.1
        have e1 : bHi (dv d1) b1 = mxN L * (b1 + 1) / blkN L := blkOf hv hn' (b := b1 + 1) (by omega)
        have e2 : bLo (dv d1) b2 = mxN L * b2 / blkN L := blkOf hv hn' (b := b2) (by omega)
        have hle' : mxN L * (b1 + 1) / blkN L ≤ mxN L * b2 / blkN L :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
        rw [e1] at hT1
        rw [e2] at hT2
        have htk : task1 + 1 ≤ task2 := Nat.lt_of_lt_of_le hT1 (Nat.le_trans hle' hT2)
        have hmw : widN L * (task1 + 1) ≤ widN L * task2 := Nat.mul_le_mul_left _ htk
        rw [Nat.mul_succ] at hmw
        have l1 : (q - grA (dv d1) t1 task1 j1).toNat < 1024 := hq1
        omega
      · exact sep_no (hown'.1 t1 ht1 t2 ht2 htt) (own_nw hown (mS _ (.inl (List.mem_map.mpr
          ⟨t1, List.mem_range.mpr ht1, rfl⟩))) hin1) (own_nw hown (mS _ (.inl (List.mem_map.mpr
          ⟨t2, List.mem_range.mpr ht2, rfl⟩))) hin2) hin1 hin2

end

end

end X86.Pilot.LeafBalanceRound
