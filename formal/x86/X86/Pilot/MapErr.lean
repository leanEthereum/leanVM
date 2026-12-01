module

public import X86.Pilot.MapErrHead
public meta import X86.Code.F.Map_err_1de1bc5b
public meta import X86.Sym

/-!
# Pilot: `Result::map_err` into `AggregateError::ProvingFailed`

`map_err` on the prover's `Result<(Proof, Stats), ProveError>` with `node::__aggregate_with`'s closure 14: `Ok`
copied, `Err` dropped (its buffers freed by `free`) and replaced by `Err(AggregateError::ProvingFailed)`. `entry`
(`MapErrHead`): the return, or the points at 37 and 68; `from37`, `from68` (`MapErrPt`) from them.
-/

namespace X86.Pilot.MapErr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit X86.Pilot.MapErrWalks
  X86.Pilot.BtcKit X86.Code.F.Map_err_1de1bc5b

@[expose] public section

variable [AllocModel] [XHostV]

/-- Past the variant's test: the return, the point at 37 (the blocks before the fault's buffer freed) or the point at
68 (every block freed), an error at both. -/
def Next (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  Ret m st ∨ (st.pc = Host.addrOf (k + 37) ∧ isErr m = true ∧
    ∃ L, Pt m L st.data ∧ blks m = L ++ (innerP m).map (blk m)) ∨
    (st.pc = Host.addrOf (k + 68) ∧ isErr m = true ∧ Pt m (blks m) st.data)

/-- **The entry**: `Ok`'s copy and the return, or `ProveError`'s variant decided past the `BTC`. -/
theorem entry {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) : Eventually (stepX) (Next k m) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := envE_ok hpre (Host.addrOf (k + 68)).toBitVec
  have l : ∀ o, o + 8 ≤ 120 → (envE m (Host.addrOf (k + 68)).toBitVec).load 1 o 8 = eAt m o :=
    fun o ho => loadE hpre _ ho
  refine walk_then hp wE hwf (by unfold envE; walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (okRet hpre ?_ hm' hpc')), trivial⟩
  rotate_left
  · unfold isErr
    rw [← l 0 (by decide)]
    exact hc.1
  have hE : isErr m = true := by
    unfold isErr
    rw [← l 0 (by decide)]
    exact hc1.1
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wE_bt
  have hdp : (btcD .rdx 63 :: b2.drop 10).IsInfixAt Host.prog (k + 24) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (btcD .rdx 63 :: b2.drop 10).IsInfixAt b2 9 from ⟨[], rfl⟩)
      b2_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  refine Eventually.bind (btc_ok (b := 63) rfl (by decide) hdp hwf hm1 hS') fun st2 ⟨hm2, hpc2⟩ => ?_
  have hst : (btcState .rdx 63 (leafState (run code jumps [24] 0 SE) 0 SE)).getD SE = S' := by
    rw [lE0, hS']
    rfl
  ok_split wB_ok with b0 b1 r1 a1 b2' b3
  have l8 := l 8 (by decide)
  have l16 := l 16 (by decide)
  refine walk_then hp wB hwf (by unfold envE; walk_ret) hpc2 (hst ▸ hm2) ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have a2 : eqW .W64 (tagE (eAt m 8)) 2 = true := by rw [← l8]; exact hc.2.1
    have a16 : eqW .W64 (eAt m 16) 0 = true := by rw [← l16]; exact hc.1
    have hb : blks m = [] := by simp only [blks, ptrs, hE, a2, a16]; rfl
    exact .done _ (.inr (.inr ⟨hpc', hE, by rw [hb]; exact ptE hpre hm' b0⟩))
  · have a2 : eqW .W64 (tagE (eAt m 8)) 2 = true := by rw [← l8]; exact hc.2.1
    have a16 : eqW .W64 (eAt m 16) 0 = false := by rw [← l16]; exact hc.1
    have hb : blks m = [blk m (eAt m 24)] := by simp only [blks, ptrs, hE, a2, a16]; rfl
    exact Eventually.mono (free_step hfree hpre hpc' (clE hpre hm' b1 (by decide) r1 ⟨[], hb⟩))
      fun st2 ⟨hpc2, hpt2⟩ => .inr (.inr ⟨hpc2, hE, by rw [hb]; exact hpt2⟩)
  · have a2 : eqW .W64 (tagE (eAt m 8)) 2 = false := by rw [← l8]; exact hc.2.1
    have a1 : eqW .W64 (tagE (eAt m 8)) 1 = false := not_true (by rw [← l8]; exact hc.1)
    have hb : blks m = [] := by simp only [blks, ptrs, hE, a2, a1]; rfl
    exact .done _ (.inr (.inr ⟨hpc', hE, by rw [hb]; exact ptE hpre hm' b2'⟩))
  · have a2 : eqW .W64 (tagE (eAt m 8)) 2 = false := by rw [← l8]; exact hc.2.2.1
    have a1 : eqW .W64 (tagE (eAt m 8)) 1 = true := not_false (by rw [← l8]; exact hc.2.1)
    have a0 : eqW .W64 (BinOp.apply .and .W64 (eAt m 8) (eAt m 8)) 0 = true := by rw [← l8]; exact hc.1
    have hb : blks m = [] ++ (innerP m).map (blk m) := by
      simp only [blks, ptrs, headP, hE, a2, a1, a0]
      rfl
    exact .done _ (.inr (.inl ⟨hpc', hE, [], ptE hpre hm' b3, hb⟩))
  · have a2 : eqW .W64 (tagE (eAt m 8)) 2 = false := by rw [← l8]; exact hc.2.2.1
    have a1 : eqW .W64 (tagE (eAt m 8)) 1 = true := not_false (by rw [← l8]; exact hc.2.1)
    have a0 : eqW .W64 (BinOp.apply .and .W64 (eAt m 8) (eAt m 8)) 0 = false := by rw [← l8]; exact hc.1
    have hb : blks m = blk m (eAt m 16) :: (innerP m).map (blk m) := by
      simp only [blks, ptrs, headP, hE, a2, a1, a0]
      rfl
    exact Eventually.mono (from34 hp hfree hpre hb hpc' (ptE hpre hm' b3))
      fun st2 ⟨hpc2, hpt2⟩ => .inr (.inl ⟨hpc2, hE, _, hpt2, hb⟩)

/-- **The contract of `Result::map_err`** into `AggregateError::ProvingFailed`: placed anywhere, given `free`'s
contract, `Ok` is copied, or the error's buffers are freed and `Err(ProvingFailed)` written. -/
theorem spec {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hfree hpre) fun st h => ?_
  rcases h with hr | ⟨hpc, hE, L, hpt, hL⟩ | ⟨hpc, hE, hpt⟩
  · exact .done _ hr
  · exact Eventually.bind (from37 hp hfree hpre hL hpc hpt) fun _ ⟨hpc2, hpt2⟩ => from68 hp hpre hE hpc2 hpt2
  · exact from68 hp hpre hE hpc hpt

end

end X86.Pilot.MapErr
