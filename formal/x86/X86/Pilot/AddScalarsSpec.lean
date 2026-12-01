module

public import X86.Pilot.AddScalarsCall

/-!
# `ProverState::add_scalars`: the contract

`entry`: the pushes to the head (or the return when `xs` is empty). `turn`: the head, `add_scalar`, back to the head or
the return. `spec`: the loop over the remaining count.
-/

namespace X86.Pilot.AddScalars

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Pilot.AddScalarsWalks X86.Code.F.Add_scalars_7c6020c4

@[expose] public section

theorem zero_of [Labels] {E : Env} {x : Reg64} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) : b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

theorem ne_of [Labels] {E : Env} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.reg .r15) (.reg .rbx)).not.eval E = b) : b = true ↔ E.regs .r15 ≠ E.regs .rbx := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at h
  rw [← h]
  simp

section
variable [AllocModel] [XHostV]

/-- Nothing done yet. -/
theorem tr_zero {m : MachineData} (hpre : Pre m) : Tr m m.dmem 0 := by
  refine ⟨tAt_tOf m.dmem (selfOf m), hpre.vec, rfl, by rw [List.take_zero, List.append_nil]; rfl,
    fun j hj => .inl ?_, fun _ _ _ => rfl, SameOutside.refl _ _, KeptOut.of_kept (Kept.refl _) _⟩
  have hc : capAt m.dmem (vOf m) ≠ 0 := by intro h; rw [h] at hj; omega
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  unfold NoWrap at o4
  unfold blkM blkAt ptrM
  simp only [hc, ↓reduceIte]
  rw [inRange_iff o4, add_nat (by omega)]
  omega

omit [XHostV] in
/-- **The postcondition** from all `n` scalars done. -/
theorem post_of {m d : MachineData} (h : Tr m d.dmem (nOf m))
    (hcs : ∀ r, calleeSaved r = true → reg d r = reg m r) (hdf : d.df = m.df) : Post m d := by
  have hl : (xsOf m).take (nOf m) = xsOf m := List.take_of_length_le (by simp [xsOf, elems])
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := h
  rw [hl] at t1 t4
  exact ⟨t1, t2, t3, t4, t5, t6, t7, hcs, t8, hdf⟩

/-- The stack bytes from the frame's base. -/
theorem bMap {m : MachineData} (hpre : Pre m) {d : DataMem} {i : Nat} (htr : Tr m d i) :
    Mapped d (B m) 32 ∧ NoWrap (B m) 32 := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hB⟩ := g
  refine ⟨fun j hj => ?_, by unfold NoWrap; omega_only [hB, h0, hW, wn]⟩
  have e : (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := add_nat (by omega_only [hB, h0, hW, wn, hj])
  obtain ⟨hs, hp⟩ := inW hpre (q := B m + BitVec.ofNat 64 j) (by omega_only [e, hB, h0, hW, hj])
    (by omega_only [e, hB, h0, hW, hj])
  exact htr.ko _ hp hs

omit [AllocModel] [XHostV] in
theorem r32 (m : MachineData) : B m = R 32 m + BitVec.ofNat 64 8 := by
  unfold B R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The entry**: the pushes, then the head, or the return for no scalars. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ Head k m 0 st) ⟨m, Host.addrOf k⟩ := by
  have g := geo hpre
  obtain ⟨hW, h0, wn, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, hv, hB⟩ := g
  obtain ⟨hBm, hBn⟩ := bMap hpre (tr_zero hpre)
  have hrsp : rspOf m = B m + BitVec.ofNat 64 24 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 32)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ?_ ?_
    · exact ⟨⟨hBm, hBn⟩, trivial⟩
    · exact .cons (fun _ h => by cases h) .nil
  have hm : Match E S0 m := by match_auto using [S0] [hrsp]
  ok_split w0_ok with hk0 hsp0 hmem0 hk1 hbx1 h141 hsp1 hw0 hw8 hw16 hww1 hrg1
  have hwd : ∀ o, o + 8 ≤ 32 → word m.dmem (B m + BitVec.ofNat 64 o) = (Sym.load 0 o 8).eval E :=
    fun o ho => (load_eq (r := 0) rfl hBm ho).symm
  walk_leaves hp w0 hwf rfl hm []
  · -- no scalars
    have hn : nOf m = 0 := by
      have := (zero_of hc.1).mp rfl
      show (reg m .rdx).toNat = 0
      rw [show reg m .rdx = E.regs .rdx from rfl, this]
      rfl
    have hf : SameOutside m.dmem st'.data.dmem (InRange (B m) 0) :=
      (hm'.sameOutside_within hwf (lim := []) w0_ww).mono fun q ⟨_, h, _⟩ => by cases h
    have htr := trKeep hpre (tr_zero hpre) (a := B m) (len := 0) (by omega_only [hB, hW, h0]) (by omega_only [hB, h0])
      hf (hm'.kept hwf)
    rw [← hn] at htr
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hBm (o := 24) (by decide) (by rw [← hrsp]) hpc',
      exit_rsp hm' rfl hsp0 ?_,
      post_of htr (fun r hr => ?_) hm'.df⟩)
    · rw [hrsp, BitVec.add_assoc]; rfl
    · have := calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm' hk0 (by simp)
  · -- to the head
    have hf : SameOutside m.dmem st'.data.dmem (InRange (B m) 24) := by
      have h := hm'.sameOutside_range hwf hww1 (r := 0) (sz := 32) (lo := 0) (hi := 24) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have htr := trKeep hpre (tr_zero hpre) (a := B m) (len := 24) (by omega_only [hB, hW, h0])
      (by omega_only [hB, h0]) hf (hm'.kept hwf)
    have hW8 : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 32) (by rw [hrg1]; rfl) rfl ho
    refine .done _ (.inr ⟨hpc', ?_, ?_, ?_, ?_, reg_all hm' hk1 (by simp), reg_all hm' hk1 (by simp),
      reg_all hm' hk1 (by simp), (reg_of hm' hsp1).trans (ptr0 rfl), fun p hp => ?_, hm'.df, htr⟩)
    · have h' : E.regs .rdx ≠ 0 := fun h => absurd ((zero_of hc.1).mpr h) (by simp)
      show 0 < (reg m .rdx).toNat
      rw [show reg m .rdx = E.regs .rdx from rfl]
      exact Nat.pos_of_ne_zero fun h => h' (BitVec.eq_of_toNat_eq h)
    · show st'.data.regs.get64 .rsi = _
      rw [reg_all hm' hk1 (q := .rsi) (by simp)]
      show reg m .rsi = reg m .rsi + BitVec.ofNat 64 (16 * 0)
      simp
    · exact (reg_of hm' h141).trans rfl
    · show st'.data.regs.get64 .rbx = _
      rw [reg_of hm' hbx1]
      show BinOp.apply .add .W64 (reg m .rsi) (BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4)) = _
      have hs : BinOp.apply .shl .W64 (reg m .rdx) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * nOf m) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
          BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
        unfold nOf
        rw [Nat.mul_comm]
      rw [hs]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hW8 0 (by decide)).trans (by rw [hw0]; rfl)
      · exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
      · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
      · refine (hf.word fun j hj h => ?_).trans ?_
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (hBn.mono (by decide)),
            add_nat (by omega_only [hB, h0, hW, wn, hj])] at h
          omega_only [h]
        · rw [hrsp]

end

end

end X86.Pilot.AddScalars
