module

public import X86.Pilot.StackOpenHead62Kit
public import X86.Pilot.StackOpenHead47a

/-!
# `stack_open::open`'s head: the ring points' lengths (`h95`)

Walks `StackOpenWalksI.wPz` (the first point), `wPs` (point `t > 0`, against the first), `wPx` (the exit, to the claims'
loop): no memory written; each length `q_keccak_vars` by `Pre.ck.pts`.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksI X86.Code.F.Stack_open_open_f2283302

@[expose] public section

theorem sub24 (n : Nat) (h : 24 ≤ n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BitVec.ofNat 64 n) = BitVec.ofNat 64 (n - 24) := by
  rw [addN]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show 18446744073709551592 + n = n - 24 + 2 ^ 64 by omega, Nat.add_mod_right]

theorem rsi_ne {N t : Nat} (ht : t < N) (hN : N ≤ 512) : (BitVec.ofNat 64 (24 * (N - t))).toNat ≠ 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cnt_ne {N : Nat} (h0 : 0 < N) (hN : N ≤ 512) : (BitVec.ofNat 64 N).toNat ≠ 0 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [XHostV] [AllocModel]

/-- `At95Fix` through a step writing no memory and keeping its registers. -/
theorem At95Fix.move {K : Nat} {m : MachineData} {st st' : MachineState} (h : At95Fix K m st)
    (hd : st'.data.dmem = st.data.dmem) (hsp : rspOf st'.data = rspOf st.data) (hdf : st'.data.df = st.data.df)
    (e : ∀ r ∈ [Reg64.rax, .r10, .r12, .r11, .r15, .r14], reg st'.data r = reg st.data r) : At95Fix K m st' := by
  have ea := e .rax (by simp)
  refine ⟨Body.of_mem h.bd hd hsp hdf, by rw [hd]; exact h.cfg, by rw [hd, ea]; exact h.cb, by rw [hd, ea]; exact h.ood,
    (e .r10 (by simp)).trans h.r10, (e .r12 (by simp)).trans h.r12, (e .r11 (by simp)).trans h.r11,
    (e .r15 (by simp)).trans h.r15, (e .r14 (by simp)).trans h.r14, by rw [hd]; exact h.w96, by rw [hd]; exact h.w144,
    by rw [hd]; exact h.ws, by rw [hd]; exact h.psb, by rw [hd]; exact h.kp, by rw [hd]; exact h.w120⟩

/-- Point `t`'s length is `q_keccak_vars`. -/
theorem pt_len {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) {t : Nat} (ht : t < nPts m) :
    lenAt m.dmem (at' (ptsP m) (24 * t)) = lenAt m.dmem (ptsP m) := by
  have hmem : vecE m.dmem (at' (ptsP m) (24 * t)) ∈ (ringOf m).points :=
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  have := hpre.ck.pts _ hmem
  rw [vecE_length, qv_pos (by omega)] at this
  exact this

theorem nPts_le {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : nPts m ≤ 512 := by
  have := hpre.ck.max
  simp only [ringOf, List.length_map, List.length_range] at this
  exact Nat.le_trans (Nat.le_add_right _ _) this

end

end

end X86.Pilot.StackOpenHead
