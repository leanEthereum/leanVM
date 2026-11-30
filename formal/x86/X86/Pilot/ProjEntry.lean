module

public import X86.Pilot.ProjDiv
public import X86.Pilot.ProjVal
public meta import X86.Code.F.Project
public meta import X86.Sym

/-!
# `Terms::project`: the entry

`w0` pushes, computes `row`, `n_blocks` and `n s`, stores `s` and `n_blocks`, and stops at the first division
(`entry`: `Dv` at 25 dividing 128 by `max(n s, 1)`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.ProjWalks
open X86.Pilot.TransposeProg (inN)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- `n_blocks` read through the walk's environment. -/
theorem nB_E {D : Nat} {X : PIx} {m : MachineData} (h : Pre D X m) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hr : R[1]? = some (tmP m, 73)) :
    nBS.eval (Env.ofMachine m R vars ret) = BitVec.ofNat 64 (nB m) := by
  rw [nBS_eval, load_eqN (r := 1) hr h.tMap (by decide)]
  have hm1 : Mapped m.dmem (tmP m + BitVec.ofNat 64 72) 1 := fun i hi => by
    rw [show i = 0 by omega, BitVec.add_zero]
    exact h.tMap 72 (by decide)
  have hl : (low .W8 (wordN m.dmem (tmP m + BitVec.ofNat 64 72) 1)).toNat = laneV m := by
    rw [show (low .W8 (wordN m.dmem (tmP m + BitVec.ofNat 64 72) 1)).toNat =
      (wordN m.dmem (tmP m + BitVec.ofNat 64 72) 1).toNat % 2 ^ 8 by unfold low; rw [BitVec.toNat_setWidth],
      wordN1 hm1]
    unfold laneV
    have := ((m.dmem.get? (tmP m + BitVec.ofNat 64 72)).getD 0).toNat_lt
    omega
  rw [hl]
  rfl

/-- **The entry**: to the first division. -/
theorem entry {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) :
    Eventually stepX (Dv D k X m (ws0 m) 25 128 (max (nSeq m) 1)) ⟨m, Host.addrOf k⟩ := by
  have hN := nums h
  have bN := hN.bN
  have r8 := hN.r8
  obtain ⟨b0m, b0n, b0g, -, b0t⟩ := reg0 h
  have b0nw := b0n
  have tN := h.tNw
  unfold NoWrap at b0nw tN
  unfold Apart at b0t
  let E := Env.ofMachine m [(B m, 168), (tmP m, 73)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨b0m, b0n⟩, ⟨h.tMap, h.tNw⟩] [b0nw, tN, b0t]
  have hrsp : m.regs.get64 .rsp = B m + BitVec.ofNat 64 160 := (b160 m).symm
  have hm : Match E S0 m := by
    match_with using [S0] [hrsp] []
    show m.regs.get64 .rsi = (Sym.ptr 1 0).eval E
    exact (ptr0 rfl).symm
  ok_split e0_ok with a_k a_ax a_bx a_cx a_dx a_bp a_sp a_13 a_si a_sy a_ww a_rg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hww : SameOutside m.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 32) (160 - 32)) :=
    hm1.sameOutside_range hwf a_ww (r := 0) (sz := 168) (lo := 32) (hi := 160) rfl (b0n.mono (by decide))
      (by decide)
  have hWt := words_walk hm1 hwf (r := 0) (sz' := 168) (by rw [a_rg]; rfl) rfl a_sy
  have hw : ∀ o (v : Sym), (o, v) ∈ wsE0 → word st1.data.dmem (B m + BitVec.ofNat 64 o) = v.eval E :=
    fun o v hv => hWt (o, v.eval E) (List.mem_map.mpr ⟨_, hv, rfl⟩)
  have hret : word st1.data.dmem (B m + BitVec.ofNat 64 160) = word m.dmem (rspOf m) := by
    rw [hww.word (a := B m + BitVec.ofNat 64 160) fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have := inN (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hx
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
      omega, b160]
  have hnB : nBS.eval E = BitVec.ofNat 64 (nB m) := nB_E h rfl
  have hcf : CallFrame m (B m) (ws0 m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws0, wsS, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw 112 (.reg .rbx) (by simp [wsE0])
    · exact hw 120 (.reg .r12) (by simp [wsE0])
    · exact hw 128 (.reg .r13) (by simp [wsE0])
    · exact hw 136 (.reg .r14) (by simp [wsE0])
    · exact hw 144 (.reg .r15) (by simp [wsE0])
    · exact hw 152 (.reg .rbp) (by simp [wsE0])
    · exact hret
    · exact hw 32 (.reg .rcx) (by simp [wsE0])
    · exact (hw 40 nBS (by simp [wsE0])).trans hnB
  have hA : Apart (B m + BitVec.ofNat 64 32) (160 - 32) base size := by
    unfold Apart at b0g ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hlv : ∀ q, live st1.data.dmem q = live m.dmem q :=
    live_eq hww fun i hi hx => not_inRange_of_apart hA.symm base_nw (b0n.shift (by decide) (by decide)) hi hx
  have hns := h.nsq
  refine .done _ ⟨hpc1, ⟨(reg_of hm1 a_sp).trans (eval_ptr rfl 8), hcf, hww.mono fun q hq => .inl (inK0 h
    (Nat.le_refl _) hq), fun q _ => hlv q⟩, ⟨reg_of hm1 a_bx, ?_, ?_, reg_all hm1 a_k (by simp),
    (reg_of hm1 a_si).trans hnB, reg_all hm1 a_k (by simp)⟩, reg_of hm1 a_ax, (reg_of hm1 a_cx).trans (mxS_eval E hns),
    reg_of hm1 a_dx, by decide, by omega, by omega⟩
  · rw [reg_of hm1 a_bp, rowS_eval, load_eq (r := 1) rfl h.tMap (by decide),
      load_eq (r := 1) rfl h.tMap (by decide)]
    rfl
  · rw [reg_of hm1 a_13, nsS_eval]
    rfl

end

end

end X86.Pilot.Proj
