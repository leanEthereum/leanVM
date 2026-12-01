module

public import X86.Pilot.PushClaimDefs
public meta import X86.Code.F.Cpu_push_claim_48e1f77e
public meta import X86.Sym

/-!
# `cpu::push_claim`: the pushes and the column's tests

`entry`: the pushes, the column tested, to directive 16 (`A` with the column in RCX, not a slot) or 32 (`A` with the
slot in RAX); the index traps the precondition excludes.
-/

namespace X86.Pilot.PushClaim

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushClaimWalks
  X86.Code.F.Cpu_push_claim_48e1f77e

@[expose] public section

variable [AllocModel]

/-- After the pushes: the arguments in their registers, the caller's words, memory the entry's but the frame. -/
structure A (m d : MachineData) : Prop where
  rsp : rspOf d = B m + BitVec.ofNat 64 8
  rbx : reg d .rbx = reg m .r9
  r15 : reg d .r15 = ptOf m
  r14 : reg d .r14 = vOf m
  rsi : reg d .rsi = plOf m
  rdx : reg d .rdx = reg m .rdx
  cf : CallFrame m (B m) (ws m) d
  fr : SameOutside m.dmem d.dmem (InRange (B m) 64)

omit [AllocModel] in
theorem ult_c (x : BitVec 64) (c : Nat) (hc : c < 2 ^ 64) :
    CmpOp.apply .ult .W64 x (BitVec.ofNat 64 c) = decide (x.toNat < c) := by
  rw [ultN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [AllocModel] in
theorem eq_c (x : BitVec 64) (c : Nat) (hc : c < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 c) = decide (x.toNat = c) := by
  rw [eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

omit [AllocModel] in
theorem slot_lo {c : BitVec 64} (h : c.toNat < 66) : slotOf c = none := by
  unfold slotOf
  split
  · rfl
  · next h' => exact absurd h h'

omit [AllocModel] in
theorem slot_a {c : BitVec 64} (h1 : 66 ≤ c.toNat) (h2 : c.toNat ≤ 79) :
    slotOf c = some (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) c) := by
  simp only [slotOf, show ¬c.toNat < 66 by omega, h2, ite_false, ite_true]

omit [AllocModel] in
theorem slot_b {c : BitVec 64} (h1 : 79 < c.toNat)
    (h2 : (BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551535)).toNat < 25) :
    slotOf c = some (BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551535)) := by
  simp only [slotOf, show ¬c.toNat < 66 by omega, show ¬c.toNat ≤ 79 by omega, h2, ite_false,
    ite_true]

omit [AllocModel] in
theorem slot_c {c : BitVec 64} (h1 : 79 < c.toNat)
    (h2 : ¬(BinOp.apply .add .W64 c (BitVec.ofNat 64 18446744073709551535)).toNat < 25) :
    slotOf c = none := by
  simp only [slotOf, show ¬c.toNat < 66 by omega, show ¬c.toNat ≤ 79 by omega, h2, ite_false]

variable [XHostV]

/-- The entry's environment: the frame. -/
def env0 (m : MachineData) : Env := Env.ofMachine m [(B m, 72)] (fun _ => 0) 0

theorem env0_ok {m : MachineData} (hpre : Pre m) : (env0 m).WF ∧ Match (env0 m) SA m := by
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hrsp : rspOf m = B m + BitVec.ofNat 64 64 := (B_ret m).symm
  refine ⟨by unfold env0; env_with [⟨hBm, hBn⟩] [hBn'], ?_⟩
  unfold env0
  match_with using [SA] [hrsp] []

/-- **A point after the pushes** from `aOk`. -/
theorem a_of {m d : MachineData} (hpre : Pre m) {S : SState} (hm' : Match (env0 m) S d) (ha : aOk S = true) :
    A m d := by
  obtain ⟨hwf, -⟩ := env0_ok hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre
  simp only [aOk, Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨hpu, hsp⟩, hbx⟩, h15⟩, h14⟩, hks⟩, hww⟩, hrg⟩ := ha
  have hf : SameOutside m.dmem d.dmem (InRange (B m + BitVec.ofNat 64 8) (64 - 8)) :=
    hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 8) (hi := 64) rfl (hBn.mono (by decide)) (by decide)
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hf' : SameOutside m.dmem d.dmem (InRange (B m) 64) := hf.mono fun q h => by
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  have hpw : ∀ p ∈ pushes, word d.dmem (B m + BitVec.ofNat 64 p.2) = reg m p.1 := fun p hp => by
    have h := List.all_eq_true.mp hpu p hp
    simp only [beq_iff_eq] at h
    have hle : p.2 + 8 ≤ 72 := by
      simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hm'.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl hle, h]
    rfl
  refine ⟨(reg_of hm' hsp).trans (eval_ptr rfl 8), reg_of hm' hbx, reg_of hm' h15, reg_of hm' h14,
    reg_all hm' hks (by simp), reg_all hm' hks (by simp), ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩, hf'⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpw (.rbx, 16) (by simp [pushes])
  · exact hpw (.r12, 24) (by simp [pushes])
  · exact hpw (.r13, 32) (by simp [pushes])
  · exact hpw (.r14, 40) (by simp [pushes])
  · exact hpw (.r15, 48) (by simp [pushes])
  · exact hpw (.rbp, 56) (by simp [pushes])
  · show word d.dmem (B m + BitVec.ofNat 64 64) = word m.dmem (rspOf m)
    rw [hf'.word fun j hj => ?_, B_ret]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

/-- **The entry**: the pushes and the column's tests, to the placement's offset or a slot's. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => A m st.data ∧
      ((st.pc = Host.addrOf (k + 16) ∧ slotOf (colOf m) = none ∧ reg st.data .rcx = colOf m) ∨
        (st.pc = Host.addrOf (k + 32) ∧ ∃ s, slotOf (colOf m) = some s ∧ reg st.data .rax = s)))
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hwf, hm⟩ := env0_ok hpre
  ok_split wA_ok with a0 x0 a1 c1 a2 x2 a3 c3
  have hc := (colOf m).isLt
  have hd := (reg m .rdx).isLt
  have hinb := hpre.inb
  have hinq := hpre.inq
  unfold plenOf at hinb hinq
  have e1 : (colOf m).toNat = (m.regs.get64 .rcx).toNat := rfl
  have e2 : (reg m .rdx).toNat = (m.regs.get64 .rdx).toNat := rfl
  have e3 : (BinOp.apply .add .W64 (colOf m) (BitVec.ofNat 64 18446744073709551535)).toNat =
      (BinOp.apply .add .W64 (m.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551535)).toNat := rfl
  refine walk_then hp wA hwf (by unfold env0; walk_ret) rfl hm ⟨fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_, fun st' ⟨hm', hc', hpc'⟩ => ?_,
    fun st' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
  all_goals simp only [CondsOk, AllOf, SBool.eval, Sym.eval, ult_c _ _ (by decide : (4 : Nat) < 2 ^ 64),
    ult_c _ _ (by decide : (79 : Nat) < 2 ^ 64), ult_c _ _ (by decide : (66 : Nat) < 2 ^ 64),
    ult_c _ _ (by decide : (25 : Nat) < 2 ^ 64), eq_c _ _ (by decide : (4 : Nat) < 2 ^ 64),
    eq_c _ _ (by decide : (79 : Nat) < 2 ^ 64), ultN, env0, Env.ofMachine_regs, Bool.or_eq_true,
    Bool.or_eq_false_iff, Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not,
    and_true] at hc'
  · exfalso
    obtain ⟨h1, h2, h3⟩ := hc'
    exact absurd (hinq (by rw [slot_a (by omega) (by omega)]; exact Option.some_ne_none _)) (by omega)
  · obtain ⟨h1, h2, h3⟩ := hc'
    exact .done _ ⟨a_of hpre hm' a0, .inr ⟨hpc', _, slot_a (by omega) (by omega), (reg_of hm' x0).trans rfl⟩⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    exact absurd (hinb (slot_c (by omega) (by omega))) (by unfold colOf; omega)
  · obtain ⟨h1, h2, h3, h4⟩ := hc'
    exact .done _ ⟨a_of hpre hm' a1, .inl ⟨hpc', slot_c (by omega) (by omega), reg_all hm' c1 (by simp)⟩⟩
  · exfalso
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    exact absurd (hinq (by rw [slot_b (by omega) (by omega)]; exact Option.some_ne_none _)) (by omega)
  · obtain ⟨h1, h2, h3, h4⟩ := hc'
    exact .done _ ⟨a_of hpre hm' a2, .inr ⟨hpc', _, slot_b (by omega) (by omega), (reg_of hm' x2).trans rfl⟩⟩
  · exfalso
    obtain ⟨h1, h2⟩ := hc'
    exact absurd (hinb (slot_lo (by omega))) (by unfold colOf; omega)
  · obtain ⟨h1, h2⟩ := hc'
    exact .done _ ⟨a_of hpre hm' a3, .inl ⟨hpc', slot_lo (by omega), reg_all hm' c3 (by simp)⟩⟩

end

end X86.Pilot.PushClaim
