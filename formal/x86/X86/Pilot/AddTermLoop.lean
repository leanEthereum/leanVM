module

public import X86.Pilot.AddTermDefs
public import X86.Cfg.Tac
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# `constraints::add_term`: the entry and the scan

The entry to the scan's head (`entry`); the head's test (`head`): an element to compare or the scan done; one
comparison (`turn`): the next head, or the match's XOR and the return.
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

theorem neg24 : BitVec.ofInt 64 (-24) = BitVec.ofNat 64 18446744073709551592 := by decide

theorem rcx_eval (x : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * (x.toNat - 0)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.sub_zero, Width.bits, Nat.reducePow]
  omega

theorem rcx_dec {n j : Nat} (hj : j < n) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BitVec.ofNat 64 (24 * (n - j))) =
      BitVec.ofNat 64 (24 * (n - (j + 1))) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem rdx_inc (p : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (p + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 (-24)) (BitVec.ofNat 64 24) =
      p + BitVec.ofNat 64 (24 * (j + 1)) + BitVec.ofInt 64 (-24) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 24 * (j + 1) = 24 * j + 24 by omega, BitVec.ofNat_add]
  ac_rfl

theorem keep_of [Labels] {E : Env} {S : SState} {d : MachineData} {qs : List Reg64} (hm : Match E S d)
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = E.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

section
variable [AllocModel] [XHostV]

omit [XHostV] in
theorem len24 {m : MachineData} (hpre : Pre m) : 24 * lenM m < 2 ^ 63 := by
  have h1 := hpre.vec.le
  have h2 := hpre.vec.capOk
  exact (show 24 * lenAt m.dmem (vOf m) < 2 ^ 63 by omega)

/-- **The entry**: the pushes, the header read, the scan's head with no element passed. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 15) ∧ Hd m 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hBm, hBn⟩ := frame_ok hpre.stk
  have vM := hpre.vM
  have vN := hpre.vN
  have vB' := vB hpre
  unfold Apart at vB'
  have hrsp : rspOf m = B m + BitVec.ofNat 64 48 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 56), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SA m := by match_auto using [SA] [hrsp, vOf]
  ok_split wA_ok with hk hax hbx hcx hdx hsp h12 h13 h14 h15 hw8 hw16 hw24 hw32 hw40 hww hr
  have hret := wA_ret
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hL : (Sym.load 1 16 8).eval E = word m.dmem (vOf m + BitVec.ofNat 64 16) :=
    load_eq (r := 1) rfl hpre.vM (by decide)
  have hP : (Sym.load 1 8 8).eval E = ptrM m := load_eq (r := 1) rfl hpre.vM (by decide)
  have hW8 : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym wA.S0.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 56) (by rw [hr]; rfl) rfl ho
  refine .done _ ⟨hpc', Nat.zero_le _, (reg_of hm' hax).trans hP, reg_of hm' hbx, ?_, ?_, reg_of hm' h12, ?_,
    reg_of hm' h14, reg_of hm' h15, keep_of hm' hk (by simp), (reg_of hm' hsp).trans (eval_ptr rfl 8),
    ⟨fun p hp => ?_, hm'.df, hm'.kept hwf⟩, ?_, fun t ht => absurd ht (by omega)⟩
  · refine (reg_of hm' hcx).trans ?_
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.load 1 16 8).eval E) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 ((Sym.load 1 16 8).eval E) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 2)) = _
    rw [hL]
    exact rcx_eval _
  · refine (reg_of hm' hdx).trans ?_
    show BinOp.apply .add .W64 ((Sym.load 1 8 8).eval E) (BitVec.ofNat 64 18446744073709551592) = _
    rw [hP]
    unfold slot
    simp only [BinOp.apply, low_W64, ext_W64, neg24, Nat.mul_zero, BitVec.add_zero]
  · refine (reg_of hm' h13).trans ?_
    show (Sym.load 1 16 8).eval E = _
    rw [hL]
    unfold lenM lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 8 (by decide)).trans (by rw [hw8]; rfl)
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; rfl)
    · exact (hW8 24 (by decide)).trans (by rw [hw24]; rfl)
    · exact (hW8 32 (by decide)).trans (by rw [hw32]; rfl)
    · exact (hW8 40 (by decide)).trans (by rw [hw40]; rfl)
    · refine (hW8 48 (by decide)).trans ?_
      rw [beq_iff_eq.mp hret]
      show E.load 0 48 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hBm (by decide), ← hrsp]
  · have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 8) (hi := 48) rfl (hBn.mono (by omega))
      (by decide)
    exact h.mono fun q hq => hq.widen (by omega) (hBn.mono (by omega)) (by decide)

end

end

end X86.Pilot.AddTerm
