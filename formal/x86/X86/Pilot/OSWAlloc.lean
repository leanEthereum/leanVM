module

public import X86.Pilot.OSWMem
public meta import X86.Code.F.Open_slot_weights_a7fa06b0
public meta import X86.Sym

/-!
# `slot_weights`: the size and `calloc`

`step21`: walk `w21` to the size computation (28), RAX `25 segments - 1` (`A28`). `step28`: walk `w28` (the shift,
the checks, the empty allocation's branch refuted) to `calloc(1, 16 L)`, its contract, `A54`: `Mem` with the output
zero.
-/

namespace X86.Pilot.OSW

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)
open X86.Pilot.OSWWalks X86.Code.F.Open_slot_weights_a7fa06b0

@[expose] public section

theorem msb_small {n : Nat} (h : n < 2 ^ 63) :
    (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)).msb = false := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.msb_eq_decide, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  omega

/-- A byte of a range none of whose bytes is data memory is not data memory. -/
theorem inRange_none {d : DataMem} {p q : BitVec 64} {n : Nat} (h : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none)
    (hq : InRange p n q) : d.get? q = none := by
  have e : q = p + BitVec.ofNat 64 (q - p).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact h _ hq

section
variable [XHostV] [AllocModel]

/-- At the size computation (28). -/
structure A28 (k D : Nat) (m : MachineData) (blk : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (25 * segs m - 1)
  a : A21 k D m blk ⟨st.data, Host.addrOf (k + 21)⟩

/-- **To the size computation**: walk `w21`. -/
theorem step21 {k D : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {blk : BitVec 64}
    {st : MachineState} (hA : A21 k D m blk st) : Eventually stepX (A28 k D m blk) st := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hpre.stk
  have hBm : Mapped st.data.dmem (B m) 152 ∧ NoWrap (B m) 152 := win_part hpre.stk hA.cf.kept
    (by omega_only [hW, hB, hsp0, fr_eq D]) (by omega_only [hB, hsp0, fr_eq D])
  let E := Env.ofMachine st.data [(B m, 152)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨hBm, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E T21 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split w21_ok with hax hkp hsp hmem hrg
  have hr14 : E.regs .r14 = BitVec.ofNat 64 (segs m) := hA.r14.trans (ofN _)
  have hs40 := hpre.s40
  have hx : xS.eval E = BitVec.ofNat 64 (25 * segs m - 1) := x_eval E hr14 hs40
  walk_open hp w21 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have hc := hc1.1
    change (BinOp.apply .and .W64 (xS.eval E) (xS.eval E)).msb = true at hc
    rw [hx, msb_small (by omega)] at hc
    exact absurd hc (by decide)
  · have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 hkp hq
    refine .done _ ⟨hpc1, (reg_of hm1 hax).trans hx, ⟨rfl, ?_, ⟨?_, hm1.df.trans hA.cf.df, ?_⟩, ?_,
      (hk .r13 (by simp)).trans hA.r13, (hk .rbp (by simp)).trans hA.rbp, (hk .r14 (by simp)).trans hA.r14,
      (hk .r15 (by simp)).trans hA.r15, hA.nz, hA.al, ?_, ?_, ?_, ?_, ?_⟩⟩
    · exact ((reg_of hm1 hsp).trans (eval_ptr rfl 8)).trans hA.rsp.symm |>.trans hA.rsp
    all_goals first
      | (show WordsAt st1.data.dmem _ _; rw [hd]; first | exact hA.cf.words | exact hA.lw)
      | (show Kept _ st1.data.dmem; rw [hd]; exact hA.cf.kept)
      | (show Fresh _ st1.data.dmem _ _; rw [hd]; exact hA.fresh)
      | (show live st1.data.dmem _ = _; rw [hd]; exact hA.lv)
      | (show ∀ q, _ → _ → live st1.data.dmem q = _; rw [hd]; exact hA.lvo)
      | (show TblAt st1.data.dmem _ _ _; rw [hd]; exact hA.tbl)
      | (show SameOutside _ st1.data.dmem _; rw [hd]; exact hA.fr)

end

end

end X86.Pilot.OSW
