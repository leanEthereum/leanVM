module

public import X86.Spec.CallStep
public import X86.Cfg.Tac
public import X86.Code.F.Grind_from_836b3d50
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `ProverState::grind_from` at zero bits

`FiatShamirState::grind_from(bits, from)` (`crates/fiat_shamir_prover/src/lib.rs`) returns `None` at once for
`bits = 0`: the frame (six pushes, 568 bytes), `bits < 64` checked, then the return with RAX zero. The contract at zero
bits, ESI zero: RAX zero, every byte outside the frame as it was, the callee-saved registers kept.
-/

namespace X86.Pilot.GrindFrom0

open X86 X86.Sym X86.Cfg X86.Code.F.Grind_from_836b3d50

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S0 : SState := init [624] [(.rsp, .ptr 0 616)]

sym_walk w := run code jumps [] 0 S0

theorem w_ok : (w.S1.reg .rax == some (.lit 0) && w.S1.reg .rsp == some (.ptr 0 624) &&
    keeps w.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && writesWithin w.S1 [(0, 0, 616)] &&
    w.S1.regions == [624]) = true := by
  decide +kernel

section
variable [XHostV]

/-- The frame: 616 bytes below the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 616

/-- The precondition: ESI zero; the frame and the return address data memory, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  bits : (reg m .rsi).toNat % 2 ^ 32 = 0
  fMap : Mapped m.dmem (F m) 624
  fNw : NoWrap (F m) 624

/-- The postcondition: `None` (RAX zero); every byte outside the frame as it was; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = 0 ∧ SameOutside m.dmem m'.dmem (InRange (F m) 616) ∧ Saved m m'

omit [XHostV] in
theorem esi0 [Labels] {E : Env} (h : (E.regs .rsi).toNat % 2 ^ 32 = 0) :
    BitVec.setWidth 32 (E.regs .rsi) = 0 := by
  apply BitVec.eq_of_toNat_eq
  simpa using h

/-- **The contract** at zero bits. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hrsp : rspOf m = F m + BitVec.ofNat 64 616 := (below_add _ _).symm
  let E := Env.ofMachine m [(F m, 624)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.fMap, hpre.fNw⟩, trivial⟩ (.cons (fun _ h => by cases h) .nil)
  have hm : Match E S0 m := by match_auto using [S0] [hrsp]
  ok_split w_ok with hax hsp hk hww hrg
  have hb : BitVec.setWidth 32 (E.regs .rsi) = 0 := esi0 hpre.bits
  walk_leaves hp w hwf rfl hm []
  · exfalso
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits, hb] at h
    simp at h
  · refine .done _ ⟨exit_ret (r := 0) rfl hpre.fMap (o := 616) (by decide) (by rw [← hrsp]) hpc',
      exit_rsp hm' (k := 624) rfl hsp (by rw [hrsp, BitVec.add_assoc]; rfl), (reg_of hm' hax).trans rfl, ?_,
      fun r hr => ?_, hm'.kept hwf, hm'.df⟩
    · have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 624) (lo := 0) (hi := 616) rfl
        (hpre.fNw.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    · have := calleeSaved_mem hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact reg_all hm' hk (by simp)
  · exfalso
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, BinOp.apply, Width.bits, BitVec.and_self, hb] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.GrindFrom0
