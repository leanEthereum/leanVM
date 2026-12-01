module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Cpu_xi_form_base_9c3ce6d9
public meta import X86.Code.F.Cpu_xi_form_base_9c3ce6d9
public meta import X86.Sym

/-!
# Pilot: `cpu::xi_form_base`, the batch's first bus power

`xi_form_base()` (`crates/stable_prover/lean_vm_core/src/cpu/mod.rs`): the tables' constraint count, which the
compiler folds to a six-byte array in the red zone and a loop that counts its entries; one walk unrolls it to 2.
-/

namespace X86.Pilot.XiFormBase

open X86.Sym X86.Code.F.Cpu_xi_form_base_9c3ce6d9

@[expose] public section

/-- The red zone's 8 bytes and the return address (region 0). -/
def X0 : SState := init [16] [(.rsp, .ptr 0 8)]

sym_walk xA := run code jumps [] 0 X0

theorem xA_ok : (xA.S0.reg .rax == some (.lit 2) && xA.S0.reg .rsp == some (.ptr 0 16) && csOk xA.S0 &&
    writesWithin xA.S0 [(0, 0, 8)]) = true := by decide +kernel

/-- The red zone and the return address. -/
def zoneOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 8

def Pre (m : MachineData) : Prop := 8 ≤ (rspOf m).toNat ∧ Mapped m.dmem (zoneOf m) 16 ∧ NoWrap (zoneOf m) 16

/-- The postcondition: RAX 2; every other byte as it was but the red zone; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = 2 ∧ SameOutside m.dmem m'.dmem (InRange (zoneOf m) 8) ∧ Saved m m'

section
variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m ⟨hsp, hmap, hnw⟩
  have hz : zoneOf m + BitVec.ofNat 64 8 = rspOf m := by unfold zoneOf; rw [BitVec.sub_add_cancel]
  let E := Env.ofMachine m [(zoneOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E X0 m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hz.symm.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok := xA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hax, hsp'⟩, hcs⟩, hww⟩ := hok
  refine walk_then hp xA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hf : SameOutside m.dmem st'.data.dmem (InRange (zoneOf m) 8) := by
    have h := hm'.sameOutside_range hwf hww (r := 0) (sz := 16) (lo := 0) (hi := 8) rfl
      (by unfold NoWrap at hnw ⊢; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hw8 : word st'.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    unfold NoWrap at hnw
    rw [← hz, hf.word fun j hj => by range_omega]
  refine ⟨?_, ?_, (hm'.regs .rax _ hax).trans rfl, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  · rw [show st'.pc = _ from hpc', show (Sym.load 0 8 8).eval E = E.load 0 8 8 from rfl,
      load_eq (r := 0) rfl hmap (by decide), hz]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp', show (Sym.ptr 0 16).eval E = zoneOf m + BitVec.ofNat 64 16
      from eval_ptr rfl 16]
    unfold zoneOf
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

end

end

end X86.Pilot.XiFormBase
