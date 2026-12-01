module

public import X86.Pilot.GrowNNReserveH
public import X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c
public meta import X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c
public meta import X86.Pilot.GrowNNReserveH
public meta import X86.Sym

/-!
# `RawVecInner::reserve::do_reserve_and_handle` for 16-byte elements, `stable_primitives`' copy

The same 28 instructions as `stable_keccak_gkr`'s copy (`GrowNNReserveH`), only the labels renamed, the same
`finish_grow`: its contract (`GrowNNReserveH.PreR`, `GrowNNInline.Post 16 8 GrowNNReserveH.nc`) by its proof, the
walks run over this copy's code.
-/

namespace X86.Pilot.GrowNNReserveH8

open X86.Sym X86.Code.F.Reserve_do_reserve_and_handle_8ac1bc1c X86.Alloc X86.AllocModel X86.Pilot.GrowNNInline
  X86.Pilot.GrowNNReserveH

@[expose] public section

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 19 SB

theorem wA_ok : callOk ncS wA.S1 = true := by decide +kernel
theorem wB_ok : backOk wB.S1 = true := by decide +kernel

variable [XHostV] [AllocModel]

/-- **The contract**, `GrowNNReserveH.spec`'s, over this copy's code. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hfg : Spec (Labels.label X86.Code.F.Finish_grow_52237265.sym) (FinishGrow1.Pre 16) (FinishGrow1.Post 16 8)) :
    Spec (Host.addrOf k) PreR (Post 16 8 nc) := by
  intro m ⟨hpre, hreq⟩
  have hc : capOf m < 2 ^ 63 := by have := hpre.capOk; omega
  have hnc : nc m < 2 ^ 64 := by have := hpre.fit; unfold nc at *; omega
  have hnz : nc m ≠ 0 := by unfold nc; omega
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) (Host.addrOf (k + 19)).toBitVec
  refine walk_then hp wA hwf (by walk_ret) rfl (matchA m _) ⟨fun st0 ⟨_, hc0, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · have h1 : (SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) = true := hc0.1
    have h2 : GrowAmortized.ncC.eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) = true :=
      GrowAmortized.ncC_eval.mpr (by unfold GrowAmortized.lenOf GrowAmortized.addOf; unfold reqOf at hreq; omega)
    have h3 : GrowAmortized.ncC.eval
        (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) =
        !(SBool.cmp .addC .W64 (.reg .rdx) (.reg .rsi)).eval
          (Env.ofMachine m [(selfOf m, 16), (B m, 56)] (fun _ => 0) (Host.addrOf (k + 19)).toBitVec) := rfl
    rw [h3, h1] at h2
    exact absurd h2 (by decide)
  have hl0 := load_eq (m := m) (R := [(selfOf m, 16), (B m, 56)]) (vars := fun _ => 0)
    (ret := (Host.addrOf (k + 19)).toBitVec) (r := 0) (off := 0) rfl hpre.sMap (by decide)
  rw [BitVec.add_zero] at hl0
  have hA := atCall hpre wA_ok hnc (nc_eval hl0 hc hreq) hm1
  exact call_leaf hpc1 hfg (fgPre hpre hnz hA) fun st2 hpc2 hsp2 hQ => fromB hp wB wB_ok hpre hA hQ hsp2 hpc2

end

end X86.Pilot.GrowNNReserveH8
