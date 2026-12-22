module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Entry0

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVm (Region)

public section

variable {a : Region} {s : TState} {inst iw : Array EW} {first claim : KeccakClaimW} {m0 : MachineData}

abbrev argPairs (m0 : MachineData) := [((argsRegion m0 3).addr, 24)]

section
variable [Labels]

theorem arg_alias {env : Env} (h0 : env.base 0 = fbA m0) (h1 : env.base 1 = (argsRegion m0 3).addr)
    (i : Nat) :
    (Sym.ptr 0 ((456 + 8 * i : Nat) : Int)).eval env = env.base 1 + BitVec.ofInt 64 ((8 * i : Nat) : Int) := by
  simp only [Sym.eval, h0, h1, BitVec.ofInt_natCast, argsRegion]
  rw [show 456 + 8 * i = F + (8 + 8 * i) by simp only [F, ← Nat.add_assoc]]
  exact (frame_add F (8 + 8 * i)).trans (by rw [BitVec.ofNat_add, BitVec.add_assoc])

theorem args_wf (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {ret : BitVec 64} : (frameEnv m0 d F (argPairs m0) (fun _ ↦ 0) ret).WF := by
  have hn := frame_noWrap h.stack (F := F) (by native_decide)
  have ha := h.args.2
  have hr : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := NativeRustcVm.toNat_add_ofNat (by omega)
  refine frame_wf ⟨Mapped.keeps (frame_mapped h.stack (by native_decide)) hb.fr.kept, hn⟩ ?_
    (List.pairwise_pair.mpr ?_)
  · intro r hr'
    rcases List.mem_singleton.mp hr' with rfl
    change NativeRustcVm.Mapped d.dmem (rspOf m0 + 8#64) 24 ∧ NativeRustcVm.NoWrap (rspOf m0 + 8#64) 24
    exact ⟨Mapped.keeps h.args.1 hb.fr.kept, by unfold NativeRustcVm.NoWrap; rw [hr]; omega⟩
  · change NativeRustcVm.Apart (fbA m0) (F + 8) (rspOf m0 + 8#64) 24
    unfold NativeRustcVm.Apart
    rw [hr, (context h).fr]
    have := h.stack.1
    have : F ≤ N := by native_decide
    omega

theorem args_match {d : MachineData} (hb : Body m0 d) {ret : BitVec 64} :
    Match (frameEnv m0 d F (argPairs m0) (fun _ ↦ 0) ret) (argsS [] []) d :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial
    ⟨arg_alias rfl rfl 0, arg_alias rfl rfl 1, arg_alias rfl rfl 2, trivial⟩

theorem args_load (h : PreOk a s inst first claim iw m0) {d : MachineData} (hb : Body m0 d)
    {env : Env} (he : env.mem0 = d.dmem) (hb1 : env.base 1 = (argsRegion m0 3).addr)
    {i : Nat} (hi : i < 3) : env.load 1 (8 * i) 8 = stackArg m0 i := by
  rw [NativeRustcVmX64.Arrays.load8_eq, he, hb1, stackArg]
  change (NativeRustcVm.wordOf d.dmem (off (rspOf m0 + 8#64) (8 * i))).toBitVec =
    (NativeRustcVm.wordOf m0.dmem (off (rspOf m0) (8 + 8 * i))).toBitVec
  rw [show off (rspOf m0) (8 + 8 * i) = off (rspOf m0 + 8#64) (8 * i) from (off_off _ _ _).symm]
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro j hj
  rw [show off (rspOf m0 + 8#64) (8 * i) + BitVec.ofNat 64 j =
    off (rspOf m0 + 8#64) (8 * i + j) from off_add _ _ _]
  apply read_kept h hb.same (r := argsRegion m0 3) (by simp [reads])
  change NativeRustcVm.InRange (rspOf m0 + 8#64) 24 (off (rspOf m0 + 8#64) (8 * i + j))
  exact inRange_off_self (by omega) (by native_decide)

end


end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
