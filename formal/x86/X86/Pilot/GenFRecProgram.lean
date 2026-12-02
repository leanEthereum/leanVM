module

public import X86.Auto.FRecZ
public import X86.Auto.PfFZ
public import X86.Code.Placed
public import X86.Pilot.AutoHintsPushVProgram
public import X86.Pilot.Program

/-!
# Program theorems under `Fors_fors_recover_532f93ae`, composed by `scripts/gen_program.py` (generated)

Each theorem is its function's contract at its placement, every callee contract discharged by a program
theorem at the callee's entry. Regenerate, do not edit.
-/

@[expose] public section

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm vecV hPush)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfFC (cE cH cM cB cD cR cC cR2 cI named vH vB vP vC vI vT bornC)
open X86.Code.F.Keccak256_path_fold_ec9af614

/-- `Keccak256_path_fold_ec9af614` in the program, from `X86.Auto.PfF.spec` (generated). -/
theorem _root_.X86.Pilot.Gen.prog_Keccak256_path_fold_ec9af614 [XHostV] [AllocModel]
    (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (hsz : 0 < AllocModel.size) (hs : List Strm) :
    Spec (Host.addrOf X86.Code.F.Keccak256_path_fold_ec9af614.offset) (PreV hs) (PostV hs) :=
  X86.Auto.PfF.spec (X86.Code.F.Keccak256_path_fold_ec9af614.placed h)
    hlibc
    (fun _ => (Spec.at_entry (X86.Code.F.Push_e369d0fd.placed h) X86.Code.F.Push_e369d0fd.entry_at
        (X86.Pilot.hintsPushV h hlibc hsz (by omega) _)))
    (Spec.at_entry (X86.Code.F.Hash_th_f887c0e6.placed h) X86.Code.F.Hash_th_f887c0e6.entry_at (X86.Pilot.hashTh h))
    hs

end X86.Auto.PfF

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)
open X86.Auto.PfF (dmem_eq)
open X86.Code.F.Fors_fors_recover_532f93ae

/-- `Fors_fors_recover_532f93ae` in the program, from `X86.Auto.FRec.spec` (generated). -/
theorem _root_.X86.Pilot.Gen.prog_Fors_fors_recover_532f93ae [XHostV] [AllocModel]
    (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (hsz : 0 < AllocModel.size) (hs : List Strm) :
    Spec (Host.addrOf X86.Code.F.Fors_fors_recover_532f93ae.offset) (PreV hs) (PostV hs) :=
  X86.Auto.FRec.spec (X86.Code.F.Fors_fors_recover_532f93ae.placed h)
    (Spec.at_entry (X86.Code.F.Hash_th_f887c0e6.placed h) X86.Code.F.Hash_th_f887c0e6.entry_at (X86.Pilot.hashTh h))
    (fun _ => (Spec.at_entry (X86.Code.F.Keccak256_path_fold_ec9af614.placed h)
        X86.Code.F.Keccak256_path_fold_ec9af614.entry_at
        (X86.Pilot.Gen.prog_Keccak256_path_fold_ec9af614 h hlibc hsz _)))
    hs

end X86.Auto.FRec
end
