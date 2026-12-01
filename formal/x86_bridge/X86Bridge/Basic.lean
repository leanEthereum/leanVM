module

public import X86.Cfg.EndStatement
public import X86.Code.Placed
public import X86.Code.Image
public import LeanVM.FvEntry.Prove

/-!
# The x86 end statement over `formal/`'s specification

`X86.End.EndStatement` (`formal/x86`) is stated over a `Target` of parameters, since `formal/x86` imports nothing of
`formal/lean_vm`. Here they are `formal/`'s own: the executable specification of `leanvm_fv_prove`,
`LeanVM.FvEntry.fvProve`, its errors `FvError` and their codes, `Error::Prove` the excluded error. The entry is
`leanvm_fv_prove`'s in the program `lake exe ingest` writes (`X86.Code.prog`).

The canonical guest's bytes (`Program::to_bytes` of `aggregation::unified_guest`) are a parameter; the end theorem
takes them to be `Decode.guestBytes` (`DecodeGuest`), which no vector yet checks against the Rust's.
-/

@[expose] public section

namespace X86Bridge

open X86.End

/-- **`formal/`'s target**: `LeanVM.FvEntry.fvProve` and its errors, on the guest bytes `guestBytes`. -/
noncomputable def fvTarget (guestBytes : List UInt8) : Target where
  Err := LeanVM.FvEntry.FvError
  code := LeanVM.FvEntry.FvError.code
  proveErr := .prove
  fvProve := LeanVM.FvEntry.fvProve
  guestBytes := guestBytes
  image := X86.Code.image
  statics := X86.Code.statics

/-- **The end statement of the x86 proofs**: on any host that places the ingested program, `leanvm_fv_prove`'s entry
meets `EndStatement` for `formal/`'s target (its external functions assumed libc's: the pool is the program's own
code, its single-thread path proved): from a state with `stackBytes` of stack and the program's data loaded at its
addresses in the binary (`Args.atBinary`: the host's layout is any, the data's addresses are the binary's).
`X86Bridge.fvPre_satisfiable` gives such a state on which `fvProve` does not answer `Error::Prove`. This is a
statement: `EndSpec.fvEndStatementG` reduces it to `leanvm_fv_prove`'s whole contract (`X86Open`), `NodeRel` and
`CountOk`, which are hypotheses (see `EndSpec`'s module doc). -/
def FvEndStatement (guestBytes : List UInt8) : Prop :=
  ∀ [X86.XHost] [X86.AllocModel], Host.prog = X86.Code.prog →
    EndStatement (fvTarget guestBytes) (Host.addrOf X86.Code.F.Leanvm_fv_prove.offset)

end X86Bridge

end
