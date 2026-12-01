module

public import X86.Pilot.SdFin

/-!
# `statement::statement_digest`: the contract

The stages in order: the seed (`entry`), the lists' digests (`s17`, `s28`), the commitment's (`s39`), the cells
(`s46`, `s52`), the loop (`loop`), out of it (`exit64`), the digest (`t91`), the end (`t103`).
-/

namespace X86.Pilot.Sd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Code.F.Statement_statement_digest_33f03de4

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **`statement_digest`'s contract**: from `Pre`, it returns with `Post` (or aborts), its callees' contracts given,
libc's allocator, no live block ending at the top of the address space (`TopOk`). -/
theorem spec {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) (htop : TopOk)
    (hts : Spec (Labels.label X86.Code.F.Merkle_hash_to_scalars_729d8cd6.sym) HashScalars.Pre HashScalars.Post)
    (hfs : Spec (Labels.label X86.Code.F.Keccak256_hash_from_state_5df1209d.sym) HashFromState.Pre HashFromState.Post)
    (hda : Spec (Labels.label X86.Code.F.Da_digest_f98daad0.sym) DaDigest.Pre DaDigest.Post)
    (hcl : Spec (Labels.label X86.Code.F.Cells_19d5c705.sym) Cells.Pre Cells.Post)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_0f894c1a.sym) SpecExtend.Pre SpecExtend.PostLv) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hts hpre) fun s1 h1 => ?_
  refine Eventually.bind (s17 hp hfs hts hpre s1 h1) fun s2 h2 => ?_
  refine Eventually.bind (s28 hp hfs hts hpre s2 h2) fun s3 h3 => ?_
  refine Eventually.bind (s39 hp hda hts hpre s3 h3) fun s4 h4 => ?_
  refine Eventually.bind (s46 hp hcl hpre s4 h4) fun s5 ⟨dw, h5⟩ => ?_
  refine Eventually.bind (s52 hp hpre s5 h5) fun s6 ⟨c, cw, fx, h6⟩ => ?_
  refine Eventually.bind (loop hp hse hpre fx (8 + (nC m + 1)) 0 s6 h6 (by omega)) fun s7 h7 => ?_
  refine Eventually.bind (exit64 hp hlibc hpre fx s7 h7) fun s8 h8 => ?_
  refine Eventually.bind (t91 hp htop hfs hts hpre fx s8 h8) fun s9 h9 => ?_
  exact t103 hp hlibc hpre s9 h9

end

end

end X86.Pilot.Sd
