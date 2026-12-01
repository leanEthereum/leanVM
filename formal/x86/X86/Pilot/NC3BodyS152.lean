module

public import X86.Pilot.NC3BodyS152Walks
public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2

/-!
# `product::polynomial`'s pool task (`New_call_3`): a step's positions

Step `z`'s head (152) to its first `embed_run`'s (168): `js = row_positions(r, 8 z)` to frame words 256 to 288
(`PosD`), `js[0]` to 208 (`s152`).
-/

namespace X86.Pilot.NC3BodyS152

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyS152Walks

@[expose] public section

/-- The walk's positions: `js[0] + 64 c`. -/
theorem pS_eval [Labels] {E : Env} {r z : Nat} (h : (Sym.reg .rax).eval E = BitVec.ofNat 64 (jsN r z 0)) :
    ∀ c, (pS c).eval E = BitVec.ofNat 64 (jsN r z c)
  | 0 => h
  | c + 1 => by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 64) ((pS c).eval E) = _
    rw [pS_eval h c]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add]
    congr 1
    unfold jsN
    omega

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC3BodyS152
