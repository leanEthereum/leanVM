module

public import ProverAsm.Bus.X64.LayoutOf.Fn.Entry
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: the form of its cuts

- `lz`: the call of `layout_of` as a `Pm` of the kit `Fn`;
- `eT`, `mkT`: the cuts, for the constants `cs` that a part of the code reads.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn

@[expose] public section

/-- The call of `layout_of`. -/
abbrev lz (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) : Pm :=
  ⟨rt, S, 912, σ0, m0, [(reg m0 .rdi, 208)], [], σ0.live⟩

/-- The result and the row counts. -/
def obT : List (Reg64 × Nat) := [(.rdi, 208), (.rcx, 48)]

/-- The runtime's functions that the code calls through their GOT slots, in regions 3 to 7. -/
def gsT : List Label := ["malloc", "calloc", "free", "memcpy", "memmove"]

/-- The fixed regions with the constants `cs`, the first in region 8. -/
def eT (cs : List (Label × Nat)) (bd : List (Sym × Nat)) : Cut2 := startC 912 obT gsT 0 [2] cs bd

/-- Their number. -/
abbrev nbT (cs : List (Label × Nat)) : Nat := obT.length + 1 + (gsT.length + cs.length)

/-- The caller's registers on the stack, and the result's place. -/
def svW : List Write := [⟨0, 864, 8, .var 1⟩, ⟨0, 872, 8, .var 12⟩, ⟨0, 880, 8, .var 13⟩, ⟨0, 888, 8, .var 14⟩,
  ⟨0, 896, 8, .var 15⟩, ⟨0, 904, 8, .var 7⟩, ⟨0, 768, 8, .ptr 1 0⟩]

/-- A cut: the open ranges `rs`, the registers, the known words `ws` besides the saved ones. -/
def mkT (cs : List (Label × Nat)) (bd : List (Sym × Nat)) (i ret : Nat) (rs : List (Nat × Nat))
    (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := (eT cs bd).rs ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := gotWords 2 gsT ++ (⟨0, 912, 8, .var 16⟩ :: svW ++ ws)
  labels := (eT cs bd).labels
  ro := (eT cs bd).ro
  bounds := bd
  born := (List.range rs.length).map (nbT cs + ·)
  dirty := [(0, 0, 912), (1, 0, 208)] ++ rs.mapIdx fun j r ↦ (nbT cs + j, 0, r.2)
  ret := ret

/-- A value that does not depend on the constants' regions and ghosts. -/
def okSym (n : Nat) : Sym → Bool
  | .var j => decide (j < 18 ∨ 18 + n ≤ j)
  | .lit _ => true
  | .ptr r _ => decide (r ≤ 2)
  | .label _ => true
  | _ => false

/-- The number of label regions. -/
abbrev nlT (cs : List (Label × Nat)) : Nat := gsT.length + cs.length

/-- **What the change asks of the old cut `A`**: the same first regions, no open range, and the registers and the words
that the new cut keeps. -/
def rebOk (A : Cut2) (cs : List (Label × Nat)) (bd : List (Sym × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) :
    Bool :=
  decide (A.rs.take 3 = [(17, 920), (5, 208), (2, 48)]) &&
    ((Reg64.rsp, Sym.ptr 0 8) :: regs).all (fun q ↦ decide (A.S.reg q.1 = some q.2) && okSym (nlT cs) q.2) &&
    ((⟨0, 912, 8, .var 16⟩ : Write) :: svW ++ ws).all
      (fun w ↦ decide (w ∈ A.words) && decide (w.r ≤ 2) && okSym (nlT cs) w.v) &&
    bd.all (fun q ↦ fixBound (nbT cs) q.1) && rsOk 912 (nbT cs) (mkT cs bd 0 0 [] regs [] ws) &&
    ((eT cs bd).rs.all fun q ↦ decide (0 < q.2) &&
      (decide (q.1 ∈ [17, 5, 2]) || decide (18 ≤ q.1 ∧ q.1 < 18 + nlT cs))) &&
    (eT cs bd).labels.all fun q ↦
      decide ((eT cs bd).labels.lookup q.1 = some q.2)

end

end ProverAsm.Bus.X64.LayoutOf.Tail
