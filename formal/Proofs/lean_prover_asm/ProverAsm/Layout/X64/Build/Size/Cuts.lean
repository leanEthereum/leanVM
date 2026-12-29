module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `Witness::committed_size` inlined into `cpu::prove_execution`: the cuts

From directive 2658, after `drop_glue::<Trace>`, to 2950, where the transcript's first fragment starts. The code adds
`2^variables` over the layout's placements: a slice at `1976(%rsp)`, `1984(%rsp)`, 24 bytes an entry. It has a loop on
sixteen entries (2806), one on four (2907) and one on one (2941). It calls nothing, and writes only 32 bytes of its
frame, a constant that it spills at `192(%rsp)`.

Region 0 is the frame, 2888 bytes from RSP. Region 1 is the part of the slice that one turn of a loop reads. Regions 2
to 4 are three constants; the code permutes dwords by the first. A register but RSP and the loop's pointer is its own
ghost.
-/

namespace ProverAsm.Layout.X64.Committed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The fragment's jumps (`jumpTable code` restricted). -/
def jt : List (Nat × Nat) :=
  [(2660, 2668), (2664, 2672), (2667, 2933), (2671, 2950), (2674, 2790), (2677, 2891), (2880, 2806), (2890, 2933),
    (2927, 2907), (2949, 2941)]

/-- The cuts' directives: the start of the code on sixteen entries, its loop, the code on four, its loop, the code on
one, its loop, the stop. -/
def cuts : List Nat := [2790, 2806, 2891, 2907, 2933, 2941, 2950]

/-- A register as its own ghost. -/
def own (r : Reg64) : Reg64 × Sym := (r, .var r.idx)

/-- A vector register as it is. -/
def ownV (r : RegMm) : RegMm × List Sym := (r, (List.range 8).map (.vreg r))

/-- The registers of every cut but the loop's pointer. -/
def baseR : List (Reg64 × Sym) :=
  (.rsp, .ptr 0 0) :: [.rax, .rcx, .rdx, .rbx, .rbp, .rsi, .r8, .r9, .r12, .r13, .r14, .r15].map own

/-- A cut on a part of `n` bytes of the slice: `rp` the registers that are not their own ghosts, `ws` what it knows
besides the constant. -/
def cN (i n : Nat) (rp : List (Reg64 × Sym)) (vs : List (RegMm × List Sym)) (ws : List Write := []) : Cut2 where
  i := i
  rs := [(18, 2888), (19, n), (20, 16), (21, 8), (22, 8)]
  regs := rp ++ baseR.filter (fun q => !(rp.map (·.1)).contains q.1)
  vregs := vs
  words := ws ++ [⟨2, 0, 8, .lit (6 * 2 ^ 32)⟩, ⟨2, 8, 8, .lit 4⟩]
  bounds := [alignFact 2 16]
  labels := [(".LCPI325_2", 2), (".LCPI325_3", 3), (".LCPI325_4", 4)]
  ro := [1, 2, 3, 4]

/-- The three words of the frame at the start: the slice's pointer (ghost 23), its length (24), the word at
`472(%rsp)` (25). -/
def startW : List Write := [⟨0, 1976, 8, .var 23⟩, ⟨0, 1984, 8, .var 24⟩, ⟨0, 472, 8, .var 25⟩]

/-- The permutation's lanes in a register. -/
def permS : List Sym := [.lit (6 * 2 ^ 32), .lit 4]

def cE : Cut2 := cN 2658 0 [] [] startW
def cB : Cut2 := cN 2790 0 [] []
def c16 : Cut2 := cN 2806 384 [(.rdi, .ptr 1 0)] ([.mm0, .mm3, .mm4, .mm5, .mm6].map ownV)
def c461 : Cut2 := cN 2891 0 [] []
def c4 : Cut2 := cN 2907 96 [(.rdi, .ptr 1 0)] ((.mm1, permS) :: [.mm0, .mm2, .mm3].map ownV)
def c464 : Cut2 := cN 2933 0 [] []
def c1 : Cut2 := cN 2941 24 [(.rcx, .ptr 1 8)] []

end

end ProverAsm.Layout.X64.Committed
