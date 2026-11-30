module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_col_kappa_sources_b1db2fba
public meta import X86.Code.F.Layout_col_kappa_sources_b1db2fba
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Walks of `cpu::layout::col_kappa_sources`, and its output as the Rust computes it

`col_kappa_sources(log_bytecode)` (`crates/lean_vm_core/src/cpu/layout.rs`): a vector of `N_COLUMNS` entries
`Option<(usize, usize)>`, each 24 bytes (the tag, then the pair). `colKappaSources` is the Rust's algorithm over the
layout's constants, `log_bytecode` kept symbolic (`Adj.logBytecode`). `wA` runs to `malloc(3792)`; `wB` from its
return, every loop unrolled (`GLOBAL_COLUMN_BASES` and `TABLE_WIDTHS` known tables, regions 3 and 4, and the two
constant-pool words, 5 and 6), cut at the two outer loops (`wB`, `wC`, `wD`): each loop's writes are a function of the
offset (`f1`, `f2`, `f3`), their composition `fin` decided against the model (`fin_ok`).
-/

namespace X86.Pilot.ColKappa

open X86.Sym X86.Code.F.Layout_col_kappa_sources_b1db2fba

@[expose] public section

/-- A kappa adjustment: a constant, or `log_bytecode`. -/
inductive Adj where
  | k (n : Nat)
  | logBytecode
  deriving DecidableEq

/-- `N_COLUMNS`, the columns `MEMORY_0`, `MEMORY_1`, `MEMORY_FINAL_COUNTERS`, `BYTECODE_FINAL_COUNTERS`, `QKECCAK`
(`verifier::layout`), `OP_KECCAK`, `keccak::SLOT_LOG`. -/
def nColumns : Nat := 158
def memory0 : Nat := 0
def memory1 : Nat := 1
def memoryFinalCounters : Nat := 2
def bytecodeFinalCounters : Nat := 3
def qKeccak : Nat := 4
def opKeccak : Nat := 5
def slotLog : Nat := 6
/-- `GLOBAL_COLUMN_BASES` and `TABLE_WIDTHS`, per table. -/
def globalColumnBases : List Nat := [5, 18, 31, 38, 52, 66]
def tableWidths : List Nat := [13, 13, 7, 14, 14, 92]
/-- `keccak_value(col).is_some()`: `q_keccak`'s slots and the KECCAK table's output lanes. -/
def keccakVirtual (c : Nat) : Bool := (66 ≤ c && c < 80) || (81 ≤ c && c < 131)

/-- `col_kappa_sources`, `log_bytecode` symbolic. -/
def colKappaSources : List (Option (Nat × Adj)) :=
  let k0 := List.replicate nColumns (some (0, Adj.k 0))
  let k1 := ((((k0.set memory0 (some (1, .k 0))).set memory1 (some (1, .k 0))).set memoryFinalCounters
    (some (1, .k 0))).set bytecodeFinalCounters (some (0, .logBytecode))).set qKeccak
    (some (2 + opKeccak, .k slotLog))
  let k2 := (List.range 6).foldl (fun k t => (List.range (tableWidths.getD t 0)).foldl
    (fun k j => k.set (globalColumnBases.getD t 0 + j) (some (2 + t, .k 0))) k) k1
  k2.zipIdx.map fun (e, c) => if keccakVirtual c then none else e

def t8L : Label := ".Lanon.d6ef6121ece7"
def t9L : Label := ".Lanon.c5805368d20d"
def c2L : Label := ".LCPI.Layout_col_kappa_sources_b1db2fba.2"
def c3L : Label := ".LCPI.Layout_col_kappa_sources_b1db2fba.3"

/-- Words below 256 as little-endian bytes. -/
def wordBytes (l : List Nat) : List UInt8 := (l.map fun w => [UInt8.ofNat w, 0, 0, 0, 0, 0, 0, 0]).flatten
def basesBytes : List UInt8 := wordBytes globalColumnBases
def widthsBytes : List UInt8 := wordBytes tableWidths
/-- The constant-pool bytes `vpmovsxbq` widens into the first eight words. -/
def c2Bytes : List UInt8 := [1, 1, 0, 1]
def c3Bytes : List UInt8 := [1, 0, 1, 1]

/-- The tables as the walk knows them. -/
def known : List Write :=
  (globalColumnBases.zipIdx.map fun (b, i) => (⟨3, 8 * i, 8, .lit b⟩ : Write)) ++
  (tableWidths.zipIdx.map fun (b, i) => (⟨4, 8 * i, 8, .lit b⟩ : Write)) ++
  ([1, 1, 0, 1].zipIdx.map fun (b, i) => (⟨5, i, 1, .lit b⟩ : Write)) ++
  ([1, 0, 1, 1].zipIdx.map fun (b, i) => (⟨6, i, 1, .lit b⟩ : Write))

theorem known_ok3 : knownOk 3 basesBytes (known.filter (·.r == 3)) = true := by decide +kernel
theorem known_ok4 : knownOk 4 widthsBytes (known.filter (·.r == 4)) = true := by decide +kernel
theorem known_ok5 : knownOk 5 c2Bytes (known.filter (·.r == 5)) = true := by decide +kernel
theorem known_ok6 : knownOk 6 c3Bytes (known.filter (·.r == 6)) = true := by decide +kernel

/-- The frame from `malloc`'s return address up (region 0). -/
def SA : SState := init [40] [(.rsp, .ptr 0 32)]
/-- Back from `malloc`: the frame, `out` (1), the block (2), the tables (3 to 6). -/
def SB0 : SState := init [40, 24, 3792, 48, 48, 4, 4] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rax, .ptr 2 0)]
  [(t8L, 3), (t9L, 4), (c2L, 5), (c3L, 6)]
def SB : SState := (((SB0.withKnownList (known.filter (·.r == 3))).withKnownList
  (known.filter (·.r == 4))).withKnownList (known.filter (·.r == 5))).withKnownList (known.filter (·.r == 6))
/-- At the tables' loop: the frame, `out`, the block, `GLOBAL_COLUMN_BASES`, `TABLE_WIDTHS`. -/
def SC0 : SState := init [40, 24, 3792, 48, 48] [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.rcx, .lit 0), (.rbx, .ptr 1 0)]
  [(t8L, 3), (t9L, 4)]
def SC : SState := (SC0.withKnownList (known.filter (·.r == 3))).withKnownList (known.filter (·.r == 4))
/-- At the last loop: the frame, `out`, the block. -/
def SD : SState := init [40, 24, 3792] [(.rsp, .ptr 0 8), (.rax, .ptr 2 0), (.rcx, .lit 0), (.rdx, .lit 0),
  (.rbx, .ptr 1 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [31] 8 SB
sym_walk wC := run code jumps [57] 31 SC
sym_walk wD := run code jumps [] 57 SD

def kept4 : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- Entry `o / 24`'s field `o % 24 / 8` after the first loop and the stores: `Some((0, 0))`, then the memory,
bytecode and `q_keccak` columns. -/
def f1 (o : Nat) : Sym :=
  if o % 24 / 8 = 0 then .lit 1
  else if o / 24 ≤ 2 then (if o % 24 / 8 = 1 then .lit 1 else .lit 0)
  else if o / 24 = 3 then (if o % 24 / 8 = 1 then .lit 0 else .reg .r14)
  else if o / 24 = 4 then (if o % 24 / 8 = 1 then .lit 7 else .lit 6)
  else .lit 0

/-- The table a column belongs to. -/
def tableOf (j : Nat) : Option Nat := (List.range 6).find? fun t =>
  globalColumnBases.getD t 0 ≤ j && j < globalColumnBases.getD t 0 + tableWidths.getD t 0

/-- After the tables' loop: their columns `Some((2 + t, 0))`, the rest unwritten. -/
def f2 (o : Nat) : Sym := match tableOf (o / 24) with
  | some t => if o % 24 / 8 = 0 then .lit 1 else if o % 24 / 8 = 1 then .lit (2 + t) else .lit 0
  | none => .load 2 o 8

/-- After the last loop: the virtual columns' tags zero, the rest unwritten. -/
def f3 (o : Nat) : Sym := if o % 24 / 8 = 0 && keccakVirtual (o / 24) then .lit 0 else .load 2 o 8

/-- The word at `o` after the three loops. -/
def fin (o : Nat) : Sym :=
  if f3 o = .load 2 o 8 then (if f2 o = .load 2 o 8 then f1 o else f2 o) else f3 o

/-- An adjustment as the walk holds it. -/
def adjS : Adj → Sym
  | .k n => .lit n
  | .logBytecode => .reg .r14

/-- Entry `j` of the block as the model's entry `e`: `Some` the tag 1 and the pair, `None` the tag 0. -/
def entB (e : Option (Option (Nat × Adj))) (j : Nat) : Bool := match e with
  | some (some (s, a)) => fin (24 * j) == .lit 1 && fin (24 * j + 8) == .lit s && fin (24 * j + 16) == adjS a
  | _ => fin (24 * j) == .lit 0

/-- **The binary's output is the Rust's.** -/
theorem fin_ok : ((List.range nColumns).all fun j => entB colKappaSources[j]? j) = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 3792) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdi) && wA.S0.reg .r14 == some (.reg .rsi) &&
    kept4.all (fun q => wA.S0.reg q == some (.reg q)) && loadSym wA.S0.mem 0 16 8 == .reg .rbx &&
    loadSym wA.S0.mem 0 24 8 == .reg .r14 && loadSym wA.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wA.S0 [(0, 0, 32)] && wA.S0.regions == [40]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 8) && wB.S1.reg .rax == some (.ptr 2 0) &&
    wB.S1.reg .rcx == some (.lit 0) && wB.S1.reg .rbx == some (.ptr 1 0) && wB.S1.reg .r14 == some (.reg .r14) &&
    kept4.all (fun q => wB.S1.reg q == some (.reg q)) && writesWithin wB.S1 [(2, 0, 3792)] &&
    wB.S1.regions == [40, 24, 3792, 48, 48, 4, 4]) = true := by decide +kernel

theorem wB_mem : ((List.range 474).all fun w => loadSym wB.S1.mem 2 (8 * w) 8 == f1 (8 * w)) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 8) && wC.S0.reg .rax == some (.ptr 2 0) &&
    wC.S0.reg .rcx == some (.lit 0) && wC.S0.reg .rdx == some (.lit 0) && wC.S0.reg .rbx == some (.ptr 1 0) &&
    wC.S0.reg .r14 == some (.reg .r14) && kept4.all (fun q => wC.S0.reg q == some (.reg q)) &&
    writesWithin wC.S0 [(2, 0, 3792)] && wC.S0.regions == [40, 24, 3792, 48, 48]) = true := by decide +kernel

theorem wC_mem : ((List.range 474).all fun w => loadSym wC.S0.mem 2 (8 * w) 8 == f2 (8 * w)) = true := by
  decide +kernel

theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 0 40) && popsOk wD.S0 0 [(.rbx, 16), (.r14, 24)] &&
    loadSym wD.S0.mem 1 0 8 == .lit 158 && loadSym wD.S0.mem 1 8 8 == .ptr 2 0 &&
    loadSym wD.S0.mem 1 16 8 == .lit 158 && writesWithin wD.S0 [(1, 0, 24), (2, 0, 3792)] &&
    wD.S0.regions == [40, 24, 3792]) = true := by decide +kernel

theorem wD_mem : ((List.range 474).all fun w => loadSym wD.S0.mem 2 (8 * w) 8 == f3 (8 * w)) = true := by
  decide +kernel

end

end X86.Pilot.ColKappa
