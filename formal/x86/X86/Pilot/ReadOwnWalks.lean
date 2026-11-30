module

public import X86.Cfg.Sim3OwnPush
public import X86.Code.F.Read_e7b57311
public meta import X86.Code.F.Read_e7b57311
public meta import X86.Sym
public meta import X86.Cfg.Sim3OwnPush

/-!
# `cpu::execute::Mem::read` under `AtO`: cuts, walks, decisions

Five cuts: the entry (`c0`), back from `at` (`cA`, 9: the cell a new region), the merge after `grow_one` (`cG`, 19),
the store (`cD`, 20: the reads vector's slot carved as a new region at `adr`). Region 0 is the frame from the calls'
return slot (48 bytes, then the return address), 1 `self` (144 bytes), 2 the cell (21 bytes), 3 the slot (4 bytes).
Ghost 18 is the cell, 20 the reads' length, 23 the slot, 24 and 25 the cell's value.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Code.F.Read_e7b57311

@[expose] public section

def atL : Label := "_RNvMs6_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7executeNtB5_3Mem2at"
def goL : Label := "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecmE8grow_oneCsbGroKH0PH6o_3isa"

/-- The pushes and the return address. -/
def ws : List Write := [⟨0, 8, 8, .var 1⟩, ⟨0, 16, 8, .var 12⟩, ⟨0, 24, 8, .var 14⟩, ⟨0, 32, 8, .var 15⟩,
  ⟨0, 40, 8, .var 7⟩, ⟨0, 48, 8, .var 16⟩]
/-- The cell index, `esi`. -/
def cS : Sym := .un .trunc .W32 (.var 4)

def c0 : Cut2 := Cut2.entry 48 [(5, 144)] [] [] 9

def cA : Cut2 where
  i := 9
  rs := [(17, 56), (5, 144), (18, 21)]
  ret := 19
  dirty := [(0, 0, 48), (1, 0, 24), (1, 128, 136), (2, 0, 21)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, cS), (.r13, .var 13), (.rax, .ptr 2 0)]
  words := ws

def cG : Cut2 where
  i := 19
  rs := [(17, 56), (5, 144), (18, 21)]
  dirty := [(0, 0, 48), (1, 0, 24), (1, 104, 136), (2, 0, 21)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, cS), (.r12, .var 20), (.r13, .var 13), (.r14, .var 24),
    (.r15, .var 25)]
  words := ws

/-- The slot's address: the block (from the header at 112) plus four times the length. -/
def adr : Sym := mkAdd64 (mkAdd64 (.load 1 112 8) (mkBin .mul .W64 (.var 20) (.lit 4))) (.lit 0)

def cD : Cut2 where
  i := 20
  rs := [(17, 56), (5, 144), (18, 21), (23, 4)]
  dirty := [(0, 0, 48), (1, 0, 24), (1, 104, 136), (2, 0, 21), (3, 0, 4)]
  regs := cG.regs
  words := ws
  aliases := [(adr, 3, 0)]

sym_walk w0 := run code jumps [9] 0 c0.S
sym_walk wA := run code jumps [19] 9 cA.S
sym_walk wG := run code jumps [20] 19 cG.S
sym_walk wD := run code jumps [] 20 cD.S

/-- The edge to the slot: its base. -/
def σD : List (Nat × Sym) := [(23, adr)]

theorem ok0 : callOk2 [] [(.rax, 18)] [] c0 cA 2 w0.S0 [(0, 0, 48)] [(1, 0, 24), (1, 128, 136)] [] [] = true := by
  decide +kernel
theorem fc0 : frameCall c0.toCut w0.S0 48 = true ∧ w0.S0.reg .rdi = some (.ptr 1 0) ∧ w0.S0.reg .rsi = some (.var 4) :=
  by decide +kernel
theorem ww0 : writesWithin w0.S0 [(0, 0, 48)] = true := by decide +kernel
theorem inf0 : ([5, 17].all fun j => sv (infer [] (exOf [(.rax, 18)] []) c0.toCut cA.toCut w0.S0) j == .var j) =
    true := by decide +kernel
/-- The ghosts the edges from `cA` name: the cell (kept), the length, the cell's value. -/
def infOk (σ : List (Nat × Sym)) : Bool :=
  sv σ 18 == .var 18 && sv σ 20 == .load 1 120 8 && sv σ 24 == .load 2 0 8 && sv σ 25 == .load 2 8 8
theorem infA1 : infOk (infer [] [] cA.toCut cG.toCut wA.S1) = true := by decide +kernel
theorem infA2 :
    infOk (infer [] (exOf [(.rax, 26)] [(1, 104, 22), (1, 104 + 8, 21)]) cA.toCut cG.toCut wA.S2) = true := by
  decide +kernel
theorem wwA : writesWithin wA.S1 [(2, 20, 21)] = true ∧ writesWithin wA.S2 [(0, 0, 8), (2, 20, 21)] = true := by
  decide +kernel
theorem memA : loadSym wA.S1.mem 2 20 1 = .lit 2 ∧ loadSym wA.S2.mem 2 20 1 = .lit 2 ∧ wA.S1.regions = [56, 144, 21] ∧
    wA.S2.regions = [56, 144, 21] := by decide +kernel
theorem exA2 : wA.S2.reg .rdi = some (.ptr 1 104) := by decide +kernel
theorem fcA2 : frameCall cA.toCut wA.S2 48 = true := by decide +kernel
theorem wwA0 : writesWithin wA.S0 [] = true := by decide +kernel
theorem exA0 : wA.S0.reg .rax = some (.load 2 0 8) ∧ wA.S0.reg .rdx = some (.load 2 8 8) := by decide +kernel
theorem okA0 : exitOk 48 cA.toCut wA.S0 (.var 16) [] = true := by decide +kernel
theorem okA1 : edgeOk2 [] cA cG 3 wA.S1 [(2, 20, 21)] = true := by decide +kernel
theorem okA2 : callOk2 [] [(.rax, 26)] [(1, 104, 22), (1, 104 + 8, 21)] cA cG 3 wA.S2 [(0, 0, 8), (2, 20, 21)]
    [(1, 104, 104 + 16)] [] [] = true := by decide +kernel
theorem shA2 : growShapeO cA wA.S2 48 1 104 = true := by decide +kernel
theorem fitA : fits cA.toCut [(2, 20, 21)] = true ∧ fits cA.toCut [(0, 0, 8), (2, 20, 21)] = true := by decide +kernel
theorem okG : edgeOkO σD cG cD 3 wG.S0 [] [] = true := by decide +kernel
theorem ndG : newDirty cD 3 = true := by decide +kernel
theorem adr_eq : adr = .bin .add .W64 (.load 1 112 8) (.bin .mul .W64 (.var 20) (.lit 4)) := by decide +kernel
/-- The edge to the slot keeps the ghosts. -/
noncomputable def σG : List (Nat × Sym) := infer σD [] cG.toCut cD.toCut wG.S0
theorem infG5 : sv σG 5 = .var 5 := by decide +kernel
theorem infG17 : sv σG 17 = .var 17 := by decide +kernel
theorem infG18 : sv σG 18 = .var 18 := by decide +kernel
theorem infG20 : sv σG 20 = .var 20 := by decide +kernel
theorem infG24 : sv σG 24 = .var 24 := by decide +kernel
theorem infG25 : sv σG 25 = .var 25 := by decide +kernel
theorem infG23 : sv σG 23 = adr := by decide +kernel
theorem inhG : inherits (infer σD [] cG.toCut cD.toCut wG.S0) [] cG.toCut cD.toCut 3 = true ∧
    writesWithin wG.S0 [] = true := by decide +kernel
theorem exD : wD.S0.reg .rax = some (.var 24) ∧ wD.S0.reg .rdx = some (.var 25) ∧
    writesWithin wD.S0 [(1, 120, 128), (3, 0, 4)] = true ∧
    loadSym wD.S0.mem 1 120 8 = .bin .add .W64 (.var 20) (.lit 1) ∧ loadSym wD.S0.mem 3 0 4 = cS ∧
    loadSym wD.S0.mem 2 20 1 = .load 2 20 1 ∧ wD.S0.regions = [56, 144, 21, 4] := by decide +kernel
theorem fitD : fits cD.toCut [(1, 120, 128), (3, 0, 4)] = true := by decide +kernel
theorem okD : exitOk 48 cD.toCut wD.S0 (.var 16) [(1, 120, 128), (3, 0, 4)] = true := by decide +kernel

end

end X86.Pilot.ReadOwn
