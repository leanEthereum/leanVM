module

public import X86.Pilot.NC4Walks
public meta import X86.Pilot.NC4Walks

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 2: `block_sums`' rows, steps and runs

Frame offsets are RSP's plus 32, as in `NC4Walks`. From 117 to row 0's head (`w117`); a row's head to step 0's
(`w120`); a step's head to its first run, the five positions stored (`w126`); run `q`'s head to `embed_run` (`wQ q`,
one walk per run, `qOk`).
-/

namespace X86.Pilot.NC4BodyWalks2

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks

@[expose] public section

def erL : Label := "_RNvNtCs115nMNGgPDe_17stable_keccak_gkr7kernels9embed_run"

sym_walk w117 := run code jumps [120] 117 (fr [])

theorem w117_ok : (frOk w117.S0 && w117.S0.reg .rax == some (.lit 0) && w117.S0.reg .rcx == some (.lit 0) &&
    kp w117.S0 [.r12, .r13] && w117.S0.mem == [] && w117.S0.regions == [92032, 56]) = true := by decide +kernel

sym_walk w120 := run code jumps [126] 120 (fr [])

def rcx1 : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)

theorem w120_ok : (frOk w120.S0 && w120.S0.reg .rbx == some (.lit 8) && w120.S0.reg .rcx == some rcx1 &&
    kp w120.S0 [.rax, .r12, .r13] && loadSym w120.S0.mem 0 104 8 == rcx1 && loadSym w120.S0.mem 0 112 8 == .reg .rax &&
    writesWithin w120.S0 [(0, 104, 120)] && w120.S0.regions == [92032, 56]) = true := by decide +kernel

/-- Position `c`, from RAX. -/
def posS : Nat → Sym
  | 0 => .reg .rax
  | c + 1 => .bin .add .W64 (.lit 64) (posS c)

sym_walk w126 := run code jumps [144] 126 (fr [])

theorem w126_ok : (frOk w126.S0 && w126.S0.reg .rbx == some (.ptr 0 8736) && w126.S0.reg .r15 == some (.lit 0) &&
    kp w126.S0 [.r12, .r13] && loadSym w126.S0.mem 0 120 8 == .reg .rax && loadSym w126.S0.mem 0 128 8 == .reg .rbx &&
    (List.range 5).all (fun c => loadSym w126.S0.mem 0 (160 + 8 * c) 8 == posS c) &&
    writesWithin w126.S0 [(0, 120, 136), (0, 160, 200), (0, 928, 968)] && w126.S0.regions == [92032, 56]) = true := by
  decide +kernel

/-- Run `q`'s head: R15 and RBX known. -/
def SQ (q : Nat) : SState := fr [] [(.r15, .lit q), (.rbx, .ptr 0 (8736 + 10368 * q))]
def wQ (q : Nat) : Option (List Leaf) := run code jumps [] 144 (SQ q)

/-- At `embed_run(block, js[q], extended[q])`. -/
def qLeaf (q : Nat) (lf : Leaf) : Bool :=
  lf.stop == .call erL 153 && lf.S.regions == [92032, 56] && callOk lf.S &&
    lf.S.reg .rdi == some (.load 0 136 8) && lf.S.reg .rsi == some (.load 0 (160 + 8 * q) 8) &&
    lf.S.reg .rdx == some (.ptr 0 (6752 + 10368 * q)) && lf.S.reg .r14 == some (.ptr 0 (6752 + 10368 * q)) &&
    lf.S.reg .r15 == some (.lit q) && lf.S.reg .rbx == some (.ptr 0 (8736 + 10368 * q)) && kp lf.S [.r12, .r13] &&
    writesWithin lf.S [(0, 24, 32)]

def qOk (q : Nat) : Bool :=
  match wQ q with
  | some [lf] => qLeaf q lf
  | _ => false

theorem qOk_all : ∀ q < 5, qOk q = true := by decide +kernel

theorem wQ_some {q : Nat} (hq : q < 5) : ∃ lf, wQ q = some [lf] ∧ qLeaf q lf = true := by
  have h := qOk_all q hq
  unfold qOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks2
