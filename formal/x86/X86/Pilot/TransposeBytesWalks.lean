module

public import X86.Pilot.VecBytes
public import X86.Sym.Facts
public import X86.Spec.CallFrame
public import X86.Code.F.X86_transpose_bytes_83be3869
public meta import X86.Code.F.X86_transpose_bytes_83be3869
public meta import X86.Sym

/-!
# `transpose_bytes`'s walks, as byte maps

`transpose_bytes(rows)` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`) runs in a frame of 4224 bytes from
`F`, 32-byte aligned (region 0: memcpy's red zone at 16, the return address at 56, the saved output pointer at 88, the
scratch at 96, the two halves of `out` at 608 and 1120, the rows' copy at 1632, the work buffer at 2656, the staging at
3168). Every walk between two calls has one leaf; each frame byte it leaves that a later step reads is one byte of the
frame before (`src1`). A point between steps knows a map from frame bytes to bytes of the rows (`rowsM` after the first
copy, ..., `stageM` before the last); `wPart` and `copyOk` decide that a walk and a `memcpy` carry one map to the next.
The checks of the later walks are in `TransposeBytesWalksG`, `T0` and `T1`, each check a few GB, the strides' in parts.
-/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869 X86.Pilot.VecBytes

@[expose] public section

def L1 : Label := ".LCPI.X86_transpose_bytes_83be3869.1"
def L2 : Label := ".LCPI.X86_transpose_bytes_83be3869.2"

/-- The strides `[8, 4, 2, 1]` as quadwords, and the bit-reversal matrix of `vgf2p8affineqb`. -/
def t1Bytes : List UInt8 :=
  [8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
def t2Bytes : List UInt8 := [1, 2, 4, 8, 16, 32, 64, 128]

theorem t1Bytes_length : t1Bytes.length = 32 := rfl
theorem t2Bytes_length : t2Bytes.length = 8 := rfl

def k1 : List Write := [⟨1, 0, 8, .lit 8⟩, ⟨1, 8, 8, .lit 4⟩, ⟨1, 16, 8, .lit 2⟩, ⟨1, 24, 8, .lit 1⟩]
def k2 : List Write := [⟨2, 0, 8, .lit 0x8040201008040201⟩]

theorem k1_ok : knownOk 1 t1Bytes k1 = true := by decide +kernel
theorem k2_ok : knownOk 2 t2Bytes k2 = true := by decide +kernel

/-- A walk inside the frame: the frame (region 0) and both tables (regions 1 and 2), the registers `ks`. -/
def SM (ks : List (Reg64 × Sym)) : SState :=
  ((((init [4224, 32, 8] ks [(L1, 1), (L2, 2)]).withAlign 0 5).withAlign 1 5).withKnownList k1).withKnownList k2

/-- The entry and the exit: the saves and the return address, 56 bytes from RSP - 48. -/
def SE : SState := init [56] [(.rsp, .ptr 0 48)]
def SX : SState := init [56] [(.rbp, .ptr 0 40)]

-- The pushes, to the store below the aligned frame.
sym_walk wE := run code jumps [10] 0 SE
sym_walk wX := run code jumps [] 160 SX

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 4064)

theorem wE_ok : (wE.S0.reg .rsp == some alS && wE.S0.reg .rbp == some (.ptr 0 40) &&
    wE.S0.reg .rdi == some (.reg .rdi) && wE.S0.reg .rsi == some (.reg .rsi) &&
    [0, 1, 2, 3, 4, 5].all (fun i => loadSym wE.S0.mem 0 (8 * i) 8 ==
      .reg ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax)) &&
    writesWithin wE.S0 [(0, 0, 48)] && wE.S0.regions == [56]) = true := by decide +kernel

/-! ## Byte maps -/

/-- The frame byte `o` a walk leaves, if it is one frame byte `o'` before. -/
def src1 (S : SState) (o : Nat) : Option Nat :=
  match (symBit 40 (loadSym S.mem 0 o 1) 0).bind asBit with
  | some (_, o', _) =>
    if (List.range 8).all (fun t => symBit 40 (loadSym S.mem 0 o 1) t == some ⟨false, [.bit 0 o' t]⟩) then some o'
    else none
  | none => none

/-- Each frame byte in `[lo, hi)` that `M'` names is a byte `M` names, moved by the walk. -/
def walkR (S : SState) (M M' : Nat → Option Nat) (lo hi : Nat) : Bool :=
  (List.range' lo (hi - lo)).all fun o => match M' o with
    | none => true
    | some j => match src1 S o with
      | some o' => decide (o' < 4224) && M o' == some j
      | none => false

/-- Each byte `M'` names is a byte `M` names, copied by `memcpy(a, b, n)` or kept (outside its red zone). -/
def copyOk (a b n : Nat) (M M' : Nat → Option Nat) : Bool :=
  (List.range 4224).all fun o => match M' o with
    | none => true
    | some j => if a ≤ o ∧ o < a + n then M (o - a + b) == some j else decide (o < 16 ∨ 56 ≤ o) && M o == some j

def rev4 (d : Nat) : Nat := 8 * (d % 2) + 4 * (d / 2 % 2) + 2 * (d / 4 % 2) + d / 8

/-- The rows' copy. -/
def rowsM (o : Nat) : Option Nat := if 1632 ≤ o ∧ o < 2656 then some (o - 1632) else none
/-- Half `h` of the rows gathered at `base`: vector `d` is half `h` of row `rev4 d`. -/
def gathM (base h o : Nat) : Option Nat :=
  if base ≤ o ∧ o < base + 512 then some (64 * rev4 ((o - base) / 32) + 32 * h + (o - base) % 32) else none
/-- Half `h` of `out` at `base`: byte `b` of lane `l` of vector `i` is byte `b` of column `32 h + 16 l + i`. -/
def colM (base h o : Nat) : Option Nat :=
  if base ≤ o ∧ o < base + 512 then
    some (64 * ((o - base) % 16) + 32 * h + 16 * ((o - base) % 32 / 16) + (o - base) / 32) else none
/-- The staging: byte `b` of column `n` at `16 n + b`. -/
def stageM (o : Nat) : Option Nat :=
  if 3168 ≤ o ∧ o < 4192 then some (64 * ((o - 3168) % 16) + (o - 3168) / 16) else none

def un (a b : Nat → Option Nat) (o : Nat) : Option Nat :=
  match a o with
  | some j => some j
  | none => b o

/-- Before half `h`'s strides, after them, after their copy to `out`. -/
def pre80 (h : Nat) : Nat → Option Nat := if h = 0 then un rowsM (gathM 2656 0) else un (colM 608 0) (gathM 2656 1)
def mid (h : Nat) : Nat → Option Nat := if h = 0 then un rowsM (colM 2656 0) else un (colM 608 0) (colM 2656 1)
def pre47 (h : Nat) : Nat → Option Nat := if h = 0 then un rowsM (colM 608 0) else un (colM 608 0) (colM 1120 1)

theorem stage_ok : ∀ n < 64, ∀ b < 16, stageM (3168 + (16 * n + b)) = some (64 * b + n) := by decide +kernel

/-! ## Segments: a walk to `memcpy` -/

/-- A value a point keeps in a register: a frame address or a literal. -/
def simple : Sym → Bool
  | .ptr r _ => r == 0
  | .lit _ => true
  | _ => false

/-- The callee-saved registers `cs` hold their values. -/
def csAll (S : SState) (cs : List (Reg64 × Sym)) : Bool :=
  cs.all fun p => calleeSaved p.1 && S.reg p.1 == some p.2 && simple p.2

/-- One leaf, at `memcpy(F + a, F + b, n)` returning to `j`: RBP and the saved output pointer kept, the callee-saved
`cs`, writes inside the frame above the red zone, the copy carrying `M'` to `M''`. -/
def segOk (r : Option (List Leaf)) (j a b n : Nat) (cs : List (Reg64 × Sym)) (M' M'' : Nat → Option Nat) : Bool :=
  match r with
  | some [lf] => lf.stop == .call "memcpy" j && lf.S.reg .rdi == some (.ptr 0 a) && lf.S.reg .rsi == some (.ptr 0 b) &&
      lf.S.reg .rdx == some (.lit n) && lf.S.reg .rsp == some (.ptr 0 56) && lf.S.reg .rbp == some (.reg .rbp) &&
      csAll lf.S cs && loadSym lf.S.mem 0 88 8 == .load 0 88 8 && writesWithin lf.S [(0, 40, 4224)] &&
      lf.S.regions == [4224, 32, 8] && decide (64 ≤ a ∧ 64 ≤ b ∧ a + n ≤ 4224 ∧ b + n ≤ 4224 ∧ 0 < n) &&
      decide ((a + n ≤ b ∨ b + n ≤ a) ∧ (a + n ≤ 88 ∨ 96 ≤ a)) && copyOk a b n M' M''
  | _ => false

/-- The walk's part: its one leaf carries `M` to `M'` over the frame bytes in `[lo, hi)`. -/
def wPart (r : Option (List Leaf)) (M M' : Nat → Option Nat) (lo hi : Nat) : Bool :=
  match r with
  | some [lf] => walkR lf.S M M' lo hi
  | _ => false

theorem wPart_split {r : Option (List Leaf)} {M M' : Nat → Option Nat} {lo mid hi : Nat}
    (h1 : wPart r M M' lo mid = true) (h2 : wPart r M M' mid hi = true) (hl : lo ≤ mid) (hh : mid ≤ hi) :
    wPart r M M' lo hi = true := by
  unfold wPart walkR at *
  split
  · rename_i lf
    simp only [] at h1 h2
    rw [show hi - lo = (mid - lo) + (hi - mid) by omega, ← List.range'_append_1, show lo + (mid - lo) = mid by omega,
      List.all_append, h1, h2, Bool.and_self]
  · simp_all

def ks64 (cs : List (Reg64 × Sym)) : List (Reg64 × Sym) := (.rsp, .ptr 0 64) :: cs

/-- The registers of half `h`'s loop. -/
def ksT (h : Nat) : List (Reg64 × Sym) := [(.r14, .ptr 0 96), (.r15, .ptr 0 2656),
  (.r12, .ptr 0 ((608 + 512 * h : Nat) : Int)), (.r13, .lit (h + 1)), (.rbx, .lit (512 * (h + 1)))]

/-- The first walk: the output pointer saved, then `memcpy(F + 1632, rows, 1024)` returning to 16. -/
def aOk (r : Option (List Leaf)) : Bool :=
  match r with
  | some [lf] => lf.stop == .call "memcpy" 16 && lf.S.reg .rdi == some (.ptr 0 1632) &&
      lf.S.reg .rsi == some (.reg .rsi) && lf.S.reg .rdx == some (.lit 1024) && lf.S.reg .rsp == some (.ptr 0 56) &&
      lf.S.reg .rbp == some (.reg .rbp) && loadSym lf.S.mem 0 88 8 == .reg .rdi &&
      writesWithin lf.S [(0, 40, 4224)] && lf.S.regions == [4224, 32, 8]
  | _ => false

/-- The last walk: then `memcpy(out, F + 3168, 1024)` returning to 160. -/
def fOk (r : Option (List Leaf)) : Bool :=
  match r with
  | some [lf] => lf.stop == .call "memcpy" 160 && lf.S.reg .rdi == some (.load 0 88 8) &&
      lf.S.reg .rsi == some (.ptr 0 3168) && lf.S.reg .rdx == some (.lit 1024) && lf.S.reg .rsp == some (.ptr 0 56) &&
      lf.S.reg .rbp == some (.reg .rbp) && writesWithin lf.S [(0, 40, 4224)] && lf.S.regions == [4224, 32, 8]
  | _ => false

theorem wA_ok : aOk (run code jumps [] 10 (SM [(.rsp, .ptr 0 160)])) = true := by decide +kernel

theorem wB_ok : segOk (run code jumps [] 16 (SM (ks64 []))) 31 608 96 512
    [(.r14, .ptr 0 96), (.r15, .ptr 0 1120)] rowsM rowsM = true := by decide +kernel
theorem wB_w : wPart (run code jumps [] 16 (SM (ks64 []))) rowsM rowsM 0 4224 = true := by decide +kernel

theorem wC_ok : segOk (run code jumps [] 31 (SM (ks64 [(.r14, .ptr 0 96), (.r15, .ptr 0 1120)]))) 35 1120 96 512
    [(.r14, .ptr 0 96)] rowsM rowsM = true := by decide +kernel
theorem wC_w : wPart (run code jumps [] 31 (SM (ks64 [(.r14, .ptr 0 96), (.r15, .ptr 0 1120)]))) rowsM rowsM 0 4224 =
    true := by decide +kernel

/-- The pops: each callee-saved register from its save. -/
def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

theorem wX_ok : (wX.S0.reg .rsp == some (.ptr 0 56) && popsOk wX.S0 0 pops && wX.S0.mem == [] &&
    wX.S0.regions == [56]) = true := by decide +kernel

end

end X86.Pilot.TransposeBytes
