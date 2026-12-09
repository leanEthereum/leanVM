module

public import NativeRustcX64.WotsLeaf.LoopRun
public import NativeRustcX64.Hasher.FinalizeExec
public meta import NativeRustcX64.Code.Sphincs.WotsLeaf
public meta import NativeRustcX64.WotsLeaf.Frame
public meta import NativeRustcX64.WotsLeaf.Bytes

/-!
# The digits' sum and the key's words: `b3`, `b4` (x86-64)

`b3` loads the 72 digits at `2344`, spills them, adds them up and jumps to `b39` (return 0) when
the sum is not 142. `b4` stores the digits at `8`, the key's layer, tree and leaf at `192`, `184`,
`176`, sets RAX to 0, RBX and R12 to the loader's `memset` and `memcpy`, R14 to the hasher at
`1248` and jumps to `b7`. The sum the executor builds is a tree of additions of the digits' loads:
`sumOf` reads its loads off it, `sumOf_eval` evaluates it; the kernel checks both blocks' results
once (`tailOk`). Their state: the frame, the loader's slots and the seed, key and message
(regions 0 to 6, `Run.encRegs`), the frame's word at `112` the key's address (region 5).
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf

@[expose] public section

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

/-- Insertion into a sorted list. -/
def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l

/-- Insertion sort, which the kernel runs. -/
def isort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (isort l)

theorem perm_ins (a : Nat) : ∀ l, (ins a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
    unfold ins
    split
    · exact List.Perm.refl _
    · exact ((perm_ins a l).cons b).trans (List.Perm.swap a b l)

theorem perm_isort : ∀ l, (isort l).Perm l
  | [] => List.Perm.refl _
  | a :: l => (perm_ins a (isort l)).trans ((perm_isort l).cons a)

/-- The offsets of a sum of one-byte loads of the frame (`movzbl`). -/
def sumOf : Sym → Option (List Nat)
  | .bin .add .W64 a b => (sumOf a).bind fun x ↦ (sumOf b).map fun y ↦ x ++ y
  | .un (.zext .W8) .W32 (.load 0 o 1) => some [o]
  | .load 0 o 1 => some [o]
  | _ => none

theorem zext8_toNat (x : BitVec 64) : (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, toNat_ext, BitVec.toNat_setWidth, toNat_low, Width.bits]
  omega

/-- **A sum's value**: the sum of its loads, modulo `2⁶⁴`. -/
theorem sumOf_eval [Labels] (env : Env) (e : Sym) :
    ∀ os, sumOf e = some os →
      (e.eval env).toNat = (os.map fun o ↦ (env.load 0 o 1).toNat).sum % 2 ^ 64 := by
  fun_induction sumOf e with
  | case1 a b iha ihb =>
    intro os h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, iha x hx, ihb y hy,
      List.map_append, List.sum_append]
    omega
  | case2 o =>
    intro os h
    simp only [Option.some.injEq] at h
    subst h
    simp only [Sym.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [zext8_toNat]
    have := Sym.natOfBytes_lt ((List.range 1).map fun i ↦
      (env.mem0.get? (env.base 0 + BitVec.ofNat 64 (o + i))).getD 0)
    simp only [Env.load, Sym.ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      List.length_map, List.length_range] at this ⊢
    omega
  | case3 o =>
    intro os h
    simp only [Option.some.injEq] at h
    subst h
    simp only [Sym.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  | case4 => intro os h; cases h

/-- The state of `b3` and `b4`: the frame, the loader's slots, the seed, key and message; the key's
address at `112`. -/
def digS : SState :=
  ((Sym.init (frameSizes ++ [18, 24, 18]) [(.rsp, .ptr 0 0)] [] []
    (Run.frameAliases ++ [(.gotSlot "memcpy", 2, 0), (.gotSlot "memset", 3, 0),
      (.load 0 112 8, 5, 0)])).withKnownBytes 2 0 8 (.label "memcpy")).withKnownBytes 3 0 8
    (.label "memset")

/-- The digit `i`, as `b4` stores it at `8 + i`. -/
def digV (i : Nat) : Sym := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 0 (2344 + i) 1))

/-- `b4`'s result. -/
def b4Ok (S : SState) : Bool :=
  match exec b4 S with
  | some (S', x) =>
    x == .jump label_4 && S'.reg .rax == some (.lit 0) && S'.reg .rbx == some (.label "memset") &&
      S'.reg .r12 == some (.label "memcpy") && S'.reg .r14 == some (.ptr 0 1248) &&
      S'.reg .rsp == some (.ptr 0 0) && Run.frameWrites S' &&
      (List.range 72).all (fun i ↦ covers S'.mem 0 (8 + i) 1 (digV i)) &&
      covers S'.mem 0 192 1 (.un .trunc .W8 (.un (.zext .W8) .W32 (.load 5 0 1))) &&
      covers S'.mem 0 184 8 (.un .bswap .W64 (.load 5 8 8)) &&
      covers S'.mem 0 176 4 (.un .trunc .W32 (.un .bswap .W32 (.load 5 16 4))) &&
      Run.noWriteIn S' 7 1 && Run.noWriteIn S' 112 8 && Run.noWriteIn S' 212 12 &&
      Run.noWriteIn S' 224 8 && Run.noWriteIn S' 256 8 && Run.noWriteIn S' 640 8 &&
      Run.noWriteIn S' 1048 32 && Run.noWriteIn S' 2344 72
  | none => false

/-- `b3`'s and `b4`'s results. -/
def tailOk : Bool :=
  match exec b3 digS with
  | some (S, .cond (.not (.cmp .eq .W64 e (.lit 142))) l) =>
    l == label_24 && ((sumOf e).map isort) == some (List.range' 2344 72) &&
      S.reg .rsp == some (.ptr 0 0) && Run.frameWrites S && b4Ok S
  | _ => false

theorem tailOk_eq : tailOk = true := by decide +kernel

end

end NativeRustcX64.WotsLeafProof
