module

public import X86.Pilot.ToBytesInsert
public import X86.Pilot.ToBytesS501
public import X86.Pilot.ToBytesBs1
public import X86.Pilot.ToBytesFin1
public import X86.Pilot.ToBytesQZeros2
public import X86.Pilot.ToBytesQIdx
public import X86.Pilot.ToBytesQHdr
public import X86.Pilot.ToBytesQLeaf
public import X86.Pilot.ToBytesQLeaf2
public import X86.Pilot.ToBytesLAll

/-!
# `write_phase`: the steps assembled

`pstepsOf`: `PSteps` from the proved steps, the callees' contracts, `LiveTop` (for the insertion's `memmove`), and
the two steps given as hypotheses (`col`, `cmp`).
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The phase's steps** from the proved ones, `col` and `cmp` given. -/
theorem pstepsOf {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend_3.sym) SpecExtend.Pre SpecExtend.PostLv)
    (hgo : Spec (Labels.label X86.Code.F.Grow_one_23.sym) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8))
    (hmv : Spec (Labels.label X86.Code.F.Memmove.sym) Memmove.Pre Memmove.Post)
    (hra : Spec (Labels.label X86.Code.F.Rustc_rust_alloc.sym) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post))
    (htop : LiveTop)
    (hcol : ∀ m, Pre m → ∀ p c q l nb i st, A382 k m p c q l nb i st → Eventually (stepX)
      (fun st' => A382 k m p c q l nb (i + 1) st' ∨ A411 k m p c q l nb 0 st' ∨ A430 k m p c q l nb 0 st') st)
    (hcmp : ∀ m, Pre m → ∀ p c q l nb r st, A485 k m p c q l nb r st → Eventually (stepX)
      (fun st' => A485 k m p c q l nb (r + 1) st' ∨ A430 k m p c q l nb 0 st') st) : PSteps k :=
  ⟨fun _ h => ph0 hp h, fun _ h => ins hp h, fun _ h => bs1 hp h, fun _ h => fin1 hp h,
    fun _ h => insertOf hp hgo hmv htop h, fun _ h => z0 hp h, fun _ h => tw0 hp h, fun _ h => z1 hp h,
    fun _ h => zo hp h, fun _ h => zi hp h, fun _ h => s251 hp hse h, fun _ h => idx hp hse h,
    fun _ h => hdr hp hse h, fun _ h => lo hp h, fun _ h => li hp hse h, fun _ h => s343 hp h,
    fun _ h => lv hp hra h, hcol, fun _ h => scan hp h, hcmp, fun _ h => nd hp h, fun _ h => bs2 hp h,
    fun _ h => fin2 hp hse h, fun _ h => s466 hp hlibc h, fun _ h => s501 hp hlibc h⟩

end

end

end X86.Pilot.ToBytes
