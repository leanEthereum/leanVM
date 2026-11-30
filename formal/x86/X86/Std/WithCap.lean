module

public import X86.Std.Vec

/-!
# Std: `Vec::with_capacity(cap)` (`malloc(cap * e)`, the null check, the header written)

Inlined at each site: `malloc` (or `__rust_alloc`, whose nonnull contract has the same shape), `test rax; je` to the
abort, then the header `(cap, ptr, 0)` stored (140 allocation sites with a null check in `fv_entry`). `withCap`
reads the allocator's success (`Alloc.Success MallocPost`) and the header's three words as the empty vector: `VecAt`,
the capacity, the pointer, no items, the block the registry's new entry. `fresh_apart`: a fresh block is apart
from a range that was data memory.
-/

namespace X86.RustStd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- A fresh block (its bytes not data memory before) is apart from a range that was data memory. -/
theorem fresh_apart {d : DataMem} {p v : BitVec 64} {n k : Nat} (hp : NoWrap p n) (hn : 0 < n) (hk : 0 < k)
    (hfr : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hv : Mapped d v k) : Apart p n v k :=
  apart_of_out hp hn hk fun i hi hin => by
    have := hfr _ hin
    rw [Pilot.Reg0Alloc.ofNat_sub] at this
    have h := hv i hi
    rw [this] at h
    exact Bool.false_ne_true h

/-- **`Vec::with_capacity(c)`** for `e`-byte items: `malloc(c * e)` succeeded, then only the header's 24 bytes at
`v` (data memory before the call, apart from the registry) were written, with `(c, ptr, 0)`. -/
theorem withCap {α : Type} (D : Dec α) {m m' : MachineData} {d : DataMem} {v : BitVec 64} {c : Nat}
    (hq : Success MallocPost m m') (hn : (reg m .rdi).toNat = c * D.e) (hpos : 0 < c * D.e)
    (hfit : c * D.e < 2 ^ 63) (hvM : Mapped m.dmem v 24) (hvN : NoWrap v 24) (hvG : Apart v 24 base size)
    (hf : SameOutside m'.dmem d (InRange v 24)) (hk : Kept m'.dmem d) (h0 : word d v = BitVec.ofNat 64 c)
    (h1 : word d (v + BitVec.ofNat 64 8) = reg m' .rax) (h2 : word d (v + BitVec.ofNat 64 16) = 0) :
    VecAt d v D.e ∧ capAt d v = c ∧ ptrAt d v = reg m' .rax ∧ items D d v = [] ∧
      live d (reg m' .rax) = some (c * D.e) ∧ ∀ q, q ≠ reg m' .rax → live d q = live m.dmem q := by
  obtain ⟨⟨-, hnz, -⟩, hne⟩ := hq
  obtain ⟨⟨fnw, ffr, fmp, fg⟩, -, hadd, -⟩ := hnz hne
  rw [hn] at fnw ffr fmp fg hadd
  have hc0 : c ≠ 0 := fun h => by rw [h, Nat.zero_mul] at hpos; exact Nat.lt_irrefl _ hpos
  have hcl : c < 2 ^ 64 := by
    have : c ≤ c * D.e := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.mul_zero] at hpos; exact Nat.lt_irrefl _ hpos)
    omega
  have hcap : capAt d v = c := by unfold capAt; rw [h0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
  have hlen : lenAt d v = 0 := by unfold lenAt; rw [h2]; rfl
  have hlv : ∀ q, live d q = live m'.dmem q := Pilot.MallocKit.live_eq hf fun i hi hin => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    unfold Apart at hvG
    unfold NoWrap at hvN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hap := fresh_apart fnw hpos (by decide) ffr hvM
  refine ⟨⟨by rw [hlen]; exact Nat.zero_le _, by rw [hcap]; exact hfit, fun _ => ?_⟩, hcap, h1, ?_, ?_, fun q hq => ?_⟩
  · rw [hcap, show ptrAt d v = reg m' .rax from h1]
    exact ⟨hne, by rw [hlv]; exact hadd.new, fmp.of_kept hk, fnw, fg, hap⟩
  · unfold items; rw [hlen]; rfl
  · rw [hlv]; exact hadd.new
  · rw [hlv]; exact hadd.keep q hq

end

end X86.RustStd
