module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Next

/-!
# A sort of `v` with a scratch: reading `sizes`, writing words of `v`

The words a sort compares are indices of `sizes`, its words read-only regions of the function's own
bytes (`size_regionOk`, any `x < sizes.length`, `slen_lt`). A window of `v` is a born region
(`vwin_regionOk`). A leaf that writes whole words of a window of `v` or of the scratch and the frame
leaves the window holding the new words where it wrote and the old ones elsewhere
(`usizes_update`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S F : Nat} {σ : RtState} {xs : List Nat}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData}

/-- `sizes`' length is below `2^64`. -/
theorem Base.slen_lt (hb : Base rt S σ xs rm m0) {sp : BitVec 64} {sizes : List Nat}
    (hsp : (sp, 8 * sizes.length) ∈ rm) : sizes.length < 2 ^ 64 := by
  have := (hb.regions.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsp))).1.1
  unfold NoWrap at this; simp only at this; omega

omit [Host] in
/-- A size is below `2^64`. -/
theorem size_lt {d : DataMem} {sp : BitVec 64} {sizes : List Nat} (hsz : UsizesAt d sp sizes) (x : Nat) :
    sizes.getD x 0 < 2 ^ 64 := by
  by_cases hx : x < sizes.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact (hsz.2 x hx).1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    exact Nat.two_pow_pos 64

/-- **A size's word**, a read-only region of the function's own bytes. -/
theorem size_regionOk (hb : Base rt S σ xs rm m0) {sp : BitVec 64} {sizes : List Nat}
    (hsp : (sp, 8 * sizes.length) ∈ rm) {B : Cut2} {r x : Nat} (hro : r ∈ B.ro) (hnb : r ∉ B.born)
    (hx : x < sizes.length) : RegionOk F σ S m0 B r (sp + BitVec.ofNat 64 x * BitVec.ofNat 64 8) 8 := by
  have hnw := (hb.regions.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hsp))).1.1
  unfold NoWrap at hnw; simp only at hnw
  rw [Sort4.ofNat_mul8]
  refine .inr (.inl ⟨hro, hnb, by decide, ?_, fun i hi => ?_⟩)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [addr_add]
    exact hb.mine hsp (i := 8 * x + i) (by simp only; omega)

/-- **A window of `v`**, `n` bytes from its byte `o`: a born region. -/
theorem vwin_regionOk (hb : Base rt S σ xs rm m0) {B : Cut2} {r o n : Nat} (hro : r ∉ B.ro)
    (hborn : r ∈ B.born) (hn : 0 < n) (hle : o + n ≤ 8 * xs.length) :
    RegionOk F σ S m0 B r (reg m0 .rdi + BitVec.ofNat 64 o) n := by
  have hnw := hb.v_region.1.1
  unfold NoWrap at hnw
  rw [hb.2.2.1] at hnw
  refine .inr (.inr ⟨hro, hborn, hn, ?_, fun i hi => .inl ?_⟩)
  · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [inRange_iff (by rw [hb.2.2.1]; omega), hb.2.2.1, addr_add,
      toNat_add_ofNat _ _ (by omega)]
    omega

/-- **Words written into `usize`s** of `v` or the scratch: where a leaf wrote (`wr t`), the new word;
elsewhere the old one, the leaf's other writes being other words of theirs or the frame. -/
theorem usizes_update (hb : Base rt S σ xs rm m0) (hS : F ≤ S) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hso : SameOutside d d' R) {b : BitVec 64} {l l' : List Nat}
    (h : UsizesAt d b l) (hlen : l'.length = l.length) (hnw : b.toNat + 8 * l.length ≤ 2 ^ 64)
    (hvs : ∀ i < 8 * l.length, VS m0 (b + BitVec.ofNat 64 i)) {wr : Nat → Prop}
    (hR : ∀ a, R a → (∃ t < l.length, wr t ∧ InRange (b + BitVec.ofNat 64 (8 * t)) 8 a) ∨ FrameByte F m0 a)
    (hw : ∀ t (ht : t < l'.length), wr t → UsizeAt d' (off b (8 * t)) l'[t])
    (hk : ∀ t (ht : t < l'.length), ¬wr t → l'[t] = l[t]'(by omega)) : UsizesAt d' b l' := by
  refine ⟨by rw [hlen]; exact h.1, fun t ht => ?_⟩
  by_cases hwt : wr t
  · exact hw t ht hwt
  rw [hk t ht hwt]
  refine ProverAsm.Bus.X64.UsizeAt.of_eq (h.2 t (by omega)) fun i hi => hso _ fun hr => ?_
  rw [off, addr_add] at hr
  rcases hR _ hr with ⟨t', ht', hwt', hin⟩ | hf
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)] at hin
    have : t' = t := by omega
    exact hwt (this ▸ hwt')
  · exact (VS.ok (F := F) hb (hvs (8 * t + i) (by omega))).2.1 (hf.ok hb hS).1

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort
