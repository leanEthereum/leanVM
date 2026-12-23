module

public import ProverAsm.Bus.X64.Products.Facts
public import ProverAsm.Bus.X64.Products.E.Cuts
public import Spec.Keccak

/-!
# `gkr::prove_products_with`: what `E`'s cuts carry

- `dS_toNat`: the code's `D` (`64 - lzcnt (len - 1)`, `0` below `2`) is `log2Ceil` of the values'
  length;
- `CloneOk`: a clone of tree `t`'s `ones` done, the dangling `8` when empty, else a block the runtime
  handed out during the call, live, holding the runs;
- `PE`: what every cut of `E` after `f` carries, the first `n` clones done; `PPm` after a clone's `malloc`;
- `PBl`: what `E` hands the layers' loop at `bl`.
-/

namespace ProverAsm.Bus.X64.Products.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The code's `D`**: `dS`'s value, `64 - lzcnt (len - 1)` for a length of at least `2`, else `0`, is
`log2Ceil` of the length. -/
theorem dS_toNat (x : BitVec 64) :
    (if (!(CmpOp.apply .ult .W64 x (BitVec.ofNat 64 2))) = true then
      BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .clz .W64 (BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551615)))
     else BitVec.ofNat 64 0).toNat = LeanVM.log2Ceil x.toNat := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low_W64, ext_W64, LeanVM.log2Ceil, LeanVM.bitLength]
  by_cases h : x.toNat < 2
  · have : x.ult (BitVec.ofNat 64 2) = true := by simp [BitVec.ult, h]
    simp [this]; omega
  · have : x.ult (BitVec.ofNat 64 2) = false := by simp [BitVec.ult]; omega
    simp only [this, Bool.not_false, ite_true, show ¬ x.toNat - 1 = 0 by omega, ite_false]
    have hy : (x + BitVec.ofNat 64 18446744073709551615).toNat = x.toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := x.isLt; omega
    generalize hyd : x + BitVec.ofNat 64 18446744073709551615 = y at hy ⊢
    have hy0 : y ≠ 0 := fun h0 => by rw [h0] at hy; simp at hy; omega
    have hlt : y.clz.toNat < 64 := (BitVec.clz_lt_iff_ne_zero (x := y)).mpr hy0
    have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hy0
    have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := y)
    have hx0 : y.toNat ≠ 0 := fun h => hy0 (BitVec.eq_of_toNat_eq h)
    have hl : Nat.log2 y.toNat = 63 - y.clz.toNat := by
      apply Nat.le_antisymm
      · have := (Nat.log2_lt hx0).mpr (show y.toNat < 2 ^ (64 - y.clz.toNat) from h2)
        omega
      · exact (Nat.le_log2 hx0).mpr h1
    rw [← hy, hl, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have : (64 : Nat) % 2 ^ 64 = 64 := rfl
    omega

/-- The ghost of tree `t`'s clone's block: 28, 38, 39. -/
def blkG (t : Fin 3) : Nat := [28, 38, 39][t]

/-- **Tree `t`'s clone done**: its block `b` the dangling `8` when `ones` is empty, else live in `σ`, a
block the runtime handed out during the call, holding `ones`. -/
def CloneOk [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (b : BitVec 64)
    (ones : List (Nat × Nat)) : Prop :=
  (ones = [] ∧ b = 8#64) ∨
    (ones ≠ [] ∧ (b, 16 * ones.length) ∈ σ.live ∧ NewBlk σ0 m0 σ d b (16 * ones.length) ∧ RangesAt d.dmem b ones)

/-- **A clone across writes** that miss the bytes the runtime owned or that were not data memory at
the entry, and are not the runtime's now (`hR`); the runtime from `σ` to `σ'` keeping the live
blocks, apart from its memory (`ho`). -/
theorem CloneOk.keep [Kraken.Labels] {σ0 σ σ' : RtState} {m0 d d' : MachineData} {b : BitVec 64}
    {ones : List (Nat × Nat)} (h : CloneOk σ0 m0 σ d b ones) (hk : Kept d.dmem d'.dmem)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, (σ0.own x ∨ Unm m0 x) → ¬σ.own x → (d.dmem.get? x).isSome → ¬R x)
    (hl : ∀ q ∈ σ.live, q ∈ σ'.live) (ho : ∀ q ∈ σ'.live, ∀ i < q.2, ¬σ'.own (q.1 + BitVec.ofNat 64 i)) :
    CloneOk σ0 m0 σ' d' b ones := by
  rcases h with h | ⟨hne, hlv, ⟨hmp, hnw, hb⟩, hr⟩
  · exact .inl h
  exact .inr ⟨hne, hl _ hlv, ⟨fun i hi => hk _ (hmp i hi), hnw, fun i hi => ⟨(hb i hi).1, ho _ (hl _ hlv) i hi⟩⟩,
    RangesAt.keep hr hs fun i hi => hR _ (hb i hi).1 (hb i hi).2 (hmp i hi)⟩

/-- **At a cut of `E` after `f`**, the first `n` clones done: `Base`, the `Leaves`' ghosts and the
`Leaves` as at the entry, `D` at ghost 26, the runtime at some `σ` that keeps the entry's live blocks, the transcript at `σ` as at the entry. -/
structure PE [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (n : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  leaves : LeavesIn a m0 d.dmem
  D : (g 26).toNat = a.D
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ PsPre σ (reg m0 .rdx) a.ps d.dmem ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧
    ∀ t : Fin 3, t.val < n → CloneOk σ0 m0 σ d (g (blkG t)) (a.leaves t).ones

/-- **After clone `t`'s `malloc`** (`pmC`), its `ones` nonempty: `PE`'s facts with the first `t` clones
done, and the block (ghost `blkG t`) null, or a block of `16 n` bytes the runtime handed out during
the call, live. -/
structure PPm [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (t : Fin 3)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  leaves : LeavesIn a m0 d.dmem
  D : (g 26).toNat = a.D
  ne : (a.leaves t).ones ≠ []
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ PsPre σ (reg m0 .rdx) a.ps d.dmem ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧
    (∀ t' : Fin 3, t'.val < t.val → CloneOk σ0 m0 σ d (g (blkG t')) (a.leaves t').ones) ∧
    (g (blkG t) = 0 ∨ ((g (blkG t), 16 * (a.leaves t).ones.length) ∈ σ.live ∧
      NewBlk σ0 m0 σ d (g (blkG t)) (16 * (a.leaves t).ones.length)))

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A clone across writes to the stack.** -/
theorem CloneOk.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {σ : RtState}
    {d d' : MachineData} {b : BitVec 64} {ones : List (Nat × Nat)} (h : CloneOk σ0 m0 σ d b ones)
    (hrt : RtAt rt σ0 m0 σ d') (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ x, R x → scratchRet m0 S x) : CloneOk σ0 m0 σ d' b ones :=
  h.keep hk hs (fun x hx _ _ hr => new_not_stack hpre hx (hR x hr)) (fun _ h => h) hrt.2.1.1.1

/-- **`PE` across writes to the stack**, under ghosts that keep `D` and the clones' blocks. -/
theorem PE.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {n : Nat}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PE rt σ0 m0 a n g d) (hb : Base m0 g' d')
    (hones : OnesG a g') (hD : g' 26 = g 26) (hblk : ∀ t : Fin 3, t.val < n → g' (blkG t) = g (blkG t))
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ x, R x → scratchRet m0 S x) : PE rt σ0 m0 a n g' d' := by
  obtain ⟨σ, hrt, hps, hl, hc⟩ := h.rt
  have hrt' := rtAt_stack hpre hrt hs hk hR
  exact ⟨hb, hones, h.leaves.stack hpre hs hR, hD ▸ h.D, σ, hrt', psPre_stack hpre hps hk hs hR, hl,
    fun t ht => (hblk t ht) ▸ (hc t ht).stack hpre hrt' hk hs hR⟩

end

/-- **At `bl`**, `E`'s exit: `PE` with the three clones done, `D` below `64`, `IN_TASK`'s address (the
word at `72(%rsp)`, ghost 40 plus its `@DTPOFF`) the dispatcher's, its byte clear, the pool ready and
the three `Leaves` and the transcript as at the entry, all at the runtime's `σ`. -/
structure PBl [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! dtp).toBitVec = sc.tbs 0 + dtpoff ∧ WordAt d.dmem (sc.tbs 0 + dtpoff) 1 0
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ PsPre σ (reg m0 .rdx) a.ps d.dmem ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    (∀ t : Fin 3, CloneOk σ0 m0 σ d (g (blkG t)) (a.leaves t).ones) ∧
    ∀ t : Fin 3, LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t)

end

end ProverAsm.Bus.X64.Products.E
