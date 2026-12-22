module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailOpen
public import ProverX64V3Clmul.KeccakGkr.Prove.TailPre
public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksTail

/-!
# `Witness::prove`'s call of `open` (x86-64)

`P2032`: the state before `open`'s call (`c2032`), after the layer loop and the scratch's drops: the
run with `open`'s moved blocks (`eq`'s, the `AtInstance`'s) and the blocks the drops free
(`dropBl`); the last claim at code offset `1032`, `eq` at `192`, the `AtInstance` at `576`, each in
its bytes and its blocks; the model's script so far, which `open`'s completes (`cont`).

The step from `c2032` to `open`'s return (`open_step`) is in `drafts/OpenStep.lean.txt`, not built yet.

Code offset `o` of RSP is the frame's region's `o + 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (VecEAt SliceAt KAt)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

@[expose] public section

variable [Kraken.Labels]

/-- The frame's region's byte `o` (code offset `o - 16`). -/
abbrev fa (c : Call) (o : Nat) : BitVec 64 := c.base + BitVec.ofNat 64 o

/-- The last claim's blocks (ghosts `70` to `73`). -/
def lastPb (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 71, (g 70).toNat)
def lastWb (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 73, (g 72).toNat)

/-- **Before `open`'s call** (`c2032`), ghosts `g`. -/
structure P2032 (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  res : ∃ (cl : LeanVM.Protocol.Verifier.KeccakClaim) (a : OpenMoved)
    (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState) (sp : Sponge) (pf : List UInt8),
    RunT c lines (a.taken ++ dropBl g) sp pf pv σc d ∧
    (∀ b ∈ a.taken ++ dropBl g, 0 < b.2) ∧
    (a.taken ++ dropBl g).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ClaimAt (fun p ↦ InRange (fa c 1048) 456 p ∨ InRegions (claimBlocks (lastPb g) (lastWb g)) p)
      d.dmem (fa c 1048) (lastPb g) (lastWb g) cl ∧
    VecEAt (fun p ↦ InRange (fa c 208) 24 p ∨ InRegions [vecBlock a.eb] p) d.dmem (fa c 208)
      a.eq.toList ∧
    WordAt d.dmem (fa c 208) 8 a.eb.2 ∧ WordAt d.dmem (fa c 216) 8 a.eb.1.toNat ∧
    VecEAt (fun p ↦ InRange (fa c 592) 72 p ∨ InRegions [vecBlock a.sb] p) d.dmem (fa c 592)
      a.ai.sums.toList ∧
    WordAt d.dmem (fa c 592) 8 a.sb.2 ∧ WordAt d.dmem (fa c 600) 8 a.sb.1.toNat ∧
    VecEAt (fun p ↦ InRange (fa c 592) 72 p ∨ InRegions [vecBlock a.cb] p) d.dmem (fa c 616)
      a.ai.committedWeights.toList ∧
    WordAt d.dmem (fa c 616) 8 a.cb.2 ∧ WordAt d.dmem (fa c 624) 8 a.cb.1.toNat ∧
    VecEAt (fun p ↦ InRange (fa c 592) 72 p ∨ InRegions [vecBlock a.bb] p) d.dmem (fa c 640)
      a.ai.blockWeights.toList ∧
    WordAt d.dmem (fa c 640) 8 a.bb.2 ∧ WordAt d.dmem (fa c 648) 8 a.bb.1.toNat ∧
    ∀ (o : ProverAsm.Model.KeccakGkr.Opening) (sp' : Sponge) (pf' : List UInt8),
      drive (ProverAsm.Model.KeccakGkr.«open» (shM c) c.committed cl a.eq a.ai) sp pf =
        some (o, sp', pf') →
      drive (c.w.prove pl c.committed c.output) c.sp c.pf = some (o, sp', pf')

end

/-! ## Facts the call's precondition takes -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem natAt_move' {R R' : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v)
    (hm : ∀ p, R p → (d.get? p).isSome → R' p ∧ d'.get? p = d.get? p) :
    ProverAsm.Statement.NatAt R' d' a n v := by
  have hs : ∀ i < (ProverAsm.Statement.leBytes n v).length,
      R (ProverAsm.Statement.at' a i) ∧ (d.get? (ProverAsm.Statement.at' a i)).isSome :=
    fun i hi ↦ ⟨h.2.2 i hi, by rw [h.2.1 i hi]; rfl⟩
  exact ⟨h.1, fun i hi ↦ ((hm _ (hs i hi).1 (hs i hi).2).2).trans (h.2.1 i hi),
    fun i hi ↦ (hm _ (hs i hi).1 (hs i hi).2).1⟩

omit [Kraken.Labels] in
/-- `committed`'s slice in a later memory with a weaker byte predicate. -/
theorem kSlice_move {R R' : BitVec 64 → Prop} {d d' : DataMem} {ptr : Nat}
    {xs : List LeanVM.Parameters.K} (h : SliceAt 8 8 (KAt R) d ptr xs)
    (hm : ∀ p, R p → (d.get? p).isSome → R' p ∧ d'.get? p = d.get? p) :
    SliceAt 8 8 (KAt R') d' ptr xs :=
  ⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ natAt_move' (h.2.2.2 i hi) hm⟩

omit [Kraken.Labels] in
theorem claimAt_move {R R' : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    {pb wb : BitVec 64 × Nat} {cl : LeanVM.Protocol.Verifier.KeccakClaim} (h : ClaimAt R d a pb wb cl)
    (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p)
    (hw : ∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ClaimAt R' d' a pb wb cl := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨vecEAt_move h1 hm, h2.of_agree fun i hi ↦ hw i (by omega),
    h3.of_agree fun i hi ↦ ?_, vecEAt_move h4 hm, h5.of_agree fun i hi ↦ ?_,
    h6.of_agree fun i hi ↦ ?_, f192At_move h7 hm, h8,
    ⟨h9.1, h9.2.1, h9.2.2.1, fun i hi ↦ f192At_move (h9.2.2.2 i hi) hm⟩⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]; exact hw _ (by omega)
  · rw [ProverAsm.Statement.at', add_add_ofNat]; exact hw _ (by omega)
  · rw [ProverAsm.Statement.at', add_add_ofNat]; exact hw _ (by omega)

omit [Kraken.Labels] in
/-- Two pieces of the frame's region, one below the other, are apart. -/
theorem fa_apart {b : BitVec 64} {o1 n1 o2 n2 : Nat} (hb : b.toNat + 2016 ≤ 2 ^ 64)
    (h : o1 + n1 ≤ o2) (h2 : o2 + n2 ≤ 2008) :
    Apart (b + BitVec.ofNat 64 o1) n1 (b + BitVec.ofNat 64 o2) n2 := by
  unfold Apart
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

omit [Kraken.Labels] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

omit [Kraken.Labels] in
/-- Regions whose bytes satisfy `P` and regions whose bytes do not are apart. -/
theorem apart_of_class {P : BitVec 64 → Prop} {r s : Region} (hr : 0 < r.2) (hs : 0 < s.2)
    (h1 : ∀ p, InRange r.1 r.2 p → P p) (h2 : ∀ p, InRange s.1 s.2 p → ¬P p) :
    Apart r.1 r.2 s.1 s.2 :=
  apart_of_bytes hr hs fun _ hi hin ↦ h2 _ (inRange_of_lt _ hi) (h1 _ hin)

omit [Kraken.Labels] in
/-- A pairwise apart list of regions of positive size has no region twice. -/
theorem not_mem_of_pairwise {l1 l2 : List Region}
    (hd : (l1 ++ l2).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hpos : ∀ b ∈ l1 ++ l2, 0 < b.2)
    {b : Region} (h2 : b ∈ l2) : b ∉ l1 := fun h1 ↦ by
  have := List.pairwise_append.mp hd
  have hap := this.2.2 b h1 b h2
  have := hpos b (List.mem_append_left _ h1)
  unfold Apart at hap; omega

end

/-! ## `c2032`'s regions -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **`c2032`'s regions**: the entry's, and the stack arguments' `32` bytes. -/
theorem c2032_regions {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st) :
    (c2032.envAt k g st.data).regions = entryC.regions (gE c) ++ [(g 75, 32)] := by
  have hlab : ∀ l r, entryC.labels.lookup l = some r →
      (c2032.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show c2032.labels.lookup l = _; exact h)
  have hrs : c2032.rs = rs0 ++ [(75, 32)] := rfl
  have hb : ∀ r j n, (rs0 ++ [(75, 32)])[r]? = some (j, n) →
      (c2032.envAt k g st.data).base r = g j := fun r j n h ↦ by
    rw [Env.base_eq (b := g j) (n := n)]
    show (c2032.regions g)[r]? = _
    rw [Cut.regions_get, hrs, h]
    rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hlab (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hlab (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hlab (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  show (c2032.rs.map fun p ↦ (g p.1, p.2)) = entryC.rs.map (fun p ↦ (gE c p.1, p.2)) ++ _
  rw [hrs, show entryC.rs = rs0 from rfl, rs0_eq]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl

/-- `c2032`'s stack arguments' region lies `32` bytes below the frame's region. -/
theorem c2032_g75 {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st) :
    g 75 = c.base - BitVec.ofNat 64 32 := by
  have hreg := c2032_regions hA
  have h0 : (c2032.envAt k g st.data).regions[0]? = some (c.base, 2016) := by
    rw [hreg, entry_regions]; rfl
  have h8 : (c2032.envAt k g st.data).regions[8]? = some (g 75, 32) := by
    rw [hreg, entry_regions]; rfl
  have hal := hA.m.aliases (Sym.ptr 0 (-8)) 8 24 rfl
  simp only [Sym.eval] at hal
  rw [Env.base_eq h0, Env.base_eq h8] at hal
  have : g 75 = c.base + BitVec.ofInt 64 (-8) - BitVec.ofInt 64 24 := by
    rw [hal, BitVec.add_sub_cancel]
  rw [this, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  congr 1

/-- The bytes of the stack arguments' region: the entry's stack's, below the frame's region,
outer memory (`c.lo`'s), data memory. -/
theorem c2032_r8 (he : Entry c) {p : BitVec 64} (hp : InRange (c.base - BitVec.ofNat 64 32) 32 p) :
    scratchRet c.m0 c.n p ∧ InRange c.lo (c.S - 8) p ∧ (c.m0.dmem.get? p).isSome ∧
      c.base.toNat - 32 ≤ p.toNat ∧ p.toNat < c.base.toNat := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hS40 : 40 ≤ c.S := by
    have := he.eqStack; unfold SlotWeights.frameBytes Mle.EqTab.frameSize at this; omega
  have hb32 : (c.base - BitVec.ofNat 64 32).toNat = c.base.toNat - 32 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  rw [inRange_iff (by omega), hb32] at hp
  have hs : scratchRet c.m0 c.n p := by rw [he.stack_iff]; omega
  exact ⟨hs, by rw [inRange_iff (by omega)]; omega, he.stack_mapped hs, by omega, by omega⟩

/-- **A byte outside `c2032`'s regions**: one of `OutT` off the entry's stack, one unmapped at the
entry, or one of `c.lo`'s below the stack arguments. -/
theorem c2032_notIn (he : Entry c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st)
    {q : BitVec 64}
    (hq : (OutT c q ∧ ¬scratchRet c.m0 c.n q) ∨ Unm c.m0 q ∨
      (scratchRet c.m0 c.n q ∧ q.toNat < c.base.toNat - 32)) :
    ¬InRegs (c2032.envAt k g st.data) q := by
  rintro ⟨r, b, n, hr, hin⟩
  have hreg := c2032_regions hA
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  by_cases h8 : r < 8
  · have hr' : (entryC.regions (gE c))[r]? = some (b, n) := by
      rw [hreg, List.getElem?_append_left (by rw [entry_regions]; simpa using h8)] at hr
      exact hr
    obtain ⟨hnw, hmap, hno⟩ := he.regions_clean hr'
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
    rcases hq with ⟨hq, hns⟩ | hq | ⟨hs, hlt⟩
    · exact hA.outer r b n hr (by simp [c2032, tbase, base]; omega) i hi hq
    · exact not_unm_of_isSome (hmap i hi) hq
    · -- below the frame's region, on the stack: outer memory.
      rcases hr' with hr'
      rw [entry_regions] at hr'
      match r, hr' with
      | 0, hr' =>
        cases hr'
        rw [toNat_add_ofNat _ _ (by omega)] at hlt
        omega
      | 1, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 2, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 3, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 4, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 5, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 6, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
      | 7, hr' => cases hr'; exact hno i hi (.inr (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega))
  · rw [hreg] at hr
    have hr8 : r = 8 := by
      have := List.getElem?_eq_none_iff.not.mp (by rw [hr]; simp)
      rw [List.length_append, entry_regions] at this
      simp at this; omega
    subst hr8
    rw [List.getElem?_append_right (by rw [entry_regions]; simp), entry_regions] at hr
    simp only [List.length_cons, List.length_nil, Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    rw [c2032_g75 hA] at hin
    obtain ⟨hs, -, hmap, hlo, -⟩ := c2032_r8 he hin
    rcases hq with ⟨-, hns⟩ | hq | ⟨-, hlt⟩
    · exact hns hs
    · exact not_unm_of_isSome hmap hq
    · omega

end

end ProverX64V3Clmul.KeccakGkr.Prove
