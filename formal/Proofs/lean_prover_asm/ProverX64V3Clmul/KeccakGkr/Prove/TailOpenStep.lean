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

`open_step`: from `c2032`, `open`'s return at `c2046` with the drops' state (`PD`), or a stop.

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
    PairVecEAt (fun p ↦ InRange (fa c 592) 72 p ∨ InRegions [pairBlock a.sb] p) d.dmem (fa c 592)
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
theorem pairVecEAt_move {R R' : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    {xs : List LeanVM.Parameters.E} (h : PairVecEAt R d a xs)
    (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p) : PairVecEAt R' d' a xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨cap, ptr, natAt_move h1 hm, natAt_move h2 hm, natAt_move h3 hm, h4, h5, h6, h7, h8, h9,
    fun i hi ↦ f192At_move (h10 i hi) hm⟩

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

/-! ## The regions `open` touches -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The last claim's blocks and those dropped after them are the drops' blocks. -/
theorem claim_dropBl (g : Nat → BitVec 64) :
    claimBlocks (lastPb g) (lastWb g) ++ bl2058 g = dropBl g := by
  have e0 : ∀ x : BitVec 64, x.toNat = 0 ↔ x = 0 :=
    fun x ↦ ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ by rw [h]; rfl⟩
  simp only [dropBl, bl2053, claimBlocks, lastPb, lastWb, vecBl, vecBlock, e0, List.append_assoc]

/-- The regions `open` touches, from the frame: the opening, the last claim (code `1032`), `eq`'s
`Vec` (`192`), the `AtInstance` (`576`). -/
abbrev openFr (c : Call) : List Region :=
  [(reg c.m0 .rdi, 48), (fa c 1048, 456), (fa c 208, 24), (fa c 592, 72)]

omit [Kraken.Labels] in
theorem openFr_pos {r : Region} (hr : r ∈ openFr c) : 0 < r.2 := by
  simp only [openFr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

omit [Kraken.Labels] in
/-- `openFr`'s regions: the opening, or pieces of the frame's region. -/
theorem openFr_call {r : Region} (hr : r ∈ openFr c) :
    r = (reg c.m0 .rdi, 48) ∨ FramePiece c r := by
  simp only [openFr, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨1048, by norm_num, by norm_num, rfl⟩
  · exact .inr ⟨208, by norm_num, by norm_num, rfl⟩
  · exact .inr ⟨592, by norm_num, by norm_num, rfl⟩

/-- `openFr`'s bytes are none the run may hand out. -/
theorem openFr_notProv (he : Entry c) {r : Region} (hr : r ∈ openFr c) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬Prov c p := by
  rcases openFr_call hr with rfl | hf
  · exact he.opening_not_prov hp
  · exact fun hpr ↦ he.prov_off hpr (he.framePiece_bytes hf hp).1

/-- The opening is apart from a piece of the frame's region. -/
theorem opening_fa (he : Entry c) {o n : Nat} (h1 : 16 ≤ o) (h2 : o + n ≤ 2008) (h3 : 0 < n) :
    Apart (reg c.m0 .rdi) 48 (fa c o) n := by
  refine apart_of_class (P := fun p ↦ ¬scratchRet c.m0 c.n p) (r := (reg c.m0 .rdi, 48))
    (s := (fa c o, n)) (by norm_num) h3 (fun p hp ↦ ?_) fun p hp hn ↦
      hn (he.framePiece_bytes ⟨o, h1, h2, rfl⟩ hp).1
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
  exact he.notStack_of_apart he.apart3.1 he.apart3.2.2.1 hi

/-- `openFr`'s regions are pairwise apart. -/
theorem openFr_pairwise (he : Entry c) :
    (openFr c).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hbase : c.base.toNat + 2016 ≤ 2 ^ 64 := by omega
  have a1 : Apart (fa c 1048) 456 (fa c 208) 24 :=
    apart_symm (fa_apart (o1 := 208) (n1 := 24) hbase (by norm_num) (by norm_num))
  have a2 : Apart (fa c 1048) 456 (fa c 592) 72 :=
    apart_symm (fa_apart (o1 := 592) (n1 := 72) hbase (by norm_num) (by norm_num))
  have a3 : Apart (fa c 208) 24 (fa c 592) 72 := fa_apart hbase (by norm_num) (by norm_num)
  have o1 := opening_fa he (o := 1048) (n := 456) (by norm_num) (by norm_num) (by norm_num)
  have o2 := opening_fa he (o := 208) (n := 24) (by norm_num) (by norm_num) (by norm_num)
  have o3 := opening_fa he (o := 592) (n := 72) (by norm_num) (by norm_num) (by norm_num)
  exact .cons (by simpa using ⟨o1, o2, o3⟩) (.cons (by simpa using ⟨a1, a2⟩)
    (.cons (by simpa using a3) (.cons (by simp) .nil)))

/-- **`open`'s regions**: the frame's and the run's blocks it reads or takes, pairwise apart and
each a call region. -/
theorem open_regions (he : Entry c) {lines : Nat → BitVec 64 × Nat} {sp : Sponge}
    {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {L1 L2 L3 : List Region}
    (hrun : RunT c lines (L1 ++ (L2 ++ L3)) sp pf pv σc d)
    (hpos : ∀ b ∈ L1 ++ (L2 ++ L3), 0 < b.2)
    (hdisj : (L1 ++ (L2 ++ L3)).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    (openFr c ++ (L2 ++ L1)).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
      ∀ r ∈ openFr c ++ (L2 ++ L1), CallRegion c (L1 ++ (L2 ++ L3)) r := by
  have hbs : ∀ b ∈ L2 ++ L1, b ∈ L1 ++ (L2 ++ L3) := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_right _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ hb
  have hbspw : (L2 ++ L1).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
    have h1 := List.pairwise_append.mp hdisj
    have h2 := List.pairwise_append.mp h1.2.1
    exact List.pairwise_append.mpr ⟨h2.1, h1.1, fun x hx y hy ↦
      apart_symm (h1.2.2 y hy x (List.mem_append_left _ hx))⟩
  refine ⟨List.pairwise_append.mpr ⟨openFr_pairwise he, hbspw, fun r hr b hb ↦ ?_⟩,
    fun r hr ↦ ?_⟩
  · exact apart_of_class (P := fun p ↦ ¬Prov c p) (openFr_pos hr) (hpos b (hbs b hb))
      (fun p hp ↦ openFr_notProv he hr hp) fun p hp hn ↦ hn ((hrun.blocks b (hbs b hb)).2 p hp)
  · rcases List.mem_append.mp hr with hr | hr
    · rcases openFr_call hr with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (hbs r hr))
end



/-! ## `c2032`'s regions -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **`c2032`'s regions**: the entry's, and the stack arguments' `32` bytes. -/
theorem c2032_regions {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st (rtRel (RelC c))) :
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
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st (rtRel (RelC c))) :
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
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH c2032 P g st (rtRel (RelC c)))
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

/-! ## A callee's effect, given its footprint -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A callee's effect, as `At2.call` takes it**, given that each byte it may change is in the
ranges `clim` or `RcOfT`'s. -/
theorem callEffG {env : Env} {B : Cut2} {g' : Nat → BitVec 64} {p N : Nat}
    {clim : List (Nat × Nat × Nat)} {σc : RtState} {Wx : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hcat : ∀ q, (σc.own q ∨ scratch d1 N q ∨ Wx q ∨ (d1.dmem.get? q).isNone) →
      InLim env clim q ∨ RcOfT c env q)
    {Gr : BitVec 64 → Prop} (hk : KeptOff (fun q ↦ σc.own q ∨ Gr q) d1.dmem d2.dmem)
    (hrel : ∀ q, σc.own q ∨ Gr q → RcOfT c env q ∧ (RelC c q ∨ Unm c.m0 q))
    (hs : SameOutside d1.dmem d2.dmem
      (fun q ↦ σc.own q ∨ scratch d1 N q ∨ Wx q ∨ (d1.dmem.get? q).isNone))
    (hsv : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r) :
    CallEff env (OutT c) c.m0 B g' p clim (RcOfT c env) d1 d2 (rtRel (RelC c)) :=
  ⟨fun q hq ↦ hs q fun hx ↦ hq ((hcat q hx).elim .inl fun h ↦ .inr (.inl h)),
    fun _ hq ↦ hq.1, fun r b n hr _ hi hq ↦ hq.2 ⟨r, b, n, hr, inRange_of_lt _ hi⟩, hk.map_rt hrel, hsv⟩

end

/-! ## The step -/

public section

variable [Host] {k : Nat} {c : Call}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
    LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}

/-- **`open`'s call**: from `c2032`, its return at `c2046` with the drops' state, or a stop. -/
theorem open_step (hp : Placed WitnessProve.code k) (he : Entry c)
    (hopen : OpenKSpec c.rt (c.S - 32) c.X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH c2032 (P2032 c pl) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      At2 k c.m0 2008 (OutT c) NoH c2046 (fun g d ↦ PD c pl (dropBl g) d) g st' (rtRel (RelC c)) ∨ AtStop st') st := by
  obtain ⟨hdf, h30, h31, cl, a, lines, pv, σc, sp, pf, hrun, hpos, hdisj, hcl, heq, he0,
    he1, hs, hs0, hs1, hcw, hc0, hc1, hbw, hb0, hb1, hcont⟩ := hA.p
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hS40 : 40 ≤ c.S := by
    have := he.eqStack; unfold SlotWeights.frameBytes Mle.EqTab.frameSize at this; omega
  refine At2.walk hp hA w2032 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp1, rdi1, rsi1, rdx1, rcx1, r81, r91, w16, w24, w0⟩ := r2032
  let env := c2032.envAt k g st.data
  have hreg := c2032_regions hA
  have hb0r : env.regions[0]? = some (c.base, 2016) := by rw [hreg, entry_regions]; rfl
  have hb1r : env.regions[1]? = some (reg c.m0 .rdi, 48) := by rw [hreg, entry_regions]; rfl
  have hb3r : env.regions[3]? = some (reg c.m0 .rdx, 288) := by rw [hreg, entry_regions]; rfl
  have hb8r : env.regions[8]? = some (c.base - BitVec.ofNat 64 32, 32) := by
    rw [hreg, entry_regions, ← c2032_g75 hA]; rfl
  have hb32 : (c.base - BitVec.ofNat 64 32).toNat = c.base.toNat - 32 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
  -- The walk writes the frame's first `8` bytes and the stack arguments' region, on the stack.
  have hlimS : ∀ p, InLim env limO p → scratchRet c.m0 c.n p ∧ p.toNat < c.base.toNat + 8 := by
    rintro p ⟨q, hq, b, sz, hb, hlo, hhi⟩
    simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hb0r] at hb; cases hb; simp only at hlo hhi
      exact ⟨by rw [he.stack_iff]; omega, by omega⟩
    · rw [hb8r] at hb; cases hb; simp only at hlo hhi
      rw [hb32] at hlo hhi
      exact ⟨by rw [he.stack_iff]; omega, by omega⟩
  have hs1' := hm.sameOutside_within hA.wf ww2032
  have hk1 := hm.kept_ro hA.wf
  have hag1 : ∀ p, (¬scratchRet c.m0 c.n p ∨ c.base.toNat + 8 ≤ p.toNat) →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hs1' p fun hin ↦ by
    obtain ⟨hst, hlt⟩ := hlimS p hin
    rcases hp with hp | hp
    · exact hp hst
    · omega
  have hrun1 := hrun.stackWrite he hk1 hs1' fun p hp ↦ (hlimS p hp).1
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  -- Registers.
  have hrsp1 : rspOf st1.data = c.base + BitVec.ofInt 64 (-24) := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp1]
    show env.base 0 + BitVec.ofInt 64 (-24) = _
    rw [Env.base_eq hb0r]
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2032 := by
    rw [hrsp1]
    show rspOf c.m0 - BitVec.ofNat 64 2008 + BitVec.ofInt 64 (-24) =
      rspOf c.m0 - BitVec.ofNat 64 2032
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    congr 1
  have hrdi1 : reg st1.data .rdi = reg c.m0 .rdi := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ rdi1]
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb1r, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrsi1 : reg st1.data .rsi = reg c.m0 .rdx := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ rsi1]
    show env.base 3 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb3r, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- The words the walk wrote: `open`'s stack arguments.
  have hw8 : ∀ (r o : Nat) (b : BitVec 64) (sz : Nat) (v : Sym), env.regions[r]? = some (b, sz) →
      o + 8 ≤ sz → (∀ t < 8, findWrite r (o + t) w2032.S0.mem = some (v, t)) →
      WordAt st1.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun r o b sz v hb hle hw ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf (hm.bytesAt_write hb hle hw)
  have hfa : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval env = fa c o := fun o ↦ eval_ptr hb0r o
  have sw1 : stackWord st1.data 1 (fa c 1048) := by
    have := hw8 8 16 _ 32 _ hb8r (by norm_num) w16
    rw [show (Sym.ptr 0 1048).eval env = fa c 1048 from hfa 1048] at this
    show WordAt _ (rspOf st1.data + BitVec.ofNat 64 (8 * 1)) 8 _
    rw [hrsp1, show c.base + BitVec.ofInt 64 (-24) + BitVec.ofNat 64 (8 * 1) =
      c.base - BitVec.ofNat 64 32 + BitVec.ofNat 64 16 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; congr 1]
    exact this
  have sw2 : stackWord st1.data 2 (fa c 208) := by
    have := hw8 8 24 _ 32 _ hb8r (by norm_num) w24
    rw [show (Sym.ptr 0 208).eval env = fa c 208 from hfa 208] at this
    show WordAt _ (rspOf st1.data + BitVec.ofNat 64 (8 * 2)) 8 _
    rw [hrsp1, show c.base + BitVec.ofInt 64 (-24) + BitVec.ofNat 64 (8 * 2) =
      c.base - BitVec.ofNat 64 32 + BitVec.ofNat 64 24 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc]; congr 1]
    exact this
  have sw3 : stackWord st1.data 3 (fa c 592) := by
    have := hw8 0 0 _ 2016 _ hb0r (by norm_num) fun t ht ↦ by rw [Nat.zero_add]; exact w0 t ht
    rw [show (Sym.ptr 0 592).eval env = fa c 592 from hfa 592] at this
    show WordAt _ (rspOf st1.data + BitVec.ofNat 64 (8 * 3)) 8 _
    rw [hrsp1, show c.base + BitVec.ofInt 64 (-24) + BitVec.ofNat 64 (8 * 3) =
      c.base + BitVec.ofNat 64 0 by rw [BitVec.add_assoc]; congr 1]
    exact this
  -- The read bytes.
  have hrd : ∀ p, c.Rd p → (c.m0.dmem.get? p).isSome → ¬Prov c p ∧ ¬Wr c p ∧
      ¬InRange (reg c.m0 .rdi) 48 p := fun p hp hmp ↦ by
    obtain ⟨ho, hs0, hop, hps, hbl⟩ := he.rd p hp
    obtain ⟨hsh, -⟩ := he.rdX p hp
    refine ⟨?_, ?_, hop⟩
    · rintro (h | h | h | h)
      · exact ho h
      · exact not_unm_of_isSome hmp h
      · exact hsh (.inl (.inr (.inr h)))
      · obtain ⟨b, hb, hin⟩ := h
        exact hbl ⟨b, by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb), hin⟩
    · rintro (h | h | h)
      · exact hs0 h
      · exact hps h
      · exact hsh (.inl h)
  have hrd1 : ∀ p, c.Rd p → (c.m0.dmem.get? p).isSome →
      st1.data.dmem.get? p = c.m0.dmem.get? p := fun p hp hmp ↦ by
    obtain ⟨hnp, hnw, hno⟩ := hrd p hp hmp
    rw [hag1 p (.inl fun hs ↦ hnw (.inl hs))]
    exact hrun.get_eq hnp hnw hno hmp
  have hce : claimBlocks (lastPb g) (lastWb g) ++ bl2058 g = dropBl g := claim_dropBl g
  have hfp : ∀ o n, 16 ≤ o → o + n ≤ 2008 → FramePiece c (fa c o, n) :=
    fun o n h1 h2 ↦ ⟨o, h1, h2, rfl⟩
  -- The run, its blocks split: `open`'s (`a.taken`), the last claim's, the others.
  rw [← hce] at hrun hpos hdisj hrun1
  have hrsP := open_regions he hrun (L3 := bl2058 g) hpos hdisj
  have hpre := hrun1.tcallPre he (j := 2032) (N := c.S - 32) (by norm_num) (by norm_num)
    (by simp only [Call.n, proveFrame]; omega) hr1 hdf1 hrsP.2 hrsP.1
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hla := hrun1.frame.2.2.1
  -- The callee's stack: from `c.lo` to `24` below the frame's region.
  have hrspN : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 2032 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : ∀ p, scratchRet st1.data (c.S - 32) p →
      scratchRet c.m0 c.n p ∧ p.toNat < c.base.toNat - 16 := fun p hp ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
    rw [he.stack_iff]
    omega
  -- The read bytes `open` takes: `committed`'s.
  let Rd' : BitVec 64 → Prop := fun p ↦ c.Rd p ∧ (c.m0.dmem.get? p).isSome
  have hRd : ∀ p, Rd' p → ¬σc.own p ∧ ¬scratchRet st1.data (c.S - 32) p ∧
      ¬InRegions (openFr c ++ (claimBlocks (lastPb g) (lastWb g) ++ a.taken)) p ∧
      ¬InRange (reg st1.data .rsi) psSize p ∧ ¬InRegions (hT c pv).blocks p ∧
      ¬c.X.Shared lines st1.data.dmem p ∧ GotApart p 1 := fun p ⟨hp, hmp⟩ ↦ by
    obtain ⟨ho, hs0, hop, hps, hbl⟩ := he.rd p hp
    obtain ⟨hsh, hgot⟩ := he.rdX p hp
    obtain ⟨hnp, -, -⟩ := hrd p hp hmp
    refine ⟨fun h ↦ hnp (hrun1.born (.inl h)), fun h ↦ hs0 (hcs p h).1, ?_, by rw [hrsi1]; exact hps,
      fun h ↦ ?_, fun h ↦ ?_, hgot⟩
    · rintro ⟨r, hr, hin⟩
      rcases hrsP.2 r hr with rfl | hf | hb
      · exact hop hin
      · exact hs0 (he.framePiece_bytes hf hin).1
      · exact hnp ((hrun1.blocks r hb).2 p hin)
    · rcases hT_blocks h with h | h
      · exact hnp (hrun1.pvFrom p h)
      · exact hbl h
    · rcases hrun1.shared h with h | h
      · exact hsh h
      · exact hnp h
  -- The arguments' values.
  have hnl : (reg st1.data .rdx).toNat = c.w.shape.nLog := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ rdx1]
    show (g 31).toNat = _
    rw [h31, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.nLog59; omega)]
  have hdp : (reg st1.data .rcx).toNat = c.w.shape.depth := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [hm.regs .rcx _ rcx1]
    show (g 30).toNat = _
    have := Nat.le_of_dvd (by decide) he.shape.depth_dvd
    rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hr9 : reg st1.data .r9 = reg c.m0 .r8 := by
    show st1.data.regs.get64 .r9 = _
    rw [hm.regs .r9 _ r91]
    exact hA.fixed.regs .r8
  have hr8 : reg st1.data .r8 = reg c.m0 .rcx := by
    show st1.data.regs.get64 .r8 = _
    rw [hm.regs .r8 _ r81]
    exact hA.fixed.regs .rcx
  -- The bytes of the frame's pieces and the run's blocks keep their values across the walk.
  have hkeep : ∀ p, (∃ o n, 16 ≤ o ∧ o + n ≤ 2008 ∧ InRange (fa c o) n p) ∨
      (∃ b ∈ a.taken ++ (claimBlocks (lastPb g) (lastWb g) ++ bl2058 g), InRange b.1 b.2 p) →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hag1 p (by
    rcases hp with ⟨o, n, ho, hon, hin⟩ | ⟨b, hb, hin⟩
    · exact .inr (by have := (he.framePiece_bytes (hfp o n ho hon) hin).2.1; omega)
    · exact .inl (he.prov_off ((hrun.blocks b hb).2 p hin)))
  have hmvF : ∀ o n (bs : List Region), 16 ≤ o → o + n ≤ 2008 →
      (∀ b ∈ bs, b ∈ a.taken ++ (claimBlocks (lastPb g) (lastWb g) ++ bl2058 g)) →
      ∀ p, InRange (fa c o) n p ∨ InRegions bs p → True ∧ st1.data.dmem.get? p = st.data.dmem.get? p :=
    fun o n bs ho hon hbs p hp ↦ ⟨trivial, hkeep p (by
      rcases hp with hp | ⟨b, hb, hin⟩
      · exact .inl ⟨o, n, ho, hon, hp⟩
      · exact .inr ⟨b, hbs b hb, hin⟩)⟩
  have hwF : ∀ o v, 16 ≤ o → o + 8 ≤ 2008 → WordAt st.data.dmem (fa c o) 8 v →
      WordAt st1.data.dmem (fa c o) 8 v := fun o v ho hon hw ↦ hw.of_agree fun i hi ↦
    hkeep _ (.inl ⟨o, 8, ho, hon, inRange_of_lt _ hi⟩)
  have hfa : ∀ o j, fa c o + BitVec.ofNat 64 j = fa c (o + j) := fun o j ↦ add_add_ofNat _ _ _
  have h8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have hmemT : ∀ x ∈ a.taken, ∀ b ∈ [x], b ∈ a.taken ++ (claimBlocks (lastPb g) (lastWb g) ++ bl2058 g) :=
    fun x hx b hb ↦ by rw [List.mem_singleton] at hb; subst hb; exact List.mem_append_left _ hx
  have hmemC : ∀ b ∈ claimBlocks (lastPb g) (lastWb g),
      b ∈ a.taken ++ (claimBlocks (lastPb g) (lastWb g) ++ bl2058 g) :=
    fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have hPc : OpenKPre c.rt (c.S - 32) σc c.X lines Rd' (shM c) c.committed cl (lastPb g) (lastWb g)
      a (fa c 1048) (fa c 208) (fa c 592) sp pf c.os (hT c pv) st1.data := by
    refine ⟨?_, sw1, sw2, sw3, hnl, hdp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrsi1, hrdi1]; exact hpre
    · rw [hr9]; exact he.committed.1
    · rw [hr8]
      exact kSlice_move he.committed.2 fun p hp hmp ↦ ⟨⟨hp, hmp⟩, hrd1 p hp hmp⟩
    · rw [hrdi1]; exact hRd
    · rw [hrdi1]; exact fun i hi ↦
        hk01.getRt (fun h ↦ he.opening_not_prov (inRange_of_lt _ hi) (prov_of_rel h)) (he.outMap i hi)
    · exact claimAt_move hcl (fun p hp ↦ ⟨trivial, (hmvF 1048 456 _ (by norm_num) (by norm_num)
        hmemC p hp).2⟩) fun i hi ↦ hkeep _ (.inl ⟨1048, 456, by norm_num, by norm_num,
          inRange_of_lt _ (by omega)⟩)
    · exact vecEAt_move heq fun p hp ↦ hmvF 208 24 _ (by norm_num) (by norm_num)
        (hmemT _ (by simp [OpenMoved.taken])) p hp
    · exact hwF 208 _ (by norm_num) (by norm_num) he0
    · rw [h8, hfa]; exact hwF 216 _ (by norm_num) (by norm_num) he1
    · exact pairVecEAt_move hs fun p hp ↦ hmvF 592 72 _ (by norm_num) (by norm_num)
        (hmemT _ (by simp [OpenMoved.taken])) p hp
    · exact hwF 592 _ (by norm_num) (by norm_num) hs0
    · rw [h8, hfa]; exact hwF 600 _ (by norm_num) (by norm_num) hs1
    · rw [ProverAsm.Statement.at', hfa]
      exact vecEAt_move hcw fun p hp ↦ hmvF 592 72 _ (by norm_num) (by norm_num)
        (hmemT _ (by simp [OpenMoved.taken])) p hp
    · rw [ProverAsm.Statement.at', hfa]; exact hwF 616 _ (by norm_num) (by norm_num) hc0
    · rw [ProverAsm.Statement.at', hfa]; exact hwF 624 _ (by norm_num) (by norm_num) hc1
    · rw [ProverAsm.Statement.at', hfa]
      exact vecEAt_move hbw fun p hp ↦ hmvF 592 72 _ (by norm_num) (by norm_num)
        (hmemT _ (by simp [OpenMoved.taken])) p hp
    · rw [ProverAsm.Statement.at', hfa]; exact hwF 640 _ (by norm_num) (by norm_num) hb0
    · rw [ProverAsm.Statement.at', hfa]; exact hwF 648 _ (by norm_num) (by norm_num) hb1
    · intro b hb
      have : vecBlock b ∈ a.taken ∨ pairBlock b ∈ a.taken := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> simp [OpenMoved.taken]
      rcases this with h | h
      · have := hpos _ (List.mem_append_left _ h)
        simp only [vecBlock] at this
        omega
      · have := hpos _ (List.mem_append_left _ h)
        simp only [pairBlock] at this
        omega
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hrun1.blocks b (hmemC b hb)).1
      · exact (hrun1.blocks b (List.mem_append_left _ hb)).1
  -- What the run may hand out, as `RcOfT`.
  have hprovR : ∀ q, Prov c q → RcOfT c env q := fun q hq ↦ by
    have hns := he.prov_off hq
    have hO : OutT c q ∨ Unm c.m0 q := by
      rcases hq with h | h | h | h
      · exact .inl (.inl (.inl h))
      · exact .inr h
      · exact .inl (.inl (.inr (.inr (.inr (.inr h)))))
      · exact .inl (.inr h)
    refine ⟨hO, c2032_notIn he hA ?_⟩
    rcases hO with h | h
    · exact .inl ⟨h, hns⟩
    · exact .inr (.inl h)
  have hb1' : env.regions[1]? = some (reg c.m0 .rdi, 48) := hb1r
  refine (At2.callS (Stp := AtStop) hA hm hpc (hopen σc lines Rd' (shM c) c.committed cl
    (lastPb g) (lastWb g) a (fa c 1048) (fa c 208) (fa c 592) sp pf c.os (hT c pv)) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 8) (lim := limO) (clim := climO) (cp := [])
    (Rc := RcOfT c env) e2046 fun st2 hq ↦ ?_).mono fun _ h ↦ h
  obtain ⟨o, sp', pf', σ2, ob, sb, hdr, hop, w1, w2, w3, w4, htc⟩ := hq
  have hrp := htc.1
  have hg' : gC [] [] [] env st2.data = g := rfl
  refine ⟨callEffG (N := c.S - 32) (σc := σc) (fun q hq ↦ ?_) hrp.1.2
      (fun q hq ↦
        have hp : Prov c q := hq.elim (fun h ↦ hrun1.born (.inl h)) fun h ↦
          hrun1.gv_prov (F := a.taken) (fun b hb ↦ List.mem_append_left _ hb) (.inr (.inr h))
        ⟨hprovR q hp, rel_of_prov hp⟩) hrp.2.2.2.1 hrp.1.1,
    fun q hq ↦ (by cases hq), fresh2_none (Nat.le_refl _), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · -- What `open` may change.
    rcases hq with hq | hq | hq | hq
    · exact .inr (hprovR q (hrun1.born (.inl hq)))
    · -- its stack: the stack arguments' first `8` bytes, or `c.lo`'s.
      have hq' : scratchRet st1.data (c.S - 32) q := by
        unfold scratchRet; unfold scratch at hq; unfold InRange at hq ⊢; omega
      have hs := hcs q hq'
      have hq24 : q.toNat < c.base.toNat - 24 := by
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hq
        omega
      by_cases hlt : q.toNat < c.base.toNat - 32
      · exact .inr ⟨.inl (.inl (.inr (.inl (by
          rw [inRange_iff (by omega)]; rw [he.stack_iff] at hs; omega)))),
          c2032_notIn he hA (.inr (.inr ⟨hs.1, hlt⟩))⟩
      · refine .inl ⟨(8, 0, 8), by simp [climO], _, 32, hb8r, ?_, ?_⟩ <;> simp only <;>
          rw [hb32] <;> omega
    · rcases hq with hq | hq | hq | hq | ⟨b, hb, hin⟩
      · rw [hrdi1] at hq
        exact .inl ⟨(1, 0, 48), by simp [climO], _, 48, hb1', by
          simp only; rw [inRange_iff he.apart3.1] at hq; omega, by
          simp only; rw [inRange_iff he.apart3.1] at hq; omega⟩
      · rw [hrsi1] at hq
        exact .inl ⟨(3, 0, 288), by simp [climO], _, 288, hb3r, by
          simp only; rw [inRange_iff he.apart3.2.1] at hq; omega, by
          simp only; rw [inRange_iff he.apart3.2.1] at hq; simp only [psSize] at hq; omega⟩
      · exact .inr (hprovR q (hrun1.pvFrom q hq))
      · rcases Disp.W_since hrun1.started hq with h | h | ⟨i, hi, hin⟩
        · exact .inr ⟨.inl (.inl (.inr (.inr (.inl h)))), c2032_notIn he hA
            (.inl ⟨.inl (.inr (.inr (.inl h))), fun hs ↦ he.stackX q hs (.inl (.inl h))⟩)⟩
        · exact .inr ⟨.inl (.inl (.inr (.inr (.inr (.inl h))))), c2032_notIn he hA
            (.inl ⟨.inl (.inr (.inr (.inr (.inl h)))),
              fun hs ↦ he.stackX q hs (.inl (.inr (.inl h)))⟩)⟩
        · exact .inr (hprovR q (hrun1.linesFrom i hi q hin))
      · exact .inr (hprovR q ((hrun1.blocks b (List.mem_append_left _ hb)).2 q hin))
    · exact .inr (hprovR q (hrun1.born (.inr hq)))
  · -- `c2046`'s bound.
    rw [show c2046.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he (drop_region0 dropCut_2046 (by rw [hg']; exact hA.fixed.base_eq) st2.data)
  · -- What the walk and the call wrote: `c2046`'s dirty ranges, or outer memory.
    rcases hx with ⟨q, hq, b, sz, hb, hlo, hhi⟩ | hx
    · by_cases h8q : q.1 = 8
      · have hq32 := r8_ranges q hq h8q
        rw [h8q, hb8r] at hb
        cases hb
        rw [hb32] at hlo hhi
        refine .inr (.inr (.inl (.inl (.inr (.inl ?_)))))
        rw [inRange_iff (by omega)]
        omega
      · exact (covered_cov (gC_gok [] [] [] env st2.data) e2046_cov (H' := NoH _)
          (fun a h ↦ h) x (.inl ⟨q, List.mem_filter.mpr ⟨hq, by simpa using h8q⟩, b, sz, hb,
            hlo, hhi⟩)).elim .inl fun h ↦ .inr (.inl h)
    · exact hx.elim
  · -- The drops' state.
    have hsc' : ∀ p, scratch st1.data (c.S - 32) p → scratchRet c.m0 c.n p := fun p hp ↦ by
      have : scratchRet st1.data (c.S - 32) p := by
        unfold scratchRet; unfold scratch at hp; unfold InRange at hp ⊢; omega
      exact (hcs p this).1
    refine open_pd he hrun1 (N := c.S - 32) hsc' hrdi1 hrsi1
      (fun b hb ↦ List.mem_append_left _ hb) hpos (bl' := dropBl g) (fun b hb ↦ ?_) ?_ hcont
      ⟨o, sp', pf', σ2, ob, sb, hdr, hop, ?_⟩
    · rw [← hce] at hb
      exact ⟨List.mem_append_right _ hb, not_mem_of_pairwise hdisj hpos hb⟩
    · rw [← hce]
      exact (List.pairwise_append.mp hdisj).2.1
    · exact ⟨w1, w2, w3, w4, htc⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
