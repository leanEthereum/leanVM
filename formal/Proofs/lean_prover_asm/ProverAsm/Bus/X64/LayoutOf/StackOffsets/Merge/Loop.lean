module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Entry

/-!
# `bidirectional_merge`: the loop

`entry_step`: from the entry to the loop's head, nothing taken. `lh_step`: the bounds checks of
`*right` and `*left` pass. `lb_step`: the bounds checks of `*right_rev` and `*left_rev` pass, the
front and the back each write their word (`front_step`, `back_step`), and the loop goes on or ends
after `len / 2` steps.

A leaf writes the frame and words of the destination (`Wr`): bytes the runtime does not own and the
function does not read.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03
open Sort4 (bitv isLess)

set_option Elab.async false

@[expose] public section

/-- A byte a leaf may write: the frame's, from 72 below the entry's RSP to its return address, or
the destination's. -/
def Wr (m0 : MachineData) (n : Nat) (a : BitVec 64) : Prop :=
  ((rspOf m0).toNat - 72 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
    InRange (reg m0 .rdx) (8 * n) a

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE [Kraken.Labels] (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

theorem frameCut_entry : FrameCut entry := ⟨rfl, fun q hq => by cases hq⟩
theorem frameCut_lh : FrameCut lh := ⟨rfl, fun q hq => by simpa [lh] using hq⟩
theorem frameCut_lb : FrameCut lb := ⟨rfl, fun q hq => by simpa [lb] using hq⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {sizes l r : List Nat} {sp : BitVec 64}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- A byte a leaf may write is not the runtime's, and not one the function reads. -/
theorem Wr.ok [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {a : BitVec 64}
    (h : Wr m0 (l ++ r).length a) : ¬σ.own a ∧ ¬Mine σ S m0 (l ++ r).length a := by
  rcases h with ⟨h1, h2⟩ | h
  · obtain ⟨hs, -, ho⟩ := frame_ok hpre hS h1 h2
    exact ⟨ho, fun hm => hm.2.2.1 hs⟩
  · have e : a = off (reg m0 .rdx) (a - reg m0 .rdx).toNat := by
      rw [off, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine ⟨fun ho => (dst_ok hpre).2 _ h (e ▸ ho), fun hm => hm.2.2.2 h⟩

/-- **A leaf's writes**: in a cut's frame (region 0) or in its words of the destination. -/
theorem lim_wr {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hpre : MergePre rt S σ sizes l r sp m0) (hA : At2 k m0 72 (Out σ S m0) H c P g st)
    (hc : c.rs[0]? = some (17, 80)) {lim : List (Nat × Nat × Nat)} {d : MachineData}
    (hlim : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 80) ∨
      (∃ bb, (c.regions g)[q.1]? = some (bb, 8) ∧ DstWord m0 (l ++ r).length bb ∧ q.2.2 ≤ 8))
    {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) : Wr m0 (l ++ r).length a := by
  obtain ⟨q, hq, bb, sz, hb, h1, h2⟩ := h
  rcases hlim q hq with ⟨h0, hhi⟩ | ⟨b', hb', hw, hhi⟩
  · rw [h0] at hb
    exact .inl (frame_region hA hc hb hhi h1 h2)
  · have hb'' : (c.envAt k g d).regions[q.1]? = some (b', 8) := hb'
    rw [hb] at hb''
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
    obtain ⟨hnw, -, hd⟩ := dstWord_ok hpre hw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega : bb.toNat ≤ a.toNat) (by omega : a.toNat < bb.toNat + 8)
    exact .inr (hd i hi).2.1

omit [Host] in
/-- **The function's own bytes after a leaf** that writes where it may. -/
theorem keeps_leaf [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hk : Keeps σ S m0 (l ++ r).length d) (hso : SameOutside d d' R)
    (hR : ∀ a, R a → Wr m0 (l ++ r).length a) : Keeps σ S m0 (l ++ r).length d' :=
  fun a ha => (hso a fun h => (Wr.ok hpre hS (hR a h)).2 ha).trans (hk a ha)

omit [Host] in
/-- **The runtime's invariant after a leaf** that writes where it may. -/
theorem inv_leaf [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) {d d' : DataMem}
    {R : BitVec 64 → Prop} (hinv : rt.Inv σ d) (hso : SameOutside d d' R)
    (hR : ∀ a, R a → Wr m0 (l ++ r).length a) : rt.Inv σ d' :=
  rt.inv_frame σ _ _ hinv fun a ha => hso a fun h => (Wr.ok hpre hS (hR a h)).1 ha

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 72 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 72 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 72, 80), (reg m0 .rcx, 16)] := by
  show [(g0 m0 17, 80), (g0 m0 2, 16)] = _
  rw [g0_17, show (2 : Nat) = Reg64.rcx.idx from rfl, g0_reg]

/-- **At the entry.** -/
theorem entry_at (hpre : MergePre rt S σ sizes l r sp m0) (hS : 72 ≤ S) :
    At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) entry (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (rspOf m0 - BitVec.ofNat 64 72).toNat = (rspOf m0).toNat - 72 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have ht : ∀ i < 80, (rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 72 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hfr]
  obtain ⟨hnwC, hmC⟩ := ref_mine hpre
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_ <;> rw [entry_regions] at *
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · unfold NoWrap; rw [hfr]; omega
      · exact hnwC
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fun i hi => (frame_ok hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)).2.1
      · exact fun i hi => (hmC i hi).1
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
        List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact apart_frame hpre hS ((pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.1.1 (reg m0 .rcx, 16)
        (by simp [rsPre])).1
  refine At2.entry2 (fsz := 72) (rest := [(2, 16)]) (labs := []) (lw := []) (ret := 0) (ro := [1])
    hwf (fun w hw => by cases hw) (fun q b n hq i hi => ?_)
    ⟨(pre_parts hpre).2.2.2.2.2.2.2.2.2.2.2.2, hpre.1.2.1⟩
  have hq' : (entry.envAt k (g0 m0) m0).regions[q]? = some (b, n) := hq
  rw [entry_regions] at hq'
  match q, hq' with
  | 0, hq' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq').symm
    rintro (h | h)
    · exact (frame_ok hpre hS (by rw [ht i hi]; omega) (by rw [ht i hi]; omega)).2.2 h
    · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0, ht i hi] at h
      omega
  | 1, hq' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq').symm
    exact (hmC i hi).not_out hpre
  | q + 2, hq' => cases hq'

omit [Host] in
/-- The back's word, `dst + 8 (n - 1) - 8 i`, as the code computes it. -/
theorem backAt_eq {dst : BitVec 64} {n i : Nat} (hi : i ≤ n - 1) :
    BinOp.apply .add .W64 (off dst (8 * (n - 1)))
      (BinOp.apply .mul .W64 (-BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) =
      off dst (8 * (n - 1 - i)) + BitVec.ofInt 64 0 := by
  have hm : ∀ x y : BitVec 64, BinOp.apply .mul .W64 x y = x * y := fun x y => by
    simp [BinOp.apply, low, ext]
  rw [add64, hm, show 8 * (n - 1) = 8 * (n - 1 - i) + 8 * i by omega, off, off, BitVec.ofNat_add,
    ← Sort4.ofNat_mul8 i, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  ring

omit [Host] in
theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

omit [Host] in
theorem neg64 (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp [UnOp.apply, low, ext]

omit [Host] in
/-- The merge's length. -/
theorem mergeM_length : (mergeM sizes l r).length = (l ++ r).length := by
  rw [mergeM, List.length_merge, List.length_append]

/-- **From the entry to the loop's head**, nothing taken. -/
theorem entry_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lh (PL rt σ sizes l r m0 0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  obtain ⟨-, -, hrsi, hh, hn2, -⟩ := pre_parts hpre
  have hnl : (l ++ r).length = l.length + r.length := List.length_append
  have h5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi
  have h3 : g0 m0 3 = reg m0 .rdx := g0_reg .rdx
  have h4 : g0 m0 4 = BitVec.ofNat 64 (l ++ r).length := by
    rw [show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg, ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hhalf : BinOp.apply .shr .W64 (g0 m0 4) (BitVec.ofNat 64 1) = BitVec.ofNat 64 l.length := by
    have hlt : (l ++ r).length < 2 ^ 64 := hrsi ▸ (reg m0 .rsi).isLt
    rw [shr1, h4, hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  let E := entry.envAt k (g0 m0) m0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set g' := gOf σEL E with hg'
  have hso := hm.sameOutside_within hA.wf wwE0
  have hwr : ∀ a, InLim E [(0, 0, 72)] a → Wr m0 (l ++ r).length a := fun a h =>
    lim_wr hpre hA rfl (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, by decide⟩) h
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 72 := g0_17
  have e2 : g' 2 = reg m0 .rcx := g0_reg .rcx
  have e19 : g' 19 = off (reg m0 .rdi) (8 * 0) := by
    show g0 m0 5 = _; rw [h5]; simp [off]
  have e20 : g' 20 = off (reg m0 .rdi) (8 * (l.length + 0)) := by
    show BinOp.apply .add .W64 (g0 m0 5) (BinOp.apply .mul .W64
      (BinOp.apply .shr .W64 (g0 m0 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = _
    rw [hhalf, mul64, Sort4.ofNat_mul8, add64, h5, Nat.add_zero]
  have e21 : g' 21 + 8#64 = off (reg m0 .rdi) (8 * l.length) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g0 m0 5) (BinOp.apply .mul .W64
      (BinOp.apply .shr .W64 (g0 m0 4) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 18446744073709551608) + 8#64 = _
    rw [hhalf, mul64, Sort4.ofNat_mul8, add64, add64, h5, m8_eq, off]
    ring
  have e22 : g' 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + r.length)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BinOp.apply .add .W64
      (g0 m0 5) (BinOp.apply .mul .W64 (g0 m0 4) (BitVec.ofNat 64 8))) + 8#64 = _
    rw [h4, mul64, Sort4.ofNat_mul8, add64, add64, h5, m8_eq, off, ← hnl]
    ring
  have e23 : g' 23 = off (reg m0 .rdx) (8 * 0) := by
    show g0 m0 3 = _; rw [h3]; simp [off]
  have e25 : g' 25 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BinOp.apply .add .W64
      (g0 m0 3) (BinOp.apply .mul .W64 (g0 m0 4) (BitVec.ofNat 64 8))) = _
    rw [h4, mul64, Sort4.ofNat_mul8, add64, add64, h3, m8_eq, off,
      show 8 * (l ++ r).length = 8 * ((l ++ r).length - 1) + 8 by omega, BitVec.ofNat_add]
    ring
  have e26 : g' 26 = -BitVec.ofNat 64 l.length := by
    show UnOp.apply .neg .W64 (BinOp.apply .shr .W64 (g0 m0 4) (BitVec.ofNat 64 1)) = _
    rw [hhalf, neg64]
  have hF : Front sizes l r 0 0 0 :=
    ⟨Nat.zero_le _, Nat.zero_le _, rfl, by simp only [List.drop_zero]⟩
  have hB : Back sizes l r 0 l.length r.length := by
    refine ⟨le_refl _, le_refl _, by omega, ?_⟩
    rw [List.take_length, List.take_length, Nat.sub_zero, ← mergeM_length (sizes := sizes),
      List.take_length]
  obtain ⟨hall, hww⟩ := l_regions hpre (g := g') (by omega) hF hB e17 e2 e19 e20 e21 e22 e23
    (by rw [Nat.sub_zero]; exact e25)
  refine .done _ ⟨_, hA.nextF (B := lh) hm hpc (k0 := 18) (σ := σEL) (p := 2)
    (lim := [(0, 0, 72)]) okEL (fresh_of hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl
      (by decide) hall hww) (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr)
    ⟨by omega, 0, 0, l.length, r.length, ⟨(Coarsen.df_leaf hm).trans hA.p.1,
      inv_leaf hpre hS hA.p.2 hso hwr, hF, hB, e19, e20, e21, e22, e23,
      fun j hj hjj => by have := mergeM_length (sizes := sizes) (l := l) (r := r); omega⟩,
      ⟨by show BitVec.ofNat 64 0 = _; decide, e25, e26, by rw [Nat.sub_zero]; exact e25⟩⟩⟩
  simp only [lh, List.mem_singleton] at hq
  subst hq
  show BinOp.apply .add .W64 (g' 25) (BinOp.apply .mul .W64 (g' 24) (BitVec.ofNat 64 8)) =
    g' 31 + BitVec.ofInt 64 0
  rw [e25, show g' 24 = -BitVec.ofNat 64 0 by show BitVec.ofNat 64 0 = _; decide,
    show g' 31 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1 - 0)) by rw [Nat.sub_zero]; exact e25]
  exact backAt_eq (by omega)

omit [Host] in
theorem RegionOk.of_ro {n : Nat} {B B' : Cut2} {q : Nat} {bb : BitVec 64} {sz : Nat}
    (h : q ∈ B.ro ↔ q ∈ B'.ro) (hr : RegionOk σ S m0 n B q bb sz) : RegionOk σ S m0 n B' q bb sz := by
  unfold RegionOk at *; rwa [← h]

omit [Host] in
/-- **The loop body's regions**: the head's and the four sizes, read only. -/
theorem lb_regions [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {g : Nat → BitVec 64}
    {i a b a' b' : Nat} (hi : i < l.length) (hF : Front sizes l r i a b) (hB : Back sizes l r i a' b')
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72) (e2 : g 2 = reg m0 .rcx)
    (e19 : g 19 = off (reg m0 .rdi) (8 * a)) (e20 : g 20 = off (reg m0 .rdi) (8 * (l.length + b)))
    (e21 : g 21 + 8#64 = off (reg m0 .rdi) (8 * a'))
    (e22 : g 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + b')))
    (e23 : g 23 = off (reg m0 .rdx) (8 * i))
    (e31 : g 31 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1 - i)))
    (e27 : g 27 = sizeAddr sp (l.getD a 0)) (e28 : g 28 = sizeAddr sp (r.getD b 0))
    (e29 : g 29 = sizeAddr sp (l.getD (a' - 1) 0)) (e30 : g 30 = sizeAddr sp (r.getD (b' - 1) 0)) :
    (∀ (q : Nat) bb n, (lb.regions g)[q]? = some (bb, n) →
      RegionOk σ S m0 (l ++ r).length lb q bb n) ∧
    (∀ (q q2 : Nat) bb b2, q ≠ q2 → (lb.regions g)[q]? = some (bb, 8) →
      (lb.regions g)[q2]? = some (b2, 8) → q ∉ lb.ro → q2 ∉ lb.ro →
      DstWord m0 (l ++ r).length bb → DstWord m0 (l ++ r).length b2 → Apart bb 8 b2 8) := by
  obtain ⟨hall, hww⟩ := l_regions hpre hi hF hB e17 e2 e19 e20 e21 e22 e23 e31
  obtain ⟨ha, hb, hab, -⟩ := hF
  obtain ⟨ha', hb', hab', -⟩ := hB
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have hh : l.length = (l ++ r).length / 2 := (pre_parts hpre).2.2.2.1
  have hsame : ∀ q < 8, (lb.regions g)[q]? = (lh.regions g)[q]? := fun q hq => by
    rw [Cut.regions_get, Cut.regions_get]; interval_cases q <;> rfl
  have hro : ∀ q < 8, (q ∈ lh.ro ↔ q ∈ lb.ro) := by decide
  have hsz : ∀ x, x < sizes.length → ∀ q ∈ lb.ro, ∀ bb n, (bb, n) = (sizeAddr sp x, 8) →
      RegionOk σ S m0 (l ++ r).length lb q bb n := fun x hx q hq bb n he => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact .inl ⟨hq, by decide, (size_mine hpre hx).1, (size_mine hpre hx).2⟩
  have hw : ∀ j, j < (l ++ r).length → (l ++ r).getD j 0 < sizes.length := fun j hj => word_lt hpre hj
  refine ⟨fun q bb n hq => ?_, fun q q2 bb b2 hne hq hq2 hro1 hro2 hw1 hw2 => ?_⟩
  · rcases Nat.lt_or_ge q 8 with h8 | h8
    · exact RegionOk.of_ro (hro q h8) (hall q bb n (by rw [← hsame q h8]; exact hq))
    · rw [Cut.regions_get] at hq
      match q, h8, hq with
      | 8, _, hq =>
        exact hsz (l.getD a 0) (by rw [← getD_left (r := r) (by omega)]; exact hw a (by omega)) 8
          (by decide) bb n
          (by rw [← e27]; exact (Option.some.inj hq).symm)
      | 9, _, hq =>
        exact hsz (r.getD b 0) (by rw [← getD_right (l := l)]; exact hw _ (by omega)) 9 (by decide)
          bb n
          (by rw [← e28]; exact (Option.some.inj hq).symm)
      | 10, _, hq =>
        exact hsz (l.getD (a' - 1) 0)
          (by rw [← getD_left (r := r) (by omega)]; exact hw (a' - 1) (by omega)) 10
          (by decide) bb n (by rw [← e29]; exact (Option.some.inj hq).symm)
      | 11, _, hq =>
        exact hsz (r.getD (b' - 1) 0) (by rw [← getD_right (l := l)]; exact hw _ (by omega)) 11
          (by decide) bb n
          (by rw [← e30]; exact (Option.some.inj hq).symm)
      | q + 12, _, hq => cases hq
  · have hlt : ∀ {q} {bb : BitVec 64}, (lb.regions g)[q]? = some (bb, 8) → q ∉ lb.ro → q < 8 :=
      fun {q} {bb} hq hro' => by
        by_contra h8
        rw [Cut.regions_get] at hq
        match q, h8, hq, hro' with
        | 8, _, _, hro' => exact hro' (by decide)
        | 9, _, _, hro' => exact hro' (by decide)
        | 10, _, _, hro' => exact hro' (by decide)
        | 11, _, _, hro' => exact hro' (by decide)
        | q + 12, _, hq, _ => cases hq
        | 0, h8, _, _ => omega
        | 1, h8, _, _ => omega
        | 2, h8, _, _ => omega
        | 3, h8, _, _ => omega
        | 4, h8, _, _ => omega
        | 5, h8, _, _ => omega
        | 6, h8, _, _ => omega
        | 7, h8, _, _ => omega
    have h1 := hlt hq hro1
    have h2 := hlt hq2 hro2
    exact hww q q2 bb b2 hne (by rw [← hsame q h1]; exact hq) (by rw [← hsame q2 h2]; exact hq2)
      (fun h => hro1 ((hro q h1).mp h)) (fun h => hro2 ((hro q2 h2).mp h)) hw1 hw2

/-- **The loop's head**: the bounds checks of `*right` and `*left` pass. -/
theorem lh_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat} (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lh (PL rt σ sizes l r m0 i) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lb (PLs rt σ sizes l r sp m0 i) g' st')
      st := by
  obtain ⟨hi, a, b, a', b', ⟨hdf, hinv, hF, hB, e19, e20, e21, e22, e23, hW⟩, hC⟩ := hA.p
  obtain ⟨ha, hb, hab, -⟩ := id hF
  obtain ⟨ha', hb', hab', -⟩ := id hB
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have hh : l.length = (l ++ r).length / 2 := (pre_parts hpre).2.2.2.1
  have hk := keeps_at hpre hS hA frameCut_lh
  let E := lh.envAt k g st.data
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72 := by rw [← hA.fixed.base]; simp
  have e2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hb1 : E.regions[1]? = some (reg m0 .rcx, 16) := by show some (g 2, 16) = _; rw [e2]
  have L1 := load_len hpre hb1 hk
  have L0 := load_sp hpre hb1 hk
  have L2 : E.load 2 0 8 = BitVec.ofNat 64 ((l ++ r).getD a 0) :=
    load_v hpre (show some (g 19, 8) = _ by rw [e19]) (by omega) hk
  have L3 : E.load 3 0 8 = BitVec.ofNat 64 ((l ++ r).getD (l.length + b) 0) :=
    load_v hpre (show some (g 20, 8) = _ by rw [e20]) (by omega) hk
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 ((l ++ r).getD (a' - 1) 0) :=
    load_v hpre (show some (g 21, 8) = _ by rw [pred8 e21 (by omega)]) (by omega) hk
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 ((l ++ r).getD (l.length + b' - 1) 0) :=
    load_v hpre (show some (g 22, 8) = _ by rw [pred8 e22 (by omega)]) (by omega) hk
  have hsa : ∀ x : BitVec 64, BinOp.apply .add .W64 (E.load 1 0 8)
      (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) = sp + x * BitVec.ofNat 64 8 := fun x => by
    rw [L0, add64, mul64]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · refine (panic_false hc.1 ?_).elim
    show (E.load 3 0 8).toNat < (E.load 1 8 8).toNat
    rw [L3, L1]; exact word_lt' hpre (by omega)
  · refine (panic_false hc.1 ?_).elim
    show (E.load 2 0 8).toNat < (E.load 1 8 8).toNat
    rw [L2, L1]; exact word_lt' hpre (by omega)
  · have hso := hm.sameOutside_within hA.wf wwL1
    have hnone : ∀ a, ¬InLim E [] a := fun a ⟨q, hq, _⟩ => by cases hq
    have hk' : Keeps σ S m0 (l ++ r).length st'.data.dmem :=
      keeps_leaf hpre hS hk hso fun a h => (hnone a h).elim
    set g' := gOf σLS E with hg'
    have e27 : g' 27 = sizeAddr sp (l.getD a 0) := by
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 2 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsa, L2, getD_left (by omega)]
    have e28 : g' 28 = sizeAddr sp (r.getD b 0) := by
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 3 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsa, L3, getD_right]
    have e29 : g' 29 = sizeAddr sp (l.getD (a' - 1) 0) := by
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 4 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsa, L4, getD_left (by omega)]
    have e30 : g' 30 = sizeAddr sp (r.getD (b' - 1) 0) := by
      show BinOp.apply .add .W64 (E.load 1 0 8) (BinOp.apply .mul .W64 (E.load 5 0 8)
        (BitVec.ofNat 64 8)) = _
      rw [hsa, L5, show l.length + b' - 1 = l.length + (b' - 1) by omega, getD_right]
    obtain ⟨e24, e25, e26, e31⟩ := hC
    obtain ⟨hall, hww⟩ := lb_regions hpre (g := g') hi hF hB e17 e2 e19 e20 e21 e22 e23 e31 e27 e28
      e29 e30
    let E' := lb.envAt k g' st'.data
    have hb1' : E'.regions[1]? = some (reg m0 .rcx, 16) := by show some (g 2, 16) = _; rw [e2]
    have L0' := load_sp hpre hb1' hk'
    have L4' : E'.load 4 0 8 = E.load 4 0 8 := by
      rw [L4]
      exact load_v hpre (show some (g 21, 8) = _ by rw [pred8 e21 (by omega)]) (by omega) hk'
    have L5' : E'.load 5 0 8 = E.load 5 0 8 := by
      rw [L5]
      exact load_v hpre (show some (g 22, 8) = _ by rw [pred8 e22 (by omega)]) (by omega) hk'
    have hsa' : ∀ x : BitVec 64, BinOp.apply .add .W64 (E'.load 1 0 8)
        (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) = sp + x * BitVec.ofNat 64 8 := fun x => by
      rw [L0', add64, mul64]
    have z0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x => BitVec.add_zero x
    refine .done _ ⟨_, hA.nextF (B := lb) hm hpc (k0 := 18) (σ := σLS) (p := 8) (lim := [])
      okLS (fresh_of hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) hall hww)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨hi, a, b, a', b', ⟨(Coarsen.df_leaf hm).trans hdf,
        inv_leaf hpre hS hinv hso (fun a h => (hnone a h).elim), hF, hB, e19, e20, e21, e22, e23,
        fun j hj hjj => ProverAsm.Bus.X64.UsizeAt.of_eq (hW j hj hjj) fun t ht => hso _ (hnone _)⟩,
        ⟨e24, e25, e26, e31⟩, ?_, ?_, e27, e28, e29, e30⟩⟩
    · simp only [lb, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · show BinOp.apply .add .W64 (g' 25) (BinOp.apply .mul .W64 (g' 24) (BitVec.ofNat 64 8)) =
          g' 31 + BitVec.ofInt 64 0
        show BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64 (g 24) (BitVec.ofNat 64 8)) =
          g 31 + BitVec.ofInt 64 0
        rw [e25, e24, e31]; exact backAt_eq (by omega)
      · show BinOp.apply .add .W64 (E'.load 1 0 8) (BinOp.apply .mul .W64 (g' 34) (BitVec.ofNat 64 8)) =
          g' 27 + BitVec.ofInt 64 0
        rw [hsa', z0]; show sp + E.load 2 0 8 * BitVec.ofNat 64 8 = BinOp.apply .add .W64 (E.load 1 0 8)
          (BinOp.apply .mul .W64 (E.load 2 0 8) (BitVec.ofNat 64 8))
        rw [hsa]
      · show BinOp.apply .add .W64 (E'.load 1 0 8) (BinOp.apply .mul .W64 (g' 33) (BitVec.ofNat 64 8)) =
          g' 28 + BitVec.ofInt 64 0
        rw [hsa', z0]; show sp + E.load 3 0 8 * BitVec.ofNat 64 8 = BinOp.apply .add .W64 (E.load 1 0 8)
          (BinOp.apply .mul .W64 (E.load 3 0 8) (BitVec.ofNat 64 8))
        rw [hsa]
      · show BinOp.apply .add .W64 (E'.load 1 0 8) (BinOp.apply .mul .W64 (E'.load 4 0 8)
          (BitVec.ofNat 64 8)) = g' 29 + BitVec.ofInt 64 0
        rw [hsa', z0, L4']; show _ = BinOp.apply .add .W64 (E.load 1 0 8)
          (BinOp.apply .mul .W64 (E.load 4 0 8) (BitVec.ofNat 64 8))
        rw [hsa]
      · show BinOp.apply .add .W64 (E'.load 1 0 8) (BinOp.apply .mul .W64 (E'.load 5 0 8)
          (BitVec.ofNat 64 8)) = g' 30 + BitVec.ofInt 64 0
        rw [hsa', z0, L5']; show _ = BinOp.apply .add .W64 (E.load 1 0 8)
          (BinOp.apply .mul .W64 (E.load 5 0 8) (BitVec.ofNat 64 8))
        rw [hsa]
    · show E.load 3 0 8 = _; rw [L3, getD_right]
    · show E.load 2 0 8 = _; rw [L2, getD_left (by omega)]

omit [Host] in
theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

omit [Host] in
theorem gd {xs : List Nat} {j : Nat} (h : j < xs.length) : xs.getD j 0 = xs[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

omit [Host] in
theorem toNat_ite (c : Bool) {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (if c then BitVec.ofNat 64 x else BitVec.ofNat 64 y).toNat = if c then x else y := by
  cases c
  · exact Nat.mod_eq_of_lt hy
  · exact Nat.mod_eq_of_lt hx

omit [Host] in
theorem neg_succ (i : Nat) : -BitVec.ofNat 64 i - BitVec.ofNat 64 1 = -BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.ofNat_add]; ring

omit [Host] in
theorem neg_inj64 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : -BitVec.ofNat 64 x = -BitVec.ofNat 64 y) : x = y := by
  have := congrArg BitVec.toNat (neg_inj.mp h)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- **A leaf's writes into words of the destination** are the destination's bytes. -/
theorem lim_dst {c : Cut2} {g : Nat → BitVec 64}
    (hpre : MergePre rt S σ sizes l r sp m0) {lim : List (Nat × Nat × Nat)} {d : MachineData}
    (hlim : ∀ q ∈ lim, ∃ bb, (c.regions g)[q.1]? = some (bb, 8) ∧ DstWord m0 (l ++ r).length bb ∧
      q.2.2 ≤ 8)
    {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) : InRange (reg m0 .rdx) (8 * (l ++ r).length) a := by
  obtain ⟨q, hq, bb, sz, hb, h1, h2⟩ := h
  obtain ⟨b', hb', hw, hhi⟩ := hlim q hq
  have hb'' : (c.envAt k g d).regions[q.1]? = some (b', 8) := hb'
  rw [hb] at hb''
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
  obtain ⟨hnw, -, hd⟩ := dstWord_ok hpre hw
  obtain ⟨i, hi, rfl⟩ := addr_of_range (by omega : bb.toNat ≤ a.toNat) (by omega : a.toNat < bb.toNat + 8)
  exact (hd i hi).2.1

omit [Host] in
/-- **A word of the destination a leaf does not write** keeps its value. -/
theorem dst_kept [Kraken.Labels] (hpre : MergePre rt S σ sizes l r sp m0) {d d' : DataMem} {R : BitVec 64 → Prop}
    (hso : SameOutside d d' R) {js : List Nat}
    (hR : ∀ a, R a → ∃ j ∈ js, j < (l ++ r).length ∧
      (off (reg m0 .rdx) (8 * j)).toNat ≤ a.toNat ∧ a.toNat < (off (reg m0 .rdx) (8 * j)).toNat + 8)
    {j : Nat} (hj : j < (l ++ r).length) (hnot : j ∉ js) {v : Nat}
    (hu : UsizeAt d (off (reg m0 .rdx) (8 * j)) v) : UsizeAt d' (off (reg m0 .rdx) (8 * j)) v := by
  have hnw := (dst_ok hpre).1.1
  unfold NoWrap at hnw
  refine ProverAsm.Bus.X64.UsizeAt.of_eq hu fun t ht => hso _ fun hr => ?_
  obtain ⟨j', hj', hj'n, h1, h2⟩ := hR _ hr
  rw [off, addr_add, toNat_add_ofNat _ _ (by omega)] at h1 h2
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  have : j = j' := by omega
  exact hnot (this ▸ hj')

omit [Host] in
theorem eval_tst [Kraken.Labels] {env : Env} {y : Sym} {c : Bool} (h : y.eval env = bitv c) :
    (Sort4.tst y).eval env = c := by
  unfold Sort4.tst
  simp only [SBool.eval, Sym.eval, h]
  cases c <;> decide

/-- **The loop's body**: the bounds checks of `*right_rev` and `*left_rev` pass, the front and the
back write their words, and the loop goes on, or ends after `len / 2` steps. -/
theorem lb_step (hp : Placed code k) (hS : 72 ≤ S) (hpre : MergePre rt S σ sizes l r sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    {i : Nat}
    (hA : At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lb (PLs rt σ sizes l r sp m0 i) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) lh (PL rt σ sizes l r m0 (i + 1)) g'
        st') ∨
      ∃ g', At2 k m0 72 (Out σ S m0) (Dst m0 (l ++ r).length) x (PX rt σ sizes l r m0) g' st') st := by
  obtain ⟨hi, a, b, a', b', ⟨hdf, hinv, hF, hB, e19, e20, e21, e22, e23, hW⟩,
    ⟨e24, e25, e26, e31⟩, e33, e34, e27, e28, e29, e30⟩ := hA.p
  obtain ⟨ha, hb, hab, hFM⟩ := id hF
  obtain ⟨ha', hb', hab', hBM⟩ := id hB
  obtain ⟨-, -, -, hh, hn2, hls, hrs, -⟩ := pre_parts hpre
  have hn : (l ++ r).length = l.length + r.length := List.length_append
  have hM : (mergeM sizes l r).length = (l ++ r).length := mergeM_length
  have hal : a < l.length := by omega
  have hbl : b < r.length := by omega
  have ha1 : 1 ≤ a' := by omega
  have hb1 : 1 ≤ b' := by omega
  have hk := keeps_at hpre hS hA frameCut_lb
  let E := lb.envAt k g st.data
  have e17 : g 17 = rspOf m0 - BitVec.ofNat 64 72 := by rw [← hA.fixed.base]; simp
  have e2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hr1 : E.regions[1]? = some (reg m0 .rcx, 16) := by show some (g 2, 16) = _; rw [e2]
  have L1 := load_len hpre hr1 hk
  have hszs : UsizesAt E.mem0 sp sizes := (ref_of hpre hk).2.2
  have hwl : ∀ j, j < l.length → l.getD j 0 < sizes.length := fun j hj => by
    rw [← getD_left (r := r) hj]; exact word_lt hpre (by omega)
  have hwr : ∀ j, j < r.length → r.getD j 0 < sizes.length := fun j hj => by
    rw [← getD_right (l := l)]; exact word_lt hpre (by omega)
  have hS64 := slen_lt hpre
  have L4 : E.load 4 0 8 = BitVec.ofNat 64 (l.getD (a' - 1) 0) := by
    rw [load_v hpre (show some (g 21, 8) = _ by rw [pred8 e21 ha1]) (by omega) hk, getD_left (by omega)]
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (r.getD (b' - 1) 0) := by
    rw [load_v hpre (show some (g 22, 8) = _ by rw [pred8 e22 (by omega)]) (by omega) hk,
      show l.length + b' - 1 = l.length + (b' - 1) by omega, getD_right]
  have L8 : E.load 8 0 8 = BitVec.ofNat 64 (sizes.getD (l.getD a 0) 0) :=
    Sort4.load_size (show some (g 27, 8) = _ by rw [e27]) hszs (hwl a hal)
  have L9 : E.load 9 0 8 = BitVec.ofNat 64 (sizes.getD (r.getD b 0) 0) :=
    Sort4.load_size (show some (g 28, 8) = _ by rw [e28]) hszs (hwr b hbl)
  have L10 : E.load 10 0 8 = BitVec.ofNat 64 (sizes.getD (l.getD (a' - 1) 0) 0) :=
    Sort4.load_size (show some (g 29, 8) = _ by rw [e29]) hszs (hwl _ (by omega))
  have L11 : E.load 11 0 8 = BitVec.ofNat 64 (sizes.getD (r.getD (b' - 1) 0) 0) :=
    Sort4.load_size (show some (g 30, 8) = _ by rw [e30]) hszs (hwr _ (by omega))
  obtain ⟨c, hc⟩ : ∃ c, isLess sizes (r.getD b 0) (l.getD a 0) = c := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, isLess sizes (r.getD (b' - 1) 0) (l.getD (a' - 1) 0) = cb := ⟨_, rfl⟩
  have Efb : fb.eval E = bitv c := by
    unfold fb
    rw [Sort4.eval_lessBit]
    show bitv (Sort4.isLessV (E.load 8 0 8) (E.load 9 0 8) (g 33) (g 34)) = _
    rw [L8, L9, e33, e34, Sort4.isLessV_eq sizes (by have := hwr b hbl; omega)
      (by have := hwl a hal; omega) (size_lt hpre _) (size_lt hpre _), hc]
  have Ebb : bb.eval E = bitv cb := by
    unfold bb
    rw [Sort4.eval_lessBit]
    show bitv (Sort4.isLessV (E.load 10 0 8) (E.load 11 0 8) (E.load 5 0 8) (E.load 4 0 8)) = _
    rw [L10, L11, L4, L5, Sort4.isLessV_eq sizes (by have := hwr (b' - 1) (by omega); omega)
      (by have := hwl (a' - 1) (by omega); omega) (size_lt hpre _) (size_lt hpre _), hcb]
  -- the merge's two words
  obtain ⟨hiM, hMi, hFM'⟩ := front_step sizes hFM hal hbl
  obtain ⟨hjM, hMj, hBM'⟩ := back_step sizes hls hrs (by omega) hBM ha1 ha' hb1 hb'
  rw [← gd hbl, ← gd hal, hc] at hMi hFM'
  rw [← gd (show b' - 1 < r.length by omega), ← gd (show a' - 1 < l.length by omega), hcb] at hMj hBM'
  have hMi' : (mergeM sizes l r).getD i 0 = if c then r.getD b 0 else l.getD a 0 := by
    rw [gd hiM, hMi]
  have hMj' : (mergeM sizes l r).getD ((l ++ r).length - 1 - i) 0 =
      if cb then l.getD (a' - 1) 0 else r.getD (b' - 1) 0 := by
    rw [gd (by omega), ← hMj]; congr 1; omega
  -- the new front and back
  have hF1 : Front sizes l r (i + 1) (if c then a else a + 1) (if c then b + 1 else b) := by
    refine ⟨by cases c <;> simp <;> omega, by cases c <;> simp <;> omega,
      by cases c <;> simp <;> omega, hFM'⟩
  have hB1 : Back sizes l r (i + 1) (if cb then a' - 1 else a') (if cb then b' else b' - 1) := by
    refine ⟨by cases cb <;> simp <;> omega, by cases cb <;> simp <;> omega,
      by cases cb <;> simp <;> omega, ?_⟩
    rw [show (l ++ r).length - (i + 1) = (l ++ r).length - i - 1 by omega]; exact hBM'
  -- the new pointers
  have z0 : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 = y := fun y => BitVec.add_zero y
  have P19 : BinOp.apply .add .W64 (E.base 2 + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 (fb.eval E)
        (BinOp.apply .xor .W8 (fb.eval E) (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 8)) =
      off (reg m0 .rdi) (8 * if c then a else a + 1) := by
    rw [Efb, nbit8, add64, z0, Env.base_eq (show E.regions[2]? = some (g 19, 8) from rfl), e19, off_add,
      show 8 * a + 8 * (!c).toNat = 8 * (if c then a else a + 1) by
        cases c <;> simp only [Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false,
          ↓reduceIte, Bool.false_eq_true] <;> omega]
  have P20 : BinOp.apply .add .W64 (E.base 3 + BitVec.ofInt 64 0) (BinOp.apply .mul .W64
      (UnOp.apply (.zext .W8) .W32 (fb.eval E)) (BitVec.ofNat 64 8)) =
      off (reg m0 .rdi) (8 * (l.length + if c then b + 1 else b)) := by
    rw [Efb, bit8, add64, z0, Env.base_eq (show E.regions[3]? = some (g 20, 8) from rfl), e20, off_add,
      show 8 * (l.length + b) + 8 * c.toNat = 8 * (l.length + if c then b + 1 else b) by
        cases c <;> simp only [Bool.toNat_true, Bool.toNat_false, ↓reduceIte, Bool.false_eq_true] <;>
          omega]
  have P21 : BinOp.apply .sub .W64 (E.base 4 + BitVec.ofInt 64 0) (BinOp.apply .shl .W32
      (UnOp.apply (.zext .W8) .W32 (bb.eval E)) (BitVec.ofNat 64 3)) + 8#64 =
      off (reg m0 .rdi) (8 * if cb then a' - 1 else a') := by
    rw [Ebb, sbit8, sub64, z0, Env.base_eq (show E.regions[4]? = some (g 21, 8) from rfl),
      show g 21 - BitVec.ofNat 64 (8 * cb.toNat) + 8#64 = g 21 + 8#64 - BitVec.ofNat 64 (8 * cb.toNat)
        by ring, e21]
    cases cb
    · simp
    · simp only [Bool.toNat_true, Nat.mul_one, ↓reduceIte]
      rw [show 8 * a' = 8 * (a' - 1) + 8 by omega, off_sub]
  have P22 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) (BinOp.apply .add .W64
      (BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (bb.eval E)) (BitVec.ofNat 64 3))
      (E.base 5 + BitVec.ofInt 64 0)) + 8#64 =
      off (reg m0 .rdi) (8 * (l.length + if cb then b' else b' - 1)) := by
    rw [Ebb, sbit8, add64, add64, z0, Env.base_eq (show E.regions[5]? = some (g 22, 8) from rfl), m8_eq,
      show -BitVec.ofNat 64 8 + (BitVec.ofNat 64 (8 * cb.toNat) + g 22) + 8#64 =
        g 22 + BitVec.ofNat 64 (8 * cb.toNat) by ring]
    cases cb
    · simp only [Bool.toNat_false, Nat.mul_zero, ↓reduceIte, Bool.false_eq_true]
      rw [pred8 e22 (by omega), show l.length + (b' - 1) = l.length + b' - 1 by omega]
      simp
    · simp only [Bool.toNat_true, Nat.mul_one, ↓reduceIte]
      exact e22
  have P23 : E.base 6 + BitVec.ofInt 64 8 = off (reg m0 .rdx) (8 * (i + 1)) := by
    rw [Env.base_eq (show E.regions[6]? = some (g 23, 8) from rfl), e23,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, off_add, show 8 * i + 8 = 8 * (i + 1) by omega]
  -- the leaf's memory
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLs
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  have hlim : ∀ q ∈ [(6, 0, 8), (7, 0, 8)], ∃ bb, (lb.regions g)[q.1]? = some (bb, 8) ∧
      DstWord m0 (l ++ r).length bb ∧ q.2.2 ≤ 8 := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨g 23, rfl, ⟨i, by omega, e23⟩, le_refl _⟩
    · exact ⟨g 31, rfl, ⟨_, by omega, e31⟩, le_refl _⟩
  have leafW : ∀ {st' : MachineState}, Match E wLs.S2 st'.data →
      Keeps σ S m0 (l ++ r).length st'.data.dmem ∧ rt.Inv σ st'.data.dmem ∧
        Written st'.data.dmem (reg m0 .rdx) (mergeM sizes l r) (i + 1) ∧
        ∀ a, InLim E [(6, 0, 8), (7, 0, 8)] a → InRange (reg m0 .rdx) (8 * (l ++ r).length) a :=
    fun {st'} hm => by
      have hso := hm.sameOutside_within hA.wf wwLs2
      have hd : ∀ a, InLim E [(6, 0, 8), (7, 0, 8)] a →
          InRange (reg m0 .rdx) (8 * (l ++ r).length) a := fun a h => lim_dst hpre hlim h
      have hwr' : ∀ a, InLim E [(6, 0, 8), (7, 0, 8)] a → Wr m0 (l ++ r).length a :=
        fun a h => .inr (hd a h)
      refine ⟨keeps_leaf hpre hS hk hso hwr', inv_leaf hpre hS hinv hso hwr', ?_, hd⟩
      have W6 := Coarsen.usize_leaf (off := 0) (v := frontW) hm
        (show E.regions[6]? = some (g 23, 8) from rfl) (by decide) wrF
      have W7 := Coarsen.usize_leaf (off := 0) (v := backW) hm
        (show E.regions[7]? = some (g 31, 8) from rfl) (by decide) wrB
      rw [show g 23 + BitVec.ofNat 64 0 = g 23 by simp, e23] at W6
      rw [show g 31 + BitVec.ofNat 64 0 = g 31 by simp, e31] at W7
      have V6 : (frontW.eval E).toNat = (mergeM sizes l r).getD i 0 := by
        show (if (Sort4.tst fb).eval E then g 33 else g 34).toNat = _
        rw [eval_tst Efb, e33, e34, hMi', toNat_ite _ (by have := hwr b hbl; omega)
          (by have := hwl a hal; omega)]
      have V7 : (backW.eval E).toNat = (mergeM sizes l r).getD ((l ++ r).length - 1 - i) 0 := by
        show (if (Sort4.tst bb).eval E then E.load 4 0 8 else E.load 5 0 8).toNat = _
        rw [eval_tst Ebb, L4, L5, hMj', toNat_ite _ (by have := hwl (a' - 1) (by omega); omega)
          (by have := hwr (b' - 1) (by omega); omega)]
      rw [V6] at W6
      rw [V7] at W7
      intro j hj hjj
      rw [hM] at hj hjj
      by_cases hji : j = i
      · subst hji; exact W6
      by_cases hjb : j = (l ++ r).length - 1 - i
      · subst hjb; exact W7
      refine dst_kept hpre hso (js := [i, (l ++ r).length - 1 - i]) (fun a ⟨q, hq, bb', sz, hbb, h1, h2⟩ => ?_)
        hj (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (hW j (by rw [hM]; exact hj) (by rw [hM]; omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · have : (bb', sz) = (g 23, 8) := Option.some.inj hbb.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        exact ⟨i, by simp, by omega, by rw [← e23]; omega, by rw [← e23]; omega⟩
      · have : (bb', sz) = (g 31, 8) := Option.some.inj hbb.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        exact ⟨(l ++ r).length - 1 - i, by simp, by omega, by rw [← e31]; omega,
          by rw [← e31]; omega⟩
  have hcov : ∀ {B : Cut2} {σ' : List (Nat × Sym)} {d : MachineData},
      (lb.dirty.all (covered σ' [] lb B)) = true →
      ∀ a, InLim E (lb.dirty ++ [(6, 0, 8), (7, 0, 8)]) a ∨ Dst m0 (l ++ r).length g a →
        InLim (B.envAt k (gOf σ' E) d) B.dirty a ∨ Dst m0 (l ++ r).length (gOf σ' E) a :=
    fun hcv a h => by
      rcases h with h | h
      · rcases inLim_append.mp h with h | h
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)
        · exact .inr (lim_dst hpre hlim h)
      · exact .inr h
  have e24' : BinOp.apply .sub .W64 (g 24) (BitVec.ofNat 64 1) = -BitVec.ofNat 64 (i + 1) := by
    rw [sub64, e24, neg_succ]
  refine ⟨fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_,
    fun st' ⟨hm, hc', hpc⟩ => ?_, fun st' ⟨hm, hc', hpc⟩ => ?_, trivial⟩
  · refine (panic_false hc'.1 ?_).elim
    show (E.load 5 0 8).toNat < (E.load 1 8 8).toNat
    rw [L5, L1, ← getD_right (l := l)]; exact word_lt' hpre (by omega)
  · refine (panic_false hc'.1 ?_).elim
    show (E.load 4 0 8).toNat < (E.load 1 8 8).toNat
    rw [L4, L1, ← getD_left (r := r) (by omega)]; exact word_lt' hpre (by omega)
  · -- the loop again
    obtain ⟨hk', hinv', hW', -⟩ := leafW hm
    have hcont : i + 1 < l.length := by
      have h := hc'.1
      change (!(CmpOp.apply .eq .W64 (g 26) (BinOp.apply .sub .W64 (g 24) (BitVec.ofNat 64 1)))) =
        true at h
      rw [eq64, e26, e24'] at h
      have hne : l.length ≠ i + 1 := fun he => by rw [he] at h; simp at h
      omega
    set g' := gOf σSL E with hg'
    have e19' : g' 19 = off (reg m0 .rdi) (8 * if c then a else a + 1) := P19
    have e20' : g' 20 = off (reg m0 .rdi) (8 * (l.length + if c then b + 1 else b)) := P20
    have e21' : g' 21 + 8#64 = off (reg m0 .rdi) (8 * if cb then a' - 1 else a') := P21
    have e22' : g' 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + if cb then b' else b' - 1)) := P22
    have e23' : g' 23 = off (reg m0 .rdx) (8 * (i + 1)) := P23
    have e24'' : g' 24 = -BitVec.ofNat 64 (i + 1) := e24'
    have e31' : g' 31 = off (reg m0 .rdx) (8 * ((l ++ r).length - 1 - (i + 1))) := by
      show BinOp.apply .add .W64 (g 25) (BinOp.apply .mul .W64
        (BinOp.apply .sub .W64 (g 24) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = _
      rw [e24', e25, backAt_eq (by omega), z0]
    obtain ⟨hall, hww⟩ := l_regions hpre (g := g') hcont hF1 hB1 e17 e2 e19' e20' e21' e22' e23' e31'
    refine .done _ (.inl ⟨_, hA.nextF (B := lh) hm hpc (k0 := 18) (σ := σSL) (p := 2)
      (lim := [(6, 0, 8), (7, 0, 8)]) okSL
      (fresh_of hpre hS (hA.kept.trans (hm.kept_ro hA.wf)) rfl (by decide) hall hww)
      (fun q hq => ?_) (fun q hq => by cases hq) (hcov (by decide +kernel))
      ⟨hcont, _, _, _, _, ⟨(Coarsen.df_leaf hm).trans hdf, hinv', hF1, hB1, e19', e20', e21',
        e22', e23', hW'⟩, ⟨e24'', e25, e26, e31'⟩⟩⟩)
    simp only [lh, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 25) (BinOp.apply .mul .W64 (g' 24) (BitVec.ofNat 64 8)) =
      g' 31 + BitVec.ofInt 64 0
    rw [e24'', show g' 25 = g 25 from rfl, e25, e31']
    exact backAt_eq (by omega)
  · -- the loop's end
    obtain ⟨hk', hinv', hW', -⟩ := leafW hm
    have hlt : (l ++ r).length < 2 ^ 64 := (pre_parts hpre).2.2.1 ▸ (reg m0 .rsi).isLt
    have hend : i + 1 = l.length := by
      have h := hc'.1
      change (!(CmpOp.apply .eq .W64 (g 26) (BinOp.apply .sub .W64 (g 24) (BitVec.ofNat 64 1)))) =
        false at h
      rw [eq64, e26, e24'] at h
      simp only [Bool.not_eq_false', beq_iff_eq] at h
      exact (neg_inj64 (by omega) (by omega) h).symm
    set g' := gOf σStep E with hg'
    have e19' : g' 19 = off (reg m0 .rdi) (8 * if c then a else a + 1) := P19
    have e20' : g' 20 = off (reg m0 .rdi) (8 * (l.length + if c then b + 1 else b)) := P20
    have e21' : g' 21 + 8#64 = off (reg m0 .rdi) (8 * if cb then a' - 1 else a') := P21
    have e22' : g' 22 + 8#64 = off (reg m0 .rdi) (8 * (l.length + if cb then b' else b' - 1)) := P22
    have e23' : g' 23 = off (reg m0 .rdx) (8 * (i + 1)) := P23
    rw [hend] at hF1 hB1 e23' hW'
    exact .done _ (.inr ⟨_, hA.nextF (B := x) hm hpc (k0 := 18) (σ := σStep) (p := 1)
      (lim := [(6, 0, 8), (7, 0, 8)]) okSX (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (hcov (by decide +kernel))
      ⟨_, _, _, _, (Coarsen.df_leaf hm).trans hdf, hinv', hF1, hB1, e19', e20', e21', e22', e23', hW'⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
