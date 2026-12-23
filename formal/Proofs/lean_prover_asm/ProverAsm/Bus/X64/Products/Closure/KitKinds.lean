module

public import ProverAsm.Bus.X64.Products.Closure.KitTask

/-!
# The closures' kit: regions by kind

Every region of a closure's cut lies in the frame (the six registers pushed and the return address),
in a band of the stack below it, in the bytes the task reads or a label region (read-only data), or
in a region the task writes (`outs`); two regions of kinds that are apart are apart (`kd_apart`). A
cut whose regions are of kinds `ks` (`kindsOk`) has its new regions fresh (`fresh_by`).

- `Kd`: the kinds; `KB` a byte of a kind, `InK` a range of one;
- `LabsOk`: the label regions, data memory apart from the stack and from what the task writes.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64

@[expose] public section

/-- A region's kind: the frame, the band `[lo, hi)` bytes below RSP of the stack below the frame,
read-only data (the bytes the task reads, a label region), the region `j` the task writes. -/
inductive Kd | frm | stk (lo hi : Nat) | rd | out (j : Nat)
  deriving DecidableEq

/-- Two kinds whose regions are apart: any two but two of read-only data, two of the frame, two of
one written region, two bands that overlap. -/
def Kd.apart : Kd → Kd → Bool
  | .frm, .frm | .rd, .rd => false
  | .stk lo hi, .stk lo' hi' => hi ≤ lo' || hi' ≤ lo
  | .out j, .out j' => j != j'
  | _, _ => true

/-- The kinds of outer memory: the stack below the frame. -/
def Kd.outer : Kd → Bool
  | .stk _ _ => true
  | _ => false

/-- The label regions: data memory, not wrapping, apart from the stack and from each region the task
writes. -/
def LabsOk (S : Nat) (outs : List (BitVec 64 × Nat)) (m0 : MachineData) (labs : List (BitVec 64 × Nat)) :
    Prop :=
  ∀ x ∈ labs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧ Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
    ∀ q ∈ outs, 0 < q.2 → Apart x.1 x.2 q.1 q.2

/-- A byte of a region of kind `k`. -/
def KB (S : Nat) (inp : BitVec 64 → Prop) (outs labs : List (BitVec 64 × Nat)) (m0 : MachineData) :
    Kd → BitVec 64 → Prop
  | .frm, a => (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8
  | .stk lo hi, a => 48 ≤ lo ∧ (rspOf m0).toNat - S ≤ a.toNat ∧ (rspOf m0).toNat - hi ≤ a.toNat ∧
      a.toNat < (rspOf m0).toNat - lo
  | .rd, a => inp a ∨ ∃ x ∈ labs, x.1.toNat ≤ a.toNat ∧ a.toNat < x.1.toNat + x.2
  | .out j, a => ∃ q, outs[j]? = some q ∧ q.1.toNat ≤ a.toNat ∧ a.toNat < q.1.toNat + q.2

/-- The range `[b, b + len)`, of kind `k`: not wrapping, data memory at the entry, each byte of the
kind. -/
def InK (S : Nat) (inp : BitVec 64 → Prop) (outs labs : List (BitVec 64 × Nat)) (m0 : MachineData) (k : Kd)
    (b : BitVec 64) (len : Nat) : Prop :=
  NoWrap b len ∧ Mapped m0.dmem b len ∧ ∀ i < len, KB S inp outs labs m0 k (b + BitVec.ofNat 64 i)

/-- The kinds `ks` of a cut's regions agree with its read-only and born ones from `p` on: two
regions not both read-only are of kinds that are apart, a region is born exactly when it is of an
outer kind. -/
def kindsOk (B : Cut2) (ks : List Kd) (p : Nat) : Bool :=
  ks.length == B.rs.length &&
  (List.range ks.length).all fun r => decide (r < p) ||
    ((List.range ks.length).all (fun r2 => r2 == r || (B.ro.contains r && B.ro.contains r2) ||
      (ks.getD r .frm).apart (ks.getD r2 .frm)) &&
    (B.born.contains r == (ks.getD r .frm).outer))

end

public section
variable [Host] {S : Nat} {inp : BitVec 64 → Prop} {P : DataMem → Prop} {outs labs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

omit [Host] in
/-- A byte `[b, b + n)` holds is a byte `b + i`. -/
theorem byte_of {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    ∃ i < n, a = b + BitVec.ofNat 64 i := addr_of_range h1 h2

/-- A byte apart from the stack is not on it. -/
theorem off_stack (h : TaskPre S inp P outs m0) {x : BitVec 64} {n : Nat}
    (hap : Apart x n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) {a : BitVec 64} (h1 : x.toNat ≤ a.toNat)
    (h2 : a.toNat < x.toNat + n) : a.toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ a.toNat := by
  unfold Apart at hap
  rw [TaskPre.rsp_sub_toNat h le_rfl] at hap
  omega

/-- No byte is of two kinds that are apart. -/
theorem kb_disj (h : TaskPre S inp P outs m0) (hL : LabsOk S outs m0 labs) (hS : 48 ≤ S) {k1 k2 : Kd}
    (hk : k1.apart k2 = true) {a : BitVec 64} (h1 : KB S inp outs labs m0 k1 a) (h2 : KB S inp outs labs m0 k2 a) :
    False := by
  have hst := TaskPre.stack h
  -- a byte of read-only data or of a written region is off the stack
  have rdOff : KB S inp outs labs m0 .rd a → a.toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ a.toNat :=
    fun hb => by
      rcases hb with hb | ⟨x, hx, hx1, hx2⟩
      · have := (TaskPre.inp_off h hS hb).1
        rw [TaskPre.scratchRet_iff h] at this
        omega
      · exact off_stack h (hL x hx).2.2.1 hx1 hx2
  have outOff : ∀ {j}, KB S inp outs labs m0 (.out j) a →
      a.toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat + 8 ≤ a.toNat := fun ⟨q, hq, hq1, hq2⟩ =>
    off_stack h (h.2.2.2.2.2.2.1 q (List.mem_of_getElem? hq)).2.2 hq1 hq2
  have rdOut : ∀ {j}, KB S inp outs labs m0 .rd a → KB S inp outs labs m0 (.out j) a → False :=
    fun hb ⟨q, hq, hq1, hq2⟩ => by
      have hqm := List.mem_of_getElem? hq
      rcases hb with hb | ⟨x, hx, hx1, hx2⟩
      · exact (TaskPre.inp_off h hS hb).2.2 ⟨q, hqm, (inRange_iff (h.2.2.2.2.2.2.1 q hqm).2.1).mpr
          ⟨hq1, hq2⟩⟩
      · have := (hL x hx).2.2.2 q hqm (by omega)
        unfold Apart at this
        omega
  have outOut : ∀ {j j'}, j ≠ j' → KB S inp outs labs m0 (.out j) a → KB S inp outs labs m0 (.out j') a →
      False := fun hne ⟨q, hq, hq1, hq2⟩ ⟨q', hq', hq1', hq2'⟩ => by
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hq'
    have hp := List.pairwise_iff_getElem.mp h.2.2.2.2.2.2.2.1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hp _ _ hj hj' hlt; unfold Apart at this; omega
    · have := hp _ _ hj' hj hlt; unfold Apart at this; omega
  match k1, k2, hk, h1, h2 with
  | .frm, .stk _ _, _, h1, h2 => simp only [KB] at h1 h2; omega
  | .stk _ _, .frm, _, h1, h2 => simp only [KB] at h1 h2; omega
  | .frm, .rd, _, h1, h2 => have := rdOff h2; simp only [KB] at h1; omega
  | .rd, .frm, _, h1, h2 => have := rdOff h1; simp only [KB] at h2; omega
  | .frm, .out _, _, h1, h2 => have := outOff h2; simp only [KB] at h1; omega
  | .out _, .frm, _, h1, h2 => have := outOff h1; simp only [KB] at h2; omega
  | .stk _ _, .stk _ _, hk, h1, h2 =>
    simp only [Kd.apart, Bool.or_eq_true, decide_eq_true_eq] at hk; simp only [KB] at h1 h2; omega
  | .stk _ _, .rd, _, h1, h2 => have := rdOff h2; simp only [KB] at h1; omega
  | .rd, .stk _ _, _, h1, h2 => have := rdOff h1; simp only [KB] at h2; omega
  | .stk _ _, .out _, _, h1, h2 => have := outOff h2; simp only [KB] at h1; omega
  | .out _, .stk _ _, _, h1, h2 => have := outOff h1; simp only [KB] at h2; omega
  | .rd, .out _, _, h1, h2 => exact rdOut h1 h2
  | .out _, .rd, _, h1, h2 => exact rdOut h2 h1
  | .out _, .out _, hk, h1, h2 => exact outOut (by simpa [Kd.apart] using hk) h1 h2

/-- **Regions of kinds that are apart are apart.** -/
theorem kd_apart (h : TaskPre S inp P outs m0) (hL : LabsOk S outs m0 labs) (hS : 48 ≤ S) {k1 k2 : Kd}
    (hk : k1.apart k2 = true) {b1 b2 : BitVec 64} {n1 n2 : Nat} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (h1 : InK S inp outs labs m0 k1 b1 n1) (h2 : InK S inp outs labs m0 k2 b2 n2) : Apart b1 n1 b2 n2 := by
  by_contra hc
  obtain ⟨a, ⟨ha1, ha2⟩, ha3, ha4⟩ := common_of_not_apart hn1 hn2 hc
  obtain ⟨i, hi, rfl⟩ := byte_of ha1 ha2
  obtain ⟨i2, hi2, e2⟩ := byte_of ha3 ha4
  exact kb_disj h hL hS hk (h1.2.2 i hi) (by rw [e2]; exact h2.2.2 i2 hi2)

/-- **A byte is outer memory exactly in the regions of an outer kind.** -/
theorem kb_out (h : TaskPre S inp P outs m0) (hL : LabsOk S outs m0 labs) (hS : 48 ≤ S) {k : Kd}
    {a : BitVec 64} (hb : KB S inp outs labs m0 k a) : Out S m0 a ↔ k.outer = true := by
  rw [TaskPre.Out_iff h hS]
  cases k with
  | stk lo hi => simp only [KB] at hb; simp only [Kd.outer, iff_true]; omega
  | frm => simp only [KB] at hb; simp only [Kd.outer]; constructor <;> intro h' <;> first | omega | cases h'
  | rd =>
    simp only [Kd.outer, Bool.false_eq_true, iff_false]
    intro ho
    exact kb_disj h hL hS (k1 := .rd) (k2 := .stk 48 S) rfl hb ⟨le_rfl, ho.1, ho.1, ho.2⟩
  | out j =>
    simp only [Kd.outer, Bool.false_eq_true, iff_false]
    intro ho
    exact kb_disj h hL hS (k1 := .out j) (k2 := .stk 48 S) rfl hb ⟨le_rfl, ho.1, ho.1, ho.2⟩

/-- **A cut's regions from `p` on are new**, given each region's kind. -/
theorem fresh_by (h : TaskPre S inp P outs m0) (hL : LabsOk S outs m0 labs) (hS : 48 ≤ S) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {d : MachineData} (hk : Kept m0.dmem d.dmem) (ks : List Kd)
    (hok : kindsOk B ks p = true)
    (hreg : ∀ r b len, p ≤ r → (B.regions g')[r]? = some (b, len) →
      InK S inp outs labs m0 (ks.getD r .frm) b len ∧ 0 < len)
    (hold : ∀ r b len, r < p → (B.regions g')[r]? = some (b, len) →
      InK S inp outs labs m0 (ks.getD r .frm) b len ∧ 0 < len) :
    Fresh2 m0 d (Out S m0) B g' p := by
  unfold kindsOk at hok
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hlen, hall'⟩ := hok
  have hall : ∀ r < ks.length, r < p ∨ ((∀ r2 < ks.length, r2 = r ∨ (r ∈ B.ro ∧ r2 ∈ B.ro) ∨
      (ks.getD r .frm).apart (ks.getD r2 .frm) = true) ∧
      (B.born.contains r = (ks.getD r .frm).outer)) := fun r hr => by
    have := hall' r (List.mem_range.mpr hr)
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
    refine this.imp id fun ⟨h1, h2⟩ => ⟨fun r2 hr2 => ?_, h2⟩
    have := h1 r2 (List.mem_range.mpr hr2)
    rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.contains_eq_mem,
      List.contains_eq_mem, decide_eq_true_eq, decide_eq_true_eq] at this
    exact or_assoc.mp this
  have hlt : ∀ {r b len}, (B.regions g')[r]? = some (b, len) → r < ks.length := fun {r b len} hb => by
    rw [hlen]; rw [Cut.regions_get] at hb
    by_contra h'; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  have hany : ∀ r b len, (B.regions g')[r]? = some (b, len) →
      InK S inp outs labs m0 (ks.getD r .frm) b len ∧ 0 < len := fun r b len hb =>
    (Nat.lt_or_ge r p).elim (fun hr => hold r b len hr hb) (fun hr => hreg r b len hr hb)
  intro r hr b len hb
  obtain ⟨hin, hpos⟩ := hreg r b len hr hb
  obtain ⟨hpair, hborn⟩ := (hall r (hlt hb)).resolve_left (by omega)
  refine ⟨fun i hi => hk _ (hin.2.1 i hi), hin.1, fun r2 b2 n2 hne hb2 hro => ?_, fun hnb i hi => ?_,
    fun hb' i hi => ?_⟩
  · obtain ⟨hin2, hpos2⟩ := hany r2 b2 n2 hb2
    rcases hpair r2 (hlt hb2) with h' | ⟨h1, h2⟩ | h'
    · exact absurd h' hne
    · rcases hro with h' | h'
      · exact absurd h1 h'
      · exact absurd h2 h'
    · exact kd_apart h hL hS h' hpos hpos2 hin hin2
  · rw [kb_out h hL hS (hin.2.2 i hi)]
    intro h'
    apply hnb
    rw [h', List.contains_eq_mem, decide_eq_true_eq] at hborn
    exact hborn
  · left
    rw [kb_out h hL hS (hin.2.2 i hi), ← hborn, List.contains_eq_mem, decide_eq_true_eq]
    exact hb'

/-! ## Ranges of each kind -/

/-- A range of the frame. -/
theorem inK_frm (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {b : BitVec 64} {len : Nat}
    (h1 : (rspOf m0).toNat - 48 ≤ b.toNat) (h2 : b.toNat + len ≤ (rspOf m0).toNat + 8) :
    InK S inp outs labs m0 .frm b len := by
  have hst := TaskPre.stack h
  have hS0 := TaskPre.rsp_sub_toNat h (le_refl S)
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi => ?_⟩
  · have e : b + BitVec.ofNat 64 i = rspOf m0 - BitVec.ofNat 64 S +
        BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [hS0]; omega), hS0]
      omega
    rw [e]
    exact h.2.1.2.2 _ (by omega)
  · simp only [KB]; rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- A range of the band `[lo, hi)` below RSP. -/
theorem inK_stk (h : TaskPre S inp P outs m0) (hS : 48 ≤ S) {lo hi : Nat} (hlo : 48 ≤ lo) {b : BitVec 64}
    {len : Nat} (h0 : (rspOf m0).toNat - S ≤ b.toNat) (h1 : (rspOf m0).toNat - hi ≤ b.toNat)
    (h2 : b.toNat + len ≤ (rspOf m0).toNat - lo) : InK S inp outs labs m0 (.stk lo hi) b len := by
  have hst := TaskPre.stack h
  obtain ⟨hm, hnw, -⟩ := TaskPre.stack_part h hS (d := m0.dmem) (n := len) (fun _ x => x) h0 (by omega)
  refine ⟨hnw, hm, fun i hi => ?_⟩
  simp only [KB]; rw [toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)]; omega

omit [Host] in
/-- A range of the bytes the task reads. -/
theorem inK_inp {b : BitVec 64} {len : Nat} (hnw : NoWrap b len) (hm : Mapped m0.dmem b len)
    (hw : Within inp b len) : InK S inp outs labs m0 .rd b len :=
  ⟨hnw, hm, fun i hi => .inl (hw i hi)⟩

omit [Host] in
/-- A range of a label region. -/
theorem inK_lab (hL : LabsOk S outs m0 labs) {x : BitVec 64 × Nat} (hx : x ∈ labs) {b : BitVec 64}
    {len : Nat} (h1 : x.1.toNat ≤ b.toNat) (h2 : b.toNat + len ≤ x.1.toNat + x.2) :
    InK S inp outs labs m0 .rd b len := by
  obtain ⟨hnw, hm, -⟩ := hL x hx
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi => .inr ⟨x, hx, ?_⟩⟩
  · have := hm (b.toNat - x.1.toNat + i) (by omega)
    rwa [show x.1 + BitVec.ofNat 64 (b.toNat - x.1.toNat + i) = b + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
  · rw [toNat_add_ofNat _ _ (by omega)]; omega

/-- A range of the region `j` the task writes. -/
theorem inK_out (h : TaskPre S inp P outs m0) {j : Nat} {q : BitVec 64 × Nat} (hq : outs[j]? = some q)
    {b : BitVec 64} {len : Nat} (h1 : q.1.toNat ≤ b.toNat) (h2 : b.toNat + len ≤ q.1.toNat + q.2) :
    InK S inp outs labs m0 (.out j) b len := by
  obtain ⟨hm, hnw, -⟩ := h.2.2.2.2.2.2.1 q (List.mem_of_getElem? hq)
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; omega, fun i hi => ?_, fun i hi => ⟨q, hq, ?_⟩⟩
  · have := hm (b.toNat - q.1.toNat + i) (by omega)
    rwa [show q.1 + BitVec.ofNat 64 (b.toNat - q.1.toNat + i) = b + BitVec.ofNat 64 i from
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)] at this
  · rw [toNat_add_ofNat _ _ (by omega)]; omega

end

end ProverAsm.Bus.X64.Products.Closure
