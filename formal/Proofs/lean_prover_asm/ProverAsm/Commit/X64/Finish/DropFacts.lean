module

public import ProverAsm.Commit.X64.Finish.Kit

/-!
# `drop_in_place::<Progress>`: its contract and the facts its cuts carry

`DropSpec`: from a `Progress` at RDI whose flags are initialized (the `Once` word `0`), the function
gives back to the runtime the flags' buffer, each level's counters and the outer box of the
counters (`dropBlocks`), each a live block when not empty; memory changes only there, in the
runtime's memory and on the stack. It is `MerkleBuilder::finish`'s tail callee, a contract of this
package, proved here.

The proof's outer memory is `OutF` with `X` the blocks freed before the tail call (`innerBlocks`); the
runtime's live blocks along it (`LiveIn`) are the entry's but those freed so far.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64


set_option Elab.async false

@[expose] public section

/-! ## The contract -/

/-- `drop_in_place::<Progress>`. -/
def dropLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkle8ProgressEBF_"

/-- Each level's counters: level `j`'s box at `ups[j]`, `cnt j` counters of 8 bytes. -/
def levelBlocks (ups : List (BitVec 64)) (cnt : Nat → Nat) : List (BitVec 64 × Nat) :=
  (List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * cnt j)

/-- The blocks freed before the tail call: the levels' counters, the flags' buffer. -/
def innerBlocks (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) :
    List (BitVec 64 × Nat) :=
  levelBlocks ups cnt ++ [(fp, n)]

/-- Every block the function frees: the counters' outer box, then `innerBlocks`. -/
def dropBlocks (up : BitVec 64) (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) :
    List (BitVec 64 × Nat) :=
  (up, 16 * ups.length) :: innerBlocks ups cnt fp n

/-- The entry state: the runtime at `σ`, the direction flag clear; at RDI a `Progress` whose counters'
outer box at `up` holds `ups.length` entries, level `j`'s box `ups[j]` of `cnt j` counters, whose
flags' buffer `fp` of `n` bytes is initialized (its `Once` word `0`); each block not empty a live
block of data memory; the `Progress` and the blocks apart, off the stack, none of the runtime's and
apart from its GOT slots (`Regions`), `free`'s among them. -/
def DropPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (up : BitVec 64)
    (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) (m : MachineData) : Prop :=
  let q := reg m .rdi
  let rs := (q, 36) :: dropBlocks up ups cnt fp n
  RtPre rt S σ m ∧ m.df = false ∧
    UsizeAt m.dmem q up.toNat ∧ UsizeAt m.dmem (off q 8) ups.length ∧
    UsizeAt m.dmem (off q 16) fp.toNat ∧ UsizeAt m.dmem (off q 24) n ∧ WordAt m.dmem (off q 32) 4 0 ∧
    (∀ j < ups.length, UsizeAt m.dmem (off up (16 * j)) (ups.getD j 0).toNat ∧
      UsizeAt m.dmem (off up (16 * j + 8)) (cnt j)) ∧
    (∀ b ∈ dropBlocks up ups cnt fp n, 0 < b.2 → b ∈ σ.live ∧ Mapped m.dmem b.1 b.2) ∧
    Regions σ m S rs

/-- The return: the runtime took the blocks back, memory changed only in them, its memory and the
stack; the live blocks are the entry's, and each of those apart from the blocks not empty is still live. -/
def DropPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (up : BitVec 64) (ups : List (BitVec 64))
    (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) (m m' : MachineData) : Prop :=
  ∃ σ', RtPostFree rt S σ σ' (InRegions (dropBlocks up ups cnt fp n)) m m' ∧ m'.df = false ∧
    (∀ b ∈ σ'.live, b ∈ σ.live) ∧
    ∀ b ∈ σ.live, 0 < b.2 → (∀ f ∈ dropBlocks up ups cnt fp n, 0 < f.2 → Apart b.1 b.2 f.1 f.2) →
      b ∈ σ'.live

/-- **`drop_in_place::<Progress>`'s contract.** -/
def DropSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ up ups cnt fp n, Spec (Kraken.label! dropLabel) (DropPre rt S σ up ups cnt fp n)
    (DropPost rt S σ up ups cnt fp n)

/-! ## The live blocks along the function -/

/-- The live blocks at `σ`: the entry's, and each of the entry's apart from the blocks `F` freed so
far, those not empty; and the same threads. -/
def LiveIn (σ0 σ : RtState) (F : List (BitVec 64 × Nat)) : Prop :=
  (∀ b ∈ σ.live, b ∈ σ0.live) ∧
    (∀ b ∈ σ0.live, 0 < b.2 → (∀ f ∈ F, 0 < f.2 → Apart b.1 b.2 f.1 f.2) → b ∈ σ.live) ∧ SameThreads σ0 σ

theorem LiveIn.nil (σ0 : RtState) : LiveIn σ0 σ0 [] := ⟨fun _ h => h, fun _ h _ _ => h, rfl, rfl⟩

/-- `free` of the block `f`, apart from nothing live but itself: one more block freed. -/
theorem LiveIn.erase {σ0 σ σ' : RtState} {F : List (BitVec 64 × Nat)} (h : LiveIn σ0 σ F)
    {f : BitVec 64 × Nat} (hf : 0 < f.2) (hl : σ'.live = σ.live.erase f) (ht : SameThreads σ σ') : LiveIn σ0 σ' (F ++ [f]) := by
  refine ⟨fun b hb => h.1 b (hl ▸ hb |> List.mem_of_mem_erase), fun b hb hb2 hap => ?_, SameThreads.trans h.2.2 ht⟩
  rw [hl]
  refine (List.mem_erase_of_ne fun he => ?_).mpr
    (h.2.1 b hb hb2 fun x hx => hap x (List.mem_append_left _ hx))
  subst he
  have := hap b (List.mem_append_right _ (List.mem_singleton_self _)) hb2
  unfold Apart at this
  omega

/-- Freeing nothing. -/
theorem LiveIn.same {σ0 σ σ' : RtState} {F : List (BitVec 64 × Nat)} (h : LiveIn σ0 σ F)
    (hl : σ'.live = σ.live) (ht : SameThreads σ σ') (f : BitVec 64 × Nat) : LiveIn σ0 σ' (F ++ [f]) :=
  ⟨fun b hb => h.1 b (hl ▸ hb), fun b hb hb2 hap => hl ▸
    h.2.1 b hb hb2 fun x hx => hap x (List.mem_append_left _ hx), SameThreads.trans h.2.2 ht⟩

/-- A block of `F`'s complement that the entry had live is live. -/
theorem LiveIn.mem {σ0 σ : RtState} {F : List (BitVec 64 × Nat)} (h : LiveIn σ0 σ F)
    {b : BitVec 64 × Nat} (hb : b ∈ σ0.live) (hb2 : 0 < b.2)
    (hap : ∀ f ∈ F, 0 < f.2 → Apart b.1 b.2 f.1 f.2) :
    b ∈ σ.live :=
  h.2.1 b hb hb2 hap

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {up fp : BitVec 64} {ups : List (BitVec 64)}
  {cnt : Nat → Nat} {n : Nat} {m0 : MachineData}

/-- What the function gives back before its tail call, as bytes. -/
abbrev Xd (ups : List (BitVec 64)) (cnt : Nat → Nat) (fp : BitVec 64) (n : Nat) : BitVec 64 → Prop :=
  InRegions (innerBlocks ups cnt fp n)

/-- The regions of the entry state. -/
abbrev dRs (m0 : MachineData) (up : BitVec 64) (ups : List (BitVec 64)) (cnt : Nat → Nat)
    (fp : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 36) :: dropBlocks up ups cnt fp n

theorem dpre_rt (hpre : DropPre rt S σ0 up ups cnt fp n m0) : RtPre rt S σ0 m0 := hpre.1

theorem dpre_regions (hpre : DropPre rt S σ0 up ups cnt fp n m0) :
    Regions σ0 m0 S (dRs m0 up ups cnt fp n) := hpre.2.2.2.2.2.2.2.2.2

/-- `free`'s GOT slot (`gotAt_of_regions`), apart from the entry's regions not empty. -/
theorem dpre_got (hpre : DropPre rt S σ0 up ups cnt fp n m0) :
    GotAt m0 S ((dRs m0 up ups cnt fp n).filter fun r => 0 < r.2) ["free"] ∧
      ∀ i < 8, ¬ σ0.own (off (gotAddr "free") i) :=
  let h := ProverAsm.Bus.X64.gotAt_of_regions (syms := ["free"]) (dpre_rt hpre) (dpre_regions hpre) (by simp [runtimeSyms])
  ⟨h.1, h.2 _ List.mem_cons_self⟩

theorem dpre_blocks (hpre : DropPre rt S σ0 up ups cnt fp n m0) :
    ∀ b ∈ dropBlocks up ups cnt fp n, 0 < b.2 → b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 :=
  hpre.2.2.2.2.2.2.2.2.1

omit [Host] in
/-- A byte in one of `rs` that do not wrap is in a range of one of them. -/
theorem inRegions_cases {rs : List (BitVec 64 × Nat)} {a : BitVec 64} (h : InRegions rs a)
    (hnw : ∀ r ∈ rs, NoWrap r.1 r.2) :
    ∃ r ∈ rs, r.1.toNat ≤ a.toNat ∧ a.toNat < r.1.toNat + r.2 := by
  obtain ⟨r, hr, ha⟩ := h
  exact ⟨r, hr, (inRange_iff (hnw r hr)).mp ha⟩

/-- Each region of the entry state is off the stack. -/
theorem dRs_off (hpre : DropPre rt S σ0 up ups cnt fp n m0) {r : BitVec 64 × Nat}
    (hr : r ∈ dRs m0 up ups cnt fp n) : OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬ σ0.own (off r.1 i) :=
  let h := (dpre_regions hpre).1 r hr
  ⟨h.1, h.2.1⟩

/-- What the function gives back before its tail call is off the stack. -/
theorem xd_off (hpre : DropPre rt S σ0 up ups cnt fp n m0) {a : BitVec 64}
    (h : Xd ups cnt fp n a) : ¬scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts (dpre_rt hpre)
  obtain ⟨r, hr, ha⟩ := h
  obtain ⟨⟨hnw, hap⟩, -⟩ := dRs_off hpre (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  intro hs
  unfold scratchRet at hs
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
  rw [inRange_iff hnw] at ha
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-- A byte of a region of the entry state apart from `innerBlocks` (the `Progress`, the outer box) is
the function's to read. -/
theorem dmine (hpre : DropPre rt S σ0 up ups cnt fp n m0) {r : BitVec 64 × Nat}
    (hr : r ∈ dRs m0 up ups cnt fp n) (hmap : Mapped m0.dmem r.1 r.2)
    (hap : ∀ x ∈ innerBlocks ups cnt fp n, Apart r.1 r.2 x.1 x.2) {i : Nat} (hi : i < r.2) :
    MineF σ0 S m0 (Xd ups cnt fp n) (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown⟩ := dRs_off hpre hr
  refine mineF_of_region (dpre_rt hpre) hmap hoff hown (fun j hj hx => ?_) hi
  obtain ⟨x, hx, hin⟩ := hx
  have := hap x hx
  have hnw := hoff.1
  obtain ⟨⟨hnwx, -⟩, -⟩ := dRs_off hpre (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  unfold NoWrap at hnw hnwx
  unfold Apart at this
  rw [inRange_iff hnwx, toNat_add_ofNat _ _ (by omega)] at hin
  omega

omit [Host] in
/-- A `usize`'s bytes are data memory. -/
theorem usize_mapped {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : Mapped d a 8 :=
  fun i hi => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]; rfl

omit [Host] in
/-- Bytes `[o, o + k)` from `a`, mapped, give bytes `o + i` of `a`. -/
theorem mapped_at {d : DataMem} {a : BitVec 64} {o k : Nat} (h : Mapped d (off a o) k) {i : Nat}
    (h1 : o ≤ i) (h2 : i < o + k) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have := h (i - o) (by omega)
  rwa [off, addr_add, show o + (i - o) = i by omega] at this

/-- The `Progress`'s first 36 bytes are data memory. -/
theorem dq_mapped (hpre : DropPre rt S σ0 up ups cnt fp n m0) : Mapped m0.dmem (reg m0 .rdi) 36 := by
  obtain ⟨-, -, h0, h8, h16, h24, h32, -⟩ := hpre
  intro i hi
  rw [show reg m0 .rdi = off (reg m0 .rdi) 0 by simp [off]] at h0
  by_cases a : i < 8
  · exact mapped_at (usize_mapped h0) (Nat.zero_le _) (by omega)
  by_cases b : i < 16
  · exact mapped_at (usize_mapped h8) (by omega) (by omega)
  by_cases c : i < 24
  · exact mapped_at (usize_mapped h16) (by omega) (by omega)
  by_cases e : i < 32
  · exact mapped_at (usize_mapped h24) (by omega) (by omega)
  · exact mapped_at h32.1 (by omega) (by omega)

/-- The `Progress`'s 36 bytes are the function's to read. -/
theorem dmine_q (hpre : DropPre rt S σ0 up ups cnt fp n m0) {i : Nat} (hi : i < 36) :
    MineF σ0 S m0 (Xd ups cnt fp n) (reg m0 .rdi + BitVec.ofNat 64 i) := by
  have hpw := (dpre_regions hpre).2
  simp only [List.pairwise_cons] at hpw
  exact dmine hpre (r := (reg m0 .rdi, 36)) List.mem_cons_self (dq_mapped hpre)
    (fun x hx => hpw.1 x (List.mem_cons_of_mem _ hx)) hi

/-- The counters' outer box is the function's to read. -/
theorem dmine_up (hpre : DropPre rt S σ0 up ups cnt fp n m0) {i : Nat} (hi : i < 16 * ups.length) :
    MineF σ0 S m0 (Xd ups cnt fp n) (up + BitVec.ofNat 64 i) := by
  have hpw := (dpre_regions hpre).2
  simp only [List.pairwise_cons, dropBlocks] at hpw
  exact dmine hpre (r := (up, 16 * ups.length)) (List.mem_cons_of_mem _ List.mem_cons_self)
    (dpre_blocks hpre _ List.mem_cons_self (by simp only; omega)).2 (fun x hx => hpw.2.1 x hx) hi

/-- `free`'s GOT slot is the function's to read. -/
theorem dmine_got (hpre : DropPre rt S σ0 up ups cnt fp n m0) {i : Nat} (hi : i < 8) :
    MineF σ0 S m0 (Xd ups cnt fp n) (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨hgot, hown⟩ := dpre_got hpre
  obtain ⟨-, hnw, hap, hareas⟩ := hgot.1 "free" List.mem_cons_self
  refine mineF_of_region (dpre_rt hpre) (GotAt.mapped hgot List.mem_cons_self) ⟨hnw, hap⟩ hown
    (fun j hj hx => ?_) hi
  obtain ⟨x, hx, hin⟩ := hx
  have := hareas x (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),
    decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hin)⟩)
  obtain ⟨⟨hnwx, -⟩, -⟩ := dRs_off hpre (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  unfold NoWrap at hnw hnwx
  unfold Apart at this
  rw [inRange_iff hnwx, toNat_add_ofNat _ _ (by omega)] at hin
  omega

end

end

end ProverAsm.Commit.X64.Finish
