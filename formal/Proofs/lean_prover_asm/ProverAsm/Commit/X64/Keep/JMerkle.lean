module

public import ProverAsm.Commit.X64.Keep.JInst
public import ProverAsm.Contract.Commit.MerklePre
public import ProverAsm.Runtime.MerkleInst.Foot

/-!
# `commit_keeping`'s windows: the Merkle sink's job against `J`

The bridge's obligations on `J` (`JInst … pin`) for the Merkle sink's job (`merkleJob`), its effect the claims'
(`merkleEff`) with the model's flags placed in the window's buffer `pin.buf`, its `Same` the renaming of the
flags' block (`MerkleSame`) over the memory the allocator hands out, `Arena`, and no thread-local memory.

- `sinkFoot`: what the sink's calls change (`SinkFoot`). A call writes the builder's header words (its slot),
  the flags at `pin.buf` (`Arena`), the builder's nodes and counters, and the flags' block of its result
  (`MerkleInst.eff_foot`); that block is the one before the call or the one at `pin.buf`
  (`MerkleInst.eff_flagsBlk_cases`), and before the first call it is the builder's flags' region (`flagsBlk_region`).
  The builder's regions are blocks the sink may take (`NewB`), `Arena` is the buffer's or one (`hA`), and
  `MerkleSame` differs only on `Arena` and the flags' pointer.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- The `n` bytes at `a + o` are among the `m` bytes at `a` when `o + n ≤ m`. -/
theorem inRange_of_add {a q : BitVec 64} {o n m : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (hm : o + n ≤ m)
    (hm64 : m < 2 ^ 64) : InRange a m q := by
  simp only [InRange] at h ⊢
  have := a.isLt; have := q.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

omit [Kraken.Labels] in
/-- The header words a claim writes are bytes of the builder's slot. -/
theorem hdrW_slot {p q : BitVec 64} (h : MerkleInst.HdrW p q) : InRange p 328 q := by
  rcases h with h | h
  · exact inRange_of_add (o := mbFlagsPtr) h (by decide) (by decide)
  · exact inRange_of_add (o := mbFlagsLen) h (by decide) (by decide)

omit [Kraken.Labels] in
/-- **The flags' block of memory holding the builder** is its flags' region: none before the `Once` is
complete. -/
theorem flagsBlk_region {d : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat}
    {st : Builder} {fp : Option (BitVec 64 × Nat)} (hB : BuilderAt d p lanes st np up ups fp) {q : BitVec 64}
    (h : MerkleInst.FlagsBlk p d q) : ∃ r ∈ (builderRegions p np up ups fp st).tail, InRange r.1 r.2 q := by
  obtain ⟨ho, hq⟩ := h
  have hm := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases fp with
  | none =>
    have hw : wordOf d (p + BitVec.ofNat 64 mbOnce) 4 = 3 := hm.2
    exact absurd (hw.symm.trans ho) (by decide)
  | some f =>
    obtain ⟨f, n⟩ := f
    obtain ⟨-, u0, u8, -⟩ := hm
    have hp : flagsPtr p d = f := by
      unfold flagsPtr
      rw [show p + BitVec.ofNat 64 mbFlagsPtr = off p 288 from rfl, wordOf_of_usizeAt u0]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt f.isLt)
    have hn : flagsLen p d = n := wordOf_of_usizeAt u8
    rw [hp, hn] at hq
    exact ⟨(f, n), by simp [builderRegions], hq⟩

omit [Kraken.Labels] in
/-- A run of the sink's calls keeps memory the same outside `P` and keeps `G`, when each call does. -/
theorem sinkRun_foot {eff : Nat → List K → DataMem → DataMem} {N start numNtts k : Nat} {lane : Nat → Array K}
    {P : BitVec 64 → Prop} {G : DataMem → Prop}
    (hstep : ∀ f xs d, G d → SameOutside d (eff f xs d) P ∧ G (eff f xs d)) :
    ∀ bs d, G d → SameOutside d (sinkRun eff N start numNtts k lane bs d) P ∧
      G (sinkRun eff N start numNtts k lane bs d)
  | [], _, hg => ⟨fun _ _ ↦ rfl, hg⟩
  | b :: bs, d, hg => by
    obtain ⟨h1, hg1⟩ := hstep b (blockRows N start numNtts k lane b) d hg
    obtain ⟨h2, hg2⟩ := sinkRun_foot hstep bs _ hg1
    exact ⟨fun q hq ↦ (h2 q hq).trans (h1 q hq), hg2⟩

variable {σ0 : RtState} {T : Nat} {sc : Scratches} {lanes : Nat} {m0 : MachineData}
  {Model : JModel} {pin : JPins}

/-- **What the Merkle sink's calls change** (`SinkFoot`), for `J` at the blocks `pin` and the Merkle sink's job
at the builder's slot `1344(%rsp)`, its nodes at `base` and counters at `uptr` laid out apart (`Layout`, no
thread-local memory), the model's flags placed at the window's buffer `pin.buf` inside `Arena` (`hfa`), `Arena`
of the memory the runtime could change at the start and off the table's blocks (`hA`), and the builder's nodes
and counters inside its regions in every state the model's part allows (`hIB`). -/
theorem sinkFoot {msg : List K} {cx : Ctx} {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena : BitVec 64 → Prop}
    {Free : BitVec 64 → Prop} {Pre : Nat → List K → DataMem → Prop}
    (hL : MerkleInst.Layout (frameAt m0 1344) base uptr N cut Arena Free)
    (hFree : ∀ q, Free q → ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hfa : ∀ i < cx.G0, Arena (pin.buf + BitVec.ofNat 64 i))
    (hA : ∀ q, Arena q → RtMem σ0 T sc.lines m0.dmem q ∧ ¬ InRegions (tableBlocks m0 pin.ev pin.tb) q)
    (hIB : ∀ i st done d fp, Model i st fp done d → BuilderAt d (frameAt m0 1344) lanes st pin.np pin.up pin.ups fp →
      ∀ q, InBuilder base uptr N cut q →
        ∃ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st).tail, InRange r.1 r.2 q) :
    SinkFoot σ0 T sc m0 msg
      (merkleJob (frameAt m0 1344) base units uptr N cut lh tabs Arena Free
        (merkleEff cx (frameAt m0 1344) base uptr N cut Arena pin.buf) Pre)
      (JInst σ0 T sc lanes m0 Model pin) := by
  rintro b w buf ev tb σ lines d bs dd - - - ⟨hos, hnwo, ⟨hla, -, -, -⟩, st, fp, done, hB, -, hO, hMd⟩ - hsame
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  have hbuf : buf = pin.buf := congrArg Prod.fst (List.cons.inj hos').1
  have htab : tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb := (List.cons.inj hos').2
  subst hbuf
  -- the bytes the sink may change
  let P : BitVec 64 → Prop := fun q ↦ InRange (frameAt m0 1344) 328 q ∨ σ.own q ∨ (d.dmem.get? q).isNone ∨
    NewB σ0 σ T sc.lines m0 (otherBlocks m0 (pin.buf, 8 * winWords m0 b) ev tb) q ∨
    InRange pin.buf (8 * winWords m0 b) q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q
  have hreg : ∀ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st).tail, ∀ q,
      InRange r.1 r.2 q → P q := fun r hr q hq ↦ by
    have h0 := pos_of_inRange hq
    obtain ⟨hrl, hnew, hrm, -, hap⟩ := hO.2 r hr h0
    refine .inr (.inr (.inr (.inl ?_)))
    rcases hnew with hn | -
    · exact .inr ⟨r, hrl, hn, not_mem_of_apart h0 hap, hq⟩
    · exact .inl ⟨hrm q hq, fun ⟨o, ho, hqo⟩ ↦ ProverAsm.Contract.Commit.Merkle.not_inRange_both
        (hap o ho (pos_of_inRange hqo)) (hla.2.2 r hrl).2.1 (hnwo o ho (pos_of_inRange hqo)) hq hqo⟩
  have harena : ∀ q, Arena q → P q := fun q ha ↦ by
    by_cases hb : InRange pin.buf (8 * winWords m0 b) q
    · exact .inr (.inr (.inr (.inr (.inl hb))))
    · refine .inr (.inr (.inr (.inl (.inl ⟨(hA q ha).1, fun ⟨o, ho, hqo⟩ ↦ ?_⟩))))
      rcases List.mem_cons.mp ho with rfl | ho
      · exact hb hqo
      · rw [htab] at ho; exact (hA q ha).2 ⟨o, ho, hqo⟩
  have hhdr : ∀ q, MerkleInst.HdrW (frameAt m0 1344) q → P q := fun q h ↦ .inl (hdrW_slot h)
  -- each call: off `P` it keeps memory, and its flags' block stays in `P`
  let G : DataMem → Prop := fun e ↦ ∀ q, MerkleInst.FlagsBlk (frameAt m0 1344) e q → P q
  have hstep : ∀ f xs e, G e →
      SameOutside e (merkleEff cx (frameAt m0 1344) base uptr N cut Arena pin.buf f xs e) P ∧
        G (merkleEff cx (frameAt m0 1344) base uptr N cut Arena pin.buf f xs e) := fun f xs e hg ↦ by
    have hc : ∀ q, MerkleInst.FlagsBlk (frameAt m0 1344)
        (merkleEff cx (frameAt m0 1344) base uptr N cut Arena pin.buf f xs e) q → P q := fun q h ↦
      (MerkleInst.eff_flagsBlk_cases hL hfa 0 (blockClaim (f / 2 ^ cx.sh.b)) e h).elim (hg q) fun ⟨i, hi, he⟩ ↦ he ▸ harena _ (hfa i hi)
    refine ⟨fun q hq ↦ MerkleInst.eff_foot hL hfa 0 (blockClaim (f / 2 ^ cx.sh.b)) e q fun h ↦ hq ?_, hc⟩
    rcases h with h | ⟨i, hi, rfl⟩ | h | h
    · exact hhdr q h
    · exact harena _ (hfa i hi)
    · obtain ⟨r, hr, hrq⟩ := hIB _ st done d.dmem fp hMd hB q h
      exact hreg r hr q hrq
    · exact hc q h
  obtain ⟨hrun, -⟩ := sinkRun_foot (N := codeLogOf m0) (start := proveCommitLoc.rate m0) (numNtts := rwOf m0)
    (k := (keepArgs m0 msg b w pin.buf).blockLog T) (lane := (keepArgs m0 msg b w pin.buf).lane) hstep bs d.dmem
    fun q h ↦ let ⟨r, hr, hrq⟩ := flagsBlk_region hB h; hreg r hr q hrq
  intro q hq
  rw [← hrun q hq]
  have hs : MerkleSame (frameAt m0 1344) Arena Free dd _ := hsame
  exact hs.outside q (fun ha ↦ hq (harena q ha)) (fun hf ↦ hq (.inr (.inr (.inr (.inr (.inr (hFree q hf)))))))
    fun hp ↦ hq (hhdr q (.inl hp))

#guard_axioms sinkFoot

end

end

end ProverAsm.Commit.X64.Keep
