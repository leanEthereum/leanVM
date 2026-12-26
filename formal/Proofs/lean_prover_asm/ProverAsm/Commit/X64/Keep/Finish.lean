module

public import ProverAsm.Commit.X64.Keep.Tail
import Elf.X64.Sym.Cfg.RtPost

/-!
# `commit_keeping`'s `finish` (`cC`, `cC2` to `cX`, `cX2`)

After the windows `J (2^b)` holds the Merkle builder at `1344(%rsp)`; `memcpy` copied it to `480` (`CopyAt`).
`finish` takes the copy and leaves the tree at `240`. The bridge's `JFinish` gives the builder's state: its
`BuilderAt` and `FlagsAt`, a tree `finish` returns whose nodes are the committed word's, and its blocks live,
handed out along the fragment (new since the start or an old scratch line), off the scratches' lines and none of
the other blocks.

At the call (`finish_call`) the builder is at `480` (`builderAt_copy`) and its regions with the tree's slot are
`FinishPre`'s `Regions` (`finish_regions`): the frame's slots are protected bytes, the builder's blocks the
memory the runtime could change at the start. After it the runtime is one call that dispatches from the start
(`DispatchRt.of_rtPostRel_lines` with the builder's blocks and the live blocks of no byte freed, `trans_live`, then
`dispatchRt_drop`), and the tree's nodes are a block handed out after the dispatches (`FreshD`, from `finish`'s
`Handed`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **`J` after all `2^b` windows gives the builder `finish` takes**, the window's buffer `bb` of `2^b` windows'
bytes: at `1344(%rsp)` in a state `st` with the
batch width `lanes`, its flags some blocks done; `finish` returns a tree of `2^N` leaves cut at `cutOf N` whose
nodes are those of the committed word's tree; its regions but itself pairwise apart, and each of them with a byte
live, not live at the start or one of the start's scratch lines, of the memory the runtime could change at the
start, off the scratches' lines `lines`, and none of the other blocks. -/
def JFinish (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData) (msg : List K)
    (J : JRel) : Prop :=
  ∀ (bb : BitVec 64 × Nat) ev tb b σ lines (d : MachineData), b ≤ 1 → bb.2 = 8 * winWords m0 b →
    J (otherBlocks m0 bb ev tb) (2 ^ b) σ lines d →
    ∃ st np up ups fp done t, BuilderAt d.dmem (frameAt m0 1344) lanes st np up ups fp ∧
      FlagsAt d.dmem st fp done ∧ st.finish = some t ∧ t.numLeaves = 2 ^ codeLogOf m0 ∧
      t.cut = cutOf (codeLogOf m0) ∧
      (∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
        t.node j i = treeNode (codeLogOf m0)
          (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i) ∧
      (builderRegions (frameAt m0 1344) np up ups fp st).tail.Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) ∧
      ∀ r ∈ (builderRegions (frameAt m0 1344) np up ups fp st).tail, 0 < r.2 → r ∈ σ.live ∧
        (r ∉ σ0.live ∨ r ∈ sc.blocks T) ∧ (∀ p, InRange r.1 r.2 p → RtMem σ0 T sc.lines m0.dmem p) ∧
        OffLines T lines r ∧ r ∉ otherBlocks m0 bb ev tb

/-- **The workers' `SCRATCH` cells are apart from their lines** at the start. -/
def CellsApart (T : Nat) (sc : Scratches) : Prop :=
  ∀ i < T, ∀ j < T, ∀ p, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p →
    ¬ InRange (lineBlock (sc.lines j)).1 (lineBlock (sc.lines j)).2 p

/-- `TlsScratch` puts a worker's cell apart from its own lines and from the other workers' scratches. -/
theorem cellsApart {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem}
    (h : TlsScratch σ T sc.tbs sc.off sc.lines d) : CellsApart T sc := fun i hi j hj p hc hl => by
  by_cases hij : i = j
  · subst hij
    exact ((h i hi).2.2.2.1 p hc).2 hl
  · exact (h i hi).2.2.1 j hj hij p (.inl hc) (.inr hl)

/-- **The tree `finish` left at `240`**, its nodes' buffer ghost 57 and their count ghost 58: a model tree of
`2^N` leaves cut at `cutOf N` whose nodes are the committed word's, its nodes in a block handed out after the
dispatches since the start (`FreshD`). -/
def TreeK (S : Nat) (σ0 σ : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t, CutTreeModelAt d.dmem (frameAt m0 240) (g 57) t ∧ t.numLeaves = 2 ^ codeLogOf m0 ∧
    t.cut = cutOf (codeLogOf m0) ∧
    (∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
      t.node j i = treeNode (codeLogOf m0)
        (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i) ∧
    g 58 = BitVec.ofNat 64 (cutTreeNodes t).length ∧
    ∃ n, 32 * (cutTreeNodes t).length ≤ n ∧ FreshD S σ0 σ T sc.lines m0 d (g 57) n

/-- **The facts after `finish`**: `PE`'s ghosts, plan, runtime and table, the tree at `240` (`TreeK`), and `X` for
the plan's defer flag and deep layers. -/
def PX (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K)
    (X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  GhostN m0 g ∧ FlagOk T m0 g ∧ g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat) ∧
    ∃ deferred deep maxG, PlanG m0 (g 38).toNat g deferred deep maxG ∧
      ∃ σ lines ev tb, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d ∧
        NttL σ0 m0 σ T lines (g 42, 8 * winWords m0 (g 38).toNat) ev tb d ∧
        TreeK S σ0 σ T sc m0 msg g d ∧ X deferred deep σ lines d

/-- `PC`'s codeword: the plan in one window, the tag (ghost 50), all rows in the buffer, the buffer. -/
def XC (σ0 : RtState) (T : Nat) (m0 : MachineData) (msg : List K) (g : Nat → BitVec 64) (deferred : Bool)
    (deep : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  (g 38).toNat = 0 ∧ g 50 = BitVec.ofNat 64 (if deferred = true then 1 else 0) ∧
    RowsAt m0 msg (g 42) deferred deep d.dmem ∧ FreshK σ0 σ m0 (g 42, 8 * winWords m0 (g 38).toNat) d ∧
    OffLines T lines (g 42, 8 * winWords m0 (g 38).toNat) ∧ ((g 42).toNat % 8 = 0 ∧ g 42 ≠ 0#64)

/-- **After `finish`, the codeword keeping the buffer** (`cX`): `PX` with `PC`'s codeword. -/
def PXC (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PX rt S σ0 T pool wp cell sc m0 msg (XC σ0 T m0 msg g) g d

/-- **After `finish`, the plan keeping nothing** (`cX2`). -/
def PX2 (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (m0 : MachineData) (msg : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PX rt S σ0 T pool wp cell sc m0 msg (fun _ _ _ _ _ => True) g d

/-- What `finish`'s call from `d` may write but the tree's slot: no GOT slot's byte, and the runtime's memory,
its stack, what was unmapped, or the builder's blocks `bs`. -/
def FinW (Sf : Nat) (σ : RtState) (d : MachineData) (bs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  ¬ GotB a ∧ (σ.own a ∨ scratch d Sf a ∨ (d.dmem.get? a).isNone ∨ InRegions bs a)

end

/-! ## The builder's copy -/

section

/-- `d` holds at `p'` the builder's bytes it holds at `p`. -/
def Copied (d : DataMem) (p p' : BitVec 64) : Prop :=
  ∀ i < builderBytes, d.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)

variable {d : DataMem} {p p' : BitVec 64}

theorem Copied.bytes (hc : Copied d p p') {o : Nat} {bs : List UInt8} (hl : o + bs.length ≤ builderBytes)
    (hb : BytesAt d (off p o) bs) : BytesAt d (off p' o) bs := fun i hi => by
  show d.get? (p' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = _
  rw [addr_add, hc _ (by omega), ← addr_add]
  exact hb i hi

theorem Copied.usize (hc : Copied d p p') {o n : Nat} (hl : o + 8 ≤ builderBytes) (h : UsizeAt d (off p o) n) :
    UsizeAt d (off p' o) n :=
  ⟨h.1, Copied.bytes hc hl h.2⟩

theorem Copied.vec (hc : Copied d p p') {o n : Nat} {q : BitVec 64} (hl : o + 24 ≤ builderBytes)
    (h : VecAt d (off p o) q n) : VecAt d (off p' o) q n := by
  obtain ⟨cap, h0, h8, h16, r⟩ := h
  have e : ∀ a : BitVec 64, ∀ j, off (off a o) j = off a (o + j) := fun a j => addr_add a o j
  refine ⟨cap, Copied.usize hc (by omega) h0, ?_, ?_, r⟩
  · rw [e] at h8 ⊢
    exact Copied.usize hc (by omega) h8
  · rw [e] at h16 ⊢
    exact Copied.usize hc (by omega) h16

theorem Copied.wordAt (hc : Copied d p p') {o n v : Nat} (hl : o + n ≤ builderBytes)
    (h : ProverAsm.Runtime.WordAt d (off p o) n v) : ProverAsm.Runtime.WordAt d (off p' o) n v := by
  have e : ∀ i < n, d.get? (off p' o + BitVec.ofNat 64 i) = d.get? (off p o + BitVec.ofNat 64 i) := fun i hi => by
    show d.get? (p' + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [addr_add, addr_add, hc _ (by omega)]
  refine ⟨fun i hi => by rw [e i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi => by rw [e i (List.mem_range.mp hi)]

theorem Copied.usize0 (hc : Copied d p p') {n : Nat} (h : UsizeAt d p n) : UsizeAt d p' n :=
  ⟨h.1, fun i hi => by rw [hc i (Nat.lt_of_lt_of_le (show i < 8 from hi) (by decide))]; exact h.2 i hi⟩

theorem Copied.leaf (hc : Copied d p p') {h : LeafHasher} (hh : LeafHasherAt d p h) : LeafHasherAt d p' h := by
  obtain ⟨h8, hrest⟩ := hh
  refine ⟨Copied.usize hc (by decide) h8, ?_⟩
  split
  · rename_i hs
    rw [ite_eq_left hs] at hrest
    exact ⟨Copied.usize0 hc hrest.1, Copied.bytes hc
      (by rw [ProverAsm.Commit.X64.Absorb.length_stateBytes]; decide) hrest.2⟩
  · rename_i hs
    rw [ite_eq_right hs] at hrest
    exact ⟨Copied.usize0 hc hrest.1, Copied.usize hc (by decide) hrest.2.1,
      Copied.bytes hc (by rw [ProverAsm.Commit.X64.Absorb.length_stateBytes]; decide) hrest.2.2⟩

/-- **The builder at its copy**: the builder at `p` is at `p'` where `d` holds its bytes; its buffers are the same. -/
theorem builderAt_copy {lanes : Nat} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} (h : BuilderAt d p lanes st np up ups fp) (hc : Copied d p p') :
    BuilderAt d p' lanes st np up ups fp := by
  obtain ⟨hl, hN, hcut, hLH, hV, h248, h256, h264, h312, h320, hnw, hmap, hnodes, h272, h280, hlen, hups, hfp⟩ := h
  refine ⟨hl, hN, hcut, Copied.leaf hc hLH, Copied.vec hc (by decide) hV, Copied.usize hc (by decide) h248, Copied.usize hc (by decide) h256,
    Copied.usize hc (by decide) h264, Copied.usize hc (by decide) h312, Copied.usize hc (by decide) h320, hnw, hmap, hnodes,
    Copied.usize hc (by decide) h272, Copied.usize hc (by decide) h280, hlen, hups, ?_⟩
  cases fp with
  | none => exact Copied.wordAt hc (by decide) hfp
  | some x =>
    obtain ⟨hw, h288, h296, hm⟩ := hfp
    exact ⟨Copied.wordAt hc (by decide) hw, Copied.usize hc (by decide) h288, Copied.usize hc (by decide) h296, hm⟩

/-- A builder's regions: itself and the regions of its buffers, which do not depend on where it is. -/
theorem builderRegions_cons (p p' : BitVec 64) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (st : Builder) :
    builderRegions p np up ups fp st = (p, builderBytes) :: (builderRegions p' np up ups fp st).tail := by
  simp only [builderRegions, List.cons_append, List.tail_cons]

theorem none_of_some {α : Type} {o : Option α} (h1 : o.isNone) (h2 : o.isSome) : False := by
  cases o <;> simp_all

/-- **Every region of a builder but itself has a byte**: its nodes (at least one), its counters' boxes (a level at
least) and each level's (a unit at least), its flags (a block at least). -/
theorem builderRegions_pos {lanes : Nat} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} (h : BuilderAt d p lanes st np up ups fp)
    (hf : FlagsAt d st fp done) : ∀ r ∈ (builderRegions p np up ups fp st).tail, 0 < r.2 := by
  obtain ⟨-, ⟨k, hN, hk⟩, hc, -, -, -, -, -, -, -, -, -, -, -, -, hlen, -, -⟩ := h
  have hlog : Nat.log2 st.numLeaves = k := by rw [hN, Nat.log2_two_pow]
  rw [hlog] at hc hlen
  intro r hr
  change r ∈ (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) :: (up, 16 * ups.length) ::
    ((List.range ups.length).map fun j ↦ (ups.getD j 0, 8 * unitCount st j)) ++ fp.toList at hr
  simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range] at hr
  rcases hr with (rfl | rfl | ⟨j, hj, rfl⟩) | hfp
  · show 0 < 32 * ((2 * st.numLeaves) >>> st.cut - 1)
    have h2N : (2 * st.numLeaves) >>> st.cut = 2 ^ (k + 1 - st.cut) := by
      rw [hN, Nat.shiftRight_eq_div_pow, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ]; omega,
        Nat.pow_div (by omega) (by decide)]
    have : 2 ≤ 2 ^ (k + 1 - st.cut) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [h2N]
    omega
  · show 0 < 16 * ups.length
    omega
  · show 0 < 8 * unitCount st j
    have hw : 1 ≤ st.width j := by
      unfold Builder.width
      rw [hN, Nat.shiftRight_eq_div_pow, Nat.pow_div (by omega) (by decide)]
      exact Nat.one_le_two_pow
    unfold unitCount
    rw [show unitNodes = 1024 from rfl]
    omega
  · cases fp with
    | none => simp at hfp
    | some x =>
      obtain ⟨f, n⟩ := x
      simp only [Option.toList_some, List.mem_singleton] at hfp
      subst hfp
      obtain ⟨-, b, hnb, -⟩ := hf
      have := Nat.two_pow_pos k
      rw [← hN, ← hnb] at this
      show 0 < n
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · rw [h0, Nat.zero_mul] at this
        omega
      · exact h0

end

/-! ## The regions at `finish`'s call -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **A block of the memory the runtime could change at the start**, live after the dispatches since the start, at
a call from the frame's base: a region `Regions` takes. -/
theorem regItem_rtMem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSf : Sf + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {r : BitVec 64 × Nat} (hn : 0 < r.2) (hl : r ∈ σ.live)
    (hr : ∀ p, InRange r.1 r.2 p → RtMem σ0 T sc.lines m0.dmem p) : RegItem σ Sf d r := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hlt := (rspOf m0).isLt
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 8 - Sf := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have hnw := (hrt.1.2.1.2.2 r hl).2.1
  refine ⟨⟨hnw, Fragment.apart_of_disjoint hn (by omega) hnw (by unfold NoWrap; rw [hsub']; omega)
    fun p hp hs => (prot_ret h (Fragment.callee_scratchRet hstk hSf hd hs)).not_rtMem (hr p hp)⟩,
    fun i hi => hrt.1.2.1.1 r hl i hi, hrt.1.2.2.2.1 r hl⟩

/-- **`finish`'s regions**: the tree's slot at `240`, the builder's copy at `480` and its blocks `rs`, live, of the
memory the runtime could change at the start and pairwise apart. -/
theorem finish_regions (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSf : Sf + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {rs : List (BitVec 64 × Nat)} (hpw : rs.Pairwise fun r r' => Apart r.1 r.2 r'.1 r'.2)
    (hrs : ∀ r ∈ rs, 0 < r.2 ∧ r ∈ σ.live ∧ ∀ p, InRange r.1 r.2 p → RtMem σ0 T sc.lines m0.dmem p) :
    Regions σ d Sf ((frameAt m0 240, cutTreeBytes) :: (frameAt m0 480, builderBytes) :: rs) := by
  have r240 : RegP σ0 σ T sc m0 msg Sf d (frameAt m0 240, cutTreeBytes) :=
    regP_slot (o' := 240) (n' := 40) h hSf hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have r480 : RegP σ0 σ T sc m0 msg Sf d (frameAt m0 480, builderBytes) :=
    regP_slot (o' := 480) (n' := 328) h hSf hrt hd (by decide) (by decide) (by decide) (by decide) (by decide)
  have item : ∀ r ∈ rs, RegItem σ Sf d r := fun r hr =>
    regItem_rtMem h hSf hrt hd (hrs r hr).1 (hrs r hr).2.1 (hrs r hr).2.2
  have apartP : ∀ {s : BitVec 64 × Nat}, RegP σ0 σ T sc m0 msg Sf d s → ∀ r ∈ rs, Apart s.1 s.2 r.1 r.2 :=
    fun hs r hr => Fragment.apart_of_disjoint hs.2.1 (hrs r hr).1 hs.1.1.1 (item r hr).1.1 fun p h1 h2 =>
      (hs.2.2 p h1).1.not_rtMem ((hrs r hr).2.2 p h2)
  refine ⟨fun r hr => ?_, .cons (fun r hr => ?_) (.cons (apartP r480) hpw)⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact r240.1
    rcases List.mem_cons.mp hr with rfl | hr
    · exact r480.1
    · exact item r hr
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_slots (o := 240) (n := cutTreeBytes) (o' := 480) (n' := builderBytes) h (by decide) (by decide)
        (by decide) (by decide) (by decide)
    · exact apartP r240 r hr

end

/-! ## `finish`'s call -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {J : JRel}

/-- **The bytes the pool reads are none the runtime could change at the start**, after the dispatches since the
start, the workers' cells apart from their lines. -/
theorem rtMem_not_poolReads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off d.dmem q) (hr : RtMem σ0 T sc.lines m0.dmem q) : False := by
  rcases hr with ho | hu | ⟨i, hi, hl⟩
  · exact not_poolReads_of (lines := lines) h hS hrt.2.2.2.1 (.inl (.inl ho)) hq
  · exact not_poolReads_of (lines := lines) h hS hrt.2.2.2.1 (.inl (.inr hu)) hq
  · rcases hq with hq | ⟨j, hj, hc⟩
    · have hq0 : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
        rcases hq with h2 | h2
        · exact (hrt.2.2.2.1 q h2).imp .inl fun hr => let ⟨hT, hl⟩ := lateMem_record hr; lateMem_worker hT hl
        · exact .inl (.inr h2)
      exact (h.2.2.1.used hq0).2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ List.mem_cons_self⟩), hl⟩
    · exact cellsApart h.2.2.2.2.1.1.2.2.2.1 j hj i hi q hc hl

/-- **`finish`'s call** from a cut whose regions are `rsL` to `B`, `Sf + 8 ≤ S` bytes of stack for it, after the
windows: `J (2^b)` holds the builder at `1344`, copied to `480` (`CopyAt`). `finish` frees the builder's blocks;
after it the runtime is one call that dispatches from the start with no block freed, the table and the window's
buffer `bb` keep their bytes, and the tree is at `240` (`TreeK`). -/
theorem finish_call (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {Sf lanes : Nat}
    (hSf : Sf + 8 ≤ S) (hfin : FinishSpec rt Sf lanes)
    (hJX : JFinish σ0 T sc lanes m0 msg J) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s1 : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A P g st (relK σ0 T sc m0)) (hrs : A.rs = rsL)
    (hl : A.labels = labsL) (hBr : B.rs.length ≤ 4) (hBa : B.aliases = []) (hBb : B.bounds = [])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy s1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k s1 (.call finishLabel 3634)) (hi : B.i = 3634)
    (rdi : Sy.reg .rdi = some (.ptr 0 248)) (rsi : Sy.reg .rsi = some (.ptr 0 488))
    (rsp : Sy.reg .rsp = some (.ptr 0 0)) (hok : callOk2 [] [] resX A B 4 Sy [(0, 0, 8)] climX [] = true)
    (hcov : (A.dirty ++ [(0, 0, 8)] ++ climX).all (covered [] (exOf [] resX) A B) = true)
    (hdf : s1.data.df = false) {σ : RtState} {lines : Nat → BitVec 64 × Nat} {bb : BitVec 64 × Nat}
    {ev tb : BitVec 64} {b : Nat} (hb : b ≤ 1) (hbb : bb.2 = 8 * winWords m0 b)
    (hrt1 : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s1.data)
    (hnl : NttL σ0 m0 σ T lines bb ev tb s1.data) (hJ1 : J (otherBlocks m0 bb ev tb) (2 ^ b) σ lines s1.data)
    (hcopy : CopyAt m0 s1.data.dmem)
    (hP' : ∀ (st2 : MachineState) σ', DispatchRt rt σ0 σ' pool wp cell T sc [] lines m0 st2.data → NttL σ0 m0 σ' T
      lines bb ev tb st2.data →
      TreeK S σ0 σ' T sc m0 msg (gC [] [] resX (A.envAt k g st.data) st2.data) st2.data →
      (0 < bb.2 → FreshK σ0 σ m0 bb s1.data → FreshK σ0 σ' m0 bb st2.data ∧
        ∀ p, InRange bb.1 bb.2 p → st2.data.dmem.get? p = s1.data.dmem.get? p) →
      P' (gC [] [] resX (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) B P' g' s (relK σ0 T sc m0)) ∨ AtStop s) s1 := by
  have hS8 : 8 ≤ S := by omega
  have hpos : ∀ b ∈ σ0.live, 0 < b.2 := fun b hb => (h.2.2.2.1.2.2.1.2.2 b hb).2.2.2.2.1
  have hF := h.2.2.1
  have hRt := h.2.2.2.1
  have hla0 := (rtK_start h).2.1
  have hpos : ∀ b ∈ σ0.live, 0 < b.2 := fun b hb => (hRt.2.2.1.2.2 b hb).2.2.2.2.1
  have hrs0 : A.rs[0]? = some (17, 2888 + 8) := by rw [hrs]; rfl
  have h0 := Fragment.region0 hA hrs0 st.data
  have hrsp := rsp_frag hA hrs0 hm rsp
  have hrdi : reg s1.data .rdi = frameAt m0 240 := reg_frame hA hrs0 hm rdi rfl
  have hrsi : reg s1.data .rsi = frameAt m0 480 := reg_frame hA hrs0 hm rsi rfl
  have hk1 : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem s1.data.dmem :=
    hA.kept.off.trans_kept (hm.kept_ro hA.wf)
  obtain ⟨stB, np, up, ups, fp, done, t, hB1344, hfl, hft, htN, htc, htn, hpw, hbr⟩ :=
    hJX bb ev tb b σ lines s1.data hb hbb hJ1
  -- the builder's blocks: each has a byte, of the memory the runtime could change at the start
  have hpos' := builderRegions_pos hB1344 hfl
  have hbr' := fun r (hr : r ∈ (builderRegions (frameAt m0 1344) np up ups fp stB).tail) => hbr r hr (hpos' r hr)
  have rtmT : ∀ p, InRegions (builderRegions (frameAt m0 1344) np up ups fp stB).tail p →
      RtMem σ0 T sc.lines m0.dmem p := fun p ⟨r, hr, hp⟩ => (hbr' r hr).2.2.1 p hp
  have hframe : ∀ {o n : Nat}, o + n ≤ 2888 → Mapped s1.data.dmem (frameAt m0 o) n :=
    frame_mapped h hS8 hk1
  have hpre : FinishPre rt Sf lanes σ stB np up ups fp s1.data := by
    unfold FinishPre
    rw [hrdi, hrsi, builderRegions_cons (frameAt m0 480) (frameAt m0 1344), List.tail_cons]
    exact ⟨rtPre_dispatch h hSf hrt1 hk1 hrsp, hdf, builderAt_copy hB1344 fun i hi => hcopy i hi,
      hframe (by decide), hframe (by decide),
      finish_regions (msg := msg) h hSf hrt1 hrsp hpw fun r hr => ⟨hpos' r hr, (hbr' r hr).1, (hbr' r hr).2.2.1⟩,
      fun r hr _ => (hbr' r hr).1, done, hfl⟩
  have hbel : ∀ q, scratch s1.data Sf q → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q := fun q hq =>
    (Fragment.callee_scratch hRt.1 hSf hrsp hq).1
  refine (At2.callS (Stp := AtStop) (σ := []) (res := []) (resM := resX) (p := 4) (lim := [(0, 0, 8)])
    (clim := climX) (cp := []) (Rc := FinW Sf σ s1.data (builderRegions (frameAt m0 1344) np up ups fp stB).tail)
    hA hm hpc (hfin σ stB np up ups fp) hpre hi hok fun st2 hq => ?_).mono
    fun _ h => h.elim (fun h => .inl ⟨_, h⟩) .inr
  obtain ⟨σ', t', np', hft', hpost, hno, htree, n, hnl', hnn, hhand, hkeep, hnew⟩ := hq
  rw [hft, Option.some.injEq] at hft'
  subst hft'
  simp only [hrdi, hrsi, builderRegions_cons (frameAt m0 480) (frameAt m0 1344), List.tail_cons]
    at hpost hno htree hkeep
  have hk12 : KeptOff (fun p => σ.own p ∨ InRegions (builderRegions (frameAt m0 1344) np up ups fp stB).tail p)
      s1.data.dmem st2.data.dmem := hpost.1.2
  -- what `finish` writes: the tree's slot and `FinW`
  have hfoot : SameOutside s1.data.dmem st2.data.dmem (fun a => InRange (frameAt m0 240) 40 a ∨
      FinW Sf σ s1.data (builderRegions (frameAt m0 1344) np up ups fp stB).tail a) := fun a ha => by
    by_cases hg : GotB a
    · exact got_same hrt1.1.2.2 hpost.got hg
    · refine hpost.2.2.2.1 a fun hx => ha ?_
      rcases hx with ho | hs | (ht | hr) | hu
      · exact .inr ⟨hg, .inl ho⟩
      · exact .inr ⟨hg, .inr (.inl hs)⟩
      · exact .inl ht
      · exact .inr ⟨hg, .inr (.inr (.inr hr))⟩
      · exact .inr ⟨hg, .inr (.inr (.inl hu))⟩
  have frameNot : ∀ a, Fragment.InFrag m0 2888 a →
      ¬ FinW Sf σ s1.data (builderRegions (frameAt m0 1344) np up ups fp stB).tail a := fun a hf ⟨_, hx⟩ => by
    have hp := prot_frame h hS8 hf
    rcases hx with ho | hs | hu | hr
    · exact hp.not_own hrt1 ho
    · exact hF.not_below hRt.1 hf (hbel a hs)
    · exact none_of_some hu (hp.mapped hk1)
    · exact hp.not_rtMem (rtmT a hr)
  have own0 : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions (sc.regions T) a := fun a ho => by
    rcases hrt1.2.2.2.2.2.2.1 a ho with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (blocks_regions h1))
  -- the runtime: the builder's blocks freed, and the blocks of no byte that `finish` does not keep
  let Z := σ.live.filter fun c => decide (c.2 = 0 ∧ c ∉ σ'.live)
  have hZ : ∀ c ∈ Z, c.2 = 0 ∧ c ∉ σ'.live := fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2
  have notFreed : ∀ q, InRegions ((builderRegions (frameAt m0 1344) np up ups fp stB).tail ++ Z) q →
      InRegions (builderRegions (frameAt m0 1344) np up ups fp stB).tail q := fun q ⟨c, hc, hq⟩ =>
    (List.mem_append.mp hc).elim (fun h => ⟨c, h, hq⟩) fun h => by
      have := (hZ c h).1
      unfold InRange at hq
      omega
  have hD2 : DispatchRt rt σ σ' pool wp cell T { sc with lines := lines }
      ((builderRegions (frameAt m0 1344) np up ups fp stB).tail ++ Z) lines s1.data st2.data :=
    DispatchRt.of_rtPostRel_lines hpost (fun q ⟨c, hc, hq⟩ => ⟨c, List.mem_append_left _ hc, hq⟩) hrt1.2.2.1
      (fun q hq _ hx => by
        rcases hx with ho | hs | ht | hr
        · exact dispatch_not_own h hS8 hrt1 hq ho
        · exact not_poolReads_of h hS8 hrt1.2.2.2.1 (.inr (.inl (hbel q hs))) hq
        · exact not_poolReads_of h hS8 hrt1.2.2.2.1
            (.inr (.inr (slotW_frame (o := 240) (n := 40) (by decide) ht))) hq
        · exact rtMem_not_poolReads h hS8 hrt1 hq (rtmT q hr))
      (fun q hq hr => hq.elim (fun hp => rtMem_not_poolReads h hS8 hrt1 (.inl (.inl hp)) (rtmT q (notFreed q hr)))
        fun ⟨i, hi, ht⟩ => tls_not_rtMem h hi ht (rtmT q (notFreed q hr)))
      (fun i h0 hi hf => by
        rcases List.mem_append.mp hf with hf | hf
        · rcases (hbr' _ hf).2.1 with hn | hb
          · exact hn (thr_live0 h hrt1 h0 hi)
          · obtain ⟨j, -, e⟩ := List.mem_map.mp hb
            exact threadBlock_ne_line _ _ e.symm
        · exact absurd (hZ _ hf).1 (by show ¬ threadBytes = 0; decide))
      (fun c hc _ hcf => by
        by_cases hc' : c ∈ σ'.live
        · exact hc'
        by_cases hz : c.2 = 0
        · exact absurd (List.mem_append_right _ (List.mem_filter.mpr ⟨hc, decide_eq_true ⟨hz, hc'⟩⟩)) hcf
        · exact hkeep c hc (Nat.pos_of_ne_zero hz) fun h => hcf (List.mem_append_left _ h))
      (fun i hi hp hl => hkeep _ hl (Nat.mul_pos (by decide) hp) fun he => by
        have hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (lineBlock (lines i)).1 := by
          unfold InRange
          rw [BitVec.sub_self]
          exact Nat.mul_pos (by decide) hp
        exact (hbr' _ he).2.2.2.1 i hi _ hq hq)
      (fun c hc hcn q hq => by
        rcases hnew c hc with h1 | rfl
        · exact absurd h1 hcn
        · obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hhand.2.1 hq
          rcases (hhand.2.2 j hj).1 with ho | hu | hn
          · exact .inl ho
          · exact .inr (.inl hu)
          · exact .inr (.inr ⟨_, List.mem_append_left _ List.mem_cons_self, hn⟩))
      fun q ho => by
        rcases hpost.2.2.2.2.1 q ho with h1 | h1 | ht | ⟨r, hr, hq⟩
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact absurd ho (hno q ⟨_, List.mem_singleton_self _, ht⟩)
        · exact .inr (.inr ⟨r, List.mem_append_left _ hr, hq⟩)
  have hD : DispatchRt rt σ0 σ' pool wp cell T sc [] lines m0 st2.data :=
    dispatchRt_drop (DispatchRt.trans hrt1 hD2 (hk1.mono fun _ => .inl) ⟨(rtK_start h).1, hla0, (rtK_start h).2.2.1⟩
      h.2.2.2.2.1 (fun _ h => absurd h List.not_mem_nil)) fun c hc => by
        rw [List.nil_append] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact ⟨(hbr' c hc).2.1, (hbr' c hc).2.2.1⟩
        · refine ⟨.inl fun h0 => ?_, fun p hp => ?_⟩
          · have := hpos c h0
            rw [(hZ c hc).1] at this
            omega
          · have := (hZ c hc).1
            unfold InRange at hp
            omega
  -- the other blocks keep their bytes, and stay live
  have osKeep : ∀ r ∈ otherBlocks m0 bb ev tb, FreshK σ0 σ m0 r s1.data → ∀ p, InRange r.1 r.2 p →
      st2.data.dmem.get? p = s1.data.dmem.get? p := fun r hro hf p hp => hfoot p fun hx => by
    rcases hx with ht | ⟨-, ho | hs | hu | ⟨c, hc, hpc⟩⟩
    · exact (prot_frame h hS8 (hF.inFrag_slot (show 240 + 40 ≤ 2888 by decide) ht)).not_fresh hf hp
    · exact live_not_own hrt1.1.2.1 hf.1 hp ho
    · have := callee_old h hSf hrsp (inRange_mono hs (Nat.le_add_right _ _))
      exact not_new_of this.1 this.2 (hf.byte hp)
    · exact none_of_some hu (live_mapped hrt1.1.2.1 hf.1 hp)
    · exact live_not_both hrt1.1.2.1 (hbr' c hc).1 hf.1 (fun e => (hbr' c hc).2.2.2.2 (e ▸ hro)) hpc hp
  have osLive : ∀ r ∈ otherBlocks m0 bb ev tb, 0 < r.2 → r ∈ σ.live → r ∈ σ'.live := fun r hro hp hl =>
    hkeep r hl hp fun ht => (hbr' r ht).2.2.2.2 hro
  -- `finish` unmaps none of them: neither the runtime's memory nor the builder's
  have osOff : ∀ r ∈ otherBlocks m0 bb ev tb, r ∈ σ.live → ∀ i < r.2, ¬ (σ.own (r.1 + BitVec.ofNat 64 i) ∨
      InRegions (builderRegions (frameAt m0 1344) np up ups fp stB).tail (r.1 + BitVec.ofNat 64 i)) := by
    rintro r hro hl i hi (ho | ⟨c, hc, hpc⟩)
    · exact live_not_own hrt1.1.2.1 hl (ProverAsm.Runtime.inRange_add hi) ho
    · exact live_not_both hrt1.1.2.1 (hbr' c hc).1 hl (fun e => (hbr' c hc).2.2.2.2 (e ▸ hro)) hpc
        (ProverAsm.Runtime.inRange_add hi)
  obtain ⟨hN1, hftb⟩ := hnl
  have hnl2 : NttL σ0 m0 σ' T lines bb ev tb st2.data := by
    refine ⟨nttAt_agree hN1 (noWrap_slot h (by decide) (by decide)) fun a ⟨r, hr, ha⟩ => ?_,
      fun r hr hn => ⟨(hftb r hr hn).1.keep_off (osLive r (List.mem_cons_of_mem _ hr) hn (hftb r hr hn).1.1) hk12
          (osOff r (List.mem_cons_of_mem _ hr) (hftb r hr hn).1.1),
        (hftb r hr hn).2⟩⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hfoot a fun hx => hx.elim
        (slot_off h (o := 240) (n := 40) (o' := 1712) (n' := 48) (by decide) (by decide) (by decide) ha).2
        (frameNot a (hF.inFrag_slot (show 1712 + 48 ≤ 2888 by decide) ha))
    · exact osKeep r (List.mem_cons_of_mem _ hr) (hftb r hr (Nat.lt_of_le_of_lt (Nat.zero_le _) ha)).1 a ha
  -- the tree
  have hByte : ∀ i < n, RtMem σ0 T sc.lines m0.dmem (np' + BitVec.ofNat 64 i) := fun i hi => by
    rcases (hhand.2.2 i hi).1 with ho | hu | hn
    · rcases hrt1.2.2.2.2.2.2.1 _ ho with h1 | h1 | ⟨r, hr, hin⟩
      · exact .inl h1
      · exact .inr (.inl h1)
      · rw [List.nil_append] at hr
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
        exact .inr (.inr ⟨j, List.mem_range.mp hj, hin⟩)
    · exact rtMem_of_none hk1 hu
    · exact rtmT _ ⟨_, List.mem_cons_self, hn⟩
  have hfd : FreshD S σ0 σ' T sc.lines m0 st2.data np' n := by
    refine ⟨⟨hhand.1, hhand.2.1, fun i hi => ⟨.inr (.inr (hByte i hi)), (hhand.2.2 i hi).2.1,
      fun hs => (prot_ret h hs).not_rtMem (hByte i hi)⟩⟩, hnl', ?_⟩
    by_cases h0 : (np', n) ∈ σ0.live
    · right
      have hn0 := hpos _ h0
      have hq : InRange np' n np' := by
        unfold InRange
        rw [BitVec.sub_self]
        exact hn0
      have hr0 := hByte 0 hn0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hr0
      rcases hr0 with ho | hu | ⟨j, hj, hl⟩
      · exact absurd ho (live_not_own hla0 h0 hq)
      · exact (none_of_some hu (live_mapped hla0 h0 hq)).elim
      · exact ⟨j, hj, Classical.byContradiction fun hne =>
          live_not_both hla0 h0 ((h.2.2.2.2.1.1.2.2.2.1 j hj).2.1 (line_pos hl)) hne hq hl⟩
    · exact .inl h0
  have e5 : ∀ j o, (j = 57 ∧ o = 256) ∨ (j = 58 ∧ o = 264) →
      gC [] [] resX (A.envAt k g st.data) st2.data j = word st2.data.dmem (frameAt m0 (o - 8)) := by
    rintro j o (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 256) = _
      rw [base0 hA hrs0, fragBase_frame m0 (o := 248) rfl]
    · show word st2.data.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 264) = _
      rw [base0 hA hrs0, fragBase_frame m0 (o := 256) rfl]
  obtain ⟨⟨cap, -, u8, u16, -⟩, -⟩ := id htree
  rw [off_frame] at u8 u16
  have g57 : gC [] [] resX (A.envAt k g st.data) st2.data 57 = np' := by
    rw [e5 57 256 (.inl ⟨rfl, rfl⟩), ProverAsm.Bus.X64.word_of_usizeAt u8]
    simp
  have g58 : gC [] [] resX (A.envAt k g st.data) st2.data 58 = BitVec.ofNat 64 (cutTreeNodes t).length := by
    rw [e5 58 264 (.inr ⟨rfl, rfl⟩), ProverAsm.Bus.X64.word_of_usizeAt u16]
  refine ⟨⟨fun a ha => hfoot a fun hx => hx.elim
      (fun h1 => ha (.inl (inLim_slot h h0 (o := 240) (n := 40) (by decide) (show (0, 248, 288) ∈ climX by decide)
        (by decide) (by decide) h1))) fun h1 => ha (.inr (.inl h1)),
      fun a ⟨hng, hx⟩ => out_of h hS8 hng (by
        rcases hx with ho | hs | hu | hr
        · exact (own0 a ho).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
        · exact .inr (.inr (.inr (.inr (hbel a hs))))
        · exact (rtMem_out (rtMem_of_none hk1 hu)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))
        · exact (rtMem_out (rtmT a hr)).elim .inl fun h1 => .inr (h1.elim .inl fun h2 => .inr (.inl h2))),
      fun r b' n' hr i hi hx => (regionL hA hrs hl hr hi).elim (fun hf => frameNot _ hf hx) fun hg => hx.1 hg,
      hk12.map_rt fun p hp => hp.elim
        (fun ho => ⟨⟨own_not_got hrt1.1.2.2 ho, .inl ho⟩, .inl (rtMem_start hrt1 hk1 (.inl ho))⟩)
        fun ht => ⟨⟨let ⟨c, hc, hin⟩ := ht; live_not_got hrt1.1.2.2 (hbr' c hc).1 hin, .inr (.inr (.inr ht))⟩,
          .inl (rtmT p ht)⟩,
      hpost.regs⟩, fun c hc => absurd hc List.not_mem_nil, fresh2_none hBr,
    fun q hq => by rw [hBa] at hq; exact absurd hq List.not_mem_nil,
    fun q hq => by rw [hBb] at hq; exact absurd hq List.not_mem_nil,
    fun a ha => .inl (covered_all (gC_gok [] [] resX _ st2.data) (A := A) (B := B)
      (l := A.dirty ++ [(0, 0, 8)] ++ climX) hcov (ha.resolve_right fun h => h)),
    hP' st2 σ' hD hnl2
      ⟨t, by rw [g57]; exact htree, htN, htc, htn, g58, n, hnn, by rw [g57]; exact hfd⟩
      fun hbp hfb => ⟨hfb.keep_off (osLive bb List.mem_cons_self hbp hfb.1) hk12 (osOff bb List.mem_cons_self hfb.1),
        fun p hp => osKeep bb List.mem_cons_self hfb p hp⟩⟩


/-- **The builder's copy across a walk** that writes frame slots `lim` apart from `480` and `1344`. -/
theorem copyAt_walk (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside d d' (InLim env lim)) (h1 : LimApart 480 328 lim = true) (h2 : LimApart 1344 328 lim = true)
    (hc : CopyAt m0 d) : CopyAt m0 d' := fun i hi => by
  have k1 : ∀ o, o + 328 ≤ 2888 → LimApart o 328 lim = true →
      d'.get? (frameAt m0 o + BitVec.ofNat 64 i) = d.get? (frameAt m0 o + BitVec.ofNat 64 i) := fun o ho hl =>
    hs _ fun hw => (lim_frame h h0 ho hl hw).2 (inRange_add _ hi)
  rw [k1 480 (by decide) h1, k1 1344 (by decide) h2]
  exact hc i hi

/-- The ghosts after `finish`'s call: `g`'s but the tree's words 57 and 58. -/
theorem gX_low {E : Env} {d : MachineData} {j : Nat} (h57 : j ≠ 57) (h58 : j ≠ 58) :
    gC [] [] resX E d j = E.vars j :=
  gC_gok [] [] resX E d j (by simp [exOf, resX]; omega)

/-- **From `cC`: `finish`'s call**, the codeword keeping the buffer, to `cX` with `PXC`, or a stop. -/
theorem cC_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {Sf lanes : Nat} (hSf : Sf + 8 ≤ S) (hfin : FinishSpec rt Sf lanes)
    (hJF : JFrame σ0 T sc m0 J) (hJX : JFinish σ0 T sc lanes m0 msg J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC (PC rt σ0 T pool wp cell sc m0 msg J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX
      (PXC rt S σ0 T pool wp cell sc m0 msg) g' s (relK σ0 T sc m0)) ∨ AtStop s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hdf, hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, hnl, hJ, h38, h50, hrows, hfb, hlb,
    hal, hcopy⟩ := hA.p
  obtain ⟨rdi, rsi, rsp, -, -, -⟩ := wC_regs
  obtain ⟨⟨hok, hwr, hcov⟩, -⟩ := wC_ok
  have hrs : cC.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  have hpos8 : 0 < 8 * winWords m0 (g 38).toNat :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.two_pow_pos _) (by have := (plan_vals h).2.2.2.1; omega))
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wC ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cC.envAt k g st.data) wC.S0 s1.data := hm
  replace hpc : Stop.Ok (cC.envAt k g st.data) k s1 (.call finishLabel 3634) := hpc
  obtain ⟨hk, hrt1, hnl1, hJ1, hkeep⟩ := walkK h hS8 hJF hA hrs hrt hnl hJ hm hwr (by decide) (by decide) (by decide)
  have hcopy1 := copyAt_walk h h0 (hm.sameOutside_within hA.wf hwr) (by decide) (by decide) hcopy
  have hfb1 := hfb.keep hfb.1 hk
  refine finish_call h hSf hfin hJX hA rfl rfl (by decide) rfl rfl hm hpc rfl rdi rsi rsp hok hcov
    (hm.df.trans hdf) (b := (g 38).toNat) (by omega) rfl hrt1 hnl1 hJ1 hcopy1
    fun st2 σ' hD hnl2 hT hbb => ?_
  have look : ∀ j, j ≠ 57 → j ≠ 58 → gC [] [] resX (cC.envAt k g st.data) st2.data j = g j :=
    fun j h1 h2 => gX_low h1 h2
  obtain ⟨hfb2, hbuf⟩ := hbb hpos8 hfb1
  unfold PXC PX XC
  rw [look 38 (by decide) (by decide), look 42 (by decide) (by decide), look 43 (by decide) (by decide),
    look 50 (by decide) (by decide)]
  refine ⟨hG.of_low fun j hj => look j (by omega) (by omega),
    by show _ ∨ _; rw [look 38 (by decide) (by decide)]; exact hfl, v43, deferred, deep, maxG, ?_, σ', lines, ev, tb,
    hD, hnl2, hT, h38, h50, hrows.keep fun p hp => ?_, hfb2, hlb, hal⟩
  · unfold PlanG
    rw [look 52 (by decide) (by decide), look 53 (by decide) (by decide), look 54 (by decide) (by decide),
      look 55 (by decide) (by decide), look 56 (by decide) (by decide)]
    exact hpl
  · rw [← h38] at hp
    exact (hbuf p hp).trans (hkeep _ hfb p hp)

/-- **From `cC2`: `finish`'s call**, the plan keeping nothing, to `cX2` with `PX2`, or a stop. -/
theorem cC2_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {Sf lanes : Nat} (hSf : Sf + 8 ≤ S) (hfin : FinishSpec rt Sf lanes)
    (hJF : JFrame σ0 T sc m0 J) (hJX : JFinish σ0 T sc lanes m0 msg J)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC2 (PC2 rt σ0 T pool wp cell sc m0 J) g st
      (relK σ0 T sc m0)) :
    Eventually (step1 Host.exe) (fun s => (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX2
      (PX2 rt S σ0 T pool wp cell sc m0 msg) g' s (relK σ0 T sc m0)) ∨ AtStop s) st := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hdf, hG, hfl, v43, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, hnl, hJ, hcopy⟩ := hA.p
  obtain ⟨-, -, -, rdi, rsi, rsp⟩ := wC_regs
  obtain ⟨-, ⟨hok, hwr, hcov⟩⟩ := wC_ok
  have hrs : cC2.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs st.data
  have hb : (g 38).toNat ≤ 1 := hfl.elim (fun e => by rw [e]; decide) fun e => by rw [e.1]; decide
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wC2 ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cC2.envAt k g st.data) wC2.S0 s1.data := hm
  replace hpc : Stop.Ok (cC2.envAt k g st.data) k s1 (.call finishLabel 3634) := hpc
  obtain ⟨-, hrt1, hnl1, hJ1, -⟩ := walkK h hS8 hJF hA hrs hrt hnl hJ hm hwr (by decide) (by decide) (by decide)
  have hcopy1 := copyAt_walk h h0 (hm.sameOutside_within hA.wf hwr) (by decide) (by decide) hcopy
  refine finish_call h hSf hfin hJX hA rfl rfl (by decide) rfl rfl hm hpc rfl rdi rsi rsp hok hcov
    (hm.df.trans hdf) hb rfl hrt1 hnl1 hJ1 hcopy1 fun st2 σ' hD hnl2 hT _ => ?_
  have look : ∀ j, j ≠ 57 → j ≠ 58 → gC [] [] resX (cC2.envAt k g st.data) st2.data j = g j :=
    fun j h1 h2 => gX_low h1 h2
  unfold PX2 PX
  rw [look 38 (by decide) (by decide), look 42 (by decide) (by decide), look 43 (by decide) (by decide)]
  refine ⟨hG.of_low fun j hj => look j (by omega) (by omega),
    by show _ ∨ _; rw [look 38 (by decide) (by decide)]; exact hfl, v43, deferred, deep, maxG, ?_, σ', lines, ev, tb,
    hD, hnl2, hT, trivial⟩
  unfold PlanG
  rw [look 52 (by decide) (by decide), look 53 (by decide) (by decide), look 54 (by decide) (by decide),
    look 55 (by decide) (by decide), look 56 (by decide) (by decide)]
  exact hpl

end

end

end ProverAsm.Commit.X64.Keep
