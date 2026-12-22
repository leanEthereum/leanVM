module

public import ProverAsm.Bus.X64.LayoutTables.SD.Pair
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.SD.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FlushesStateDerived

/-!
# `state_derived` meets its contract

After `pair` (`retp`), the return. Each new row is the 24 bytes `pair` copied from the frame (`row_moved`),
a `Vec<Form>` the cut knows: its buffer, the forms the function built (one-key leaves, `leaf_of_cut`) and the
moved forms `npc` and `nfp`, whose bytes are the entry's and whose trees nothing wrote (`tree_same`). The
eight blocks are the call's new live blocks (`fresh_perm`), none of them an old buffer; the new buffers are
`pair`'s, lifted to the entry (`handed_lift`). The cuts in order give `state_derived_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.SD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.FlushesStateDerived

set_option Elab.async false

@[expose] public section

/-- `E::ONE` as the leaves' words hold it: `SEP_STATE` and `gpow(0)`. -/
def one : E := ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)

theorem one_sep : one = sepStateRs := by decide

theorem one_gpow : one = gpowRs 0 := one_eq_gpow0

/-! ## Bytes -/

theorem bytesAt_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h : BytesAt d a (xs ++ ys)) :
    BytesAt d a xs := fun i hi => by
  rw [h i (by simp only [List.length_append]; omega), List.getElem_append_left hi]

/-- **Bytes copied after a prefix**: the `n` bytes after `n0` from `a` in `d` are those at `q` in `d1`. -/
theorem get?_of_bytesOf {d d0 d1 : DataMem} {a p q : BitVec 64} {n0 n : Nat}
    (h : BytesAt d a (bytesOf d0 p n0 ++ bytesOf d1 q n)) (hmap : Mapped d1 q n) :
    ∀ i < n, d.get? (off a n0 + BitVec.ofNat 64 i) = d1.get? (q + BitVec.ofNat 64 i) := fun i hi => by
  have hl : ∀ d a m, (NativeRustcX64.bytesOf d a m).length = m := by simp [NativeRustcX64.bytesOf]
  have hget : ∀ d a m j (hj : j < (NativeRustcX64.bytesOf d a m).length),
      (NativeRustcX64.bytesOf d a m)[j] = (d.get? (a + BitVec.ofNat 64 j)).getD 0 := by
    simp [NativeRustcX64.bytesOf]
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add,
    h (n0 + i) (by rw [List.length_append, hl, hl]; omega), List.getElem_append_right (by rw [hl]; omega),
    hget]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
  simp only [hl, Nat.add_sub_cancel_left, hy, Option.getD_some]

/-- **A form's 24 bytes moved**: at offset `o` from `b` in `d`, the words of `d0` at `q`. -/
theorem moved_bytes {d d0 : DataMem} {b q : BitVec 64} {o : Nat} (hmap : Mapped d0 q 24)
    (h : ∀ j < 3, ∀ t < 8,
      d.get? (b + BitVec.ofNat 64 (o + 8 * j + t)) = some (byteOf (word d0 (off q (8 * j))) t)) :
    ∀ i < 24, d.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d0.get? (q + BitVec.ofNat 64 i) :=
  fun i hi => by
    have e := get?_of_word (hmap.shift (o := 8 * (i / 8)) (n' := 8) (by omega)) (i := i % 8) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at e
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show o + i = o + 8 * (i / 8) + i % 8 by omega,
      h _ (by omega) _ (by omega)]
    exact e.symm

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {fP fF : FormRs} {tP tF : Option Node} {m0 : MachineData}

/-- What `pair` may give: the `Flushes` and the old buffers, data memory at the entry, none of the
runtime's, off the stack. -/
theorem gift_mine (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx rt 128 S (old bP bL) σ0 m0)
    {a : BitVec 64} (ha : InRange (reg m0 .rdi) 48 a ∨ InRegions (old bP bL) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a := by
  rcases ha with ha | ha
  · have hfnw : NoWrap (reg m0 .rdi) 48 := (rsA_mine h hC flushes_rsA (j := 0) (by omega)).1
    rw [inRange_iff hfnw] at ha
    obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
    exact ⟨(flushes_mine h hC hi).1, (flushes_mine h hC hi).2.1, (flushes_mine h hC hi).2.2.1⟩
  · exact hC.xs a ha

/-- **A moved form's tree**: none of its blocks is the runtime's, the stack, the `Flushes`, an old buffer
or unmapped, so a memory that differs from the entry's only there agrees on it. -/
theorem tree_same (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) (hC : Ctx rt 128 S (old bP bL) σ0 m0)
    {d : DataMem}
    (hs : SameOutside m0.dmem d (fun a => σ0.own a ∨ scratch m0 S a ∨ InRange (reg m0 .rdi) 48 a ∨
      InRegions (old bP bL) a ∨ (m0.dmem.get? a).isNone))
    : Agree m0.dmem d (formBlocks tP ++ formBlocks tF) := by
  intro p hp
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp
  have hb' : b ∈ old bP bL ++ formBlocks tP ++ formBlocks tF := by
    rw [List.append_assoc]; exact List.mem_append_right _ hb
  obtain ⟨hl, hm, hnw, hap, hst⟩ := pre_blk h hb'
  have hpw : (old bP bL ++ (formBlocks tP ++ formBlocks tF)).Pairwise (fun a b => Apart a.1 a.2 b.1 b.2) :=
    (pre_disj h).2.sublist (by
      rw [← List.append_assoc]; exact (List.sublist_cons_self _ _).trans (List.sublist_append_right _ _))
  have hold : ∀ r ∈ old bP bL, Apart b.1 b.2 r.1 r.2 := fun r hr =>
    Or.symm ((List.pairwise_append.mp hpw).2.2 r hr b hb)
  have hrdi : Apart (reg m0 .rdi) 48 b.1 b.2 := hap _ flushes_rsA
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  unfold NoWrap at hnw
  refine hs _ fun hr => ?_
  rcases hr with hr | hr | hr | hr | hr
  · exact (pre_rt h).2.2.1.1 b hl i hi hr
  · refine not_scratchRet_of_apart hnw hst hS0 hS1 hi ?_
    unfold scratch InRange at hr
    unfold scratchRet InRange
    omega
  · have hrnw : NoWrap (reg m0 .rdi) 48 := (rsA_mine h hC flushes_rsA (j := 0) (by omega)).1
    rw [inRange_iff hrnw, toNat_add_ofNat _ _ (by omega)] at hr
    unfold Apart at hrdi
    omega
  · exact not_old_of_apart h hnw hold hi hr
  · have := hm i hi
    rw [Option.isNone_iff_eq_none.mp hr] at this
    cases this

/-- **An old buffer's first bytes after `pair`'s call**: as at the entry. -/
theorem bytesOf_kept (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {d1 : MachineData}
    (hkx : KeptXs (old bP bL) m0 d1) {b : Buf} (hb : ∀ x ∈ b.block 24, x ∈ old bP bL) {l : Nat}
    (hl : l ≤ b.cap) :
    NativeRustcX64.bytesOf d1.dmem b.ptr (24 * l) = NativeRustcX64.bytesOf m0.dmem b.ptr (24 * l) := by
  unfold NativeRustcX64.bytesOf
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  have hc : b.cap ≠ 0 := by omega
  have hmem : (b.ptr, 24 * b.cap) ∈ old bP bL := hb _ (by simp [Buf.block, hc])
  have hnw := (pre_blk h (List.mem_append_left _ (List.mem_append_left _ hmem))).2.2.1
  rw [hkx _ (inRegions_of hmem hnw (by simp only; omega))]

/-- **A block `pair` handed out**, lifted to the entry: each byte the runtime's at the entry, unmapped then
or what the caller gave, none of the stack. -/
theorem handed_lift (hC : Ctx rt 128 S (old bP bL) σ0 m0) {σ1 σ2 : RtState} {d1 d d' : MachineData}
    (hrt1 : RtOk rt σ0 m0 σ1 d1) (hk0 : Kept m0.dmem d1.dmem) (hdd : ∀ a, d'.dmem.get? a = d.dmem.get? a)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → ¬scratchRet m0 S a) {b : BitVec 64} {n : Nat}
    (hH : Handed Sr σ1 σ2 G d1 d b n) : Handed S σ0 σ2 G m0 d' b n := by
  refine ⟨fun i hi => by rw [hdd]; exact hH.1 i hi, hH.2.1, fun i hi => ?_⟩
  obtain ⟨hw, hno, -⟩ := hH.2.2 i hi
  have hw' : σ0.own (b + BitVec.ofNat 64 i) ∨ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isNone ∨
      G (b + BitVec.ofNat 64 i) := by
    rcases hw with hw | hw | hw
    · exact (hrt1.2 _ hw).imp_right .inl
    · exact .inr (.inl (unm_of_kept hk0 hw))
    · exact .inr (.inr hw)
  refine ⟨hw', hno, fun hs => ?_⟩
  obtain ⟨hm, ho⟩ := stack_ok hC hs
  rcases hw' with hw | hw | hw
  · exact ho hw
  · rw [Option.isNone_iff_eq_none.mp hw] at hm; cases hm
  · exact hG _ hw hs

/-- **A block the function allocated, after `pair`**: still none of the runtime's. -/
theorem newBlk_pair (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx rt 128 S (old bP bL) σ0 m0) {σ1 σ2 : RtState} {d1 : MachineData}
    (hown : ∀ a, σ2.own a → σ1.own a ∨ (d1.dmem.get? a).isNone ∨
      (InRange (reg m0 .rdi) 48 a ∨ InRegions (old bP bL) a))
    {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ1 d1 b n) : NewBlk σ0 m0 σ2 d1 b n :=
  ⟨hb.1, hb.2.1, fun i hi => ⟨(hb.2.2 i hi).1, fun ho => by
    rcases hown _ ho with ho | ho | ho
    · exact (hb.2.2 i hi).2 ho
    · have := hb.1 i hi
      rw [Option.isNone_iff_eq_none.mp ho] at this
      cases this
    · obtain ⟨hm, hno, -⟩ := gift_mine h hC ho
      rcases (hb.2.2 i hi).1 with h' | h'
      · exact hno h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm⟩⟩

/-- A block the function allocated is no old buffer. -/
theorem new_not_old (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0) {σ : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n) : (b, n) ∉ old bP bL := fun ho => by
  have hx := inRegions_of ho hb.2.1 hn
  obtain ⟨hm, hno, -⟩ := old_mine h hx
  rcases (hb.2.2 0 hn).1 with h' | h'
  · exact hno h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

end

/-! ## The return -/

/-- The blocks the function built, as `StateDerivedPost` lists them. -/
def freshL (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  [(g 21, 72), (g 22, 544), (g 23, 72), (g 24, 544), (g 26, 544), (g 25, 8), (g 28, 544), (g 27, 8)]

/-- They are `bsI 8`'s. -/
theorem fresh_perm (g : Nat → BitVec 64) : (freshL g).Perm (blkLive (bsI 8) g) :=
  List.Perm.trans (l₂ := [(g 21, 72), (g 22, 544), (g 23, 72), (g 24, 544), (g 25, 8), (g 26, 544), (g 27, 8),
      (g 28, 544)])
    (.cons _ (.cons _ (.cons _ (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.cons _ (List.Perm.swap _ _ _))))))))
    (List.reverse_perm (blkLive (bsI 8) g))

sym_walk wRetp := run code (jumpTable code) cuts retp.i retp.S

/-- Where a run of `state_derived` ends: the return with `StateDerivedPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (bP bL : Buf) (lP lL : Nat) (fP fF : FormRs)
    (tP tF : Option Node) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    StateDerivedPost rt S σ0 bP bL lP lL fP fF tP tF m0 st.data) ∨ AtStop st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat}
  {fP fF : FormRs} {tP tF : Option Node} {m0 : MachineData} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A one-key leaf at `retp`** the exit leaf did not write: parent `0`, the key `hk`, the value `E::ONE`,
one key. -/
theorem leaf_of_cut (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) retp P g st) {Sy : SState}
    {d' : MachineData} (hm : Match (retp.envAt k g st.data) Sy d') (hnone : ∀ r o, findWrite r o Sy.mem = none)
    {r : Nat} {a : BitVec 64} (hb : (retp.envAt k g st.data).regions[r]? = some (a, 544))
    (hw : ∀ w ∈ [(⟨r, 0, 8, .lit 0⟩ : Write), ⟨r, 272, 8, .lit 1⟩, ⟨r, 280, 8, .lit 0⟩, ⟨r, 288, 8, .lit 0⟩,
      ⟨r, 538, 2, .lit 1⟩], w ∈ retp.words)
    {key : Buf} {ks : List Nat} (hk : UsizesAt d'.dmem (a + BitVec.ofNat 64 8) key ks) :
    NodeAt d'.dmem 0 none (.mk a [(key, ks, one)] []) := by
  have hnw := hA.wf.noWrap r a 544 hb
  have kb := fun {o n : Nat} {v : Sym} (hw' : (⟨r, o, n, v⟩ : Write) ∈ retp.words) (hn : o + n ≤ 544) =>
    known_byte hA hm hw' hb hn fun _ _ => hnone _ _
  have w0 := hw ⟨r, 0, 8, .lit 0⟩ (by simp)
  have w1 := hw ⟨r, 272, 8, .lit 1⟩ (by simp)
  have w2 := hw ⟨r, 280, 8, .lit 0⟩ (by simp)
  have w3 := hw ⟨r, 288, 8, .lit 0⟩ (by simp)
  have w4 := hw ⟨r, 538, 2, .lit 1⟩ (by simp)
  exact leafAt (known_usize hA hm w0 hb (by omega) fun _ _ => hnone _ _) hk
    (esAt_ofWords (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (kb w1 (by omega)) (kb w2 (by omega)) (kb w3 (by omega)))
    (kb w4 (by omega))

/-- **From `retp` to the return**: `StateDerivedPost`. -/
theorem retp_step (hp : Placed code k) (h : StateDerivedPre rt S σ0 bP bL lP lL fP fF tP tF m0)
    (hC : Ctx rt 128 S (old bP bL) σ0 m0) (hSr : Sr + 128 ≤ S)
    (hA : At2 k m0 128 (Out 128 (old bP bL) σ0 S m0) (Hp σ0 m0) retp (Paired rt Sr σ0 m0 bP bL lP lL) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 bP bL lP lL fP fF tP tF m0) st := by
  have hc : Std retp = true := by decide +kernel
  have hstd := std_cut h hC hA hc
  obtain ⟨-, h5, -⟩ := base0 hA hc
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  obtain ⟨hfx, σ1, d1, hrt1, hk0, hkx1, hl1, hnb, hrsp1, hrdi1, hrsi1, hrdx1, hpp⟩ := hA.p
  obtain ⟨σ2, bP', bL', hpost, hvP, hvL, hcapP, hcapL, hbP, hbL, hlive2, hswap, hhP, hhL, hno2, hdf2⟩ := hpp
  -- the regions
  let env := retp.envAt k g st.data
  have hb0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := hstd.frame'
  have hb1 : (retp.regions g)[1]? = some (reg m0 .rdi, 48) := by rw [← h5]; rfl
  have hb7 : env.regions[7]? = some (g 21, 72) := rfl
  have hb8 : env.regions[8]? = some (g 22, 544) := rfl
  have hb9 : env.regions[9]? = some (g 23, 72) := rfl
  have hb10 : env.regions[10]? = some (g 24, 544) := rfl
  have hb11 : env.regions[11]? = some (g 25, 8) := rfl
  have hb12 : env.regions[12]? = some (g 26, 544) := rfl
  have hb13 : env.regions[13]? = some (g 27, 8) := rfl
  have hb14 : env.regions[14]? = some (g 28, 544) := rfl
  have hptr : ∀ {r b n}, env.regions[r]? = some (b, n) → (Sym.ptr r 0).eval env = b := fun hb => by
    show env.base _ + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- the blocks
  have hblk : ∀ j n, (j, n) ∈ bsI 8 → g j ≠ 0 ∧ (g j).toNat % 8 = 0 := fun j n hj =>
    ⟨(hnb _ hj).1, (hnb _ hj).2.1⟩
  obtain ⟨hz21, ha21⟩ := hblk 21 72 (by decide)
  obtain ⟨hz23, ha23⟩ := hblk 23 72 (by decide)
  obtain ⟨hz25, ha25⟩ := hblk 25 8 (by decide)
  obtain ⟨hz27, ha27⟩ := hblk 27 8 (by decide)
  -- the moved forms' words
  have f29 : g 29 = word m0.dmem (off (reg m0 .rcx) 0) := hfx _ (List.mem_cons_self ..)
  have f30 : g 30 = word m0.dmem (off (reg m0 .rcx) 8) := hfx _ (.tail _ (List.mem_cons_self ..))
  have f31 : g 31 = word m0.dmem (off (reg m0 .rcx) 16) := hfx _ (.tail _ (.tail _ (List.mem_cons_self ..)))
  have f32 : g 32 = word m0.dmem (off (reg m0 .r8) 0) := hfx _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self ..))))
  have f33 : g 33 = word m0.dmem (off (reg m0 .r8) 8) :=
    hfx _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self ..)))))
  have f34 : g 34 = word m0.dmem (off (reg m0 .r8) 16) :=
    hfx _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (List.mem_cons_self ..))))))
  -- the frame across `pair`
  have hfm : ∀ j < 136, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j)).isSome := fun j hj =>
    (frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2).1
  have hfk : ∀ j < 136, st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j) =
      d1.dmem.get? (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 j) := fun j hj =>
    hpost.2.2.2.1 _ fun hr => by
      rcases hr with ho | hs | hg | hn
      · exact frame_not_own hC hrt1 (frame_in hC hj).1 (frame_in hC hj).2 ho
      · have := (callee_out hC hSr hrsp1 hs).2.1
        have := (frame_in hC hj).1
        omega
      · exact (gift_mine h hC (by rw [← hrdi1]; exact hg)).2.2
          (frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2)
      · have := hk0 _ (hfm j hj)
        rw [Option.isNone_iff_eq_none.mp hn] at this
        cases this
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRetp ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) (by decide +kernel)
  have hdd : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
    (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨_, hq, _⟩ => by cases hq
  have ku := fun {r o : Nat} {v : Sym} {b : BitVec 64} {n : Nat} (hw : (⟨r, o, 8, v⟩ : Write) ∈ retp.words)
      (hb : env.regions[r]? = some (b, n)) (hn : o + 8 ≤ n) =>
    known_usize hA hm hw hb hn fun _ _ => rfl
  have kp : ∀ {r o r' : Nat} {b b' : BitVec 64} {n n' : Nat}, (⟨r, o, 8, .ptr r' 0⟩ : Write) ∈ retp.words →
      env.regions[r]? = some (b, n) → env.regions[r']? = some (b', n') → o + 8 ≤ n →
      UsizeAt st'.data.dmem (b + BitVec.ofNat 64 o) b'.toNat := fun hw hb hb' hn => by
    have := ku hw hb hn
    rwa [hptr hb'] at this
  -- the frame's memory after the exit: as before `pair`
  have hfr : ∀ o, o + 24 ≤ 136 → ∀ i < 24, st'.data.dmem.get? (frAt m0 o + BitVec.ofNat 64 i) =
      d1.dmem.get? (frAt m0 o + BitVec.ofNat 64 i) := fun o ho i hi => by
    rw [hdd, frAt, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hfk _ (by omega)
  -- the memory of the entry, outside what the function may write
  have hframe := exit_frame hC hA hstd (R := InRange (reg m0 .rdi) 48) (fun i hi b n hb j hj => by
      simp only [List.mem_singleton] at hi
      subst hi
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hfnw : NoWrap (reg m0 .rdi) 48 := (rsA_mine h hC flushes_rsA (j := 0) (by omega)).1
      unfold NoWrap at hfnw
      unfold InRange
      rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
      exact hj) (lim := []) (by decide +kernel) e4
  have hsame : Agree m0.dmem st'.data.dmem (formBlocks tP ++ formBlocks tF) := tree_same h hC hframe
  -- the push row
  let cP : Node := .mk (g 22) [(⟨0, 8⟩, [], one)] []
  have hcP : NodeAt st'.data.dmem 0 none cP :=
    leaf_of_cut hA hm (fun _ _ => rfl) hb8 (by decide +kernel)
      ⟨vecHdrAt_words (ku (r := 8) (o := 8) (v := .lit 0) (by decide) hb8 (by omega))
        (ku (r := 8) (o := 16) (v := .lit 8) (by decide) hb8 (by omega))
        (ku (r := 8) (o := 24) (v := .lit 0) (by decide) hb8 (by omega)) le_rfl (by decide) (by decide)
        (by decide), fun i hi => absurd hi (by simp)⟩
  have hmovedP : ∀ (q : BitVec 64) (o w : Nat), Mapped m0.dmem q 24 →
      g w = word m0.dmem (off q 0) → g (w + 1) = word m0.dmem (off q 8) → g (w + 2) = word m0.dmem (off q 16) →
      (⟨7, o, 8, .var w⟩ : Write) ∈ retp.words → (⟨7, o + 8, 8, .var (w + 1)⟩ : Write) ∈ retp.words →
      (⟨7, o + 16, 8, .var (w + 2)⟩ : Write) ∈ retp.words → o + 24 ≤ 72 →
      ∀ i < 24, st'.data.dmem.get? (g 21 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        m0.dmem.get? (q + BitVec.ofNat 64 i) := fun q o w hq e0 e1 e2 w0 w1 w2 ho =>
    moved_bytes hq fun j hj t ht => by
      match j, hj with
      | 0, _ =>
        have := known_byte hA hm w0 hb7 (by simp only; omega) (fun _ _ => rfl) t ht
        rw [show (Sym.var w).eval env = g w from rfl, e0] at this
        exact this
      | 1, _ =>
        have := known_byte hA hm w1 hb7 (by simp only; omega) (fun _ _ => rfl) t ht
        rw [show (Sym.var (w + 1)).eval env = g (w + 1) from rfl, e1] at this
        exact this
      | 2, _ =>
        have := known_byte hA hm w2 hb7 (by simp only; omega) (fun _ _ => rfl) t ht
        rw [show (Sym.var (w + 2)).eval env = g (w + 2) from rfl, e2] at this
        exact this
  have hmapRcx : Mapped m0.dmem (reg m0 .rcx) 24 := (h.2.2.2.2.2.2.2.2.2.1 (reg m0 .rcx, 24) (by simp)).1
  have hmapR8 : Mapped m0.dmem (reg m0 .r8) 24 := (h.2.2.2.2.2.2.2.2.2.1 (reg m0 .r8, 24) (by simp)).1
  let sP : FormsShape := ⟨⟨3, g 21⟩, [some cP, tP, tF]⟩
  have hpushF : FormsAt st'.data.dmem (frAt m0 56) [constant sepStateRs, fP, fF] sP := by
    refine ⟨vecHdrAt_words (ku (r := 0) (o := 56) (v := .lit 3) (by decide) hb0 (by omega))
      (kp (r := 0) (o := 64) (by decide) hb0 hb7 (by omega))
      (ku (r := 0) (o := 72) (v := .lit 3) (by decide) hb0 (by omega)) le_rfl (show 3 < 2 ^ 63 by decide) hz21 ha21, rfl,
      fun i hi _ => ?_⟩
    match i, hi with
    | 0, _ =>
      exact formAt_words (kp (r := 7) (o := 0) (by decide) hb7 hb8 (by omega))
        (ku (r := 7) (o := 8) (v := .lit 0) (by decide) hb7 (by omega))
        (ku (r := 7) (o := 16) (v := .lit 1) (by decide) hb7 (by omega)) hcP rfl
        (by rw [leaf_entries, one_sep]; rfl)
    | 1, _ =>
      exact FormAt.move h.2.2.2.2.2.2.1
        (hmovedP _ 24 29 hmapRcx f29 f30 f31 (by decide) (by decide) (by decide) (by omega))
        (hsame.mono fun _ hp => List.mem_append_left _ hp)
    | 2, _ =>
      exact FormAt.move h.2.2.2.2.2.2.2.1
        (hmovedP _ 48 32 hmapR8 f32 f33 f34 (by decide) (by decide) (by decide) (by omega))
        (hsame.mono fun _ hp => List.mem_append_right _ hp)
  -- the pull row
  let cL : Node := .mk (g 24) [(⟨0, 8⟩, [], one)] []
  let nPc : Node := .mk (g 26) [(⟨1, g 25⟩, [(reg m0 .rsi).toNat], one)] []
  let nFp : Node := .mk (g 28) [(⟨1, g 27⟩, [(reg m0 .rdx).toNat], one)] []
  have hcL : NodeAt st'.data.dmem 0 none cL :=
    leaf_of_cut hA hm (fun _ _ => rfl) hb10 (by decide +kernel)
      ⟨vecHdrAt_words (ku (r := 10) (o := 8) (v := .lit 0) (by decide) hb10 (by omega))
        (ku (r := 10) (o := 16) (v := .lit 8) (by decide) hb10 (by omega))
        (ku (r := 10) (o := 24) (v := .lit 0) (by decide) hb10 (by omega)) le_rfl (by decide) (by decide)
        (by decide), fun i hi => absurd hi (by simp)⟩
  have hnPc : NodeAt st'.data.dmem 0 none nPc := by
    refine leaf_of_cut hA hm (fun _ _ => rfl) hb12 (by decide +kernel)
      ⟨vecHdrAt_words (ku (r := 12) (o := 8) (v := .lit 1) (by decide) hb12 (by omega))
        (kp (r := 12) (o := 16) (by decide) hb12 hb11 (by omega))
        (ku (r := 12) (o := 24) (v := .lit 1) (by decide) hb12 (by omega)) le_rfl (show 1 < 2 ^ 63 by decide) hz25 ha25,
        fun i hi => ?_⟩
    match i, hi with
    | 0, _ =>
      have : UsizeAt st'.data.dmem (g 25 + BitVec.ofNat 64 0) (g 4).toNat :=
        ku (r := 11) (o := 0) (v := .var 4) (by decide) hb11 (by omega)
      rw [h4] at this
      exact this
  have hnFp : NodeAt st'.data.dmem 0 none nFp := by
    refine leaf_of_cut hA hm (fun _ _ => rfl) hb14 (by decide +kernel)
      ⟨vecHdrAt_words (ku (r := 14) (o := 8) (v := .lit 1) (by decide) hb14 (by omega))
        (kp (r := 14) (o := 16) (by decide) hb14 hb13 (by omega))
        (ku (r := 14) (o := 24) (v := .lit 1) (by decide) hb14 (by omega)) le_rfl (show 1 < 2 ^ 63 by decide) hz27 ha27,
        fun i hi => ?_⟩
    match i, hi with
    | 0, _ =>
      have : UsizeAt st'.data.dmem (g 27 + BitVec.ofNat 64 0) (g 3).toNat :=
        ku (r := 13) (o := 0) (v := .var 3) (by decide) hb13 (by omega)
      rw [h3] at this
      exact this
  let sL : FormsShape := ⟨⟨3, g 23⟩, [some cL, some nPc, some nFp]⟩
  have hpullF : FormsAt st'.data.dmem (frAt m0 8)
      [constant sepStateRs, col (reg m0 .rsi).toNat 0, col (reg m0 .rdx).toNat 0] sL := by
    refine ⟨vecHdrAt_words (ku (r := 0) (o := 8) (v := .lit 3) (by decide) hb0 (by omega))
      (kp (r := 0) (o := 16) (by decide) hb0 hb9 (by omega))
      (ku (r := 0) (o := 24) (v := .lit 3) (by decide) hb0 (by omega)) le_rfl (show 3 < 2 ^ 63 by decide) hz23 ha23, rfl,
      fun i hi _ => ?_⟩
    match i, hi with
    | 0, _ =>
      exact formAt_words (kp (r := 9) (o := 0) (by decide) hb9 hb10 (by omega))
        (ku (r := 9) (o := 8) (v := .lit 0) (by decide) hb9 (by omega))
        (ku (r := 9) (o := 16) (v := .lit 1) (by decide) hb9 (by omega)) hcL rfl
        (by rw [leaf_entries, one_sep]; rfl)
    | 1, _ =>
      exact formAt_words (kp (r := 9) (o := 24) (by decide) hb9 hb12 (by omega))
        (ku (r := 9) (o := 32) (v := .lit 0) (by decide) hb9 (by omega))
        (ku (r := 9) (o := 40) (v := .lit 1) (by decide) hb9 (by omega)) hnPc rfl
        (by rw [leaf_entries, one_gpow]; rfl)
    | 2, _ =>
      exact formAt_words (kp (r := 9) (o := 48) (by decide) hb9 hb14 (by omega))
        (ku (r := 9) (o := 56) (v := .lit 0) (by decide) hb9 (by omega))
        (ku (r := 9) (o := 64) (v := .lit 1) (by decide) hb9 (by omega)) hnFp rfl
        (by rw [leaf_entries, one_gpow]; rfl)
  -- the rows `pair` appended: the frame's 24 bytes
  have hrow : ∀ {a p q : BitVec 64} {n0 : Nat} {o : Nat}, 8 ≤ o → o + 24 ≤ 136 → q = frAt m0 o →
      BytesAt st.data.dmem a (NativeRustcX64.bytesOf d1.dmem p n0 ++ NativeRustcX64.bytesOf d1.dmem q 24) →
      ∀ i < 24, st'.data.dmem.get? (off a n0 + BitVec.ofNat 64 i) =
        st'.data.dmem.get? (frAt m0 o + BitVec.ofNat 64 i) := fun ho1 ho2 hq hb i hi => by
    subst hq
    rw [hdd, get?_of_bytesOf hb (fun j hj => by
        rw [frAt, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk0 _ (hfm _ (by omega))) i hi,
      hfr _ ho2 i hi]
  -- the blocks
  have hfresh : stateDerivedFresh sP sL cP = freshL g := by
    simp [stateDerivedFresh, FormsShape.blocks, formBlocks, Node.blocks, Node.size, Buf.block, freshL, sP, sL,
      cP, cL, nPc, nFp]
  have hmemF : ∀ x, x ∈ freshL g ↔ x ∈ blkLive (bsI 8) g := fun x => (fresh_perm g).mem_iff
  have hpos8 : ∀ bk ∈ bsI 8, 0 < bk.2 := by decide
  have hnold : ∀ x ∈ blkLive (bsI 8) g, x ∉ old bP bL := fun x hx => by
    obtain ⟨bk, hbk, rfl⟩ := List.mem_map.mp hx
    exact new_not_old h (hnb bk hbk).2.2 (hpos8 bk hbk)
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (d1.dmem.get? a).isNone ∨
      (InRange (reg m0 .rdi) 48 a ∨ InRegions (old bP bL) a) := fun a ho => by
    rcases hpost.2.2.2.2.1 a ho with h1 | h1 | h1 | h1
    exacts [.inl h1, .inr (.inl h1), .inr (.inr (.inl (hrdi1 ▸ h1))), .inr (.inr (.inr h1))]
  have hkd : Kept st.data.dmem st'.data.dmem := fun a ha => by rw [hdd]; exact ha
  -- the return
  refine .done _ (.inl ⟨e1, e2, σ2, bP', bL', sP, sL, cP, ⟨e3,
    rt.inv_frame σ2 _ _ hpost.2.1 fun p _ => hdd p,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hpost.2.2.1 hkd,
    hframe.mono fun p hp => ?_, fun p ho => ?_,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpost.2.2.2.2.2 (W := fun _ => False)
      (fun a _ => hdd a) fun _ _ _ _ h => h⟩,
    ?_, ?_, hcapP, hcapL, ?_, ?_, FormsAt.move hpushF (hrow (by omega) (by omega) hrsi1 hbP) fun _ _ => rfl, rfl,
    FormsAt.move hpullF (hrow (by omega) (by omega) hrdx1 hbL) fun _ _ => rfl, ?_⟩)
  · rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl (.inl hp)))
    · exact .inr (.inr (.inl (.inr hp)))
    · exact .inr (.inr (.inr hp))
  · rcases hown2 p ho with ho | ho | ho
    · exact (hrt1.2 p ho).imp_right .inl
    · exact .inr (.inl (unm_of_kept hk0 ho))
    · exact .inr (.inr ho)
  · rw [hrdi1] at hvP
    exact VecHdrAt.move hvP fun i _ => hdd _
  · rw [hrdi1] at hvL
    exact VecHdrAt.move hvL fun i _ => hdd _
  · rw [← bytesOf_kept h hkx1 (fun x hx => List.mem_append_left _ hx) h.2.2.1.2.2.2.1]
    exact fun i hi => (hdd _).trans (bytesAt_left hbP i hi)
  · rw [← bytesOf_kept h hkx1 (fun x hx => List.mem_append_right _ hx) h.2.2.2.1.2.2.2.1]
    exact fun i hi => (hdd _).trans (bytesAt_left hbL i hi)
  · show BlocksLive _ _ _ ∧ SwapLive _ _ _ (_ ++ stateDerivedFresh sP sL cP) ∧ _
    rw [hfresh]
    refine ⟨fun b hb => ⟨(hlive2 b hb).1, fun i hi => by rw [hdd]; exact (hlive2 b hb).2.1 i hi,
      (hlive2 b hb).2.2⟩, ?_,
      hhP.imp_right fun H b hb => handed_lift hC hrt1 hk0 hdd (fun a ha => (hC.xs a ha).2.2) (H b hb),
      hhL.imp_right fun H b hb => handed_lift hC hrt1 hk0 hdd (fun a ha => (hC.xs a ha).2.2) (H b hb),
      fun b hb => ?_, ((fresh_perm g).pairwise_iff fun h => Or.symm h).mpr ?_, by rwa [hrdi1] at hno2,
      (df_leaf hm).trans hdf2⟩
    · -- `pair`'s swap, after the blocks the call built (none of them an old buffer)
      refine SwapLive.of_count (fun b => ?_) fun b => ?_
      · obtain ⟨hc, -⟩ := hswap.count b
        simp only [hl1, List.count_append, (fresh_perm g).count_eq] at hc ⊢
        omega
      · obtain ⟨-, hle⟩ := hswap.count b
        simp only [hl1, List.count_append] at hle ⊢
        by_cases hb : b ∈ old bP bL
        · have : (blkLive (bsI 8) g).count b = 0 := List.count_eq_zero.mpr fun hm' => hnold b hm' hb
          omega
        · have h0 : (old bP bL).count b = 0 := List.count_eq_zero.mpr hb
          simp only [old, List.count_append] at h0
          omega
    · obtain ⟨bk, hbk, rfl⟩ := List.mem_map.mp ((hmemF b).mp hb)
      exact handed_of hC (newBlk_pair h hC hown2 (hnb bk hbk).2.2) (hpost.1.2.trans hkd)
    · have hd := hrt1.1.2.1.2.1
      unfold LiveDisjoint at hd
      rw [hl1] at hd
      exact (List.pairwise_append.mp hd).1

/-- **`Flushes::state_derived` meets its contract**, with `malloc`'s and `Flushes::pair`'s contracts for
`Sr` bytes of stack and `Sr + 128` bytes for `state_derived`. -/
theorem state_derived_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hpair : PairSpec rt Sr)
    (hSr : Sr + 128 ≤ S) : StateDerivedSpec rt S := by
  intro σ0 bP bL lP lL fP fF tP tF m0 h
  have hC := ctx h (by omega)
  have hl : Kraken.label! stateDerivedLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr h) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post1_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk1_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post2_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk2_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post3_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk3_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post4_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk4_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post5_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk5_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post6_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk6_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post7_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk7_step hp hmal hSr h hC hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post8_step hp h hC hA) fun st h1 => ?_
  obtain h1 | ⟨g, hA⟩ := h1
  · exact .done _ (.inr h1)
  refine Eventually.bind (blk8_step hp hpair hSr h hC hA) fun st h1 => ?_
  obtain ⟨g, hA⟩ | h1 := h1
  · exact retp_step hp h hC hSr hA
  · exact .done _ (.inr h1)

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.SD.state_derived_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms state_derived_spec

end

end ProverAsm.Bus.X64.LayoutTables.SD
