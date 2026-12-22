module

public import ProverAsm.Bus.X64.LayoutTables.Col.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `col`: the key's buffer and the value

After `malloc(8)` a null block ends at `handle_alloc_error`, a stop entry; a block is the key's
buffer (`post1_step`). The buffer gets the index and the value `gpow(exponent)` is made at `0(%rsp)`:
`E::ONE` for the exponent `0`, `E::ONE * E::GEN` by `<E as Mul>::mul` for `1` (`blk1_step`). Then
`malloc(544)` for the leaf (`pow_step`), whose null result ends at `handle_alloc_error`
(`post2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.Coarsen (rsp_sub RtAt NewBlk unm_of_kept word_of_usizeAt)
open ProverX64V3Clmul.Verifier.LayoutCol

set_option Elab.async false

@[expose] public section

sym_walk wPost1 := run code (jumpTable code) cuts post1.i post1.S

sym_walk wBlk1 := run code (jumpTable code) cuts blk1.i blk1.S

sym_walk wPow := run code (jumpTable code) cuts pow.i pow.S

sym_walk wPost2 := run code (jumpTable code) cuts post2.i post2.S

/-- The `E` whose limbs are three words. -/
def ofWords (a b c : BitVec 64) : E := ⟨⟨UInt64.ofBitVec a⟩, ⟨UInt64.ofBitVec b⟩, ⟨UInt64.ofBitVec c⟩⟩

/-- At `blk1`: the key's buffer of 8 bytes at ghost 21, the new live block. -/
def PB1 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ ∃ σ1, RtAt rt σ0 m0 σ1 d ∧
    σ1.live = (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 8

/-- At `pow`: `blk1`'s, and the value's words (ghosts 23, 24, 25) `gpow(exponent)`. -/
def PPow (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => PB1 rt σ0 m0 g d ∧ ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat

/-- After the second `malloc`: the runtime at some `σ2`, the key's buffer, and RAX (ghost 22) null
with the live blocks as they were, or the new live block of 544 bytes. -/
def P2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧
    ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat ∧
    ∃ σ2, RtAt rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 8 ∧
      ((g 22 = 0 ∧ σ2.live = (g 21, 8) :: σ0.live) ∨
        (g 22 ≠ 0 ∧ σ2.live = (g 22, 544) :: (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
          (g 22).toNat % 8 = 0))

/-- At `blk2`: the key's buffer and the leaf, the new live blocks. -/
def PB2 (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 21 ≠ 0 ∧ (g 21).toNat % 8 = 0 ∧ (g 22).toNat % 8 = 0 ∧
    ofWords (g 23) (g 24) (g 25) = gpowRs (reg m0 .rdx).toNat ∧
    ∃ σ2, RtAt rt σ0 m0 σ2 d ∧ NewBlk σ0 m0 σ2 d (g 21) 8 ∧ NewBlk σ0 m0 σ2 d (g 22) 544 ∧
      σ2.live = (g 22, 544) :: (g 21, 8) :: σ0.live

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-! ## Words and tests -/

omit [Host] in
theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

omit [Host] in
theorem eq64 (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by
  simp [CmpOp.apply, low]

/-- `testq %r, %r` with `je`: the branch is taken when the ghost is zero. -/
theorem zero_test {env : Env} (j : Nat) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)).eval env = b) :
    b = true ↔ env.vars j = 0 := by
  rw [← h]
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0) = true ↔ _
  rw [eq64, and64, beq_iff_eq]
  rfl

omit [Host] in
/-- The low four bits of a word. -/
theorem and15_toNat (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

omit [Host] in
/-- The `E` of an `E`'s limbs. -/
theorem ofWords_limbs (x : E) :
    ofWords x.c0.lane.toBitVec x.c1.lane.toBitVec x.c2.lane.toBitVec = x := by
  cases x; rfl

omit [Host] in
theorem E_limb_bytes (x : E) (j : Fin 3) (i : Nat) (hi : i < 8) :
    x.toBytes[8 * j.val + i]'(by rw [E_toBytes_length]; omega) =
      (LeanVM.Protocol.KeccakHash.wordBytes (x.limb j).lane)[i]'(by
        simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega) := by
  match j with
  | 0 => simp [E.toBytes, K.toBytes, List.getElem_append_left, LeanVM.Protocol.KeccakHash.wordBytes, hi]
  | 1 =>
    simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_append_left,
      List.getElem_append_right, hi]
  | 2 =>
    simp only [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp [show 16 + i - 8 - 8 = i by omega]

omit [Host] in
theorem flatMap_one (x : E) : [x].flatMap E.toBytes = x.toBytes := by simp

omit [Host] in
/-- **An `E` from its limbs' words.** -/
theorem esAt_of_limbs {d : DataMem} {a : BitVec 64} {x : E} (hnw : NoWrap a 24)
    (h : ∀ j : Fin 3, UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat) :
    EsAt d a [x] := by
  refine ⟨by simpa using hnw, ?_⟩
  rw [flatMap_one]
  intro i hi
  have hi' : i < 24 := by rwa [E_toBytes_length] at hi
  have hb := (h ⟨i / 8, by omega⟩).2 (i % 8) (by simp [LeanVM.Protocol.KeccakHash.wordBytes]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (i / 8) + i % 8 = i by omega] at hb
  have he := E_limb_bytes x ⟨i / 8, by omega⟩ (i % 8) (by omega)
  simp only [show 8 * (i / 8) + i % 8 = i by omega] at he
  rw [hb, he]
  simp

omit [Host] in
/-- **An `E`'s limbs** as words at their offsets. -/
theorem esAt_limb {d : DataMem} {a : BitVec 64} {x : E} (h : EsAt d a [x]) (j : Fin 3) :
    UsizeAt d (a + BitVec.ofNat 64 (8 * j.val)) (x.limb j).lane.toNat := by
  have hb := h.2
  rw [flatMap_one] at hb
  refine ⟨(x.limb j).lane.toNat_lt, fun i hi => ?_⟩
  have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  have := hb (8 * j.val + i) (by rw [E_toBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, E_limb_bytes x j i hi8]
  simp

omit [Host] in
/-- A constant from its words: each limb's word `v` or `0`. -/
theorem esAt_const {d : DataMem} {a : BitVec 64} {x : E} {v : Nat}
    (hx : ∀ j < 3, ∀ i < 8, x.toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (if j = 0 then v else 0)) i))
    (hnw : NoWrap a 24)
    (hw : ∀ j < 3, ∀ i < 8, d.get? (a + BitVec.ofNat 64 (8 * j + i)) =
      some (byteOf (BitVec.ofNat 64 (if j = 0 then v else 0)) i)) : EsAt d a [x] := by
  refine ⟨by simpa using hnw, fun i hi => ?_⟩
  have hi' : i < 24 := by simpa [E_toBytes_length] using hi
  have h1 := hw (i / 8) (by omega) (i % 8) (by omega)
  have h2 := hx (i / 8) (by omega) (i % 8) (by omega)
  rw [show 8 * (i / 8) + i % 8 = i by omega] at h1 h2
  rw [List.getElem?_eq_getElem (by simp [E_toBytes_length]; omega)] at h2
  rw [h1]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact h2.symm

/-! ## Regions -/

omit [Host] in
/-- A block of bytes each the runtime's at the entry or not data memory then is apart from a range
of data memory at the entry none the runtime's. -/
theorem apart_of_new {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hb : ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))
    (hn2 : 0 < n2) (he : ∀ i < n2, (m0.dmem.get? (b2 + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (b2 + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have hE := he j hj
  rw [← hj'] at hE
  rcases hb i hi with h | h
  · exact hE.2 h
  · have := hE.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The regions every cut has are data memory at the entry, none the runtime's.** -/
theorem reg0_ok (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true) {d : MachineData}
    {i : Nat} (hi : i < 5) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) :
    0 < n ∧ ∀ j < n, (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases reg0_cases hpre hA hc hi h with ⟨-, rfl, rfl⟩ | ⟨-, hn, -, hmine⟩
  · have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    refine ⟨by decide, fun j hj => ?_⟩
    have hfr : (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 64 + j :=
      by rw [toNat_add_ofNat _ _ (by omega), hlo]
    obtain ⟨h1, h2, -⟩ := frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 j)
      (by rw [hfr]; omega) (by rw [hfr]; omega)
    exact ⟨h1, h2⟩
  · exact ⟨hn, fun j hj => ⟨(hmine j hj).1, (hmine j hj).2.1⟩⟩

/-- Two `Std0` cuts with the same ghosts have the same first five regions. -/
theorem region_same {c' : Cut2} (hc : Std0 c = true) (hc' : Std0 c' = true) {d d' : MachineData}
    {i : Nat} (hi : i < 5) : (c'.envAt k g d').regions[i]? = (c.envAt k g d).regions[i]? := by
  rw [region_get hc' hi, region_get hc hi]

/-- **A leaf's byte of a word the cut knows** that the leaf did not write. -/
theorem known_byte (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) c P g st) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt k g st.data) Sy d') {w : Write} (hw : w ∈ c.words) {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g st.data).regions[w.r]? = some (b, n)) (hn : w.off + w.n ≤ n)
    (hnone : ∀ i < w.n, findWrite w.r (w.off + i) Sy.mem = none) :
    ∀ i < w.n, d'.dmem.get? (b + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.envAt k g st.data)) i) := by
  intro i hi
  rw [hm.mem w.r b n hb (w.off + i) (by omega)]
  unfold memByte
  rw [hnone i hi]
  have := hA.m.known w hw i hi
  rwa [Env.base_eq hb] at this

/-- RSP at a `Std0` cut, 8 bytes into the frame, is 16-byte aligned. -/
theorem align_ok (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S) {c : Cut2} (hc : Std0 c = true)
    {d : MachineData} (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 64) :
    ∀ q ∈ rspAligned, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h16 := (pre_parts hpre).2.2.1
  have hb : (c.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [Env.base_eq (region_get (k := k) (g := g) (d := d) hc (i := 0) (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  intro q hq
  simp only [rspAligned, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  subst hq
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 8) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
    toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
  omega

/-- **The bytes of a leaf's ranges are not the runtime's**: the regions every cut has, and the
blocks given by `hblk`. -/
theorem lim_not_own (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)}
    (hl : (lim.all fun q => decide (q.2.2 ≤ sizeAt c.toCut q.1)) = true) {σ : RtState} {d' : MachineData}
    (hrt : RtAt rt σ0 m0 σ d')
    (hblk : ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i)) :
    ∀ a, InLim (c.envAt k g st.data) lim a → ¬σ.own a := by
  intro a ⟨q, hq, b, sz, hb, h1, h2⟩
  have hle := List.all_eq_true.mp hl q hq
  simp only [decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [sizeAt_of hb'] at hle
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  rcases Nat.lt_or_ge q.1 5 with h5 | h5
  · exact reg0_not_own hpre hS hA hc hrt h5 hb hi
  · exact hblk q.1 h5 b sz hb i hi

omit [Host] in
/-- A block `NewBlk` gives is not the runtime's after a call that owns only what its caller's
runtime owned and what was not data memory. -/
theorem newBlk_step {σ σ' : RtState} {d d' : MachineData} {b : BitVec 64} {n : Nat}
    (h : NewBlk σ0 m0 σ d b n) (hk : Kept d.dmem d'.dmem)
    (hown : ∀ a, σ'.own a → σ.own a ∨ (d.dmem.get? a).isNone) : NewBlk σ0 m0 σ' d' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, fun i hi => ⟨(h.2.2 i hi).1, fun ho => by
    rcases hown _ ho with h' | h'
    · exact (h.2.2 i hi).2 h'
    · have := h.1 i hi
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this⟩⟩

/-- A new block's byte is not on the stack. -/
theorem newBlk_not_stack (hpre : ColPre rt S σ0 m0) {σ : RtState} {d : MachineData} {b : BitVec 64}
    {n : Nat} (h : NewBlk σ0 m0 σ d b n) {i : Nat} (hi : i < n) :
    ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  obtain ⟨hm, ho⟩ := stack_ok hpre hs
  rcases (h.2.2 i hi).1 with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-! ## After `malloc(8)` -/

/-- **After `malloc(8)`**: a null block ends at `handle_alloc_error`; a block is the key's buffer. -/
theorem post1_step (hp : Placed code k) (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) post1 (P1 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) blk1 (PB1 rt σ0 m0) g' st') st := by
  obtain ⟨hdf, σ1, hrt, hcase⟩ := hA.p
  have hstd : Std0 post1 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 21 ≠ 0 := fun h => by
      have := (zero_test 21 hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := blk1) hm hpc (σ := []) (p := 5) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hpre hS (by decide +kernel) (base17 hA))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h0, h8, σ1, hrt.frame (R := fun _ => False)
        (fun a _ => hsame a) (fun _ h => h.elim), hl, hnb'⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 21) (n := 8) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 5 := by
        have := regions_lt (B := blk1.toCut) hb2
        have : blk1.rs.length = 6 := rfl
        omega
      have hb2' : (post1.envAt k g st.data).regions[r2]? = some (b2, n2) := by
        rw [← region_same (c := post1) (c' := blk1) (d' := st'.data) hstd (by decide +kernel) hr2]
        exact hb2
      obtain ⟨hn2, he2⟩ := reg0_ok hpre hS hA hstd hr2 hb2'
      exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The value -/

omit [Host] in
/-- `E::ONE * E::GEN` is `gpow(1)`. -/
theorem one_mul_gen : eNew 1 0 0 * eGen = gpowRs 1 := by decide

omit [Host] in
/-- `E::ONE` is `gpow(0)`. -/
theorem one_eq_gpow0 : ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = gpowRs 0 := by
  decide

/-- **The key's buffer gets the index; the value is `gpow(exponent)`**: `E::ONE` for the exponent
`0`, `<E as Mul>::mul(&mut value, &E::ONE, &E::GEN)` for `1`. -/
theorem blk1_step (hp : Placed code k) (hmul : EMulSpec Sr) (hSr : Sr + 64 ≤ S)
    (hpre : ColPre rt S σ0 m0)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) blk1 (PB1 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) pow (PPow rt σ0 m0) g' st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨-, -, -, hrdx, -, -, -, -, hone, hgen⟩ := pre_parts hpre
  obtain ⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩ := hA.p
  have hstd : Std0 blk1 = true := by decide +kernel
  obtain ⟨h17, h5, h18, h19, h20⟩ := base0 hA hstd
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  set E0 := blk1.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (g 21, 8) := rfl
  -- the leaf writes the frame and the key's buffer
  have hblk : ∀ r, 5 ≤ r → ∀ b n, E0.regions[r]? = some (b, n) → ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) :=
    fun r hr b n hb i hi => by
      have hr6 : r < 6 := by
        have := regions_lt (B := blk1.toCut) (g' := g) hb
        have : blk1.rs.length = 6 := rfl
        omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact (hnb.2.2 i hi).2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk1 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the exponent `0`: `E::ONE`
    have hz : (reg m0 .rdx).toNat = 0 := by
      have := (zero_test 3 hc.1).mp rfl
      rw [envAt_vars', h3] at this
      rw [this]; rfl
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ ⟨_, hA.next (B := pow) hm hpc (σ := [(23, .lit 1), (24, .lit 0), (25, .lit 0)]) (p := 6)
      (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
        hrt.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel))
          (lim_not_own hpre hS hA hstd (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel) hrt hblk),
        hl, hnb.kept hk⟩, by rw [hz]; exact one_eq_gpow0⟩⟩
  · -- the exponent `1`: `E::ONE * E::GEN`
    have hz : (reg m0 .rdx).toNat = 1 := by
      have h0 : g 3 ≠ 0 := fun h => by
        have := (zero_test 3 hc.1).mpr h
        cases this
      rw [h3] at h0
      have : (reg m0 .rdx).toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq h)
      omega
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hb0 : E0.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) := kept_frame hA hstd
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 8 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]
      show E0.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]; rfl
    have hrsi : reg st1.data .rsi = oneAddr := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.label oneLabel) rfl]; rfl
    have hrdx' : reg st1.data .rdx = genAddr := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.label genLabel) rfl]; rfl
    have hb3 : E0.regions[3]? = some (oneAddr, 24) := by
      rw [region_get hstd (by decide), ← h19]; rfl
    have hb4 : E0.regions[4]? = some (genAddr, 24) := by
      rw [region_get hstd (by decide), ← h20]; rfl
    -- the operands
    have hx : EsAt st1.data.dmem oneAddr [eNew 1 0 0] := by
      refine esAt_const (v := 1) (one_bytes) hone.2.1.1 fun j hj i hi => ?_
      match j, hj with
      | 0, _ =>
        exact known_byte hA hm (w := ⟨3, 0, 8, .lit 1⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | 1, _ =>
        exact known_byte hA hm (w := ⟨3, 8, 8, .lit 0⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | 2, _ =>
        exact known_byte hA hm (w := ⟨3, 16, 8, .lit 0⟩) (by decide) hb3 (by decide) (by decide +kernel) i hi
      | _ + 3, h => exact absurd h (by omega)
    have hy : EsAt st1.data.dmem genAddr [eGen] := by
      refine esAt_const (v := 2) (gen_bytes) hgen.2.1.1 fun j hj i hi => ?_
      match j, hj with
      | 0, _ =>
        exact known_byte hA hm (w := ⟨4, 0, 8, .lit 2⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | 1, _ =>
        exact known_byte hA hm (w := ⟨4, 8, 8, .lit 0⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | 2, _ =>
        exact known_byte hA hm (w := ⟨4, 16, 8, .lit 0⟩) (by decide) hb4 (by decide) (by decide +kernel) i hi
      | _ + 3, h => exact absurd h (by omega)
    -- the callee's stack
    have hstk := callee_stackOk hpre hSr hrsp hk0
    have hoffc : ∀ {a : BitVec 64}, OffStack m0 S a 24 → OffStack st1.data Sr a 24 := fun ⟨hnw, hap⟩ => by
      refine ⟨hnw, ?_⟩
      unfold Apart at hap ⊢
      rw [rsp_sub hS0] at hap
      rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
      omega
    have hres : OffStack st1.data Sr (reg st1.data .rdi) 24 := by
      rw [hrdi]
      refine ⟨by unfold NoWrap; rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]; omega, ?_⟩
      unfold Apart
      rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
      omega
    have hmap : Mapped st1.data.dmem (reg st1.data .rdi) 24 := fun i hi => by
      rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (8 + i) (by omega))
    have hPc : EMulPre Sr (eNew 1 0 0) eGen st1.data :=
      ⟨hstk, by rw [hrsi]; exact hx, by rw [hrdx']; exact hy, hmap, hres,
        by rw [hrsi]; exact hoffc hone.2.1, by rw [hrdx']; exact hoffc hgen.2.1⟩
    refine Eventually.mono (At2.call hA hm hpc (hmul (eNew 1 0 0) eGen) hPc rfl
      (σ := []) (res := []) (resM := [(0, 8, 23), (0, 16, 24), (0, 24, 25)]) (p := 6)
      (lim := [(0, 0, 32), (5, 0, 8)]) (clim := [(0, 8, 32)]) (cp := [])
      (Rc := scratch st1.data Sr) (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
    intro st2 ⟨hsv, hes, hso, hdf2⟩
    -- the callee's writes: the value and its scratch stack
    have hin : ∀ a, InRange (reg st1.data .rdi) 24 a → InLim E0 [(0, 8, 32)] a := fun a ha => by
      rw [hrdi, inRange_iff (by rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]; omega),
        toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] at ha
      exact ⟨(0, 8, 32), List.mem_singleton_self _, _, _, hb0, by simp only [hlo]; omega,
        by simp only [hlo]; omega⟩
    have hsc : ∀ a, scratch st1.data Sr a → (rspOf m0).toNat - 64 > a.toNat ∧ scratchRet m0 S a :=
      fun a ha => ⟨(callee_out hpre hSr hrsp ha).2.1, (callee_out hpre hSr hrsp ha).2.2⟩
    have hrt2 : RtAt rt σ0 m0 σ1 st2.data := by
      have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
        hrt.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel))
          (lim_not_own hpre hS hA hstd (lim := [(0, 0, 32), (5, 0, 8)]) (by decide +kernel) hrt hblk)
      refine hrt1.frame hso fun a ha => ?_
      rcases ha with ha | ha
      · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin a ha
        simp only [List.mem_singleton] at hq
        subst hq
        rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        simp only [hlo] at h1 h2
        exact frame_not_own hpre hS hrt1 (by omega) (by omega)
      · obtain ⟨hm', hn'⟩ := stack_ok hpre (hsc a ha).2
        intro ho
        rcases hrt1.2.2 a ho with h | h
        · exact hn' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    refine ⟨⟨hso.mono fun a h => h.elim (fun h => .inl (hin a h)) (fun h => .inr (.inl h)),
        fun a h => .inl (callee_out hpre hSr hrsp h).1,
        fun r b n hr i hi h => ?_, hsv.2, hsv.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(0, 8, 23), (0, 16, 24), (0, 24, 25)])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)),
      ⟨hdf2.trans ((df_leaf hm).trans hdf), hn0, h8, σ1, hrt2, hl, hnb.kept (hk1.trans hsv.2)⟩, ?_⟩
    · -- the callee's scratch stack misses the regions
      obtain ⟨hlt, hsr⟩ := hsc _ h
      have hr6 : r < 6 := by
        have := regions_lt (B := blk1.toCut) (g' := g) hr
        have : blk1.rs.length = 6 := rfl
        omega
      rcases Nat.lt_or_ge r 5 with h5 | h5
      · rcases reg0_cases hpre hA hstd h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
        · rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] at hlt
          omega
        · exact (hmine i hi).2.2 hsr
      · obtain rfl : r = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact newBlk_not_stack hpre hnb hi hsr
    · -- the value: `E::ONE * E::GEN`
      have hw : ∀ j : Fin 3, gC [] [] [(0, 8, 23), (0, 16, 24), (0, 24, 25)] E0 st2.data (23 + j.val) =
          ((eNew 1 0 0 * eGen).limb j).lane.toBitVec := by
        intro j
        have hu := esAt_limb hes j
        rw [hrdi] at hu
        have hwd := word_of_usizeAt hu
        match j with
        | ⟨0, _⟩ =>
          show word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 8) = _
          rw [Env.base_eq hb0]
          simpa using hwd
        | ⟨1, _⟩ =>
          show word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 16) = _
          rw [Env.base_eq hb0]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hwd
          simpa using hwd
        | ⟨2, _⟩ =>
          show word st2.data.dmem (E0.base 0 + BitVec.ofNat 64 24) = _
          rw [Env.base_eq hb0]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hwd
          simpa using hwd
      show ofWords (gC [] [] _ E0 st2.data (23 + (0 : Fin 3).val)) (gC [] [] _ E0 st2.data (23 + (1 : Fin 3).val))
        (gC [] [] _ E0 st2.data (23 + (2 : Fin 3).val)) = _
      rw [hw 0, hw 1, hw 2, hz, ← one_mul_gen]
      exact ofWords_limbs _

/-! ## `malloc(544)` -/

/-- **From the value to `post2`**: `malloc(544)` through the GOT. -/
theorem pow_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : ColPre rt S σ0 m0)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) pow (PPow rt σ0 m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st') st := by
  have hS : 64 ≤ S := by omega
  obtain ⟨⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩, hval⟩ := hA.p
  have hstd : Std0 pow = true := by decide +kernel
  set E0 := pow.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (g 21, 8) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPow ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (kept_frame hA hstd)]
    exact BitVec.add_zero _
  have hblk : ∀ r, 5 ≤ r → ∀ b n, E0.regions[r]? = some (b, n) → ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) :=
    fun r hr b n hb i hi => by
      have hr6 : r < 6 := by
        have := regions_lt (B := pow.toCut) (g' := g) hb
        have : pow.rs.length = 6 := rfl
        omega
      obtain rfl : r = 5 := by omega
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact (hnb.2.2 i hi).2
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
    hrt.frame (hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel))
      (lim_not_own hpre hS hA hstd (lim := [(0, 0, 8)]) (by decide +kernel) hrt hblk)
  have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ1) ⟨hPc, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 22)]) (resM := []) (p := 6) (lim := [(0, 0, 8)])
    (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hal⟩, hdf2⟩
  have hpost := hal.1
  have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.2.2.2.2 a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hnb2 : NewBlk σ0 m0 σ2 st2.data (g 21) 8 := newBlk_step (hnb.kept hk1) hpost.1.2 hown2
  refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => (hrt1.2.2 a h).imp_left .inl)
      (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 22)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    (hdf2 : st2.data.df = false), hn0, h8, hval, σ2, rtAt_of_malloc hk0 hpost hrt1, hnb2, ?_⟩
  · -- the callee's footprint misses the regions
    have hr6 : r < 6 := by
      have := regions_lt (B := pow.toCut) (g' := g) hr
      have : pow.rs.length = 6 := rfl
      omega
    rcases h with h | h | h
    · rcases Nat.lt_or_ge r 5 with h5 | h5
      · exact reg0_not_own hpre hS hA hstd hrt1 h5 hr hi h
      · exact hblk r h5 b n hr i hi h
    · obtain ⟨-, hlt, hsr⟩ := callee_out hpre hSr hrsp h
      rcases Nat.lt_or_ge r 5 with h5 | h5
      · rcases reg0_cases hpre hA hstd h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
        · obtain ⟨hS0, hS1⟩ := stack_facts hpre
          have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
          rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] at hlt
          omega
        · exact (hmine i hi).2.2 hsr
      · obtain rfl : r = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact newBlk_not_stack hpre hnb hi hsr
    · exact h
  · -- after the call
    have h22 : gC [] [(.rax, 22)] [] E0 st2.data 22 = reg st2.data .rax := rfl
    have h21 : gC [] [(.rax, 22)] [] E0 st2.data 21 = g 21 := rfl
    rw [h22, h21]
    have hrdi : (reg st1.data .rdi).toNat = 544 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; rfl
    rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
    · exact .inl ⟨h0, by rw [hl2, hl]⟩
    · rw [hrdi] at hl2 hH hal8
      refine .inr ⟨h0, by rw [hl2, hl], ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
        hal8 3 (by decide) (by decide)⟩
      rcases (hH.2.2 i hi).1 with h | h | h
      · exact (hrt1.2.2 _ h)
      · exact .inr (unm_of_kept hk0 h)
      · exact h.elim

/-- **After `malloc(544)`**: a null block ends at `handle_alloc_error`; a block is the leaf. -/
theorem post2_step (hp : Placed code k) (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) blk2 (PB2 rt σ0 m0) g' st') st := by
  obtain ⟨hdf, hn0, h8, hval, σ2, hrt, hnb1, hcase⟩ := hA.p
  have hstd : Std0 post2 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 22 ≠ 0 := fun h => by
      have := (zero_test 22 hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8'⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    have hb5 : (blk2.regions (gOf [] (post2.envAt k g st.data)))[5]? = some (g 21, 8) := rfl
    refine .done _ (.inr ⟨_, hA.next (B := blk2) hm hpc (σ := []) (p := 6) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hpre hS (by decide +kernel) (base17 hA))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hn0, h8, h8', hval, σ2, hrt.frame (R := fun _ => False)
        (fun a _ => hsame a) (fun _ h => h.elim), hnb1.kept hk, hnb', hl⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 22) (n := 544) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 6 := by
        have := regions_lt (B := blk2.toCut) hb2
        have : blk2.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r2 5 with h5 | h5
      · have hb2' : (post2.envAt k g st.data).regions[r2]? = some (b2, n2) := by
          rw [← region_same (c := post2) (c' := blk2) (d' := st'.data) hstd (by decide +kernel) h5]
          exact hb2
        obtain ⟨hn2, he2⟩ := reg0_ok hpre hS hA hstd h5 hb2'
        exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
      · obtain rfl : r2 = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        have hd := hrt.2.1.2
        unfold LiveDisjoint at hd
        rw [hl, List.pairwise_cons] at hd
        exact hd.1 _ (List.mem_cons_self ..)
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Col
