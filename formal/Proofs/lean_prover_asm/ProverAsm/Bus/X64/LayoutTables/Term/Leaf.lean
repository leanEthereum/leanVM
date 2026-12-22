module

public import ProverAsm.Bus.X64.LayoutTables.Term.Entry

/-!
# `col` and `prod`: tests, regions, blocks and the exit

What the walks of a function that builds a `Form::term` share: a zero test's branch (`zero_test`), a
constant from its words (`esAt_const`), the regions every cut has (`reg0_ok`, `region_same`), a word
a leaf did not write (`known_byte`), RSP's alignment (`align_ok`), the blocks `malloc` handed out
(`blk_ok`, `newBlk_step`, `newBlk_not_stack`, `apart_of_new`), the words a leaf wrote (`usize_leaf`),
the exit's frame (`exit_frame`) and the one-key leaf's entries and blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Term

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- The `E` whose limbs are three words. -/
def ofWords (a b c : BitVec 64) : E := ⟨⟨UInt64.ofBitVec a⟩, ⟨UInt64.ofBitVec b⟩, ⟨UInt64.ofBitVec c⟩⟩


/-- The ranges of a cut and of the exit's writes: on the frame below the return address, on regions of `W`,
or on a born region, each within its region. -/
def ExOk (F : Nat) (W : List Nat) (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  (c.dirty ++ lim).all fun q => (q.1 == 0 && decide (q.2.2 ≤ F)) ||
    ((W.contains q.1 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1))

section
variable [Host] {k : Nat} {rt : Runtime} {S F N : Nat} {W : List Nat} {xs : List (BitVec 64 × Nat)}
  {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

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
/-- The `E` of an `E`'s limbs. -/
theorem ofWords_limbs (x : E) :
    ofWords x.c0.lane.toBitVec x.c1.lane.toBitVec x.c2.lane.toBitVec = x := by
  cases x; rfl

omit [Host] in
/-- `E::ONE` is `gpow(0)`. -/
theorem one_eq_gpow0 : ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = gpowRs 0 := by
  decide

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
theorem reg0_ok (hC : Ctx rt F S xs σ0 m0) (hstd : StdCut F N W xs σ0 S m0 c g) {d : MachineData}
    {i : Nat} (hi : i < N) {b : BitVec 64} {n : Nat} (h : (c.envAt k g d).regions[i]? = some (b, n)) :
    0 < n ∧ ∀ j < n, (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 j) := by
  rcases hstd.cases hi h with ⟨-, rfl, rfl⟩ | ⟨-, hn, -, hmine⟩
  · refine ⟨by omega, fun j hj => ?_⟩
    obtain ⟨h1, h2, -⟩ := frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2
    exact ⟨h1, h2⟩
  · exact ⟨hn, fun j hj => ⟨(hmine j hj).1, (hmine j hj).2.1⟩⟩

/-- Two `Std0` cuts with the same ghosts have the same first five regions. -/
theorem region_same {c' : Cut2} (hc : Std0 F c = true) (hc' : Std0 F c' = true) {d d' : MachineData}
    {i : Nat} (hi : i < 5) : (c'.envAt k g d').regions[i]? = (c.envAt k g d).regions[i]? := by
  rw [region_get hc' hi, region_get hc hi]

/-- **A leaf's byte of a word the cut knows** that the leaf did not write. -/
theorem known_byte (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) {Sy : SState} {d' : MachineData}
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

/-- **The frame's offsets `os` at a cut are 16-byte aligned**, each 8 past a multiple of 16 in a frame of a
multiple of 16 bytes, RSP 8 past a multiple of 16 at the entry, the cut's region 0 the frame. -/
theorem align_ok (hC : Ctx rt F S xs σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hF : F % 16 = 0)
    {os : List Nat} (hos : ∀ o ∈ os, o % 16 = 8 ∧ o ≤ F)
    (hfr : (c.regions g)[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8))
    {d : MachineData} : ∀ q ∈ alignAt os, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  have hb : (c.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 F := Env.base_eq (env := c.envAt k g d) hfr
  intro q hq
  simp only [alignAt, alignFactAt, List.mem_map] at hq
  obtain ⟨o, ho, rfl⟩ := hq
  obtain ⟨ho8, hoF⟩ := hos o ho
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 o) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, hb, show BitVec.ofInt 64 o = BitVec.ofNat 64 o from rfl, frame_toNat hC (by omega)]
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  omega

/-- A live block the call allocated: below `2^64` bytes, apart from the GOT slots, none of it the
runtime's. -/
theorem blk_ok {σ : RtState} {d d' : MachineData} (hrt : RtOk rt σ0 m0 σ d) {b : BitVec 64} {n : Nat}
    (hn : n < 2 ^ 64) (hl : (b, n) ∈ σ.live) (hnb : NewBlk σ0 m0 σ d' b n) :
    n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) :=
  ⟨hn, hrt.1.2.2.2 _ hl, fun i hi => (hnb.2.2 i hi).2⟩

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
theorem newBlk_not_stack (hC : Ctx rt F S xs σ0 m0) {σ : RtState} {d : MachineData} {b : BitVec 64}
    {n : Nat} (h : NewBlk σ0 m0 σ d b n) {i : Nat} (hi : i < n) :
    ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  obtain ⟨hm, ho⟩ := stack_ok hC hs
  rcases (h.2.2 i hi).1 with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- A leaf's bytes of a write of `w` bytes. -/
theorem bytes_at {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n off w : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + w ≤ n) (hw : ∀ t < w, findWrite r (off + t) Sy.mem = some (v, t)) :
    ∀ t < w, m.dmem.get? (b + BitVec.ofNat 64 off + BitVec.ofNat 64 t) =
      some (byteOf (v.eval env) t) := by
  intro t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
  unfold memByte
  rw [hw t ht]

/-- A `usize` a leaf wrote: the word at `off` of region `r`. -/
theorem usize_leaf {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) Sy.mem = some (v, t)) :
    UsizeAt m.dmem (b + BitVec.ofNat 64 off) (v.eval env).toNat :=
  usizeAt_of_bytes (bytes_at hm hb hoff hw)

/-- **The exit's frame**: memory changes only on the runtime's memory, the scratch stack, the bytes `R`
of the regions of `W`, `xs`, and what was not data memory. -/
theorem exit_frame (hC : Ctx rt F S xs σ0 m0)
    (hA : At2 k m0 F (Out F xs σ0 S m0) (Hp σ0 m0) c P g st) (hstd : StdCut F N W xs σ0 S m0 c g)
    {R : BitVec 64 → Prop}
    (hR : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → ∀ j < n, R (b + BitVec.ofNat 64 j))
    {lim : List (Nat × Nat × Nat)} (hx : ExOk F W c lim = true)
    (h : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out F xs σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨ R a ∨ InRegions xs a ∨
      (m0.dmem.get? a).isNone) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hout : ∀ a, Out F xs σ0 S m0 a → σ0.own a ∨ scratch m0 S a ∨ R a ∨ InRegions xs a ∨
      (m0.dmem.get? a).isNone := fun a h =>
    (out_scratch hC h).elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inl h)))
  refine h.mono fun a h => ?_
  rcases h with h | h | h | h
  · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    have hnw := hA.wf.noWrap q.1 b sz hb
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    simp only [ExOk, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_eq_mem] at hx
    rcases hx q hq with ⟨hq0, hqs⟩ | ⟨hw | hborn, hqs⟩
    · rw [hq0, hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hlo] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · rw [sizeAt_of hb'] at hqs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      exact .inr (.inr (.inl (hR q.1 hw b sz hb' i hi)))
    · rw [sizeAt_of hb'] at hqs
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
      rcases hA.born q.1 hborn b sz hb' i hi with h | h
      · exact hout _ h
      · exact .inr (.inr (.inr (.inr (by rw [h]; rfl))))
  · exact h.elim .inl fun h => .inr (.inr (.inr (.inr h)))
  · exact hout a h
  · exact .inr (.inr (.inr (.inr h)))

/-- **The exit's frame at a `Std0` cut**: memory changes only on the runtime's memory, the scratch stack,
the result and what was not data memory. -/
theorem exit_frame_res (hT : TermPre rt S σ0 m0) (hC : Ctx rt F S [] σ0 m0)
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 F c = true)
    {lim : List (Nat × Nat × Nat)} (hx : ExOk F [1] c lim = true)
    (h : SameOutside m0.dmem st'.data.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hp σ0 m0 g q ∨ Out F [] σ0 S m0 q ∨ Unm m0 q)) :
    SameOutside m0.dmem st'.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨
      InRange (reg m0 .rdi) 24 a ∨ (m0.dmem.get? a).isNone) := by
  have hstd := std0_cut hT hC hA hc
  obtain ⟨-, h5, -⟩ := base0 hA hc
  have hnw : NoWrap (reg m0 .rdi) 24 := ((pre_parts hT).2.2.2.2.1.1 (reg m0 .rdi, 24) (by simp)).1.1
  refine (exit_frame hC hA hstd (R := InRange (reg m0 .rdi) 24) (fun i hi b n hb j hj => ?_) hx h).mono
    fun a h => h.imp_right (Or.imp_right (Or.imp_right fun h => h.resolve_left not_inRegions_nil))
  simp only [List.mem_singleton] at hi
  subst hi
  rw [Cut.regions_get, rs_get hc (by decide)] at hb
  simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h5]
  unfold InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A block the call allocated, handed out as `NewBlocks` says. -/
theorem handed_of (hC : Ctx rt F S xs σ0 m0) {σ : RtState} {d m' : MachineData} {b : BitVec 64}
    {n : Nat} (h : NewBlk σ0 m0 σ d b n) (hk : Kept d.dmem m'.dmem) :
    Handed S σ0 σ (fun _ => False) m0 m' b n :=
  ⟨fun i hi => hk _ (h.1 i hi), h.2.1, fun i hi =>
    ⟨(h.2.2 i hi).1.imp id .inl, (h.2.2 i hi).2, newBlk_not_stack hC h hi⟩⟩

omit [Host] in
/-- The one-key leaf's entries and blocks. -/
theorem leaf_entries (a : BitVec 64) (key : Buf × List Nat × E) :
    (Node.mk a [key] []).entries = [key.2] := by
  simp [Node.entries, Node.weave]

/-! ## A `Form` from its words -/

omit [Host] in
theorem off_add (a : BitVec 64) (o k : Nat) : off (a + BitVec.ofNat 64 o) k = a + BitVec.ofNat 64 (o + k) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- **A `Vec`'s header from its three words.** -/
theorem vecHdrAt_words {d : DataMem} {a : BitVec 64} {o : Nat} {b : Buf} {n : Nat}
    (h0 : UsizeAt d (a + BitVec.ofNat 64 o) b.cap) (h8 : UsizeAt d (a + BitVec.ofNat 64 (o + 8)) b.ptr.toNat)
    (h16 : UsizeAt d (a + BitVec.ofNat 64 (o + 16)) n) (hle : n ≤ b.cap) (hcap : b.cap < 2 ^ 63)
    (hnz : b.ptr ≠ 0) (hal : b.ptr.toNat % 8 = 0) : VecHdrAt d (a + BitVec.ofNat 64 o) b n :=
  ⟨h0, by rwa [off_add], by rwa [off_add], hle, hcap, hnz, hal⟩

omit [Host] in
/-- **A one-key leaf from its words**: parent `0`, the key, the value, the length `1`. -/
theorem leafAt {d : DataMem} {a : BitVec 64} {key : Buf} {ks : List Nat} {v : E}
    (h0 : UsizeAt d (a + BitVec.ofNat 64 0) 0) (hk : UsizesAt d (a + BitVec.ofNat 64 8) key ks)
    (hv : EsAt d (a + BitVec.ofNat 64 272) [v])
    (hlen : ∀ t < 2, d.get? (a + BitVec.ofNat 64 (538 + t)) = some (byteOf (BitVec.ofNat 64 1) t)) :
    NodeAt d 0 none (.mk a [(key, ks, v)] []) := by
  have hl : ∀ t < 2, d.get? (off a 538 + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 1) t) :=
    fun t ht => by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hlen t ht
  unfold NodeAt
  refine ⟨by simp, ⟨fun t ht => by rw [hl t ht]; rfl, ?_⟩, by simpa using h0, fun i hi => ?_, fun _ => rfl,
    fun h => absurd h (by decide)⟩
  · unfold wordOf
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [hl 0 (by decide), hl 1 (by decide)]
    simp [byteOf]
  · match i, hi with
    | 0, _ => exact ⟨hk, hv⟩

omit [Host] in
/-- **A one-term `Form` from its words**: the root `n`, a leaf, at height `0`, its one entry the term. -/
theorem formAt_words {d : DataMem} {a : BitVec 64} {o : Nat} {f : FormRs} {n : Node}
    (h0 : UsizeAt d (a + BitVec.ofNat 64 o) n.addr.toNat) (h8 : UsizeAt d (a + BitVec.ofNat 64 (o + 8)) 0)
    (h16 : UsizeAt d (a + BitVec.ofNat 64 (o + 16)) 1) (hn : NodeAt d 0 none n) (hl : f.terms.length = 1)
    (he : n.entries = f.terms) : FormAt d (a + BitVec.ofNat 64 o) f (some n) :=
  ⟨0, h0, by rwa [off_add], by rw [off_add, hl]; exact h16, hn, he⟩

omit [Host] in
theorem leaf_blocks (a p : BitVec 64) {cap : Nat} (hc : cap ≠ 0) (key : List Nat × E) :
    (Node.mk a [(⟨cap, p⟩, key)] []).blocks = [(a, 544), (p, 8 * cap)] := by
  simp [Node.blocks, Node.size, Buf.block, hc]
end

end

end ProverAsm.Bus.X64.LayoutTables.Term
