module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Copy
public import ProverAsm.Bus.X64.LayoutTables.Col.Alloc
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit

/-!
# `clone_subtree`: a leaf's copy

The leaf loop's state at key `i` (`Pl`): the copy so far a leaf at ghost 20 holding the source's
first `i` keys. A leaf's walk writes the leaf's words (`word16_of_bytes` its length) and reads the
source's (`src_word`, `src_len`); its ranges on the frame and the result are none of the copy's
(`lim_not_built`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_usize load_word)
open ProverAsm.Bus.X64.LayoutOf (DyingNext.zext16 DyingNext.cmp_ult DyingNext.cmp_eq DyingNext.and_self)

set_option Elab.async false

@[expose] public section

/-- At `ll i`: the source a leaf (height `0`) with a key `i`; the copy so far the leaf at ghost 20,
holding the source's first `i` keys. -/
def Pl [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ i < (keysOf n).length ∧ ∃ σ ks,
    Built rt σ0 m0 σ d 0 (.mk (g 20) ks []) [] ∧ ks.map (·.2) = ((keysOf n).take i).map (·.2)

/-- A node at height `0` has no children. -/
theorem size_leaf' {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × E)} {edges : List Node} (hn : NodeAt d 0 par (.mk a keys edges)) :
    edges = [] := by
  rw [NodeAt.eq_def] at hn
  exact hn.2.2.2.2.1 rfl

/-- A word of two bytes from its bytes. -/
theorem word16_of_bytes {d : DataMem} {a : BitVec 64} {v : Nat} (hv : v < 2 ^ 16)
    (h : ∀ t < 2, d.get? (a + BitVec.ofNat 64 t) = some (byteOf (BitVec.ofNat 64 v) t)) :
    WordAt d a 2 v := by
  refine ⟨fun t ht => by rw [h t ht]; rfl, ?_⟩
  unfold wordOf
  rw [show List.range 2 = [0, 1] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h 0 (by decide),
    h 1 (by decide), Option.getD_some, byteOf, BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  omega

/-- **A two-byte word a leaf wrote**: the literal `v` at `o` of region `r`. -/
theorem word16_wrote [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {r : Nat} {b : BitVec 64} {n o v : Nat} (hb : env.regions[r]? = some (b, n)) (hoff : o + 2 ≤ n)
    (hv : v < 2 ^ 16) (hw : ∀ t < 2, findWrite r (o + t) Sy.mem = some (.lit v, t)) :
    WordAt m.dmem (off b o) 2 v :=
  word16_of_bytes hv fun t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (o + t) (by omega)]
    unfold memByte
    rw [hw t ht]
    rfl

/-- `cmpw $0` of a value below `2^16`. -/
theorem cmp_eq16_zero {v : Nat} (hv : v < 2 ^ 16) :
    CmpOp.apply .eq .W16 (BitVec.ofNat 64 v) (BitVec.ofNat 64 0) = decide (v = 0) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : v = 0
  · subst h; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- Ranges on the frame (below the return address) or the result. -/
def LimFR (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24))

/-- **A byte of a range on the frame or the result** was data memory at the entry and not the
runtime's: none of the copy's. -/
theorem lim_not_built (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    {lim : List (Nat × Nat × Nat)} (hl : LimFR lim = true) {d : MachineData} {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨h17, h5, -⟩ := base0 hA hc
  have hlo := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [LimFR, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hl
  rcases hl q hq with ⟨hq0, hqs⟩ | ⟨hq1, hqs⟩
  · rw [hq0, region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h17, hlo] at h1 h2
    obtain ⟨hm, ho, -⟩ := frame_ok hC (a := a) (by omega) (by omega)
    exact ⟨hm, ho⟩
  · rw [hq1, region_get hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h5] at h1 h2
    have hnw := ((pre_parts hpre).2.2.2.2.2.2.2.2.2.1 _ List.mem_cons_self).1.1
    unfold NoWrap at hnw
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := a) (n := 24) (by omega) (by omega)
    exact ⟨(res_mine hpre hS hi).1, (res_mine hpre hS hi).2.1⟩

/-- **A callee entered 192 bytes down touches no region of a standard cut**: not the runtime's,
not the callee's scratch stack (the frame is above it, the rest off the stack), the regions from
`5` on blocks of the copy. -/
theorem call_apart (hC : Ctx rt 192 S [] σ0 m0) (hstd : StdCut 192 5 [1] [] σ0 S m0 c g) {Sr : Nat}
    (hSr : Sr + 192 ≤ S) {σ : RtState} {d d1 : MachineData} {t : Node} {xs : List (BitVec 64 × Nat)}
    (hB : Built rt σ0 m0 σ d h t xs) (hrt : RtOk rt σ0 m0 σ d1)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 192) {D : MachineData}
    (hblk : ∀ r, 5 ≤ r → ∀ b sz, (c.envAt k g D).regions[r]? = some (b, sz) → ∀ i < sz,
      InRegions (xs ++ t.blocks) (b + BitVec.ofNat 64 i))
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → False) :
    ∀ (r : Nat) (b : BitVec 64) (sz : Nat), (c.envAt k g D).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 Sr (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i)) := by
  intro r b sz hr i hi h
  rcases Nat.lt_or_ge r 5 with h5 | h5
  · rcases h with h | h | h
    · exact reg0_not_own hC hstd hrt h5 hr hi h
    · have ho := callee_out hC hSr hd h
      rcases hstd.cases h5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
      · have := (frame_in hC hi).1
        omega
      · exact (hmine i hi).2.2.1 ho.2.2
    · exact hG _ h
  · obtain ⟨hb0, hno, -⟩ := built_byte hB (hblk r h5 b sz hr i hi)
    rcases h with h | h | h
    · exact hno h
    · obtain ⟨hm, ho⟩ := stack_ok hC (callee_out hC hSr hd h).2.2
      rcases hb0 with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
    · exact hG _ h

/-- **A byte of the copy's blocks is none of the callee's scratch stack.** -/
theorem built_not_scratch (hC : Ctx rt 192 S [] σ0 m0) {Sr : Nat} (hSr : Sr + 192 ≤ S) {σ : RtState}
    {d d1 : MachineData} {t : Node} {xs : List (BitVec 64 × Nat)} (hB : Built rt σ0 m0 σ d h t xs)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 192) {a : BitVec 64}
    (ha : InRegions (xs ++ t.blocks) a) : ¬scratch d1 Sr a := fun hs => by
  obtain ⟨hm, ho⟩ := stack_ok hC (callee_out hC hSr hd hs).2.2
  rcases (built_byte hB ha).1 with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

omit [Host] in
/-- `cmpq` of `i + 1` with the source's length. -/
theorem cond_next [Kraken.Labels] {env : Env} {K i : Nat} (hK : K < 2 ^ 16) (hi : i + 1 < 2 ^ 16)
    (hl : env.load 4 538 2 = BitVec.ofNat 64 K) :
    (SBool.cmp .ult .W64 (.lit (i + 1)) (.un (.zext .W16) .W32 (.load 4 538 2))).eval env =
      decide (i + 1 < K) := by
  simp only [SBool.eval, Sym.eval]
  rw [hl, DyingNext.zext16 hK, DyingNext.cmp_ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

omit [Host] in
/-- `testq` of a loaded word. -/
theorem cond_zero_load [Kraken.Labels] {env : Env} {o L : Nat} (hL : L < 2 ^ 64)
    (hl : env.load 4 o 8 = BitVec.ofNat 64 L) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.load 4 o 8) (.load 4 o 8)) (.lit 0)).eval env =
      decide (L = 0) := by
  simp only [SBool.eval, Sym.eval, DyingNext.cmp_eq, DyingNext.and_self]
  rw [hl]
  by_cases h : L = 0
  · subst h; rfl
  · rw [decide_eq_false h, beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- The source's region at a cut: region 4, the source node. -/
theorem src_region (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st)
    (hpre : ClonePre rt S σ0 h par n m0) {sz : Nat} (h4 : c.rs[4]? = some (4, sz)) {d : MachineData} :
    (c.envAt k g d).regions[4]? = some (n.addr, sz) := by
  show (c.regions g)[4]? = _
  rw [Cut.regions_get, h4]
  simp only [Option.map_some]
  rw [show g 4 = n.addr from (hA.fixed.regs .rsi).trans (pre_parts hpre).2.2.2.1]

/-- **A word of the source a cut loads**: the source's memory is the entry's. -/
theorem src_word (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st)
    (hpre : ClonePre rt S σ0 h par n m0) {sz : Nat} (h4 : c.rs[4]? = some (4, sz)) {o v : Nat}
    (hu : UsizeAt st.data.dmem (off n.addr o) v) : (c.envAt k g st.data).load 4 o 8 = BitVec.ofNat 64 v :=
  load_usize (by rw [Env.base_eq (src_region hA hpre h4)]; exact hu)

/-! ## A key appended to the leaf -/

/-- A leaf's ranges: on the frame, the result, or the ranges of key `i`'s append to the leaf
(region 5). -/
def LimPush (i : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (q.1 == 5 && decide (q.2.1 ≤ q.2.2) && decide (q.2.2 ≤ 544) &&
      (appendW i []).contains (q.2.1, q.2.2 - q.2.1))

/-- **A byte of a leaf's ranges**: the entry's (the frame's, the result's), or the append's. -/
theorem push_cases (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true) {d : MachineData}
    (h5 : (c.envAt k g d).regions[5]? = some (g 20, 544)) (hnw : NoWrap (g 20) 544) {i : Nat}
    {lim : List (Nat × Nat × Nat)} (hl : LimPush i lim = true) {a : BitVec 64}
    (ha : InLim (c.envAt k g d) lim a) :
    ((m0.dmem.get? a).isSome ∧ ¬σ0.own a) ∨ InW (g 20) (appendW i []) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_eq_mem] at hq'
  rcases hq' with (⟨h0, hs⟩ | ⟨h1', hs⟩) | ⟨⟨⟨h5', hle⟩, h544⟩, hw⟩
  · exact .inl (lim_not_built hpre hS hA hc (lim := [q]) (by simp [LimFR, h0, hs])
      ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · exact .inl (lim_not_built hpre hS hA hc (lim := [q]) (by simp [LimFR, h1', hs])
      ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rw [h5', h5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    refine .inr ⟨_, hw, (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩ <;>
      simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

/-- An append of key `i`: the key's words `cap`, `ptr` and `len`, the value's three words `v 0`,
`v 1`, `v 2`. -/
def keyWs (i : Nat) (cap ptr len : Sym) (v : Nat → Sym) : List (Nat × Sym) :=
  [(8 + 24 * i, cap), (16 + 24 * i, ptr), (24 + 24 * i, len), (272 + 24 * i, v 0),
    (280 + 24 * i, v 1), (288 + 24 * i, v 2)]

/-- A leaf's value words: the source's key `i`'s. -/
def srcVal (i j : Nat) : Sym := .load 4 (272 + 24 * i + 8 * j) 8

/-- The append's writes in `S`, the length `i + 1`. -/
def PushOk (i : Nat) (cap ptr len : Sym) (v : Nat → Sym) (S : SState) : Bool :=
  ((keyWs i cap ptr len v).all fun w => (List.range 8).all fun t => findWrite 5 (w.1 + t) S.mem == some (w.2, t)) &&
    (List.range 2).all fun t => findWrite 5 (538 + t) S.mem == some (.lit (i + 1), t)

omit [Host] in
theorem pushOk_word {i : Nat} {cap ptr len : Sym} {v : Nat → Sym} {Sy : SState}
    (h : PushOk i cap ptr len v Sy = true) {w : Nat × Sym} (hw : w ∈ keyWs i cap ptr len v) :
    ∀ t < 8, findWrite 5 (w.1 + t) Sy.mem = some (w.2, t) := by
  intro t ht
  simp only [PushOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.1 w hw t ht

omit [Host] in
theorem pushOk_len {i : Nat} {cap ptr len : Sym} {v : Nat → Sym} {Sy : SState}
    (h : PushOk i cap ptr len v Sy = true) :
    ∀ t < 2, findWrite 5 (538 + t) Sy.mem = some (.lit (i + 1), t) := by
  intro t ht
  simp only [PushOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h.2 t ht

omit [Host] in
theorem off_off (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

/-- **The append's words** in a node's block (region 5): the length, key `i` in its buffer `p`, the
value. -/
theorem push_words {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {b : BitVec 64}
    {sz : Nat} (hb : env.regions[5]? = some (b, sz)) (h544 : 544 ≤ sz) (hnw : NoWrap b sz) {i : Nat}
    (hi : i < 11) {cap ptr len : Sym} {v : Nat → Sym} (hpush : PushOk i cap ptr len v Sy = true)
    {key : Buf × List Nat × E} {p : BitVec 64}
    (hcap : (cap.eval env).toNat = key.2.1.length) (hlen : (len.eval env).toNat = key.2.1.length)
    (hptr : ptr.eval env = p) (hp0 : p ≠ 0) (hp8 : p.toNat % 8 = 0) (hL : key.2.1.length < 2 ^ 63)
    (hbuf : ∀ j (hj : j < key.2.1.length), UsizeAt m.dmem (off p (8 * j)) key.2.1[j])
    (hv : ∀ j : Fin 3, (v j.val).eval env = BitVec.ofNat 64 (key.2.2.limb j).lane.toNat) :
    WordAt m.dmem (off b 538) 2 (i + 1) ∧
      UsizesAt m.dmem (off b (8 + 24 * i)) ⟨key.2.1.length, p⟩ key.2.1 ∧
      EsAt m.dmem (off b (272 + 24 * i)) [key.2.2] := by
  have hwr := fun w hw => usize_wrote (o := (w : Nat × Sym).1) (v := w.2) hm hb ?_ (pushOk_word hpush hw)
  rotate_left
  · simp only [keyWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  refine ⟨word16_wrote (o := 538) hm hb (by omega) (by omega) (pushOk_len hpush), ?_, ?_⟩
  · have w0 := hwr (8 + 24 * i, cap) (by simp [keyWs])
    have w8 := hwr (16 + 24 * i, ptr) (by simp [keyWs])
    have w16 := hwr (24 + 24 * i, len) (by simp [keyWs])
    dsimp only at w0 w8 w16
    rw [hcap] at w0
    rw [hlen] at w16
    rw [hptr] at w8
    refine ⟨⟨w0, ?_, ?_, le_refl _, hL, hp0, hp8⟩, hbuf⟩
    · rw [off_off, show 8 + 24 * i + 8 = 16 + 24 * i by omega]; exact w8
    · rw [off_off, show 8 + 24 * i + 16 = 24 + 24 * i by omega]; exact w16
  · refine Col.esAt_of_limbs ?_ fun j => ?_
    · unfold NoWrap at hnw ⊢
      rw [off, toNat_add_ofNat _ _ (by omega)]; omega
    · have hw' := hwr (272 + 24 * i + 8 * j.val, v j.val) (by
        obtain ⟨j, hj⟩ := j
        match j, hj with
        | 0, _ => simp [keyWs]
        | 1, _ => simp [keyWs]; omega
        | 2, _ => simp [keyWs]; omega)
      dsimp only at hw'
      rw [hv j, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (key.2.2.limb j).lane.toNat_lt, ← off_off] at hw'
      exact hw'

/-- **Key `i` appended to the leaf copy** by a leaf: its buffer `p` of length `L` holding the
source's key, the source's value. -/
theorem push_leaf (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    (h4 : c.rs[4]? = some (4, 544)) (h5r : c.rs[5]? = some (20, 544)) (h6 : c.rs.length = 6)
    {σ : RtState} {ks : List (Buf × List Nat × E)} {xs : List (BitVec 64 × Nat)}
    (hB : Built rt σ0 m0 σ st.data 0 (.mk (g 20) ks []) xs) (hi : ks.length < 11)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimPush ks.length lim = true)
    {cap ptr len : Sym} (hpush : PushOk ks.length cap ptr len (srcVal ks.length) Sy = true)
    {key : Buf × List Nat × E} (hkey : (keysOf n)[ks.length]? = some key) {p : BitVec 64}
    (hcap : (cap.eval (c.envAt k g st.data)).toNat = key.2.1.length)
    (hlen : (len.eval (c.envAt k g st.data)).toNat = key.2.1.length)
    (hptr : ptr.eval (c.envAt k g st.data) = p) (hp0 : p ≠ 0) (hp8 : p.toNat % 8 = 0)
    (hL : key.2.1.length < 2 ^ 63)
    (hbuf : ∀ j (hj : j < key.2.1.length), UsizeAt st'.data.dmem (off p (8 * j)) key.2.1[j])
    (hxs : xs.Perm ((⟨key.2.1.length, p⟩ : Buf).block 8)) :
    Built rt σ0 m0 σ st'.data 0 (.mk (g 20) (ks ++ [(⟨key.2.1.length, p⟩, key.2.1, key.2.2)]) []) [] := by
  have hC := ctx hpre hS
  have hstd := std_cut hpre hS hA hc (n := n) fun x sz hx => by
    rw [h4] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    obtain ⟨a, keys, es⟩ := n
    have hes := size_leaf' (src_at hpre hS hA hc)
    subst hes
    exact ⟨rfl, by rw [blocks_mk]; exact List.mem_cons_self, by decide⟩
  have hb5 : (c.envAt k g st.data).regions[5]? = some (g 20, 544) := by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, h5r]; rfl
  have hb5' : ∀ d, (c.envAt k g d).regions[5]? = some (g 20, 544) := fun d => by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, h5r]; rfl
  have hmem5 : (g 20, 544) ∈ xs ++ (Node.mk (g 20) ks []).blocks :=
    List.mem_append_right _ (by rw [blocks_mk]; exact List.mem_cons_self)
  obtain ⟨hlive5, hnb5⟩ := built_live hB hmem5
  have hnw5 : NoWrap (g 20) 544 := hnb5.2.1
  have hrt := hB.1
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hwl : WriteOk 5 [1] c lim = true := by
    simp only [LimPush, WriteOk, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
    intro q hq
    rcases hl q hq with (⟨h0, hs⟩ | ⟨h1, hs⟩) | ⟨⟨⟨h5, -⟩, hs⟩, -⟩
    · refine ⟨.inl (.inl h0), ?_⟩
      rw [h0, sizeAt_of (show (c.regions g)[0]? = some _ from hstd.frame)]; omega
    · refine ⟨.inl (.inr h1), ?_⟩
      rw [h1, sizeAt_of (show (c.regions g)[1]? = some (reg m0 .rdi, 24) by
        rw [Cut.regions_get, rs_get hc (by decide)]
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some]
        rw [(base0 hA hc).2.1])]
      omega
    · refine ⟨.inr (by omega), ?_⟩
      rw [h5, sizeAt_of (show (c.regions g)[5]? = some (g 20, 544) from hb5)]; exact hs
  have hrt' : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC hA hstd hm hw hwl hrt fun r hr b sz hb => by
    have : r < 6 := by have := regions_lt (B := c.toCut) (g' := g) hb; omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact Col.blk_ok hrt (by norm_num) hlive5 hnb5
  -- the source's key `i` and value at the cut
  obtain ⟨a, keys, es⟩ := n
  have hsrc := src_at hpre hS hA hc
  have hes := size_leaf' hsrc
  subst hes
  have hik : ks.length < keys.length := (List.getElem?_eq_some_iff.mp hkey).1
  have hkk : keys[ks.length] = key := (List.getElem?_eq_some_iff.mp hkey).2
  rw [NodeAt.eq_def] at hsrc
  have hval := (hsrc.2.2.2.1 ks.length hik).2
  rw [hkk] at hval
  obtain ⟨hlen', hkey', hv⟩ := push_words hm hb5 le_rfl hnw5 hi hpush hcap hlen hptr hp0 hp8 hL hbuf
    fun j => by
      have hlimb := Col.esAt_limb hval j
      rw [← off, off_off] at hlimb
      exact src_word hA hpre h4 hlimb
  refine built_push hB hi ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ hrt' hk
    (R := fun q => (m0.dmem.get? q).isSome ∧ ¬σ0.own q)
    ((hm.sameOutside_within hA.wf hw).mono fun q hq => push_cases hpre hS hA hc (hb5' _) hnw5 hl hq)
    (fun q hq hin => not_built hB hq.1 hq.2 (inRegions_right hin)) hlen' hkey' hv (fun c hc => by cases hc) ?_
  simpa using hxs

/-! ## The return of a leaf copy -/

/-- The result's words a `ret` leaf wrote: the node (region 5), the height `hv`, the count `kv`. -/
def ResW (hv kv : Sym) (Sy : SState) : Bool :=
  (List.range 8).all fun t => findWrite 1 (0 + t) Sy.mem == some (.ptr 5 0, t) &&
    findWrite 1 (8 + t) Sy.mem == some (hv, t) && findWrite 1 (16 + t) Sy.mem == some (kv, t)

/-- A leaf's result: the height `0`, the count `K`. -/
abbrev ResOk (K : Nat) : SState → Bool := ResW (.lit 0) (.lit K)

omit [Host] in
theorem resW_at {hv kv : Sym} {Sy : SState} (h : ResW hv kv Sy = true) :
    (∀ t < 8, findWrite 1 (0 + t) Sy.mem = some (.ptr 5 0, t)) ∧
      (∀ t < 8, findWrite 1 (8 + t) Sy.mem = some (hv, t)) ∧
      ∀ t < 8, findWrite 1 (16 + t) Sy.mem = some (kv, t) := by
  simp only [ResW, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨fun t ht => (h t ht).1.1, fun t ht => (h t ht).1.2, fun t ht => (h t ht).2⟩

omit [Host] in
theorem map_take_succ {α β : Type} {l : List α} {i : Nat} (hi : i < l.length) (f : α → β) :
    (l.take (i + 1)).map f = (l.take i).map f ++ [f l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
  rfl

/-- **The return of a leaf copy** holding all the source's keys: `ClonePost`. -/
theorem leaf_done (hpre : ClonePre rt S σ0 0 par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) c P g st) (hc : Std0 c = true)
    (h5r : c.rs[5]? = some (20, 544)) {Sy : SState} {st' : MachineState}
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hex : exitOk 192 c.toCut Sy (.var 16) lim = true) (hx : ExOk c lim = true) {K : Nat}
    (hres : ResOk K Sy = true) {σ : RtState} {ks : List (Buf × List Nat × E)}
    (hB : Built rt σ0 m0 σ st'.data 0 (.mk (g 20) ks []) [])
    (hks : ks.map (·.2) = (keysOf n).map (·.2)) (hK : ks.length = K) (hdf : st'.data.df = false) :
    Done rt S σ0 0 n m0 st' := by
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
  obtain ⟨w0, w8, w16⟩ := resW_at hres
  have hb1 : (c.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hc (by decide), ← (base0 hA hc).2.1]; rfl
  have hb5 : (c.envAt k g st.data).regions[5]? = some (g 20, 544) := by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, h5r]; rfl
  have r0 := usize_wrote (o := 0) hm hb1 (by decide) w0
  have r8 := usize_wrote (o := 8) hm hb1 (by decide) w8
  have r16 := usize_wrote (o := 16) hm hb1 (by decide) w16
  have hp5 : (Sym.ptr 5 0).eval (c.envAt k g st.data) = g 20 := by
    show (c.envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb5]; exact BitVec.add_zero _
  rw [hp5, show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at r0
  change UsizeAt _ _ 0 at r8
  change UsizeAt _ _ (BitVec.ofNat 64 K).toNat at r16
  obtain ⟨a, keys, es⟩ := n
  have hes := size_leaf' (pre_parts hpre).2.2.2.2.2.1
  subst hes
  have hKl : K = keys.length := by
    rw [← hK]; simpa [keysOf] using congrArg List.length hks
  have hK64 : K < 2 ^ 64 := by
    have := (pre_parts hpre).2.2.2.2.2.2.1
    simp only [count_mk, List.map_nil, List.sum_nil, Nat.zero_add] at this
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK64] at r16
  exact exit_post hpre hS hA hc hx e1 e2 e3 e4 hB r0 r8
    (by simpa [count_mk, hKl] using r16) (entries_copy hks rfl) hdf

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
