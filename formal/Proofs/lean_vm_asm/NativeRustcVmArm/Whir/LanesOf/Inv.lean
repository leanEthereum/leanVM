module

public import NativeRustcVmArm.Whir.LanesOf.Exec

/-!
# `lanes_of`'s states

The model decodes cubic triples at later levels and reverses scalar words at level zero.
The invariants record the decoded prefix and keep the unread row disjoint from all writes.
-/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (Region wordOf ewOf)

@[expose] public section

/-- The row. -/
def rowOf (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
/-- The lanes. -/
def outOf (m0 : MachineData) : BitVec 64 := m0.regs.X3.toBitVec
/-- The row's word count. -/
def lenOf (m0 : MachineData) : Nat := m0.regs.X2.toNat
/-- The number of complete triples. -/
def nOf (m0 : MachineData) : Nat := lenOf m0 / 3
/-- The reversal's four-lane turns. -/
def qOf (m0 : MachineData) : Nat := lenOf m0 / 4
/-- The row's word `i` at the entry. -/
def rowW (m0 : MachineData) (i : Nat) : UInt64 :=
  wordOf m0.dmem (rowOf m0 + BitVec.ofNat 64 (8 * i))
/-- Level `0`'s lane `j`: the row's words reversed. -/
def revL (m0 : MachineData) (j : Nat) : EW := EW.ofK (rowW m0 (lenOf m0 - 1 - j))
/-- A later level's lane `j`: the row's triple `j`. -/
def tripleL (m0 : MachineData) (j : Nat) : EW := ⟨rowW m0 (3 * j), rowW m0 (3 * j + 1), rowW m0 (3 * j + 2)⟩
/-- The model's lanes. -/
def lanesM (m0 : MachineData) : Array EW :=
  NativeVm.Model.lanesOf m0.regs.X0.toNat (wordSlice m0 (rowOf m0) (lenOf m0))
/-- The output. -/
def outs (m0 : MachineData) : List Region := [⟨outOf m0, lanesBytes⟩]

/-- A state of the body: no frame. -/
abbrev Fr (m0 st : MachineData) : Prop := Frame m0 0 lanesOfStack [] (outs m0) st

/-- The lanes `f` below `c` written. -/
def Lanes (m0 : MachineData) (f : Nat → EW) (c : Nat) (st : MachineData) : Prop :=
  ∀ j < c, NativeRustcVm.EWAt st.dmem (outOf m0 + BitVec.ofNat 64 (24 * j)) (f j)

/-- What every state keeps. -/
structure Body (m0 : MachineData) (f : Nat → EW) (c : Nat) (st : MachineData) : Prop where
  fr : Fr m0 st
  lanes : Lanes m0 f c st
  x1 : st.regs.X1 = m0.regs.X1
  x3 : st.regs.X3 = m0.regs.X3
  x30 : st.regs.X30 = m0.regs.X30

/-- Later levels: one complete triple per iteration. -/
structure CpLoop (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 (tripleL m0) i st
  x2 : st.regs.X2.toNat = nOf m0
  x8 : st.regs.X8.toNat = nOf m0 - i
  x9 : st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (24 * i + 16)
  x10 : st.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * i + 16)
  hi : i < nOf m0

/-- Level zero: four reversed scalar embeddings per iteration. -/
structure RvLoop (m0 : MachineData) (j : Nat) (st : MachineData) : Prop where
  body : Body m0 (revL m0) (4 * j) st
  x2 : st.regs.X2.toNat = lenOf m0
  x10 : st.regs.X10.toNat = lenOf m0
  x11 : st.regs.X11.toNat = 4 * qOf m0
  x14 : st.regs.X14.toNat = 4 * qOf m0 - 4 * j
  x13 : st.regs.X13.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * lenOf m0 - 16 - 32 * j)
  x12 : st.regs.X12.toBitVec = outOf m0 + BitVec.ofNat 64 (96 * j + 48)
  x8 : st.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (96 * qOf m0)
  x9 : st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 4 * qOf m0))
  hj : j < qOf m0

/-- Scalar tail dispatch at lane `e`. -/
structure RvTail (m0 : MachineData) (e : Nat) (st : MachineData) : Prop where
  body : Body m0 (revL m0) e st
  x2 : st.regs.X2.toNat = lenOf m0
  x8 : st.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * e)
  x9 : st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - e))
  he : e < lenOf m0

/-- Scalar tail loop head. -/
structure Rv1Loop (m0 : MachineData) (i : Nat) (st : MachineData) : Prop where
  body : Body m0 (revL m0) i st
  x2 : st.regs.X2.toNat = lenOf m0
  x8 : st.regs.X8.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * i)
  x10 : st.regs.X10.toBitVec = outOf m0 + BitVec.ofNat 64 (24 * lenOf m0)
  x9 : st.regs.X9.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 1 - i))
  x11 : st.regs.X11.toBitVec = rowOf m0 + BitVec.ofNat 64 (8 * (lenOf m0 - 1 - i))
  hi : i < lenOf m0

/-- `b13`: the `n` lanes `f` written. -/
structure Done (m0 : MachineData) (f : Nat → EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m0 f n st
  x2 : st.regs.X2.toNat = n

end

public section

theorem pre_parts {m0 : MachineData} (hpre : LanesOfPre m0) :
    WhirIn m0 (rowOf m0) (8 * lenOf m0) 0 ∧ WhirIn m0 (outOf m0) lanesBytes 0 ∧
      NativeRustcVm.Apart (outOf m0) lanesBytes (rowOf m0) (8 * lenOf m0) :=
  hpre.2

theorem pre_len {m0 : MachineData} (hpre : LanesOfPre m0) : lenOf m0 < 65 := by
  have := hpre.1; unfold NativeRustcVm.Transcript.maxLeafWords at this; unfold lenOf; omega

theorem lanesBytes_eq : lanesBytes = 1536 := rfl

/-! ## The model -/

/-- **Level `0`'s lanes**: the row reversed. -/
theorem lanes_rev {m0 : MachineData} (h0 : m0.regs.X0.toNat = 0) :
    (lanesM m0).size = lenOf m0 ∧
      ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = revL m0 j := by
  have hs : (lanesM m0).size = lenOf m0 := by
    simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice]
  refine ⟨hs, fun j h ↦ ?_⟩
  rw [hs] at h
  simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice, revL, rowW, NativeRustcVm.wordsOf]

/-- **A later level's lanes**: the row's complete triples. -/
theorem lanes_triple {m0 : MachineData} (h0 : m0.regs.X0.toNat ≠ 0) :
    (lanesM m0).size = nOf m0 ∧
      ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = tripleL m0 j := by
  have hs : (lanesM m0).size = nOf m0 := by
    simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice, extRow, nOf]
  refine ⟨hs, fun j h ↦ ?_⟩
  rw [hs] at h
  have h1 : 3 * j + 2 < lenOf m0 := by unfold nOf at h; omega
  simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice, extRow, tripleL, rowW, NativeRustcVm.wordsOf,
    Array.getD_eq_getD_getElem?, h1, show 3 * j < lenOf m0 by omega, show 3 * j + 1 < lenOf m0 by omega]

/-! ## Frames and memory -/

section
variable {m0 st st' : MachineData}

theorem fr_entry : Fr m0 m0 := Frame.of_saved ⟨fun _ _ ↦ rfl, rfl, fun _ h ↦ h⟩ rfl

theorem Fr.saved (h : Fr m0 st) : Saved m0 st := by
  refine ⟨fun r hr ↦ h.regs r hr (by simp), ?_, h.kept⟩
  apply UInt64.toBitVec_inj.mp
  rw [h.sp]
  simp

/-- **The row's words** in a body: apart from the lanes. -/
theorem row_word (hpre : LanesOfPre m0) (hfr : Fr m0 st) {i : Nat} (hi : i < lenOf m0) :
    wordOf st.dmem (rowOf m0 + BitVec.ofNat 64 (8 * i)) = rowW m0 i := by
  obtain ⟨hrin, hoin, hap⟩ := pre_parts hpre
  refine NativeRustcVm.wordOf_congr fun b hb ↦ ?_
  rw [addr_add]
  refine hfr.get?_eq fun h ↦ h.elim (fun ⟨r, hr, hp⟩ ↦ ?_) (fun h ↦ ?_)
  · simp only [outs, List.mem_singleton] at hr
    subst hr
    exact not_inRange_of_apart hap.symm hrin.1.2 hoin.1.2 (by omega) hp
  · unfold InRange at h
    simp [lanesOfStack] at h

theorem Lanes.of_dmem {f : Nat → EW} {c : Nat} (h : Lanes m0 f c st) (hd : st'.dmem = st.dmem) :
    Lanes m0 f c st' := by
  unfold Lanes; rw [hd]; exact h

theorem lanes_zero (f : Nat → EW) : Lanes m0 f 0 st := fun _ h ↦ absurd h (by omega)

/-- **Lanes written** from `c`, `w` of them: the earlier ones kept. -/
theorem Lanes.extend {f : Nat → EW} {c w : Nat} (h : Lanes m0 f c st)
    (hnw : NativeRustcVm.NoWrap (outOf m0) 1536) (hcw : c + w ≤ 64)
    (hs : SameOutside st.dmem st'.dmem (InRange (outOf m0 + BitVec.ofNat 64 (24 * c)) (24 * w)))
    (hn : ∀ t < w,
      NativeRustcVm.EWAt st'.dmem (outOf m0 + BitVec.ofNat 64 (24 * (c + t))) (f (c + t))) :
    Lanes m0 f (c + w) st' := by
  intro j hj
  by_cases hjc : j < c
  · intro b hb
    have hb24 : b < 24 := by rwa [NativeRustcVm.length_ewBytes] at hb
    rw [hs _ fun hin ↦ ?_]
    · exact h j hjc b hb
    · unfold NativeRustcVm.NoWrap at hnw
      rw [addr_add, Sym.inRange_iff (NativeRustcVm.NoWrap.sub hnw (by omega)),
        toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)] at hin
      omega
  · have := hn (j - c) (by omega)
    rwa [show c + (j - c) = j by omega] at this

/-- A lane a block wrote: three consecutive words. -/
theorem Match.ewAt_write [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r o : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : o + 24 ≤ sz) {v0 v1 v2 : Sym}
    (hw0 : ∀ i < 8, findWrite r (o + i) S.mem = some (v0, i))
    (hw1 : ∀ i < 8, findWrite r (o + 8 + i) S.mem = some (v1, i))
    (hw2 : ∀ i < 8, findWrite r (o + 16 + i) S.mem = some (v2, i)) :
    NativeRustcVm.EWAt m.dmem (b + BitVec.ofNat 64 o)
      ⟨UInt64.ofBitVec (v0.eval env), UInt64.ofBitVec (v1.eval env), UInt64.ofBitVec (v2.eval env)⟩ := by
  rw [NativeRustcVm.ewAt_iff]
  refine ⟨Match.wordAt_write hm hb (by omega) hw0, ?_, ?_⟩ <;> rw [addr_add]
  · exact Match.wordAt_write hm hb (by omega) hw1
  · exact Match.wordAt_write hm hb (by omega) hw2

/-- A row word an environment loads: region `0` the row from word `o`. -/
theorem load_row (hpre : LanesOfPre m0) (hfr : Fr m0 st) {o t : Nat}
    {rest : List (BitVec 64 × Nat)} {n : Nat} (ht : o + t < lenOf m0) :
    (Env.ofMachine st ((rowOf m0 + BitVec.ofNat 64 (8 * o), n) :: rest)).load 0 (8 * t) 8 =
      (rowW m0 (o + t)).toBitVec := by
  rw [load8_eq]
  show (wordOf st.dmem (rowOf m0 + BitVec.ofNat 64 (8 * o) + BitVec.ofNat 64 (8 * t))).toBitVec = _
  rw [addr_add, show 8 * o + 8 * t = 8 * (o + t) by omega, row_word hpre hfr ht]

/-- A row word a block loaded: `load 0 off 8`, `off` the word `t`'s. -/
theorem load_eval [Kraken.Labels] (hpre : LanesOfPre m0) (hfr : Fr m0 st) {o t off : Nat}
    {rest : List (BitVec 64 × Nat)} {n : Nat} (hoff : off = 8 * t) (ht : o + t < lenOf m0) :
    UInt64.ofBitVec ((Sym.load 0 off 8).eval
      (Env.ofMachine st ((rowOf m0 + BitVec.ofNat 64 (8 * o), n) :: rest))) = rowW m0 (o + t) := by
  subst hoff
  show UInt64.ofBitVec ((Env.ofMachine st _).load 0 (8 * t) 8) = _
  rw [load_row hpre hfr ht]

/-- **A loop body's environment**: the row's `n` bytes from word `o`, the lanes' `n'` from lane
`c`. -/
theorem wf_two (hpre : LanesOfPre m0) (hfr : Fr m0 st) {o n c n' : Nat}
    (hrow : 8 * o + n ≤ 8 * lenOf m0) (hout : 24 * c + n' ≤ 1536) (hn : 0 < n) (hn' : 0 < n') :
    (Env.ofMachine st [(rowOf m0 + BitVec.ofNat 64 (8 * o), n),
      (outOf m0 + BitVec.ofNat 64 (24 * c), n')]).WF := by
  obtain ⟨hrin, hoin, hap⟩ := pre_parts hpre
  have hr := hfr.readable (Readable.sub hrin.1 hrow)
  have ho := hfr.readable (Readable.sub hoin.1 hout)
  refine Env.wf_of ⟨⟨hr.1, hr.2⟩, ⟨ho.1, ho.2⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  have h1 : (rowOf m0).toNat + 8 * lenOf m0 ≤ 2 ^ 64 := hrin.1.2
  have h2 : (outOf m0).toNat + 1536 ≤ 2 ^ 64 := hoin.1.2
  have hap' : (outOf m0).toNat + 1536 ≤ (rowOf m0).toNat ∨
      (rowOf m0).toNat + 8 * lenOf m0 ≤ (outOf m0).toNat := hap
  show Apart _ _ _ _
  unfold Apart
  rw [toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]
  omega

/-- A block writing lanes keeps a body: its writes in region `1`, the lanes from lane `c`. -/
theorem Fr.of_lanes [Kraken.Labels] {env : Env} {S₀ S₁ : SState} (hpre : LanesOfPre m0) (hb : Fr m0 st)
    (hm₀ : Match env S₀ st) (hm : Match env S₁ st') (hwf : env.WF) (hd : st.dmem = env.mem0)
    (hk : keepsRegs S₀ S₁ (freeRegs []) = true) {c n len : Nat}
    (hr : env.regions[1]? = some (outOf m0 + BitVec.ofNat 64 (24 * c), n)) (hlen : len ≤ n)
    (hall : ∀ w ∈ S₁.mem, w.r = 1 ∧ w.off + w.n ≤ len) (hc : 24 * c + len ≤ 1536) :
    Fr m0 st' :=
  hb.of_block hm₀ hm hwf hd hk hr hlen hall
    (fun p h ↦ .inl ⟨_, List.mem_singleton_self _,
      NativeRustcVm.InRange.of_sub h (pre_parts hpre).2.1.1.2 (by rw [lanesBytes_eq]; omega)⟩)
    (fun _ hq ↦ absurd hq List.not_mem_nil)

/-- A register-only block keeps a body. -/
theorem Fr.of_regsS [Kraken.Labels] {S₁ : SState} (hb : Fr m0 st)
    (hm : Match (Env.ofMachine st []) S₁ st') (hk : keepsRegs regsS S₁ (freeRegs []) = true)
    (hmem : S₁.mem = []) : Fr m0 st' :=
  hb.of_regs (match_nil st) hm (Env.wf_nil _) rfl hk hmem

/-- A register a block kept. -/
theorem reg_kept [Kraken.Labels] {regions : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine st regions) S st') {r : XReg} (h : S.reg r = some (.reg r)) :
    st'.regs.getXReg r = st.regs.getXReg r :=
  UInt64.toBitVec_inj.mp ((hm.regs r _ h).trans rfl)

/-- A register-only block keeps a body's lanes and registers. -/
theorem Body.of_regsS [Kraken.Labels] {f : Nat → EW} {c : Nat} {S₁ : SState} (hb : Body m0 f c st)
    (hm : Match (Env.ofMachine st []) S₁ st') (hk : keepsRegs regsS S₁ (freeRegs []) = true)
    (hmem : S₁.mem = []) (h1 : S₁.reg .X1 = some (.reg .X1)) (h3 : S₁.reg .X3 = some (.reg .X3))
    (h30 : S₁.reg .X30 = some (.reg .X30)) : Body m0 f c st' where
  fr := hb.fr.of_regsS hm hk hmem
  lanes := hb.lanes.of_dmem (hm.dmem_eq (Env.wf_nil _) hmem)
  x1 := (reg_kept hm h1).trans hb.x1
  x3 := (reg_kept hm h3).trans hb.x3
  x30 := (reg_kept hm h30).trans hb.x30

end

/-! ## The end -/

/-- **The postcondition**: the model's lanes, `n` of them, written; X0 `n`. -/
theorem post_some {m0 st : MachineData} {f : Nat → EW} {n : Nat} (hfr : Fr m0 st)
    (hl : Lanes m0 f n st) (hsz : (lanesM m0).size = n)
    (hf : ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = f j)
    (hx0 : st.regs.X0.toNat = n) : LanesOfPost m0 st := by
  refine ⟨hx0.trans hsz.symm, ?_, hfr.same, hfr.saved⟩
  show NativeRustcVm.EWsAt st.dmem (outOf m0) (lanesM m0).toList
  refine NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ ?_
  have hi' : i < (lanesM m0).size := by simpa using hi
  rw [Array.getElem_toList, hf i hi']
  exact hl i (by omega)

/-! ## Words -/

theorem bv_eq_toNat {x : BitVec 64} {v : UInt64} (h : x.toNat = v.toNat) : x = v.toBitVec :=
  BitVec.eq_of_toNat_eq (by simpa using h)

theorem ofInt_pos (c : Nat) : BitVec.ofInt 64 (c : Int) = BitVec.ofNat 64 c := rfl

/-- A pointer's negative offset. -/
theorem add_ofInt_neg (a : BitVec 64) {n c : Nat} {z : Int} (hz : z = -(c : Int)) (h : c ≤ n) :
    a + BitVec.ofNat 64 n + BitVec.ofInt 64 z = a + BitVec.ofNat 64 (n - c) := by
  subst hz
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sub_ofNat (a : BitVec 64) {n c : Nat} (h : c ≤ n) :
    a + BitVec.ofNat 64 n - BitVec.ofNat 64 c = a + BitVec.ofNat 64 (n - c) := by
  have e : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - c) + BitVec.ofNat 64 c := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel h]
  rw [e, ← BitVec.add_assoc, BitVec.add_sub_cancel]

theorem ofNat_sub_ofNat {n c : Nat} (h : c ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n - c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem shl_apply (x : BitVec 64) (n : Nat) :
    UnOp.apply (.shift .LSL n) .W64 x = BitVec.ofNat 64 (2 ^ n * x.toNat) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64, shiftW]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]

/-- Level `0`'s lane `c`: the row's word `o + u`, `0`. -/
theorem revL_of [Kraken.Labels] {env : Env} {m0 : MachineData} {o u c : Nat}
    (h : o + u = lenOf m0 - 1 - c) :
    (⟨rowW m0 (o + u), UInt64.ofBitVec ((Sym.lit 0).eval env),
      UInt64.ofBitVec ((Sym.lit 0).eval env)⟩ : EW) = revL m0 c := by
  rw [h]; rfl

theorem toNat_take' {w : Nat} (x : BitVec w) (n : Nat) : (x.take n).toNat = x.toNat % 2 ^ n := by
  simp [BitVec.take, BitVec.extractLsb'_toNat]

/-- `lsl #3` as rustc writes it (`ubfm #61, #60`). -/
theorem lsl3 (x : BitVec 64) : UnOp.apply (.ubfm 61 60) .W64 x = BitVec.ofNat 64 (8 * x.toNat) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, toNat_take', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- `lsl #4` as rustc writes it (`ubfm #60, #59`). -/
theorem lsr3 (x : BitVec 64) : UnOp.apply (.ubfm 3 63) .W64 x = BitVec.ofNat 64 (x.toNat / 8) := by
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  apply BitVec.eq_of_toNat_eq
  simp [evalUBFM, toNat_take', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

/-- Round a row length down to a multiple of four. -/
theorem and_mask4 (x : BitVec 64) (h : x.toNat < 65) :
    (x &&& BitVec.ofNat 64 4611686018427387900).toNat = 4 * (x.toNat / 4) := by
  have key : ∀ L < 65,
      (BitVec.ofNat 64 L &&& BitVec.ofNat 64 4611686018427387900).toNat = 4 * (L / 4) := by
    decide
  simpa using key x.toNat h

end

public section
variable [Host]

/-- Run a bounded loop to its exit. -/
theorem run_loop {L : Nat → MachineData → Prop} {Q : MachineState → Prop} {pc : Int64}
    (B : Nat) (hB : ∀ i st, L i st → i < B)
    (ht : ∀ i st, L i st →
      Eventually (step1 Host.exe) (fun s ↦ Q s ∨ (L (i + 1) s.data ∧ s.pc = pc)) ⟨st, pc⟩)
    {i : Nat} {st : MachineData} (h0 : L i st) : Eventually (step1 Host.exe) Q ⟨st, pc⟩ :=
  Sym.loop (tr := step1 Host.exe) (Q := Q)
    (fun n s ↦ ∃ i, n = B - i ∧ s.pc = pc ∧ L i s.data)
    (fun n s ⟨i, hn, hpc, hL⟩ ↦ by
      obtain ⟨d, pc'⟩ := s
      simp only at hpc
      subst hpc
      have := hB i d hL
      refine (ht i d hL).mono fun s' h ↦ ?_
      rcases h with h | ⟨hL', hpc'⟩
      · exact .inl h
      · exact .inr ⟨B - (i + 1), by omega, i + 1, rfl, hpc', hL'⟩)
    (n := B - i) ⟨i, rfl, rfl, h0⟩

/-- Continue from a state at `pc`. -/
theorem at_pc {P : MachineData → Prop} {R : MachineState → Prop} {pc : Int64}
    (h : ∀ st, P st → Eventually (step1 Host.exe) R ⟨st, pc⟩) {s : MachineState}
    (hs : P s.data ∧ s.pc = pc) : Eventually (step1 Host.exe) R s := by
  obtain ⟨d, pc'⟩ := s
  obtain ⟨hP, hpc⟩ := hs
  simp only at hpc
  subst hpc
  exact h d hP

end

end NativeRustcVmArm.Whir.LanesOf
