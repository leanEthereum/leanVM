module

public import X86.Pilot.EqTabModel
public import X86.Pilot.AllocZeroed
public import X86.Pilot.RustAlloc
public import X86.Pilot.FromElemUsize

/-!
# `multilinear::eq_table`: the points of the inline serial loop

From `calloc`'s return (`AtB`) through the outer heads (`OHead`, level `i` next) and the inner heads (`IHead`, turn `t`
of level `i`) to the recursive call (`AtRec`): `low` is the fresh block `q` of 16384 bytes, its entries the levels'
tables (`EqTableSerial.eqT`, `midT`); every byte outside the stack, the registry and what was not data memory as at the
entry (`Fr`).
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Pilot.EqTableSerial (El mulEl eqT midT TblAt outOf rP nOf rV lenOf szOf blk lane0)
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

/-- `r_i` in XMM1 as one 128-bit load leaves it; `r_i`'s words' XOR below its high word in XMM2. -/
def aVal (m : MachineData) (i : Nat) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ ((rV m i).2 ++ (rV m i).1)).zeroExtend 512
def a2Val (m : MachineData) (i : Nat) : BitVec 512 := VBin.apply .xor .W128 (aVal m i) (lane0 (rV m i).2)

/-- The registers the loop's heads hold. -/
structure Regs (m : MachineData) (q : BitVec 64) (i : Nat) (d : MachineData) : Prop where
  rax : reg d .rax = q + BitVec.ofNat 64 8
  rbx : reg d .rbx = reg m .rdx
  rcx : reg d .rcx = BitVec.ofNat 64 (16 * i)
  rdx : reg d .rdx = BitVec.ofNat 64 16
  rsi : reg d .rsi = rP m
  rdi : reg d .rdi = BitVec.ofNat 64 i
  r12 : reg d .r12 = q
  r15 : reg d .r15 = outOf m

section
variable [AllocModel]

/-- What every point past `calloc` keeps: `low`, live; the registry; the frame. -/
structure Com (D : Nat) (m : MachineData) (q : BitVec 64) (d : MachineData) : Prop where
  q0 : q ≠ 0
  fresh : Fresh m.dmem d.dmem q 16384
  lq : live d.dmem q = some 16384
  lv : ∀ p, p ≠ q → live d.dmem p = live m.dmem p
  frame : SameOutside m.dmem d.dmem (Fr D m)
  cf : CallFrame m (B m) (ws m) d
  cs : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r

end

section
variable [XHostV] [AllocModel]

/-- Where `calloc` returns, its block zeroed. -/
structure AtB (D k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  rax : reg st.data .rax = q
  com : Com D m q st.data
  zero : ∀ i < 16384, st.data.dmem.get? (q + BitVec.ofNat 64 i) = some 0
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = outOf m
  r14 : reg st.data .r14 = rP m
  rbx : reg st.data .rbx = reg m .rdx

/-- At the outer head, level `i` next. -/
structure OHead (D k : Nat) (m : MachineData) (q : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 33)
  lt : i < 10
  regs : Regs m q i st.data
  com : Com D m q st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  v0 : st.data.zmms.get512 .mm0 = tVal
  tbl : TblAt st.data.dmem q (eqT (rV m) i) 1024

/-- At the inner head, turn `t` of level `i`. -/
structure IHead (D k : Nat) (m : MachineData) (q : BitVec 64) (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  lt : i < 10
  tl : t < 2 ^ i
  regs : Regs m q i st.data
  r8 : reg st.data .r8 = BitVec.ofNat 64 (16 * 2 ^ i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (2 ^ i - t)
  r10 : reg st.data .r10 = q + BitVec.ofNat 64 (16 * t + 8)
  v1 : st.data.zmms.get512 .mm1 = aVal m i
  v2 : st.data.zmms.get512 .mm2 = a2Val m i
  com : Com D m q st.data
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  v0 : st.data.zmms.get512 .mm0 = tVal
  tbl : TblAt st.data.dmem q (midT (rV m) i t) 1024

/-- At the recursive call `eq_table(&r[10..])`, its output `high` at `B + 56`. -/
structure AtRec (D k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Labels.label selfL
  ret : retOf st.data = Host.addrOf (k + 85)
  rsp : rspOf st.data = B m
  rdi : reg st.data .rdi = B m + BitVec.ofNat 64 56
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 56
  rsi : reg st.data .rsi = rP m + BitVec.ofNat 64 160
  rdx : reg st.data .rdx = BitVec.ofNat 64 (nOf m - 10)
  rbx : reg st.data .rbx = reg m .rdx
  r12 : reg st.data .r12 = q
  r15 : reg st.data .r15 = outOf m
  com : Com D m q st.data
  tbl : TblAt st.data.dmem q (eqT (rV m) 10) 1024

/-! ## Kept words -/

/-- **A word kept**: a range of the entry's data memory apart from the stack and the registry keeps its words through
`Fr`. -/
theorem keepW {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem} (hf : SameOutside m.dmem d (Fr D m))
    {a : BitVec 64} {L : Nat} (hm : Mapped m.dmem a L) (hn : NoWrap a L) (hg : Apart a L base size)
    (hw : Apart a L (K D m) (Z D (nOf m) + 8)) {o : Nat} (h8 : o + 8 ≤ L) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h)
  · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.wNw.mono (by omega)) (by omega) h
  · exact not_inRange_of_apart hg hn base_nw (by omega) h
  · have := hm (o + j) (by omega)
    rw [h] at this
    exact absurd this (by decide)

/-- A table's words through `Fr`. -/
theorem Tbl.words {D : Nat} {m : MachineData} (hpre : Pre D m) {t : BitVec 64} (ht : Tbl D m t) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr D m)) :
    word d t = BitVec.ofNat 64 VecLanes.G0 ∧ word d (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
  have e0 := keepW hpre hf ht.map ht.nw ht.g ht.win (o := 0) (by decide)
  have e8 := keepW hpre hf ht.map ht.nw ht.g ht.win (o := 8) (by decide)
  rw [BitVec.add_zero] at e0
  exact ⟨e0.trans ht.w0, e8.trans ht.w1⟩

/-- `r_k`'s words through `Fr`. -/
theorem rWords {D : Nat} {m : MachineData} (hpre : Pre D m) {d : DataMem} (hf : SameOutside m.dmem d (Fr D m))
    {k : Nat} (hk : k < nOf m) :
    word d (rP m + BitVec.ofNat 64 (16 * k)) = (rV m k).1 ∧
      word d (rP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) = (rV m k).2 := by
  have e0 := keepW hpre hf hpre.rMap hpre.rNw hpre.rG hpre.rW (o := 16 * k) (by omega)
  have e8 := keepW hpre hf hpre.rMap hpre.rNw hpre.rG hpre.rW (o := 16 * k + 8) (by omega)
  refine ⟨e0, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, e8]
  show _ = word m.dmem (rP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [XHostV] [AllocModel] in
/-- A byte not data memory after a `Kept` was not before. -/
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} (h : d'.get? a = none) : d.get? a = none := by
  cases e : d.get? a with
  | none => rfl
  | some v =>
    have := hk a (by rw [e]; rfl)
    rw [h] at this
    exact absurd this (by decide)

omit [XHostV] in
/-- A fresh block's bytes were not data memory. -/
theorem fresh_none {d d' : DataMem} {p a : BitVec 64} {n : Nat} (hF : Fresh d d' p n) (h : InRange p n a) :
    d.get? a = none := by
  have e := hF.2.1 _ h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e

omit [XHostV] in
/-- `low` apart from every range the entry maps. -/
theorem Com.apart {D : Nat} {m : MachineData} {q : BitVec 64} {d : MachineData} (hc : Com D m q d) {a : BitVec 64}
    {L : Nat} (hm : Mapped m.dmem a L) (hL : 0 < L) (hn : NoWrap a L) : Apart q 16384 a L :=
  AllocZeroed.fresh_apart hc.fresh (by decide) hm hL hn

end

/-- The pushed registers' words, as the frame keeps them. -/
theorem popsW {m d : MachineData} (hcf : CallFrame m (B m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 120 ∧ word d.dmem (B m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩

/-- The callee-saved registers not pushed. -/
theorem keep_cs {m d : MachineData} (h : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r) :
    ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → d.regs.get64 q = m.regs.get64 q := by
  intro q hq hn
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp [pops]) hn
  · exact h _ (by simp)
  · exact absurd (by simp [pops]) hn
  · exact h _ (by simp)
  · exact absurd (by simp [pops]) hn
  · exact absurd (by simp [pops]) hn

end

end X86.Pilot.EqTab
