module

public import X86.Pilot.FromSumsWalks
public import X86.Pilot.EqTableSerialOuter
public import X86.Pilot.FieldDot
public import X86.Cfg.Tac2
public import X86.Cfg.Tac2Kit

/-!
# `DeferredBytecodeClaim::from_sums`: the contract

`from_sums(bytecode_point, sums)` (`crates/aggregation/src/deferred.rs`): `bytecode_value(sums, &point)`, that is
`dot(&eq_table_serial(&point[..10]), sums)`, then `Self { bytecode_point, bytecode_value }`. LTO passes the output
(40 bytes: the point's `Vec`, then the value's words) in RDI, the point's `Vec` by reference in RSI (moved: its 24
bytes are copied), `sums` in RDX:RCX. The binary checks `point.len() > 9` (else `ud2`), calls `eq_table_serial` with a
`Vec` slot in its frame, `field::dot` on the table and `sums`, frees the table, and stores the result.

The value is `FieldDot.rv md` for the machine `md` at `dot`'s entry, whose slices `DotOk` describes: the table
`eqT (ptV m) 10` (`eq_table_serial`'s model of the point's first ten coordinates) and `sums` as at the entry, with
`G_SPILL` as at the entry. The frame `R 80 m` holds the callees' return slot, the table's `Vec` at 8, the pushes from
32 and the return address at 80; the precondition maps `W 1024 m` below it (`Stk 1024`), which holds every callee's
stack (`dot` uses 944 bytes below its return address).
-/

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El eqT TblAt)

@[expose] public section

/-- The output, the point's `Vec`, `sums` and its length. -/
def outOf (m : MachineData) : BitVec 64 := reg m .rdi
def pvOf (m : MachineData) : BitVec 64 := reg m .rsi
def sP (m : MachineData) : BitVec 64 := reg m .rdx
def sN (m : MachineData) : Nat := (reg m .rcx).toNat
/-- The point's pointer and length; coordinate `k`'s words. -/
def ptP (m : MachineData) : BitVec 64 := word m.dmem (pvOf m + BitVec.ofNat 64 8)
def ptLen (m : MachineData) : Nat := (word m.dmem (pvOf m + BitVec.ofNat 64 16)).toNat
def ptV (m : MachineData) (k : Nat) : El :=
  (word m.dmem (ptP m + BitVec.ofNat 64 (16 * k)), word m.dmem (ptP m + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8))

/-- The caller's words in the frame: the pushes, the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(32, reg m .rbx), (40, reg m .r12), (48, reg m .r13), (56, reg m .r14), (64, reg m .r15), (72, reg m .rbp),
    (80, word m.dmem (rspOf m))]

theorem eqT_congr {r r' : Nat → El} : ∀ {n : Nat}, (∀ k < n, r k = r' k) → ∀ j, eqT r n j = eqT r' n j
  | 0, _, _ => rfl
  | n + 1, h, j => by
    have ih := eqT_congr (n := n) fun k hk => h k (by omega)
    simp only [eqT, ih, h n (by omega)]

section
variable [XHost]

/-- What `field::dot` read, `md` the machine at its entry: the table `eqT (ptV m) 10` and `sums` as at the entry,
both of 1024 elements, and `G_SPILL` as at the entry. -/
structure DotOk (m md : MachineData) : Prop where
  n : FieldDot.nOf md = 1024
  b : FieldDot.bP md = sP m
  mn : FieldDot.mOf md = 1024
  eq : ∀ j < 1024, FieldDot.eW md.dmem (FieldDot.aP md) j 0 = (eqT (ptV m) 10 j).1 ∧
    FieldDot.eW md.dmem (FieldDot.aP md) j 1 = (eqT (ptV m) 10 j).2
  s : ∀ i < 1024, ∀ h < 2, FieldDot.eW md.dmem (sP m) i h = FieldDot.eW m.dmem (sP m) i h
  g : FieldDot.gOf md = word128 m.dmem FieldMul.tableAddr

variable [AllocModel]

/-- The precondition: the stack below the return address for every callee (`Stk 1024`); the point's `Vec`, its
first ten coordinates (`point.len() ≥ 10`), the output, `sums` (1024 elements), `eq_table_serial`'s reduction table
(`G_SPILL`, 16-byte aligned) and `field::mul`'s `G_SPILL` table, data memory, not wrapping, apart from the stack and
the registry; the output apart from the point's `Vec`. -/
structure Pre (m : MachineData) : Prop where
  stk : Stk 1024 m
  pvMap : Mapped m.dmem (pvOf m) 24
  pvNw : NoWrap (pvOf m) 24
  pvW : Apart (pvOf m) 24 (W 1024 m) (stack + 1032)
  pvG : Apart (pvOf m) 24 base size
  len : 10 ≤ ptLen m
  rMap : Mapped m.dmem (ptP m) 160
  rNw : NoWrap (ptP m) 160
  rW : Apart (ptP m) 160 (W 1024 m) (stack + 1032)
  rG : Apart (ptP m) 160 base size
  oMap : Mapped m.dmem (outOf m) 40
  oNw : NoWrap (outOf m) 40
  oW : Apart (outOf m) 40 (W 1024 m) (stack + 1032)
  oG : Apart (outOf m) 40 base size
  oPv : Apart (outOf m) 40 (pvOf m) 24
  sn : sN m = 1024
  sMap : Mapped m.dmem (sP m) 16384
  sNw : NoWrap (sP m) 16384
  sW : Apart (sP m) 16384 (W 1024 m) (stack + 1032)
  sG : Apart (sP m) 16384 base size
  tMap : Mapped m.dmem EqTableSerial.T 16
  tNw : NoWrap EqTableSerial.T 16
  tAl : EqTableSerial.T.toNat % 16 = 0
  t0 : word m.dmem EqTableSerial.T = BitVec.ofNat 64 X86.Pilot.VecLanes.G0
  t1 : word m.dmem (EqTableSerial.T + BitVec.ofNat 64 8) = BitVec.ofNat 64 X86.Pilot.VecLanes.G1
  tW : Apart EqTableSerial.T 16 (W 1024 m) (stack + 1032)
  tG : Apart EqTableSerial.T 16 base size
  fMap : Mapped m.dmem FieldMul.tableAddr 16
  fNw : NoWrap FieldMul.tableAddr 16
  fAl : FieldMul.tableAddr.toNat % 2 ^ 4 = 0
  fW : Apart FieldMul.tableAddr 16 (W 1024 m) (stack + 1032)
  fG : Apart FieldMul.tableAddr 16 base size

/-- The postcondition: the output holds the point's `Vec` and `dot(eq_table_serial(point[..10]), sums)` (`DotOk`);
every byte outside the output, the registry and the stack below the return address as it was; the registry's
entries at data memory kept; the callee-saved registers and data memory kept. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (outOf m) = word m.dmem (pvOf m) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 8) = word m.dmem (pvOf m + BitVec.ofNat 64 8) ∧
    word m'.dmem (outOf m + BitVec.ofNat 64 16) = word m.dmem (pvOf m + BitVec.ofNat 64 16) ∧
    (∃ md, DotOk m md ∧ word m'.dmem (outOf m + BitVec.ofNat 64 24) = FieldDot.rv md 0 ∧
      word m'.dmem (outOf m + BitVec.ofNat 64 32) = FieldDot.rv md 1) ∧
    SameOutside m.dmem m'.dmem (fun a => InRange (outOf m) 40 a ∨ InRange base size a ∨
      InRange (W 1024 m) (stack + 1024) a) ∧
    (∀ a, (m.dmem.get? a).isSome → live m'.dmem a = live m.dmem a) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The callees' stack: the window below the pushes. -/
def Cs (m : MachineData) (a : BitVec 64) : Prop := InRange (W 1024 m) (stack + 976) a

/-- What may change before the table is freed: the table, the registry, the stack below the return address. -/
def Fr (m : MachineData) (q a : BitVec 64) : Prop :=
  InRange q 16384 a ∨ InRange base size a ∨ InRange (W 1024 m) (stack + 1024) a

/-! ## Places as numbers -/

theorem geo {m : MachineData} (hpre : Pre m) :
    stack + 1024 ≤ (rspOf m).toNat ∧ (W 1024 m).toNat = (rspOf m).toNat - (stack + 1024) ∧
      (R 80 m).toNat = (rspOf m).toNat - 80 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hs := hpre.stk
  have hs0 := hs.sp
  have hw := hs.wNw
  unfold NoWrap at hw
  have e1 : (W 1024 m).toNat = (rspOf m).toNat - (stack + 1024) := toNat_below hs0
  exact ⟨hs0, e1, toNat_below (by omega), by omega⟩

/-- A part of the window, the frame and the return address. -/
theorem win_part {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 1024) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped d b n ∧ NoWrap b n := by
  obtain ⟨g0, g1, -, -⟩ := geo hpre
  exact part_ok hpre.stk.wMap hpre.stk.wNw hk (by omega) (by omega)

/-- The frame: mapped, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R 80 m) 88 ∧ NoWrap (R 80 m) 88 := by
  obtain ⟨g0, -, g2, -⟩ := geo hpre
  exact win_part hpre hk (by omega) (by omega)

/-- A range apart from the window misses every byte of it. -/
theorem notW {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (ha : Apart a n (W 1024 m) (stack + 1032)) {i : Nat} (hi : i < n) {L : Nat} (hL : L ≤ stack + 1032) :
    ¬InRange (W 1024 m) L (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart (ha.mono (Nat.le_refl _) hL) hn (hpre.stk.wNw.mono hL) hi

/-- A range apart from the window is apart from the frame and the return address. -/
theorem apartR {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat}
    (ha : Apart a n (W 1024 m) (stack + 1032)) : Apart a n (R 80 m) 88 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  unfold Apart at ha ⊢
  omega

/-- A range apart from the window misses the frame's bytes. -/
theorem notR {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (ha : Apart a n (W 1024 m) (stack + 1032)) {i : Nat} (hi : i < n) {L : Nat} (hL : L ≤ 88) :
    ¬InRange (R 80 m) L (a + BitVec.ofNat 64 i) :=
  not_inRange_of_apart ((apartR hpre ha).mono (Nat.le_refl _) hL) hn ((frame_ok hpre fun _ h => h).2.mono hL) hi

/-- A byte of a range inside the window's first `L` bytes is a byte of them. -/
theorem inW_sub {m : MachineData} (hpre : Pre m) {L : Nat} (hL : L ≤ stack + 1032) {b a : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 1024) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat - (stack + 1024) + L)
    (h : InRange b n a) : InRange (W 1024 m) L a := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega), g1]
  omega

/-- The frame apart from the registry. -/
theorem apartRG {m : MachineData} (hpre : Pre m) : Apart (R 80 m) 88 base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have wG := hpre.stk.wG
  unfold Apart at wG ⊢
  rw [g2]
  rw [g1] at wG
  omega

/-- The registry kept by a change in the frame. -/
theorem live_frame {m : MachineData} (hpre : Pre m) {d d' : DataMem} {L : Nat} (hL : L ≤ 88)
    (hf : SameOutside d d' (InRange (R 80 m) L)) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun _ hi h =>
    not_inRange_of_apart ((apartRG hpre).symm.mono (Nat.le_refl _) hL) base_nw
      ((frame_ok hpre fun _ h => h).2.mono hL) hi h

/-- A word of a range apart from the window and the registry, mapped at the entry, through a frame `Fr`. -/
theorem keepFr {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d d' : DataMem} (hF : Fresh d d' q 16384)
    (hk : Kept m.dmem d) {d2 : DataMem} (hf : SameOutside m.dmem d2 (Fr m q)) {a : BitVec 64} {L : Nat}
    (hm : Mapped m.dmem a L) (hn : NoWrap a L) (hg : Apart a L base size) (hw : Apart a L (W 1024 m) (stack + 1032))
    {o : Nat} (h8 : o + 8 ≤ L) : word d2 (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h)
  · exact RustAlloc.not_fresh hF (hk _ (hm _ (by omega))) h
  · exact not_inRange_of_apart hg hn base_nw (by omega) h
  · exact notW hpre hn hw (by omega) (by omega) h

end

end

end X86.Pilot.FromSums
