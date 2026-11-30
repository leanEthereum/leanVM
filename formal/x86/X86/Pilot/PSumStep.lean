module

public import X86.Pilot.PSumKeep
public import X86.Pilot.PSumChunk
public import X86.Pilot.ADEqT
public import X86.Pilot.EqTableSerialLanes

/-!
# `sumcheck::product_sumcheck`: what the call steps share

The frame's words through region 0 (`load0`), a walk's writes in region 0 as `Scr` (`scr_r0`), `field::mul`'s table
as at the entry at every cut (`tbl_at`), its precondition at a call from the body (`fmPre`), its product as `mulX`
(`prod_eq`).
-/

namespace X86.Pilot.PSumStep

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR ImgByte ImgApart)

@[expose] public section

theorem lcpi301 : ((X86.Code.image.find ".LCPI301_0").map fun p => usizes p.1) = some 16 := by decide +kernel

section
variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
/-- Region 0's offset `o + 16` is the frame's offset `o`. -/
theorem r0_add (m : MachineData) (o : Nat) : r0 m + BitVec.ofNat 64 (o + 16) = B m + BitVec.ofNat 64 o := by
  rw [b_r0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]

/-- **A frame word through region 0.** -/
theorem load0 {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) (ret : BitVec 64) {o : Nat}
    {v : BitVec 64} (hv : (o, v) ∈ svWs m ++ rWs m) (ho : o + 16 + 8 ≤ 232) :
    (E0 m st ret).load 0 (o + 16) 8 = v := by
  rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 ho, r0_add]
  exact bd.ws _ hv

/-- A frame word through region 0, at any offset. -/
theorem load0' {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) (ret : BitVec 64) {o : Nat}
    (ho : o + 16 + 8 ≤ 232) : (E0 m st ret).load 0 (o + 16) 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := by
  rw [load_eq (r := 0) rfl (r0_ok hpre bd).1 ho, r0_add]

/-- **A walk's writes in region 0** below the body's RSP or in the frame's scratch are `Scr`. -/
theorem scr_r0 {m : MachineData} (hpre : Pre m) {lo hi : Nat} (h : lo ≤ hi ∧ hi ≤ 16 ∨ 112 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 168)
    {q : BitVec 64} (hq : InRange (r0 m + BitVec.ofNat 64 lo) (hi - lo) q) : Scr m q := by
  obtain ⟨hsp, hhi, -, hr, -, -, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega), hr]; omega), toNat_add_ofNat _ _ (by omega), hr] at hq
  rw [scr_iff hpre]
  omega

/-- The walk's frame: `SameOutside` over its region-0 writes `[lo, hi)`, as `Scr`. -/
theorem walk_scr {m : MachineData} (hpre : Pre m) {st : MachineState} (bd : Body m st) {ret : BitVec 64}
    {S : SState} {d : MachineData} (hm : Match (E0 m st ret) S d) {lo hi : Nat}
    (hw : writesWithin S [(0, lo, hi)] = true) (h : lo ≤ hi ∧ hi ≤ 16 ∨ 112 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 168) :
    SameOutside st.data.dmem d.dmem (Scr m) :=
  (hm.sameOutside_range (e0_wf hpre bd ret) hw (r := 0) (sz := 232) (lo := lo) (hi := hi) rfl
    ((r0_ok hpre bd).2.mono (by omega)) (by simp [List.all_cons])).mono fun _ hq => scr_r0 hpre h hq

/-! ## `field::mul` -/

omit [AllocModel] in
/-- `field::mul`'s table: a byte of the image. -/
theorem tbl_img {i : Nat} (hi : i < 16) : ImgByte (FieldMul.tableAddr + BitVec.ofNat 64 i) :=
  ADEqT.imgByte_of lcpi301 (by decide) hi

/-- The image misses what the call writes and the entry's blocks. -/
theorem img_notWr {m : MachineData} (hpre : Pre m) {q : BitVec 64} (hq : ImgByte q) :
    ¬InAny (wrL m) q ∧ ¬Blk0 m q := by
  have h := hpre.imgSep q hq
  exact ⟨fun h' => h (PSumKeep.inAny_append.mpr (.inl h')), fun h' => h (PSumKeep.inAny_append.mpr (.inr h'))⟩

/-- **`field::mul`'s table as at the entry, `G_SPILL`, at every cut.** -/
theorem tbl_at {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m))
    (hko : KeptOut m.dmem d (Blk0 m)) :
    Mapped d FieldMul.tableAddr 16 ∧ word128 d FieldMul.tableAddr = EqTableSerial.gSpill := by
  obtain ⟨hM, hG⟩ := ImageFacts.fieldMul_table hpre.img
  have hn : ∀ i < 16, ¬Wr m (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi hw => by
    obtain ⟨h1, h2⟩ := img_notWr hpre (tbl_img hi)
    rcases hw with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · have := hM i hi; rw [hw] at this; exact absurd this (by simp)
  refine ⟨fun i hi => hko _ (img_notWr hpre (tbl_img hi)).2 (hM i hi), ?_⟩
  rw [hf.word128 hn, hG]
  rfl

/-- The table apart from the stack. -/
theorem tbl_stack {m : MachineData} (hpre : Pre m) : Apart FieldMul.tableAddr 16 (Stack m).1 (Stack m).2 :=
  ADEqT.apart_img lcpi301 (by decide) (by decide) hpre.imgSep (r := Stack m) (by simp [wrL]) hpre.sN
    (by obtain ⟨-, -, -, -, -, hsz, -⟩ := geo hpre; omega)

/-- **`field::mul`'s precondition** at a call from the body (RSP 8 below `B`). -/
theorem fmPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m))
    (hko : KeptOut m.dmem d.dmem (Blk0 m)) (hsp : rspOf d = r0 m + BitVec.ofNat 64 8)
    (hst : Mapped d.dmem (Stack m).1 (Stack m).2) : FieldMul.Pre d := by
  obtain ⟨hsp0, hhi, -, hr, hs, hsz, -⟩ := geo hpre
  have hk : KS = 856 := rfl
  have tb := hpre.tbls ".LCPI301_0" (by simp)
  have ha := tbl_stack hpre
  unfold Apart at ha
  rw [hs, hsz] at ha
  have hs8 : (rspOf d).toNat = (rspOf m).toNat - 208 := by
    rw [hsp, toNat_add_ofNat _ _ (by omega), hr]; omega
  have hsN := hpre.sN
  unfold NoWrap at hsN
  rw [hs, hsz] at hsN
  refine ⟨(tbl_at hpre hf hko).1, tb.1, tb.2.1, ?_, by unfold NoWrap; omega, by unfold Apart; rw [hs8]; omega⟩
  have hsa : rspOf d = (Stack m).1 + BitVec.ofNat 64 (stack + KS - 208) := by
    apply BitVec.eq_of_toNat_eq
    rw [hs8, toNat_add_ofNat _ _ (by rw [hs]; omega), hs]
    omega
  rw [hsa]
  exact hst.shift (by rw [hsz]; omega)

omit [AllocModel] in
/-- **The product** `field::mul` returns, as `mulX`. -/
theorem prod_eq {d : MachineData} {x y : P} (ht : word128 d.dmem FieldMul.tableAddr = EqTableSerial.gSpill)
    (hdi : reg d .rdi = x.1) (hsi : reg d .rsi = x.2) (hdx : reg d .rdx = y.1) (hcx : reg d .rcx = y.2) :
    (FieldMul.prod d).extractLsb' 0 64 = (mulX x y).1 ∧ (FieldMul.prod d).extractLsb' 64 64 = (mulX x y).2 := by
  have h : FieldMul.prod d = EqTableSerial.toV (mulX x y) := by
    unfold FieldMul.prod FieldMul.a FieldMul.b
    rw [ht, hdi, hsi, hdx, hcx]
    exact EqTableSerial.mulF128_toV _ EqTableSerial.gSpill_ok x y
  rw [h]
  exact ⟨EqTableSerial.toV_lo _, EqTableSerial.toV_hi _⟩

end

end

end X86.Pilot.PSumStep
