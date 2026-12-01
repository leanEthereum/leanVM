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

theorem lcpi301 : ((X86.Code.image.find ".LCPI.Leaves_4f5325c5.5").map fun p => usizes p.1) = some 16 := by decide +kernel

section
variable [AllocModel] [XHostV]

omit [AllocModel] [XHostV] in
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
