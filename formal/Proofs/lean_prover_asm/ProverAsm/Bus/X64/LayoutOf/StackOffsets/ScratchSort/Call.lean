module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort.Entry
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverX64V3Clmul.Runtime.Common

/-!
# A sort of `v` with a scratch: its calls

A callee is entered at the frame's base, `F` bytes below the entry's RSP, with `S'` bytes of stack:
its stack is below the frame (`callee_scratch`), its runtime precondition holds (`callee_rtPre`), and
a range of `v` or the scratch is off its stack (`InVS.ok`). `call_at` takes a call leaf from a cut,
whose callee writes only `v` and the scratch (`G`), to the cut after the call; `memcpy_at` a call of
`memcpy` that copies `w` words of `v` or the scratch to another range of them. Words side by side:
`UsizesAt.split`, `append`, `window`, `splice`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

@[expose] public section

variable {Stp : MachineState → Prop}

/-- `usize`s side by side, apart. -/
theorem UsizesAt.split {d : DataMem} {b : BitVec 64} {l r : List Nat} (h : UsizesAt d b (l ++ r)) :
    UsizesAt d b l ∧ UsizesAt d (b + BitVec.ofNat 64 (8 * l.length)) r := by
  obtain ⟨hnw, hw⟩ := h
  unfold NoWrap at hnw
  simp only [List.length_append] at hnw
  refine ⟨⟨by unfold NoWrap; omega, fun i hi => by
    have := hw i (by simp; omega)
    rwa [List.getElem_append_left hi] at this⟩, ⟨?_, fun i hi => ?_⟩⟩
  · rcases Nat.eq_zero_or_pos r.length with h0 | h0
    · unfold NoWrap; rw [h0]; have := (b + BitVec.ofNat 64 (8 * l.length)).isLt; omega
    · unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · have := hw (l.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    rw [off, addr_add, ← Nat.mul_add]
    simpa only [Nat.add_sub_cancel_left] using this

/-- `usize`s side by side. -/
theorem UsizesAt.append {d : DataMem} {b : BitVec 64} {l r : List Nat} (hl : UsizesAt d b l)
    (hr : UsizesAt d (b + BitVec.ofNat 64 (8 * l.length)) r) (hnw : NoWrap b (8 * (l ++ r).length)) :
    UsizesAt d b (l ++ r) := by
  refine ⟨hnw, fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]; exact hl.2 i h
  · rw [List.getElem_append_right (by omega)]
    have := hr.2 (i - l.length) (by omega)
    rwa [off, addr_add, show 8 * l.length + 8 * (i - l.length) = 8 * i by omega] at this

/-- **A window of `usize`s**: `m` words from the `o`th. -/
theorem UsizesAt.window {d : DataMem} {b : BitVec 64} {ys : List Nat} (h : UsizesAt d b ys) {o m : Nat}
    (hm : 0 < m) (ho : o + m ≤ ys.length) :
    UsizesAt d (b + BitVec.ofNat 64 (8 * o)) ((ys.drop o).take m) := by
  obtain ⟨hnw, hw⟩ := h
  unfold NoWrap at hnw
  have hl : ((ys.drop o).take m).length = m := by simp; omega
  refine ⟨by unfold NoWrap; rw [hl, toNat_add_ofNat _ _ (by omega)]; omega, fun i hi => ?_⟩
  rw [hl] at hi
  have := hw (o + i) (by omega)
  rw [off, addr_add, ← Nat.mul_add]
  simpa [List.getElem_take, List.getElem_drop] using this

/-- **Words replaced in the middle**: `M'` written over `M`, the bytes before and after kept. -/
theorem UsizesAt.splice {d d' : DataMem} {b : BitVec 64} {P M M' R : List Nat}
    (h : UsizesAt d b (P ++ M ++ R)) (hn : UsizesAt d' (b + BitVec.ofNat 64 (8 * P.length)) M')
    (hl : M'.length = M.length)
    (he : ∀ t < 8 * (P ++ M ++ R).length, (t < 8 * P.length ∨ 8 * (P.length + M.length) ≤ t) →
      d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t)) :
    UsizesAt d' b (P ++ M' ++ R) := by
  obtain ⟨hPM, hR⟩ := UsizesAt.split h
  obtain ⟨hP, -⟩ := UsizesAt.split hPM
  have hnw := h.1
  unfold NoWrap at hnw
  simp only [List.length_append] at hnw he
  have hlen : (P ++ M').length = (P ++ M).length := by simp [hl]
  refine UsizesAt.append (UsizesAt.append (StackOffsets.UsizesAt.of_eq hP fun t ht =>
      he t (by omega) (.inl ht)) hn (by unfold NoWrap; simp only [List.length_append]; omega)) ?_
    (by unfold NoWrap; simp only [List.length_append]; omega)
  rw [hlen]
  refine StackOffsets.UsizesAt.of_eq hR fun t ht => ?_
  rw [addr_add]
  simp only [List.length_append] at ht ⊢
  exact he _ (by omega) (.inr (by omega))

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The range `x` lies in the range `y`. -/
def Within (x y : BitVec 64 × Nat) : Prop := y.1.toNat ≤ x.1.toNat ∧ x.1.toNat + x.2 ≤ y.1.toNat + y.2

/-- A range off the entry's stack, none of whose bytes the runtime's or a GOT slot's. -/
def RangeOk [Kraken.Labels] (σ : RtState) (S : Nat) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ.own (off x.1 i)) ∧ GotApart x.1 x.2

/-- A sub-range of a range off the stack, none of whose bytes the runtime's. -/
theorem RangeOk.sub [Kraken.Labels] {σ : RtState} {S : Nat} {m0 : MachineData} {x y : BitVec 64 × Nat}
    (hy : RangeOk σ S m0 y) (h : Within x y) : RangeOk σ S m0 x := by
  obtain ⟨⟨hnw, hap⟩, hown, hg⟩ := hy
  have hnwy : NoWrap y.1 y.2 := hnw
  unfold NoWrap at hnw
  unfold Within at h
  refine ⟨⟨by unfold NoWrap; omega, by unfold Apart at hap ⊢; omega⟩, fun i hi => ?_,
    fun l hl j hj hin => hg l hl j hj ?_⟩
  swap
  · rw [inRange_iff (show NoWrap x.1 x.2 by unfold NoWrap; omega)] at hin
    rw [inRange_iff hnwy]
    omega
  have := hown (x.1.toNat - y.1.toNat + i) (by omega)
  rwa [show off y.1 (x.1.toNat - y.1.toNat + i) = off x.1 i by
    apply BitVec.eq_of_toNat_eq
    rw [off, off, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega] at this

/-- Sub-ranges of two apart ranges are apart. -/
theorem Within.apart {x y x' y' : BitVec 64 × Nat} (h : Within x y) (h' : Within x' y')
    (hap : Apart y.1 y.2 y'.1 y'.2) : Apart x.1 x.2 x'.1 x'.2 := by
  unfold Within at h h'
  unfold Apart at hap ⊢
  omega

/-- A range of `v` or of the scratch. -/
def InVS (m0 : MachineData) (xs : List Nat) (x : BitVec 64 × Nat) : Prop :=
  Within x (reg m0 .rdi, 8 * xs.length) ∨ Within x (reg m0 .rdx, 8 * (reg m0 .rcx).toNat)

theorem ww_of_callOk2 {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {res : List (Reg64 × Nat)} {resM lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ' res resM A B p Sy lim clim cp = true) :
    writesWithin Sy lim = true ∧ σ'.all (fun q => decide (18 ≤ q.1)) = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.1⟩

/-- **`memcpy`'s return as the runtime's**: it wrote the destination and its stack, neither the
runtime's nor a GOT slot. -/
theorem rtPost_memcpy [Kraken.Labels] {rt : Runtime} {S' : Nat} {σ : RtState} {m m' : MachineData}
    (hrt : RtPre rt S' σ m)
    (hd : ∀ p, InRange (reg m .rdi) (reg m .rdx).toNat p → ¬σ.own p)
    (hg : GotApart (reg m .rdi) (reg m .rdx).toNat)
    (h : UpToScratch S' MemcpyPost m m') :
    RtPost rt S' σ σ (InRange (reg m .rdi) (reg m .rdx).toNat) m m' := by
  obtain ⟨⟨d, ⟨-, -, hso1, hsv⟩, hso2⟩, hk⟩ := h
  have hso : SameOutside m.dmem m'.dmem
      fun p => InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S' p := hso1.trans hso2
  have hsr : ∀ p, scratch m S' p → scratchRet m S' p := fun p h => by
    unfold scratch InRange at h; unfold scratchRet InRange; omega
  refine ⟨LibcWitness.savedOff_of_saved ⟨hsv.1, hk⟩, rt.inv_frame σ _ _ hrt.2.1 fun p hp => hso p fun h => ?_,
    LibcWitness.LiveApart.kept hrt.2.2.1 hk,
    hso.mono (fun p h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)),
    (fun p hp => .inl hp), LibcWitness.GotSlots.frame hrt.2.2.2.2.1 fun l hl i hi => hso _ fun h =>
      h.elim (hg l hl i hi) fun h => hrt.2.2.2.2.2 l hl i hi (hsr _ h), rfl, rfl⟩
  rcases h with h | h
  · exact hd p h hp
  · exact hrt.2.2.2.1 p (hsr p h) hp

/-- **The words copied**: the bytes of `ys` at `s` copied to `t`. -/
theorem usizes_copy {d d' : DataMem} {s t : BitVec 64} {ys : List Nat} (h : UsizesAt d s ys)
    (hb : BytesAt d' t (NativeRustcX64.bytesOf d s (8 * ys.length))) (hnw : NoWrap t (8 * ys.length)) :
    UsizesAt d' t ys := by
  refine ⟨hnw, fun i hi => ⟨(h.2 i hi).1, fun j hj => ?_⟩⟩
  have hj8 : j < 8 := by
    simpa only [ProverAsm.Bus.X64.toUInt64_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map,
      List.length_range] using hj
  have hs := (h.2 i hi).2 j hj
  have hb' := hb (8 * i + j) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  rw [off, addr_add] at hs ⊢
  rw [hb']
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hs, Option.getD_some]

section
variable [Host] {rt : Runtime} {S S' F : Nat} {σ : RtState} {xs : List Nat}
  {rm : List (BitVec 64 × Nat)} {m0 : MachineData} {k : Nat}

theorem gC_nil {σ' : List (Nat × Sym)} {E : Env} {d : MachineData} :
    gC σ' [] [] E d = gOf σ' E := rfl

/-- RSP after a leaf whose state has it at the frame's base. -/
theorem rsp_at {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 F (Out F σ S m0) H A P g st (rtRel σ.own))
    (hc : FrameCut F A) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (h : Sy.reg .rsp = some (.ptr 0 0)) : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
  rw [show rspOf st'.data = _ from hm.regs .rsp _ h]
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [base_of (B := A) (j := 17) (n := F + 8) hc.1, base17 hA]
  exact BitVec.add_zero _

/-- A range of `v` or of the scratch: off the stack, not the runtime's, apart from each range the
function only reads, data memory at the entry. -/
theorem InVS.ok (hb : Base rt S σ xs rm m0) {x : BitVec 64 × Nat} (h : InVS m0 xs x) :
    RangeOk σ S m0 x ∧ (∀ y ∈ rm, Apart x.1 x.2 y.1 y.2) ∧ Mapped m0.dmem x.1 x.2 := by
  obtain ⟨hall, hpw⟩ := hb.regions
  obtain ⟨-, hv, -, hms, -⟩ := hb
  have hmv := StackOffsets.usizes_mapped hv
  have wy : ∀ y : BitVec 64 × Nat, Within y y := fun _ => ⟨le_rfl, le_rfl⟩
  rcases h with h | h
  · refine ⟨RangeOk.sub (hall _ (List.mem_cons_self ..)) h, fun y hy => h.apart (wy y)
      (List.rel_of_pairwise_cons hpw (List.mem_cons_of_mem _ hy)), fun i hi => ?_⟩
    have := hmv (x.1.toNat - (reg m0 .rdi).toNat + i) (by unfold Within at h; simp only at h; omega)
    have hnw := (hall _ (List.mem_cons_self ..)).1.1
    unfold NoWrap Within at *; simp only at *
    rwa [show reg m0 .rdi + BitVec.ofNat 64 (x.1.toNat - (reg m0 .rdi).toNat + i) =
      x.1 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have hpw' := (List.pairwise_cons.mp hpw).2
    refine ⟨RangeOk.sub (hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) h, fun y hy => h.apart (wy y)
      (List.rel_of_pairwise_cons hpw' hy), fun i hi => ?_⟩
    have := hms (x.1.toNat - (reg m0 .rdx).toNat + i) (by unfold Within at h; simp only at h; omega)
    have hnw := (hall _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1.1
    unfold NoWrap Within at *; simp only at *
    rwa [show reg m0 .rdx + BitVec.ofNat 64 (x.1.toNat - (reg m0 .rdx).toNat + i) =
      x.1 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega] at this

/-- A byte of a range of `v` or the scratch is `VS`. -/
theorem InVS.vs (hb : Base rt S σ xs rm m0) {x : BitVec 64 × Nat} (h : InVS m0 xs x) {a : BitVec 64}
    (ha : InRange x.1 x.2 a) : VS m0 a := by
  have hn := hb.2.2.1
  have hnwv := hb.v_region.1.1
  have hnws := hb.s_region.1.1
  unfold NoWrap at hnwv hnws
  rw [hn] at hnwv
  have hnw := (InVS.ok hb h).1.1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at ha
  rcases h with h | h
  · unfold Within at h; simp only at h; exact .inl (by rw [inRange_iff (by omega), hn]; omega)
  · unfold Within at h; simp only at h; exact .inr (by rw [inRange_iff (by omega)]; omega)

/-- A callee's stack, entered at the frame's base with `S'` bytes, is the function's, below its
frame. -/
theorem callee_stack (hb : Base rt S σ xs rm m0) (hS' : S' + F ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64}
    (ha : scratchRet d S' a) : scratchRet m0 S a ∧ a.toNat + F < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - F - S' := by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: below the frame, the function's outer memory. -/
theorem callee_scratch (hb : Base rt S σ xs rm m0) (hS' : S' + F ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64}
    (ha : scratch d S' a) :
    Out F σ S m0 a ∧ a.toNat + F < (rspOf m0).toNat ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 F - BitVec.ofNat 64 S').toNat =
      (rspOf m0).toNat - F - S' := by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered at the frame's base. -/
theorem callee_rtPre (hb : Base rt S σ xs rm m0) (hS' : S' + F ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    (hkeep : Keeps σ S m0 d.dmem) (hinv : rt.Inv σ d.dmem) : RtPre rt S' σ d := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  refine ⟨⟨by rw [hd, hF]; omega, by rw [hd, hF]; omega, fun i hi => ?_⟩, hinv,
    ProverAsm.Runtime.LiveApart.kept_rt hb.1.2.2.1 hk,
    fun a ha => hb.1.2.2.2.1 a (callee_stack hb hS' hd ha).1,
    LibcWitness.GotSlots.frame hb.1.2.2.2.2.1 fun l hl i hi => hkeep _ (hb.got_mine hl hi),
    fun l hl i hi h => hb.1.2.2.2.2.2 l hl i hi (callee_stack hb hS' hd h).1⟩
  have hsc : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F - S' + i)) := by
    unfold scratchRet InRange
    have hcan : ∀ x y : BitVec 64, x + y - x = y := fun x y => by bv_omega
    rw [hcan, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show S - F - S' + i < 2 ^ 64 by omega)]
    omega
  have := hk.getRt (hb.1.2.2.2.1 _ hsc) (hb.1.1.2.2 (S - F - S' + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F - S' + i) =
      rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
      toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), hF]
    omega
  rwa [he] at this

/-- **A callee's regions**: ranges off the entry's stack are off the callee's. -/
theorem callee_regions (hb : Base rt S σ xs rm m0) (hS' : S' + F ≤ S)
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F) {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ x ∈ rs, RangeOk σ S m0 x) (hpw : rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2) :
    Regions σ d S' rs := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  have hF := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := F) (by omega)
  refine ⟨fun x hx => ⟨⟨(hrs x hx).1.1, ?_⟩, (hrs x hx).2⟩, hpw⟩
  have hap := (hrs x hx).1.2
  have hnw := (hrs x hx).1.1
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0] at hap
  rw [hd, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [hF]; omega), hF]
  omega

/-- A byte of a cut's region is not the runtime's, not on a callee's stack, and, when not born, not
`v`'s or the scratch's. -/
theorem RegionOk.not_callee (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hS' : S' + F ≤ S) {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 F)
    {B : Cut2} {r : Nat} {b : BitVec 64} {n : Nat} (h : RegionOk F σ S m0 B r b n) {i : Nat}
    (hi : i < n) :
    ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratch d S' (b + BitVec.ofNat 64 i) ∧
      (r ∉ B.born → ¬VS m0 (b + BitVec.ofNat 64 i)) := by
  obtain ⟨hS0, hS1⟩ := hb.stack
  rcases h with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, -, hm⟩ | ⟨-, hbn, -, -, hv⟩
  · have ht : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat =
        (rspOf m0).toNat - F + i := by
      rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    have h1 : (rspOf m0).toNat - F ≤ (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat := by
      rw [ht]; omega
    have h2 : (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8 := by
      rw [ht]; omega
    have ho := hb.frame_not_out hS h1 h2
    refine ⟨fun h => ho (.inl h), fun h => ?_, fun _ h => ho (.inr (.inr h))⟩
    have := (callee_scratch hb hS' hd h).2.1
    omega
  · exact ⟨(hm i hi).2.1, fun h => (hm i hi).2.2.1 (callee_scratch hb hS' hd h).2.2,
      fun _ => (hm i hi).2.2.2⟩
  · exact ⟨(VS.ok (F := F) hb (hv i hi)).1,
      fun h => (VS.ok (F := F) hb (hv i hi)).2.1 (callee_scratch hb hS' hd h).2.2, fun h => absurd hbn h⟩

/-- **What a call does**, from a cut whose regions are `RegionOk`: the callee writes the runtime's
memory, its stack and `G`, bytes of `v` and the scratch; where `G` meets a born region of the cut, it
is in the call's written ranges `clim`. -/
theorem call_eff (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hS' : S' + F ≤ S) {A B : Cut2} {g g' : Nat → BitVec 64} {d0 d1 d2 : MachineData}
    {p : Nat} {clim : List (Nat × Nat × Nat)} (hreg : RegsOk F σ S m0 A g)
    (hk1 : Kept d0.dmem d1.dmem) (hk01 : KeptRel (rtRel σ.own) m0.dmem d1.dmem) (hwf : (A.envAt k g d0).WFRo)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → VS m0 a) (hpost : RtPost rt S' σ σ G d1 d2)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g d0) clim (b + BitVec.ofNat 64 i)) :
    CallEff (A.envAt k g d0) (Out F σ S m0) m0 B g' p clim
      (fun a => (σ.own a ∨ scratch d1 S' a ∨ G a ∨ (d1.dmem.get? a).isNone) ∧
        ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
          a ≠ b + BitVec.ofNat 64 i) d1 d2 (rtRel σ.own) where
  frame a ha := by
    refine hpost.2.2.2.1 a fun h => ?_
    by_cases hin : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
        ∀ i < n, a ≠ b + BitVec.ofNat 64 i
    · exact ha (.inr (.inl ⟨h, hin⟩))
    · push Not at hin
      obtain ⟨r, b, n, hr, i, hi, rfl⟩ := hin
      obtain ⟨h1, h2, h3⟩ := RegionOk.not_callee hb hS hS' hd (hreg r b n hr) hi
      rcases h with h | h | h | h
      · exact h1 h
      · exact h2 h
      · by_cases hbn : r ∈ A.born
        · exact ha (.inl (hcl r b n hr hbn i hi h))
        · exact h3 hbn (hG _ h)
      · have := hk1 _ (hwf.mapped r b n hr i hi)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  rc a h := by
    rcases h.1 with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (callee_scratch hb hS' hd h).1
    · exact .inl (.inr (.inr (hG a h)))
    · rcases hk01.isNoneRt h with h1 | h1
      · exact .inl (.inl h1)
      · exact .inr h1
  apart r b n hr i hi h := h.2 r b n hr i hi rfl
  kept := hpost.keep.map_rt (f := fun R a => ((σ.own a ∨ scratch d1 S' a ∨ G a ∨
      (d1.dmem.get? a).isNone) ∧ ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.regions g)[r]? = some (b, n) → ∀ i < n, a ≠ b + BitVec.ofNat 64 i) ∧ (R a ∨ Unm m0 a))
    fun a h => ⟨⟨.inl h, fun r b n hr i hi he =>
      ((hreg r b n hr).not_callee hb hS hS' hd hi).1 (he ▸ h)⟩, .inl h⟩
  saved := hpost.regs

/-- **A call leaf** to the cut after the call: the callee returns with `RtPost` over `G`, bytes of
`v` and the scratch, the direction flag clear; or it stops. Where `G` meets a born region of the
cut, it is in the call's written ranges `clim`. -/
theorem call_at (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hS' : S' + F ≤ S) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out F σ S m0) (Hv m0) A (Pq F rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut F A) (hcB : FrameCut F B) (hdB : (0, 0, F) ∈ B.dirty)
    (hbd : B.bounds = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable F A) clim [] = true)
    {G : BitVec 64 → Prop} (hG : ∀ a, G a → VS m0 a)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      G (b + BitVec.ofNat 64 i) → InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    (hQc : ∀ d2, Qc st1.data d2 → RtPost rt S' σ σ G st1.data d2 ∧ d2.df = false)
    (hreg : RegsOk F σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2, Qc st1.data d2 → Keeps σ S m0 d2.dmem →
      SameOutside st1.data.dmem d2.dmem
        (fun a => σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) →
      Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 F (Out F σ S m0) (Hv m0) B (Pq F rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, hfx⟩ := ww_of_callOk2 hok
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hkeep1 := keeps_leaf hb hS hA hcA hregA.bornVS hm hww
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 F := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  refine Eventually.mono (At2.callS (Stp := Stp) hA hm hpc hspec hPc hi hok
    (Rc := fun a => (σ.own a ∨ scratch st1.data S' a ∨ G a ∨ (st1.data.dmem.get? a).isNone) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
        a ≠ b + BitVec.ofNat 64 i)
    (H' := Hv m0) (P' := Pq F rt σ S m0 B Q') ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) fun h => h
  intro st2 hq
  obtain ⟨hpost, hdf2⟩ := hQc st2.data hq
  have hkeep2 : Keeps σ S m0 st2.data.dmem := fun a ha =>
    (hpost.2.2.2.1 a fun h => by
      rcases h with h | h | h | h
      · exact ha.2.1 h
      · exact ha.2.2.1 (callee_scratch hb hS' hrsp h).2.2
      · exact ha.2.2.2 (hG a h)
      · have := hk01.getRt ha.2.1 ha.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this).trans (hkeep1 a ha)
  rw [gC_nil]
  refine ⟨call_eff hb hS hS' hregA hk1 hk01 hA.wf hrsp hG hpost hcl,
    (fun cc hcc => by cases hcc), fresh_of hb hS (hk01.trans_rt hpost.keep (fun _ h => h) fun _ h => .inl h) hreg hba,
    hal st2.data hkeep2, (fun q hq => by rw [hbd] at hq; cases hq), (fun a h => ?_),
    hdf2, hpost.2.1, hreg, hba, hQ' st2.data hq hkeep2 hpost.2.2.2.1⟩
  rcases h with h | h
  · rcases inLim_append.mp h with h | h
    · rcases inLim_append.mp h with h | h
      · obtain ⟨q, hq, rest⟩ := h
        obtain rfl := hcA.2 q hq
        exact .inl (frameByte_dirty hb hS hcB hdB e17
          (dirty_frame hA hcA ⟨_, List.mem_singleton_self _, rest⟩))
      · rcases writable_cases hA hcA hregA.bornVS h with h | h
        · exact .inl (frameByte_dirty hb hS hcB hdB e17 h)
        · exact .inr (.inl h)
    · exact .inr (.inl (hclv a h))
  · exact .inr (.inl h)

/-- **A call of `memcpy`** from a cut, copying the `w` words `ys` at `s` to `t`, both ranges of `v`
or the scratch (`s` any address when `ys` is empty), apart, to the cut after the call. The call may write the cut's
born regions (`clim`,
in `v` and the scratch). After it, `t` holds `ys`, and every other byte of `v`, the scratch and the
frame is as at the call. -/
theorem memcpy_at (hb : Base rt S σ xs rm m0) (hS : F ≤ S)
    (hcpy : MemcpySpec (S - F)) {A B : Cut2} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out F σ S m0) (Hv m0) A (Pq F rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut F A) (hcB : FrameCut F B) (hdB : (0, 0, F) ∈ B.dirty) (hbd : B.bounds = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "memcpy" i)) (hi : B.i = i)
    {σ' : List (Nat × Sym)} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A B p Sy (writable F A) clim [] = true)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    {s t : BitVec 64} {ys : List Nat} (hs : ys = [] ∨ InVS m0 xs (s, 8 * ys.length))
    (ht : InVS m0 xs (t, 8 * ys.length)) (hst : Apart t (8 * ys.length) s (8 * ys.length))
    (hrdi : reg st1.data .rdi = t) (hrsi : reg st1.data .rsi = s)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 (8 * ys.length))
    (hys : UsizesAt st1.data.dmem s ys)
    (hreg : RegsOk F σ S m0 B (gOf σ' (A.envAt k g st.data)))
    (hba : BornApart B (gOf σ' (A.envAt k g st.data)))
    (hal : ∀ d2 : MachineData, Keeps σ S m0 d2.dmem → ∀ q ∈ B.aliases,
      q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) d2) =
        (B.envAt k (gOf σ' (A.envAt k g st.data)) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hQ' : ∀ d2 : MachineData, UsizesAt d2.dmem t ys →
      (∀ a, VS m0 a → ¬InRange t (8 * ys.length) a → d2.dmem.get? a = st1.data.dmem.get? a) →
      (∀ a, FrameByte F m0 a → d2.dmem.get? a = st1.data.dmem.get? a) →
      Keeps σ S m0 d2.dmem → Q' (gOf σ' (A.envAt k g st.data)) d2) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 F (Out F σ S m0) (Hv m0) B (Pq F rt σ S m0 B Q') g' st2 (rtRel σ.own)) ∨ Stp st2) st1 := by
  obtain ⟨hdf, hinv, hregA, -, -⟩ := hA.p
  have hww := (ww_of_callOk2 hok).1
  have hS' : S - F + F ≤ S := by omega
  have hrsp1 := rsp_at hA hcA hm hrsp
  have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrt := callee_rtPre hb hS' hrsp1 hk01 (keeps_leaf hb hS hA hcA hregA.bornVS hm hww)
    (inv_leaf hb hS hA hcA hregA.bornVS hm hww hinv)
  have hdf1 := (Coarsen.df_leaf hm).trans hdf
  obtain ⟨hnws, hsm, hso'⟩ : NoWrap s (8 * ys.length) ∧ Mapped m0.dmem s (8 * ys.length) ∧
      ∀ i < 8 * ys.length, ¬σ.own (s + BitVec.ofNat 64 i) := by
    rcases hs with rfl | hs
    · exact ⟨by unfold NoWrap; have := s.isLt; simp only [List.length_nil]; omega, fun i hi => absurd hi (by simp),
        fun i hi => absurd hi (by simp)⟩
    · obtain ⟨⟨⟨hnws, -⟩, hso', -⟩, -, hsm⟩ := InVS.ok hb hs
      exact ⟨hnws, hsm, hso'⟩
  obtain ⟨⟨⟨hnwt, hto⟩, hto', -⟩, -, htm⟩ := InVS.ok hb ht
  unfold NoWrap at hnws hnwt
  simp only at hnws hnwt hto
  have h8w : 8 * ys.length < 2 ^ 64 := by
    have := hst
    unfold Apart at this
    have := t.isLt
    have := s.isLt
    omega
  have hn : (reg st1.data .rdx).toNat = 8 * ys.length := by
    rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8w]
  have hdV : ∀ a, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat a → VS m0 a := fun a ha => by
    rw [hrdi, hn] at ha; exact InVS.vs hb ht ha
  have hpc' : MemcpyPre st1.data ∧ StackOk st1.data (S - F) ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hrt.1 (Nat.zero_le _), ?_, ?_, ?_, ?_, ?_, ?_⟩,
      hrt.1, hdf1⟩
    · rw [hrdi, hn]; exact fun i hi => hk01.getRt (hto' i hi) (htm i hi)
    · rw [hrsi, hn]; exact fun i hi => hk01.getRt (hso' i hi) (hsm i hi)
    · rw [hrdi, hn]; unfold NoWrap; omega
    · rw [hrsi, hn]; unfold NoWrap; omega
    · rw [hrdi, hrsi, hn]; exact hst
    · rw [hrdi, hn]
      unfold Apart at hto ⊢
      rw [hrsp1, ProverAsm.Commit.X64.toNat_sub_ofNat (by have := hb.stack.1; omega)]
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by have := hb.stack.1; omega)] at hto
      omega
  refine call_at hb hS hS' hA hcA hcB hdB hbd hm hrsp1 hpc
    (Pc := fun m ↦ MemcpyPre m ∧ StackOk m (S - F) ∧ m.df = false)
    (Qc := fun m m' ↦ UpToScratch (S - F) MemcpyPost m m' ∧ m'.df = false)
    (fun m h => (hcpy m h).mono fun _ h => .inl h) hpc' hi hok
    (G := InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat) hdV
    (fun r b n hr hbn i hi _ => hcl r b n hr hbn i hi) hclv
    (fun d2 h => ⟨rtPost_memcpy hrt (fun p hp => (VS.ok (F := F) hb (hdV p hp)).1)
      (fun l hl i hi h' => (hb.got_mine hl hi).2.2.2 (hdV _ h')) h.1, h.2⟩) hreg hba hal
    fun d2 hq hkeep2 _ => ?_
  obtain ⟨⟨d, ⟨-, hby, hso1, -⟩, hso2⟩, -⟩ := hq.1
  have hscr : ∀ a, VS m0 a → ¬scratch st1.data (S - F) a := fun a ha h =>
    (VS.ok (F := F) hb ha).2.1 (callee_scratch hb hS' hrsp1 h).2.2
  have hd2 : ∀ a, VS m0 a → d2.dmem.get? a = d.get? a := fun a ha => hso2 a (hscr a ha)
  refine hQ' d2 ?_ (fun a ha hout => (hd2 a ha).trans (hso1 a ?_)) (fun a ha => ?_) hkeep2
  · rw [hrdi, hrsi, hn] at hby
    refine usizes_copy (d := st1.data.dmem) hys (fun j hj => ?_) (by unfold NoWrap; omega)
    have hj' : j < 8 * ys.length := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hd2 _ (InVS.vs hb ht (by
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj'))]
    exact hby j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
  · rw [hrdi, hn]; exact hout
  · obtain ⟨-, -, -, hout⟩ := ha.ok hb hS
    refine (hso2 a fun h => ?_).trans (hso1 a fun h => hout (.inr (.inr (InVS.vs hb ht ?_))))
    · have := (callee_scratch hb hS' hrsp1 h).2.1
      have := ha.1
      omega
    · rwa [hrdi, hn] at h

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.ScratchSort
