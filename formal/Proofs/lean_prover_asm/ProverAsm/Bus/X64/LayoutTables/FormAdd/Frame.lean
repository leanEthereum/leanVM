module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Inv
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Call

/-!
# `add`: the frame's ranges for the loop's callees

The iterator (`itA`, 72 bytes) and `dying_next`'s result (`outA`, 24 bytes) are frame ranges above a callee's stack
(entered at the frame's base): off its stack, none the runtime's, apart from the GOT slots, from each other and
from `other`'s tree's blocks (`frame_range`). From these, `dying_next`'s precondition (`dn_pre`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Front IterAt HandleAt FrontAt count restBlocks kvAt inRange_nat
  inRange_off apart_symm PwApart PwApart.subperm DyingNextPre)
open ProverAsm.Bus.X64.LayoutOf (SlotsOwn)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The frame's base, by its value. -/
theorem base_toNat (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - 128 :=
  rsp_sub (by have := hpre.1.1.1; omega)

/-- **A frame range** from offset `o ≥ 8`, `n` bytes: off a callee's stack (entered at the frame's base), none
the runtime's, apart from the GOT slots, from the trees' blocks. -/
theorem frame_range (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {S' : Nat} (hSr : S' + 128 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {o n : Nat} (ho : 8 ≤ o) (hn : 0 < n) (hon : o + n ≤ 136) :
    OffStack d S' (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n ∧
      (∀ i < n, ¬σ.own (off (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) i)) ∧
      GotApart (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n ∧
      ∀ b ∈ gone tf tg, Apart (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n b.1 b.2 := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hb := base_toNat hpre hS
  have hft := frame_toNat hC (F := 128) (j := o) (by omega)
  have hbyte : ∀ i < n, off (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) i =
      rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 (o + i) := fun i _ => by rw [off, addr_add]
  refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun i hi => ?_, fun l hl t ht hin => ?_, fun b hb' => ?_⟩
  · unfold Apart
    rw [hrsp, rsp_sub (by rw [hb]; omega), hb, hft]
    omega
  · rw [hbyte i hi]
    exact frame_not_own hC hrt (frame_in hC (by omega)).1 (frame_in hC (by omega)).2
  · have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n := by unfold NoWrap; omega
    obtain ⟨i, hi, he⟩ := addr_of_range (inRange_nat hnw hin).1 (inRange_nat hnw hin).2
    rw [addr_add] at he
    exact frame_not_got hC (j := o + i) (by omega) hl ht he.symm
  · have hap := apart_frame hC (objs_offStack hpre (gone_objs (m0 := m0) hb')).2
    unfold Apart at hap ⊢
    rw [hft]
    rw [hb] at hap
    omega

/-- The GOT slot of `free` at a state whose runtime holds its slots: the loader's form, apart from a callee's
stack and from the frame's ranges. -/
theorem got_at (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {S' : Nat} (hSr : S' + 128 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {areas : List (BitVec 64 × Nat)}
    (har : ∀ a ∈ areas, 0 < a.2 ∧ ∃ o, 8 ≤ o ∧ o + a.2 ≤ 136 ∧
        a.1 = rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) :
    SlotsOwn σ S' areas ["free"] d := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfree : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.1.2.2
  have hnwG := (hgs.1 _ hfree).2.1
  have hb := base_toNat hpre hS
  refine ⟨⟨fun l hl => ?_, by simp⟩, fun l hl i hi => ?_⟩
  · simp only [List.mem_singleton] at hl
    subst hl
    refine ⟨fun i hi => ?_, hnwG, ?_, fun a ha => ?_⟩
    · rw [Int.toBytes_length] at hi
      rw [GotSlots.byte hgs hfree hi]
      have hv := Sym.toBytes_setWidth (Kraken.Labels.label! "free").toBitVec 8 i hi
      simp only [BitVec.setWidth_eq] at hv
      rw [List.getElem?_eq_getElem (by simpa only [Int.toBytes_length] using hi)] at hv
      exact (Option.some.inj hv).symm ▸ rfl
    · refine apart_of_pt (by decide) (by omega) fun i hi j hj he => hC.got _ hfree i hi ?_
      rw [he]
      have h2 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 128 - S' := by
        rw [hrsp, rsp_sub (by rw [hb]; omega), hb]
      have h3 : (rspOf d - BitVec.ofNat 64 S' + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 128 - S' + j := by
        rw [toNat_add_ofNat _ _ (by rw [h2]; omega), h2]
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, h3]
      omega
    · obtain ⟨hpos, o, ho, hon, he⟩ := har a ha
      rw [he]
      exact apart_symm (apart_of_pt hpos (by decide) fun i hi j hj hh =>
        frame_not_got hC (j := o + i) (by omega) hfree hj (by rw [← addr_add]; exact hh))
  · simp only [List.mem_singleton] at hl
    subst hl
    exact (hgs.1 _ hfree).2.2 i hi

/-- A frame byte is data memory along the function. -/
theorem frame_mapped (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem d.dmem) {o n : Nat} (hon : o + n ≤ 136) :
    Mapped d.dmem (rspOf m0 - BitVec.ofNat 64 128 + BitVec.ofNat 64 o) n := fun i hi => by
  have hC := ctx hpre hS
  rw [addr_add]
  have h := frame_ok hC (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2
  exact hk.getRt h.2.1 h.1

/-- A block of `other`'s live ones is live. -/
theorem MemAt.live {σ : RtState} {a : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (h : MemAt rt S σ0 f g tf tg m0 σ a L d) {b : BitVec 64 × Nat} (hb : b ∈ L) : b ∈ σ.live := by
  obtain ⟨n, rest, -, -, -, h1, -⟩ := h
  exact h1.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hb))

/-- `other`'s live blocks are among its tree's. -/
theorem MemAt.sub {σ : RtState} {a : BitVec 64} {L : List (BitVec 64 × Nat)} {d : MachineData}
    (h : MemAt rt S σ0 f g tf tg m0 σ a L d) : L.Subperm (formBlocks tg) := by
  obtain ⟨n, rest, Fd, -, -, -, hp, -⟩ := h
  exact (List.sublist_append_left L Fd).subperm.trans hp.subperm

/-- **`dying_next`'s precondition** from the loop's call leaf: entered at the frame's base, RSI the iterator in
the state `fr`, RDI the result's 24 bytes. -/
theorem dn_pre (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {S' : Nat} (hSr : S' + 128 ≤ S)
    {σ : RtState} {L : List (BitVec 64 × Nat)} {d : MachineData} (hM : MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rdi) L d)
    (hk : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem d.dmem) (hdf : d.df = false)
        (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128)
    (hrsi : reg d .rsi = itA m0) (hrdi : reg d .rdi = outA m0) {fr : Front} {j : Nat}
    (hit : IterAt d.dmem (itA m0) fr) (hs : Sit m0.dmem tg fr j) (hL : L.Perm (fr.blocks ++ keysOf tg j)) :
    DyingNextPre rt S' σ fr d := by
  have hC := ctx hpre hS
  have hrt : RtOk rt (σX σ0 (gone tf tg)) m0 σ d := hM.choose_spec.choose_spec.choose_spec.1
  have hfb : ∀ b ∈ fr.blocks, b ∈ L := fun b hb => hL.mem_iff.mpr (List.mem_append_left _ hb)
  have hfg : ∀ b ∈ fr.blocks, b ∈ gone tf tg := fun b hb =>
    tg_gone (sit_blocks hs b (List.mem_append_left _ hb))
  have hsub : fr.blocks.Subperm (formBlocks tg) :=
    ((List.sublist_append_left _ _).subperm.trans hL.symm.subperm).trans hM.sub
  have hpw : PwApart fr.blocks := PwApart.subperm hsub (tg_pairwise hpre)
  have fi := frame_range hpre hS hSr hrt hrsp (o := 8) (n := 72) (by decide) (by decide) (by decide)
  have fo := frame_range hpre hS hSr hrt hrsp (o := 80) (n := 24) (by decide) (by decide) (by decide)
  have hb := base_toNat hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  unfold DyingNextPre
  rw [hrsi, hrdi]
  refine ⟨callee_rtPre_rt hC hSr hrsp hk hrt, frame_mapped hpre hS hk (by decide),
    frame_mapped hpre hS hk (by decide), hit, fun b hb => hM.live (hfb b hb), ⟨fun r hr => ?_, ?_⟩,
    got_at hpre hS hSr hrt hrsp fun a ha => ?_, hdf⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact ⟨fi.1, fi.2.1, fi.2.2.1⟩
    · exact ⟨fo.1, fo.2.1, fo.2.2.1⟩
    · obtain ⟨hl, -, hnw, -⟩ := gone_facts hpre (hfg r hr)
      exact ⟨offStack_callee hpre hSr hrsp (objs_offStack hpre (gone_objs (hfg r hr))),
        fun i hi => hrt.1.2.1.1 r (hM.live (hfb r hr)) i hi,
        hrt.1.2.2.2.1 r (hM.live (hfb r hr))⟩
  · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => fo.2.2.2 r (hfg r hr)) hpw)
    rcases List.mem_cons.mp hr with rfl | hr
    · unfold Apart
      dsimp only
      rw [frame_toNat hC (by decide), frame_toNat hC (by decide)]
      omega
    · exact fi.2.2.2 r (hfg r hr)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨Nat.succ_pos 71, 8, le_refl 8, Nat.le_of_ble_eq_true rfl, rfl⟩
    · exact ⟨Nat.succ_pos 23, 80, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl⟩

/-- **The iterator across a change** that keeps its 72 bytes and every byte off the stack. -/
theorem iter_congr (hpre : FormAddPre rt S σ0 f g tf tg m0) {fr : Front} {j : Nat} (hs : Sit m0.dmem tg fr j)
    {it : BitVec 64} {d d' : DataMem} (hit : IterAt d it fr)
    (hw : ∀ i < 72, d'.get? (it + BitVec.ofNat 64 i) = d.get? (it + BitVec.ofNat 64 i))
    (hoff : ∀ p, ¬scratchRet m0 S p → d'.get? p = d.get? p) : IterAt d' it fr := by
  have hu : ∀ {o v : Nat}, o + 8 ≤ 72 → UsizeAt d (off it o) v → UsizeAt d' (off it o) v := fun ho h =>
    UsizeAt.move h fun i hi => by rw [off, addr_add]; exact hw _ (by omega)
  have hu0 : ∀ {v : Nat}, UsizeAt d it v → UsizeAt d' it v := fun h =>
    UsizeAt.move h fun i hi => hw i (by omega)
  have hag : ∀ {n : Node}, tg = some n → ∀ k, ProverAsm.Bus.X64.LayoutOf.DyingNext.Agree (restBlocks n k) d d' :=
    fun hn k b hb i hi => hoff _ (gone_not_stack hpre (tg_gone (by rw [hn]; exact rest_sub hb)) hi)
  rcases hs with ⟨-, rfl, -⟩ | ⟨n, hh, hn, -, ⟨rfl, -⟩ | ⟨rfl, -, -⟩⟩
  · exact ⟨hu0 hit.1, hu (by decide) hit.2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hit
    exact ⟨hu0 h1, hu (by decide) h2, hu (by decide) h3, hu (by decide) h4, hu (by decide) h5,
      ProverAsm.Bus.X64.LayoutOf.DyingNext.frontAt_congr n h6 (hag hn 0)⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hit
    exact ⟨h0, hu0 h1, hu (by decide) h2, hu (by decide) h3, hu (by decide) h4, hu (by decide) h5,
      ProverAsm.Bus.X64.LayoutOf.DyingNext.frontAt_congr n h6 (hag hn j)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
