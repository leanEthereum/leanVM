module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Basic
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pre

/-!
# A frame's records: what a callee entered at the frame's base is given

A callee entered at the frame's base (RSP `F` below the entry's) is given ranges of the frame (`frameAreas`, offset
and bytes, from 8 on) and blocks the function allocated: they are data memory apart from the runtime's GOT slots,
none of them the runtime's, pairwise apart and apart from the callee's stack (`callee_env`). The entry's constants
and tables, which the function never writes (`KeptMine`), are as the entry has them, apart from those ranges
(`consts_callee`, `tables_callee`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The frame's ranges `ws` (offset, bytes) as regions. -/
def frameAreas (F : Nat) (m0 : MachineData) (ws : List (Nat × Nat)) : List (BitVec 64 × Nat) :=
  ws.map fun w => (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 w.1, w.2)

/-- The bytes the function only reads are as at the entry. -/
def KeptMine (σ0 : RtState) (S : Nat) (m0 d : MachineData) : Prop :=
  ∀ a, Mine [] σ0 S m0 a → d.dmem.get? a = m0.dmem.get? a

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {W : List Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- **The bytes the function only reads, at a cut.** -/
theorem keptMine_cut (hC : Ctx F S [] σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : DirtyOk F c = true) : KeptMine σ0 S m0 st.data :=
  fun _ ha => mine_kept hC hA hc ha

/-- **The bytes the function only reads, after a leaf** that writes the frame and born regions. -/
theorem keptMine_leaf (hC : Ctx F S [] σ0 m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own))
    (hc : DirtyOk F c = true) {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimOk c lim = true) :
    KeptMine σ0 S m0 d :=
  fun _ ha => by
    rw [← mine_kept hC hA hc ha]
    refine hm.sameOutside_within hA.wf hw _ fun h => ?_
    rcases dirty_cases hC hA hc hl h with h | h | h | h
    · exact ha.2.2.1 h
    · exact ha.2.1 h
    · exact ha.not_unm h
    · exact ha.2.2.2 h

/-- A range off the entry's stack is off a callee's, entered at the frame's base. -/
theorem offStack_callee (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {a : BitVec 64} {n : Nat} (h : OffStack m0 S a n) :
    OffStack d1 Sr a n := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨hnw, hap⟩ := h
  refine ⟨hnw, ?_⟩
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  rw [rsp_sub hS0] at hap
  rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

/-- A range off the entry's stack is apart from the frame's bytes. -/
theorem apart_frame_off (hC : Ctx F S [] σ0 m0) {a : BitVec 64} {n : Nat} (h : OffStack m0 S a n) {o l : Nat}
    (hl : 0 < l) (hol : o + l ≤ F + 8) : Apart a n (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) l := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  rw [rsp_sub hS0] at hap
  rw [frame_toNat hC (j := o) (by omega)]
  omega

omit [Host] in
/-- A new block is apart from bytes that were data memory at the entry and none of them the entry runtime's. -/
theorem newBlk_apart_entry {d : MachineData} {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n)
    {a : BitVec 64} {l : Nat} (hl : 0 < l) (hmap : Mapped m0.dmem a l) (hown : ∀ i < l, ¬σ0.own (off a i)) :
    Apart a l b n :=
  Tables.newBlk_apart_entry hb hn hl hmap hown

/-- A new block is apart from the frame's bytes. -/
theorem newBlk_apart_frame (hC : Ctx F S [] σ0 m0) {d : MachineData} {b : BitVec 64} {n : Nat}
    (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n) {o l : Nat} (hl : 0 < l) (hol : o + l ≤ F + 8) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o) l :=
  apart_of_pt hn hl fun i hi j hj he => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at he
    exact (frame_byte hC (j := o + j) (by omega)).2.2.2.1 (he ▸ (hb.2.2 i hi).1)

/-- A new block is apart from a callee's stack, entered at the frame's base. -/
theorem newBlk_apart_stack (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) {d : MachineData} {b : BitVec 64} {n : Nat}
    (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n) : Apart b n (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  refine apart_of_pt hn (by omega) fun i hi j hj he => newBlk_not_stack hC hb hi ?_
  rw [he]
  exact (callee_stack hC hSr hrsp (by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub (by rw [hrsp, rsp_sub (by omega)]; omega)]; rw [hrsp, rsp_sub (by omega)]; omega)]
    rw [toNat_add_ofNat _ _ (by
      rw [rsp_sub (by rw [hrsp, rsp_sub (by omega)]; omega), hrsp, rsp_sub (by omega)]
      omega)]
    omega)).1

/-- The callee's stack does not wrap. -/
theorem stack_noWrap (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) :
    NoWrap (stackRegion d1 Sr).1 (stackRegion d1 Sr).2 := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  unfold stackRegion NoWrap
  rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
  omega

/-- The callee's stack alignment and return address, entered at the frame's base. -/
theorem ret_callee (hC : Ctx F S [] σ0 m0) (h16 : (rspOf m0).toNat % 16 = 8) (hF : F % 16 = 0)
    {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F) :
    (rspOf d1).toNat % 16 = 8 ∧ ∀ i < 8, ¬σ.own (off (rspOf d1) i) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  refine ⟨by rw [hrsp, rsp_sub (by omega)]; omega, fun i hi => ?_⟩
  rw [hrsp, off]
  exact frame_not_own hC hrt (frame_in hC (j := i) (by omega)).1 (frame_in hC (j := i) (by omega)).2

/-- **What a callee is given**, entered at the frame's base: the frame's ranges `ws` (from 8 on, pairwise apart)
and the live blocks `bl` the function allocated (pairwise apart, none empty) are data memory, apart from the GOT
slots, none of them the runtime's; the ranges, the callee's stack and the blocks are pairwise apart. -/
theorem callee_env (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    {d0 : MachineData} (hrt : RtOk rt σ0 m0 σ d1) (hk : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) {bl : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) (hkb : Kept d0.dmem d1.dmem)
    (hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    (∀ r ∈ frameAreas F m0 ws, Mapped d1.dmem r.1 r.2 ∧ GotApart r.1 r.2) ∧ NotOwned σ (frameAreas F m0 ws) ∧
      BlocksLive σ d1.dmem bl ∧
      Statement.TranscriptTier.Disjoint (frameAreas F m0 ws ++ stackRegion d1 Sr :: bl) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  have hfb0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F := rsp_sub (by omega)
  have harea : ∀ r ∈ frameAreas F m0 ws, ∃ w ∈ ws, r = (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 w.1, w.2) :=
    fun r hr => by
      unfold frameAreas at hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      exact ⟨w, hw, rfl⟩
  refine ⟨fun r hr => ?_, fun p ⟨r, hr, hp⟩ => ?_, fun x hx => ?_, ⟨fun r hr => ?_, ?_⟩⟩
  · obtain ⟨w, hw, rfl⟩ := harea r hr
    obtain ⟨h1, h2, -⟩ := hws w hw
    refine ⟨fun i hi => ?_, fun l hl t ht hin => ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk.getRt (frame_byte hC (j := w.1 + i) (by omega)).2.1 (frame_byte hC (j := w.1 + i) (by omega)).1
    · obtain ⟨j, -, hj, he⟩ := frame_index hC h2 hin
      exact (frame_byte hC (j := j) (by omega)).2.2.2.2 l hl t ht he.symm
  · obtain ⟨w, hw, rfl⟩ := harea r hr
    obtain ⟨h1, h2, -⟩ := hws w hw
    obtain ⟨j, -, hj, rfl⟩ := frame_index hC h2 hp
    exact frame_not_own hC hrt (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2
  · obtain ⟨hl, hb, -⟩ := hnb x hx
    exact ⟨hl, fun i hi => hkb _ (hb.1 i hi), hb.2.1⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨w, hw, rfl⟩ := harea r hr
      obtain ⟨h1, h2, h3⟩ := hws w hw
      unfold NoWrap
      rw [frame_toNat hC (j := w.1) (by omega)]
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact stack_noWrap hC hSr hrsp
      · exact (hnb r hr).2.1.2.1
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hbp⟩, fun a ha b hb => ?_⟩
    · refine List.pairwise_map.mpr (hwp.imp_of_mem fun {w w'} hw hw' h => ?_)
      obtain ⟨h1, h2, h3⟩ := hws w hw
      obtain ⟨h1', h2', h3'⟩ := hws w' hw'
      unfold Apart
      rw [frame_toNat hC (j := w.1) (by omega), frame_toNat hC (j := w'.1) (by omega)]
      omega
    · have := newBlk_apart_stack hC hSr hrsp (hnb y hy).2.1 (hnb y hy).2.2
      unfold Apart at this ⊢
      simp only [stackRegion]
      omega
    · obtain ⟨w, hw, rfl⟩ := harea a ha
      obtain ⟨h1, h2, h3⟩ := hws w hw
      rcases List.mem_cons.mp hb with rfl | hb
      · show Apart _ _ (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8)
        unfold Apart
        rw [hrsp, rsp_sub (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega), frame_toNat hC (j := w.1) (by omega)]
        omega
      · have := newBlk_apart_frame hC (hnb b hb).2.1 (hnb b hb).2.2 h3 h2
        unfold Apart at this ⊢
        dsimp only at this ⊢
        omega

/-- **Constants of the entry for a callee** entered at the frame's base, apart from the frame's ranges `ws` and the
blocks `bl` the function allocated. -/
theorem consts_callee (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1) {areas : List (BitVec 64 × Nat)}
    {cs : List (Label × E)} (hc : ConstsAt σ0 S areas cs m0) {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ F + 8) {d0 : MachineData} {bl : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    ConstsAt σ Sr (frameAreas F m0 ws ++ bl) cs d1 := by
  intro c hc'
  obtain ⟨hes, hoff, -, hown⟩ := hc c hc'
  have hmap := esAt_mapped hes
  refine ⟨EsAt.same hes fun i hi => hkm _ (mine_of_region hC hmap hoff hown (fun _ _ => not_inRegions_nil)
      (by simpa using hi)), offStack_callee hC hSr hrsp hoff, fun w hw => ?_, fun i hi => ?_⟩
  · rcases List.mem_append.mp hw with hw | hw
    · unfold frameAreas at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      exact apart_frame_off hC hoff (hws w' hw').1 (hws w' hw').2
    · exact newBlk_apart_entry (hnb w hw).1 (hnb w hw).2 (by decide)
        (fun i hi => hmap i (by simpa using hi)) hown
  · rw [off]
    exact Tables.not_own_of hrt (hmap i hi) (by rw [← off]; exact hown i hi)

/-- **Tables of the entry for a callee** entered at the frame's base: as the entry has them, none of them the
runtime's, apart from the frame's ranges `ws` and the blocks `bl` the function allocated. -/
theorem tables_callee (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1) {ts : List (Label × List UInt8)}
    (hts : Statement.TablesAt m0 S ts) (hown : ∀ t ∈ ts, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i))
    (hpos : ∀ t ∈ ts, 0 < t.2.length) {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ F + 8)
        {d0 : MachineData}
    {bl : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    Statement.TablesAt d1 Sr ts ∧ (∀ b ∈ frameAreas F m0 ws ++ bl, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬σ.own (off (Kraken.label! t.1).toBitVec i) := by
  refine ⟨tablesAt_below hts hC.stack.1 hSr hrsp fun t ht i hi =>
      hkm _ (mine_of_region hC (hts t ht).2.1 ⟨(hts t ht).2.2.1, (hts t ht).2.2.2⟩ (hown t ht)
        (fun _ _ => not_inRegions_nil) hi), fun b hb t ht => ?_, fun t ht i hi => ?_⟩
  · obtain ⟨-, hmap, hnw, hap⟩ := hts t ht
    rcases List.mem_append.mp hb with hb | hb
    · unfold frameAreas at hb
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
      have := apart_frame_off hC ⟨hnw, hap⟩ (hws w hw).1 (hws w hw).2
      unfold Apart at this ⊢
      dsimp only at this ⊢
      omega
    · have := newBlk_apart_entry (hnb b hb).1 (hnb b hb).2 (hpos t ht) hmap (hown t ht)
      unfold Apart at this ⊢
      omega
  · rw [off]
    exact Tables.not_own_of hrt ((hts t ht).2.1 i hi) (by rw [← off]; exact hown t ht i hi)

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
