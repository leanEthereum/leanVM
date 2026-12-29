module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form
public import ProverAsm.Bus.X64.LayoutTables.Tables.Drop

/-!
# `tables`' phase G: the constants a callee reads

A callee entered at the frame's base, after a leaf that kept the bytes the function never writes (`Rod`), reads
the entry's constants as its own contract states them: `E::ONE` and `E::GEN` (`consts_callee`), the tables of
`clmul` and `E::square` (`tables_callee`). `prodPre_of` assembles `prod`'s precondition from them.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- A range off the entry's stack, data memory then and none of it the runtime's, is never written. -/
theorem rod_of_off (hpre : TablesPreI rt S σ0 m0) {a : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem a n)
    (hoff : OffStack m0 S a n) (hown : ∀ i < n, ¬σ0.own (off a i)) {i : Nat} (hi : i < n) :
    Rod σ0 S m0 (a + BitVec.ofNat 64 i) :=
  rod_of_buf hpre ⟨hmap, hoff⟩ hown hi

/-- A range off the entry's stack is apart from the frame's bytes. -/
theorem apart_frame_off (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {a : BitVec 64} {n : Nat}
    (h : OffStack m0 S a n) {o l : Nat} (ho : o < 2072) (hol : o + l ≤ 2072) :
        Apart a n (fr0 m0 + BitVec.ofNat 64 o) l := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  rw [rsp_sub hS0] at hap
  rw [frame_off hpre hS (by omega)]
  omega

/-- A byte the entry's runtime did not own and that was data memory is not the runtime's at a cut. -/
theorem not_own_of (hrt : RtOk rt σ0 m0 σ d1) {a : BitVec 64} (hm : (m0.dmem.get? a).isSome) (h0 : ¬σ0.own a) :
    ¬σ.own a := fun ho => (hrt.2 a ho).elim h0 fun hu => by
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- The frame's ranges `ws` (offset, bytes) as regions. -/
def frameAreas (m0 : MachineData) (ws : List (Nat × Nat)) : List (BitVec 64 × Nat) :=
  ws.map fun w => (fr0 m0 + BitVec.ofNat 64 w.1, w.2)

/-- **`E::ONE` and `E::GEN` for a callee** entered at the frame's base, apart from the frame's ranges `ws`. -/
theorem consts_callee (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a)
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, w.1 + w.2 ≤ 2064) :
    ConstsAt σ Sr (frameAreas m0 ws) [(oneLabel, eNew 1 0 0), (genLabel, eGen)] d1 := by
  have hS : 2064 ≤ S := by omega
  intro c hc
  obtain ⟨hes, hoff, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc
  have hmap := esAt_mapped hes
  refine ⟨EsAt.same hes fun i hi => hrod _ (rod_of_off hpre hmap hoff hown (by simpa using hi)),
    offStack_callee hpre hSr hrsp hoff, fun w hw => ?_, fun i hi => ?_⟩
  · unfold frameAreas at hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    have := hws w' hw'
    exact apart_frame_off hpre hS hoff (by omega) (by simp only; omega)
  · rw [off]
    exact not_own_of hrt (hmap i hi) (by rw [← off]; exact hown i hi)

/-- **Tables of the entry for a callee** entered at the frame's base: as `TablesPreI` has them, none of them the
runtime's. -/
theorem tables_callee (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a)
    {ts : List (Label × List UInt8)} (hts : Statement.TablesAt m0 S ts)
    (hown : ∀ t ∈ ts, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i)) :
    Statement.TablesAt d1 Sr ts ∧ ∀ t ∈ ts, ∀ i < t.2.length, ¬σ.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨tablesAt_below hts (stack_facts hpre).1 hSr hrsp fun t ht i hi =>
      hrod _ (rod_of_buf hpre (hts t ht).2 (hown t ht) hi),
    fun t ht i hi => by
      rw [off]
      exact not_own_of hrt ((hts t ht).2.1 i hi) (by rw [← off]; exact hown t ht i hi)⟩

/-- The callee's stack alignment and return address, entered at the frame's base. -/
theorem ret_callee (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) : (rspOf d1).toNat % 16 = 8 ∧ ∀ i < 8, ¬σ.own (off (rspOf d1) i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h16 := (pre_parts hpre).2.1
  refine ⟨by rw [hrsp, rsp_sub (by omega)]; omega, fun i hi => ?_⟩
  rw [hrsp, off]
  exact (frame_mine hpre hS (by omega)).not_own hrt

/-- **`prod`'s precondition** at a callee entered at the frame's base, its result the frame's 24 bytes at `o`. -/
theorem prodPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) : ProdPre rt Sr σ d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  obtain ⟨hT, hTo⟩ := tables_callee hpre hSr hrt hrsp hrod hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1
  have hreg := frame_regions hpre hSr hrt hrsp ho ho'
  have hc : ConstsAt σ Sr [(fr0 m0 + BitVec.ofNat 64 o, 24)] _ d1 :=
    consts_callee hpre hSr hrt hrsp hrod (ws := [(o, 24)]) (by simp; omega)
  rw [← hrdi] at hreg hc
  refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret, fun i hi => ?_, hreg, hc, hT, hTo⟩
  rw [hrdi, addr_add]
  exact (frame_mine hpre hS (by omega)).getRt hk0

/-- **`col`'s precondition** at a callee entered at the frame's base, its result the frame's 24 bytes at `o`, the
exponent at most `1`. -/
theorem colPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) (hrdx : (reg d1 .rdx).toNat ≤ 1) : ColPre rt Sr σ d1 := by
  obtain ⟨hR, hdf', h16, hret, hmap, hreg, hc, hT, hTo⟩ :=
    prodPre_of hpre hSr hrt hrsp hk0 hdf hrod ho ho' hrdi
  exact ⟨hR, hdf', h16, hret, hrdx, hmap, hreg, hc, fun t ht => hT t (List.mem_append_left _ ht),
    fun t ht => hTo t (List.mem_append_left _ ht)⟩

/-- A new block is apart from the frame's bytes. -/
theorem newBlk_apart_frame (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {d : MachineData} {b : BitVec 64}
    {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n) {o l : Nat} (hl : 0 < l) (hol : o + l ≤ 2072) :
    Apart b n (fr0 m0 + BitVec.ofNat 64 o) l :=
  apart_of_pt hn hl fun i hi j hj he => NewBlk.not_mine hb hi (by
    rw [he, addr_add]
    exact frame_mine hpre hS (by omega))

omit [Host] in
/-- A new block is apart from bytes that were data memory at the entry and none of them the entry runtime's. -/
theorem newBlk_apart_entry {d : MachineData} {b : BitVec 64} {n : Nat} (hb : NewBlk σ0 m0 σ d b n) (hn : 0 < n)
    {a : BitVec 64} {l : Nat} (hl : 0 < l) (hmap : Mapped m0.dmem a l) (hown : ∀ i < l, ¬σ0.own (off a i)) :
    Apart a l b n :=
  apart_of_pt hl hn fun i hi j hj he => by
    rcases (hb.2.2 j hj).1 with h | h
    · exact hown i hi (by rw [off, he]; exact h)
    · unfold Unm at h
      have := hmap i hi
      rw [he, Option.isNone_iff_eq_none.mp h] at this
      cases this

omit [Host] in
theorem rodata_pos : ∀ t ∈ clmulRodata ++ squareRodata, 0 < t.2.length := by decide

/-- **The regions of a callee entered at the frame's base are disjoint**: the frame's ranges `ws` (from 8 on,
pairwise apart), the callee's stack and the new blocks `bl` (pairwise apart). -/
theorem callee_disjoint (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrsp : rspOf d1 = fr0 m0)
    {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : ws.Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1) {d : MachineData}
    {bl : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d x.1 x.2) (hpos : ∀ x ∈ bl, 0 < x.2)
    (hbp : bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    Statement.TranscriptTier.Disjoint (frameAreas m0 ws ++ Statement.TranscriptTier.stackRegion d1 Sr :: bl) := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  refine ⟨fun r hr => ?_, List.pairwise_append.mpr ⟨?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, hbp⟩,
    fun a ha b hb => ?_⟩⟩
  · rcases List.mem_append.mp hr with hr | hr
    · unfold frameAreas at hr
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨h1, h2, -⟩ := hws w hw
      unfold NoWrap
      rw [frame_off hpre hS (by omega)]
      omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact stack_noWrap hpre hSr hrsp
      · exact (hnb r hr).2.1
  · refine List.pairwise_map.mpr (hwp.imp_of_mem fun {w w'} hw hw' h => ?_)
    obtain ⟨h1, h2, -⟩ := hws w hw
    obtain ⟨h1', h2', -⟩ := hws w' hw'
    unfold Apart
    rw [frame_off hpre hS (by omega), frame_off hpre hS (by omega)]
    omega
  · exact apart_symm (newBlk_apart_stack hpre hSr hrsp (hnb y hy) (hpos y hy))
  · unfold frameAreas at ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h1, h2, h3⟩ := hws w hw
    rcases List.mem_cons.mp hb with rfl | hb
    · show Apart _ _ (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8)
      unfold Apart
      rw [hrsp, rsp_sub (by omega), hfr, frame_off hpre hS (by omega)]
      omega
    · exact apart_symm (newBlk_apart_frame hpre hS (hnb b hb) (hpos b hb) h3 (by omega))

/-- **`<Form as Add>::add`'s precondition** at a callee entered at the frame's base: the result and the two forms
the frame's 24 bytes at `od`, `os` and `ox`, the first form sorted, the forms' trees' blocks new, live and pairwise
apart (and so apart from the entry's constants). -/
theorem formAddPre_of (hpre : TablesPreI rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 2064 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = fr0 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = fr0 m0 + BitVec.ofNat 64 ox) {f g : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (fr0 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (fr0 m0 + BitVec.ofNat 64 ox) g tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt Sr σ f g tf tg d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hT, hTo⟩ := tables_callee hpre hSr hrt hrsp hrod hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1
  have hT0 : Statement.TablesAt m0 S (clmulRodata ++ squareRodata) := hpre.2.2.2.2.2.2.2.1
  have hc := consts_callee hpre hSr hrt hrsp hrod (ws := [(od, 24), (os, 24), (ox, 24)])
    fun w hw' => by have := hw w hw'; omega
  have hdis := callee_disjoint hpre hSr hrsp hw hwp (fun x hx => (hbl x hx).2)
    (fun x hx => (List.mem_append.mp hx).elim formBlocks_pos formBlocks_pos) hbp
  -- each of the three areas: the frame's 24 bytes at `o`
  have harea : ∀ r ∈ frameAreas m0 [(od, 24), (os, 24), (ox, 24)], ∃ o, 8 ≤ o ∧ o + 24 ≤ 2064 ∧
      r = (fr0 m0 + BitVec.ofNat 64 o, 24) := fun r hr => by
    unfold frameAreas at hr
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, -⟩ := hw w hw'
    have h24 : w.2 = 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl | rfl <;> rfl
    exact ⟨w.1, h1, by omega, by rw [h24]⟩
  unfold FormAddPre
  rw [hrdi, hrsi, hrdx]
  refine ⟨rtPre_callee_rtPre_rt (pre_rt hpre) hSr hrsp hk0 hrt, hdf, (ret_callee hpre hS hrt hrsp).1, hf, hfs, hg,
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2.1, (hbl x hx).2.2.1⟩, fun r hr => ?_, fun p ⟨r, hr, hp⟩ => ?_, hdis,
    fun c hc' => ?_, fun ts hts => ?_⟩
  · obtain ⟨o, h8, ho, rfl⟩ := harea r hr
    refine ⟨fun i hi => ?_, ((frame_regions hpre hSr hrt hrsp h8 ho).1 _ (List.mem_singleton_self _)).2.2⟩
    rw [addr_add]
    exact (frame_mine hpre hS (by omega)).getRt hk0
  · obtain ⟨o, h8, ho, rfl⟩ := harea r hr
    obtain ⟨h1, h2⟩ := frame_res hpre hS ho hp
    exact (frame_byte hpre hS (by omega) (by omega)).1.not_own hrt
  · have hc0 : c ∈ [(oneLabel, eNew 1 0 0), (genLabel, eGen)] := by
      simp only [List.mem_singleton] at hc'
      simp [hc']
    obtain ⟨h1, h2, h3, h4⟩ := hc c hc0
    obtain ⟨hes, -, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc0
    refine ⟨h1, h2, fun r hr => ?_, h4⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact h3 r hr
    · exact newBlk_apart_entry (hbl r hr).2 ((List.mem_append.mp hr).elim formBlocks_pos formBlocks_pos)
        (l := 24) (by decide) (fun i hi => esAt_mapped hes i (by simpa using hi)) hown
  · have hsub : ∀ t ∈ ts, t ∈ clmulRodata ++ squareRodata := fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
      rcases hts with rfl | rfl
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ ht
    refine ⟨fun t ht => hT t (hsub t ht), fun b hb t ht => ?_, fun t ht => hTo t (hsub t ht)⟩
    obtain ⟨-, hmap, hnw, hap⟩ := hT0 t (hsub t ht)
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨o, h8, ho, rfl⟩ := harea b hb
      exact apart_symm (apart_frame_off hpre hS ⟨hnw, hap⟩ (by omega) (by omega))
    · exact apart_symm (newBlk_apart_entry (hbl b hb).2 ((List.mem_append.mp hb).elim formBlocks_pos formBlocks_pos)
        (rodata_pos t (hsub t ht)) hmap (hpre.2.2.2.2.2.2.2.2.1 t (hsub t ht)))

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
