module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Entry
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: `add_scaled(&self, &other)`

From the entry the three pushes and `add_scaled(&self, &other)`, entered 128 bytes below the entry's RSP
(`entry_step`). Its precondition from `FormAddPre` (`as_pre`): every object is off the stack, so the leaf keeps it;
its postcondition gives `post`'s facts (`post_mem`): the result's form in `self`, `other`'s tree as at the entry.
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_nat inRange_off apart_symm nodup_of_apart)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

/-- A region replaced by a smaller one in a pairwise-apart list. -/
theorem pairwise_shrink {R : BitVec 64 × Nat → BitVec 64 × Nat → Prop} {l1 l2 : List (BitVec 64 × Nat)}
    {s s' : BitVec 64 × Nat} (h : (l1 ++ s :: l2).Pairwise R) (h1 : ∀ x, R x s → R x s')
    (h2 : ∀ x, R s x → R s' x) : (l1 ++ s' :: l2).Pairwise R := by
  rw [List.pairwise_append, List.pairwise_cons] at h ⊢
  refine ⟨h.1, ⟨fun x hx => h2 x (h.2.1.1 x hx), h.2.1.2⟩, fun x hx y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h1 x (h.2.2 x hx _ List.mem_cons_self)
  · exact h.2.2 x hx y (List.mem_cons_of_mem _ hy)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- A range off the entry's stack is off a callee's, entered 128 bytes below the entry's RSP. -/
theorem offStack_callee (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) {b : BitVec 64} {n : Nat} (h : OffStack m0 S b n) :
    OffStack d S' b n := by
  have hS0 := hpre.1.1.1
  have hS1 := hpre.1.1.2.1
  refine ⟨h.1, ?_⟩
  have hap := h.2
  unfold Apart at hap ⊢
  rw [rsp_sub hS0] at hap
  have h1 : (rspOf m0 - BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - 128 := rsp_sub (by omega)
  rw [hrsp, rsp_sub (by rw [h1]; omega), h1]
  omega

/-- The stack region of a callee entered 128 bytes below the entry's RSP is within the entry's. -/
theorem stack_callee (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) :
    NoWrap (stackRegion d S').1 (stackRegion d S').2 ∧
      ∀ b n, Apart b n (stackRegion m0 S).1 (stackRegion m0 S).2 → Apart b n (stackRegion d S').1
          (stackRegion d S').2 := by
  have hS0 := hpre.1.1.1
  have hS1 := hpre.1.1.2.1
  have h1 : (rspOf m0 - BitVec.ofNat 64 128).toNat = (rspOf m0).toNat - 128 := rsp_sub (by omega)
  have h2 : (rspOf d - BitVec.ofNat 64 S').toNat = (rspOf m0).toNat - 128 - S' := by
    rw [hrsp, rsp_sub (by rw [h1]; omega), h1]
  refine ⟨by unfold NoWrap stackRegion; dsimp only; rw [h2]; omega, fun b n hap => ?_⟩
  unfold Apart stackRegion at hap ⊢
  dsimp only at hap ⊢
  rw [rsp_sub hS0] at hap
  rw [h2]
  omega

/-- The live blocks at the entry: the trees' and the others `rest`. -/
theorem live_split (hpre : FormAddPre rt S σ0 f g tf tg m0) : ∃ rest, σ0.live.Perm (gone tf tg ++ rest) := by
  have hnd := gone_nodup hpre
  have hsub : (gone tf tg).Subperm σ0.live := List.subperm_ext_iff.mpr fun b hb => by
    rw [List.count_eq_one_of_mem hnd hb]
    exact List.count_pos_iff.mpr (gone_facts hpre hb).1
  obtain ⟨l, hl, hs⟩ := hsub
  obtain ⟨rest, hp⟩ := hs.exists_perm_append
  exact ⟨rest, hp.trans (hl.append_right rest)⟩

/-- **The objects' bytes, unchanged off the stack.** -/
theorem objs_same (hpre : FormAddPre rt S σ0 f g tf tg m0) {d : MachineData}
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) {x : BitVec 64 × Nat}
    (hx : x ∈ objs tf tg m0) : Same m0.dmem d.dmem x.1 x.1 x.2 := fun _ hi =>
  hoff _ (not_scratchRet_of_apart (objs_offStack hpre hx).1 (objs_offStack hpre hx).2 hpre.1.1.1 hpre.1.1.2.1 hi)

theorem gone_agree (hpre : FormAddPre rt S σ0 f g tf tg m0) {d : MachineData}
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) {bs : List (BitVec 64 × Nat)}
    (hbs : ∀ b ∈ bs, b ∈ gone tf tg) : Agree m0.dmem d.dmem bs := fun p hp =>
  hoff p fun hs => by
    obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp
    exact gone_not_stack hpre (hbs b hb) hi hs

/-- The runtime at the call, as at the entry. -/
theorem rt_call (hpre : FormAddPre rt S σ0 f g tf tg m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) :
    RtOk rt (σX σ0 (gone tf tg)) m0 σ0 d := by
  have hrt := hpre.1
  have h0 : RtOk rt (σX σ0 (gone tf tg)) m0 σ0 m0 :=
    ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl (.inl h), HoleKept.refl m0, ⟨rfl, rfl⟩⟩
  exact h0.frame0 (R := scratchRet m0 S) (fun a ha => hoff a ha) hk (fun a ha => (rtPre_stack_ok hrt ha).1)
    (fun a h => hrt.2.2.2.1 a h) fun l hl t ht h => hrt.2.2.2.2.2 l hl t ht h

/-- The regions `add_scaled` keeps apart: `self`, `other`, its stack, the trees' blocks. -/
theorem disjoint_call (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) :
    Statement.TranscriptTier.Disjoint
      ([(reg m0 .rsi, 24), (reg m0 .rdx, 24)] ++ stackRegion d S' :: gone tf tg) := by
  have hsc := stack_callee (S' := S') hpre hSr hrsp
  obtain ⟨hnw, hpw⟩ := hpre.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.nil_append] at hr
    rcases hr with rfl | rfl | rfl | hr
    · exact hnw _ (by simp)
    · exact hnw _ (by simp)
    · exact hsc.1
    · exact hnw _ (by simp [hr])
  · have hpw' := List.Pairwise.of_cons (by simpa only [List.cons_append, List.nil_append] using hpw)
    have := pairwise_shrink (l1 := [(reg m0 .rsi, 24), (reg m0 .rdx, 24)]) (s := stackRegion m0 S)
      (s' := stackRegion d S') (R := fun a b => Apart a.1 a.2 b.1 b.2) (l2 := gone tf tg) (by simpa using hpw')
      (fun x hx => hsc.2 _ _ hx) (fun x hx => apart_symm (hsc.2 _ _ (apart_symm hx)))
    simpa using this

/-- `E::ONE` at the call. -/
theorem consts_call (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128)
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) :
    ConstsAt σ0 S' ((reg m0 .rsi, 24) :: formBlocks tf) [(oneLabel, eNew 1 0 0)] d := by
  intro c hc
  obtain ⟨hes, hoffc, hap, hown⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 c hc
  refine ⟨EsAt.same hes fun j hj => hoff _ (not_scratchRet_of_apart hoffc.1 hoffc.2 hpre.1.1.1 hpre.1.1.2.1
    (by simpa using hj)), offStack_callee hpre hSr hrsp hoffc, fun r hr => hap r ?_, hown⟩
  simp only [List.mem_cons, List.mem_append] at hr ⊢
  rcases hr with rfl | hr
  · simp
  · exact .inr (.inl hr)

/-- The tables at the call. -/
theorem tables_call (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128)
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) :
    ∀ ts ∈ [clmulRodata, squareRodata], Statement.TablesAt d S' ts ∧
      (∀ b ∈ (reg m0 .rsi, 24) :: formBlocks tf, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬ σ0.own (off (Kraken.label! t.1).toBitVec i) := by
  have hS0 := hpre.1.1.1
  have hS1 := hpre.1.1.2.1
  intro ts hts'
  obtain ⟨hT, hA, hown⟩ := hpre.2.2.2.2.2.2.2.2.2.2.2 ts hts'
  refine ⟨tablesAt_below hT hS0 hSr hrsp fun t ht i hi => hoff _ fun hs => ?_, fun b hb => hA b ?_, hown⟩
  · have hap := (hT t ht).2.2.2
    have hnw := (hT t ht).2.2.1
    unfold Apart Statement.stackOf at hap
    unfold NoWrap at hnw
    unfold scratchRet at hs
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
    rw [rsp_sub hS0] at hap
    omega
  · simp only [List.mem_cons, List.mem_append] at hb ⊢
    rcases hb with rfl | hb
    · simp
    · exact .inr (.inl hb)

/-- **`add_scaled`'s precondition** at the call, entered 128 bytes below the entry's RSP, memory off the stack as
at the entry, RDI `self` and RSI `other`. -/
theorem as_pre (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 128) (hk : Kept m0.dmem d.dmem)
    (hoff : ∀ p, ¬scratchRet m0 S p → d.dmem.get? p = m0.dmem.get? p) (hdf : d.df = false)
    (hrdi : reg d .rdi = reg m0 .rsi) (hrsi : reg d .rsi = reg m0 .rdx) :
    AddScaledPre rt S' σ0 f g tf tg d := by
  have hC := ctx hpre (by omega)
  have hS0 := hpre.1.1.1
  have h16 := hpre.2.2.1
  have hbl := (pre_parts hpre).2.2.2.2.2.1
  have hmr := (pre_parts hpre).2.2.2.2.2.2.1
  have hno := (pre_parts hpre).2.2.2.2.2.2.2
  unfold AddScaledPre
  rw [hrdi, hrsi]
  refine ⟨callee_rtPre hC (by omega) hrsp hk (rt_call hpre hk hoff), hdf, ?_,
    (pre_parts hpre).2.2.1.move (objs_same hpre hoff rsi_objs) (gone_agree hpre hoff
      fun b hb => List.mem_append_left _ hb), (pre_parts hpre).2.2.2.1,
    (pre_parts hpre).2.2.2.2.1.move (objs_same hpre hoff rdx_objs) (gone_agree hpre hoff
      fun b hb => List.mem_append_right _ hb),
    fun b hb => ⟨(hbl b hb).1, fun i hi => hk _ ((hbl b hb).2.1 i hi), (hbl b hb).2.2⟩, ?_,
    (hmr (reg m0 .rsi, 24) (by simp)).2, fun p hp => hno p ?_, disjoint_call hpre hSr hrsp,
    consts_call hpre hSr hrsp hoff, tables_call hpre hSr hrsp hoff⟩
  · rw [hrsp, rsp_sub (by omega)]; omega
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact fun i hi => hk _ ((hmr (reg m0 .rsi, 24) (by simp)).1 i hi)
    · exact fun i hi => hk _ ((hmr (reg m0 .rdx, 24) (by simp)).1 i hi)
  · obtain ⟨r, hr, hin⟩ := hp
    exact ⟨r, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto, hin⟩

/-- **After `add_scaled`**: the result's form in `self`, `other`'s tree as at the entry. -/
theorem post_mem (hpre : FormAddPre rt S σ0 f g tf tg m0) {S' : Nat} (hSr : S' + 128 ≤ S) {d1 d2 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 128) (hk : Kept m0.dmem d1.dmem)
    (hoff : ∀ p, ¬scratchRet m0 S p → d1.dmem.get? p = m0.dmem.get? p) (hrdi : reg d1 .rdi = reg m0 .rsi)
    (hQ : AddScaledPost rt S' σ0 f g tf d1 d2) :
    d2.df = false ∧ ∃ σ, MemAt rt S σ0 f g tf tg m0 σ (reg m0 .rsi) (formBlocks tg) d2 := by
  have hC := ctx hpre (by omega)
  obtain ⟨σ', n, hpost, hF, ⟨rest', h1', h2'⟩, hH, hpw, hht, hocc, hno', hdf, hhk⟩ := hQ
  have h01 : HoleKept m0 d1 := fun p _ hn => by
    rw [hoff p fun hs => by
      have := (rtPre_stack_ok hpre.1 hs).1
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this]
    exact hn
  rw [hrdi] at hpost hF hht hno'
  obtain ⟨rest, hrest⟩ := live_split hpre
  have hsi : (reg m0 .rsi, 24) ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)] := by simp
  refine ⟨hdf, σ', n, rest, [], ⟨hpost.rtAt, fun p ho => ?_, h01.trans hhk, hpost.threads⟩, hrest, ?_,
    by simp, fun b hb i hi => ?_, hF, ⟨fun b hb => ⟨(hH b hb).1, (hH b hb).2.1, fun i hi => ?_⟩, hpw⟩,
    fun h1 h2 => hht (h1.imp (fun h1 i hi => ?_) fun h => ⟨UsizeAt.move h.1 fun j hj => ?_, h.2⟩) h2, hocc⟩
  · rcases hpost.2.2.2.2.1 p ho with h | h | h | h
    · exact .inl (.inl h)
    · exact .inr (unm_of_kept hk h)
    · exact absurd ho (hno' p ⟨_, List.mem_singleton_self _, h⟩)
    · obtain ⟨b, hb, hin⟩ := h
      exact .inl (.inr ⟨b, List.mem_append_left _ hb, hin⟩)
  · have e : rest'.Perm (formBlocks tg ++ rest) :=
      (List.perm_append_left_iff (formBlocks tf)).mp (h1'.symm.trans (hrest.trans (by simp)))
    exact h2'.trans ((e.append_left _).trans (by simp))
  · have hbg := tg_gone (tf := tf) hb
    obtain ⟨hl, hmap, hnw, -⟩ := gone_facts hpre hbg
    rw [← hoff _ (gone_not_stack hpre hbg hi)]
    refine hpost.2.2.2.1 _ fun hx => ?_
    rcases hx with h | h | h | h
    · exact hpre.1.2.2.1.1 b hl i hi h
    · exact gone_not_stack hpre hbg hi (callee_out hC (Sr := S') hSr hrsp h).2.2
    · rcases h with h | ⟨c, hc, hin⟩
      · exact gone_not_form hpre hsi hbg hi h
      · exact not_in_apart (apart_symm (tf_tg_apart hpre hc hb)) hnw
          (gone_facts hpre (List.mem_append_left _ hc)).2.2.1 hi hin
    · have := hk _ (hmap i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · obtain ⟨hor, hno, -⟩ := (hH b hb).2.2 i hi
    have hor' : σ0.own (byteAt b i) ∨ Unm m0 (byteAt b i) ∨ InRegions (formBlocks tf) (byteAt b i) :=
      hor.imp id (Or.imp_left (unm_of_kept hk))
    refine ⟨hor', hno, fun hs => ?_⟩
    rcases hor' with h | h | ⟨c, hc, hin⟩
    · exact hpre.1.2.2.2.1 _ hs h
    · have := (stack_ok hC hs).1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact inGone_not_stack hpre ⟨c, List.mem_append_left _ hc, hin⟩ hs
  · obtain ⟨h, hu, hle⟩ := h1 i hi
    refine ⟨h, UsizeAt.move hu fun j hj => ?_, hle⟩
    rw [off, addr_add]
    exact objs_same hpre hoff rsi_objs (24 * i + 8 + j) (by simp; omega)
  · exact objs_same hpre hoff rsi_objs j (by simp; omega)

/-- `post`'s regions at the entry's ghosts: the frame, `other`, the GOT slot, the result, `self`. -/
theorem post_regions :
    post.regions (g0 m0) = [(rspOf m0 - BitVec.ofNat 64 128, 136), (reg m0 .rdx, 24), (gotAddr "free", 8),
      (reg m0 .rdi, 24), (reg m0 .rsi, 24)] := by
  show [(g0 m0 17, 136), (g0 m0 3, 24), (g0 m0 18, 8), (g0 m0 5, 24), (g0 m0 4, 24)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 128 := by rw [g0, entryG_low (by decide)]; rfl
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdx
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rsi
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h3, h18, h5, h4]

/-- A form is apart from `free`'s GOT slot. -/
theorem form_got (hpre : FormAddPre rt S σ0 f g tf tg m0) {x : BitVec 64 × Nat}
    (hx : x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)]) : Apart x.1 x.2 (gotAddr "free") 8 := by
  have hga := ((pre_parts hpre).2.2.2.2.2.2.1 x hx).2
  have hx24 : x.2 = 24 := by simp only
      [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl
  exact apart_of_pt (by omega) (by decide) fun i hi j hj he =>
    blk_not_got hga (by omega) hi (l := "free") (by simp [runtimeSyms]) hj he

/-- **`post`'s new regions**, the result and `self`. -/
theorem fresh_post (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {d : MachineData}
    (hk : KeptRel (rtRel (σX σ0 (gone tf tg)).own) m0.dmem d.dmem) : Fresh2 m0 d (OutA σ0 S tf tg m0) post (g0 m0) 3 :=
        by
  have hC := ctx hpre hS
  have hfa := forms_apart hpre
  have hfr : ∀ x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)],
      Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 128) (128 + 8) := fun x hx =>
    apart_frame hC (objs_offStack hpre (List.mem_append_left _ hx)).2
  have hmr := (pre_parts hpre).2.2.2.2.2.2.1
  have hnX : ∀ x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (reg m0 .rdx, 24)], ∀ i < 24,
      ¬(σX σ0 (gone tf tg)).own (x.1 + BitVec.ofNat 64 i) := fun x hx i hi ho => by
    have hx24 : x.2 = 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> rfl
    rcases ho with h | h
    · exact (pre_parts hpre).2.2.2.2.2.2.2 _ ⟨x, hx, hx24 ▸ inRange_off hi (by decide)⟩ h
    · exact form_not_gone hpre hx (by rw [hx24]; exact hi) h
  intro r hr b n hb
  rw [post_regions] at hb
  have hxs : ∀ x ∈ [(reg m0 .rdi, 24), (reg m0 .rsi, 24)], ∀ i < x.2,
      OutA σ0 S tf tg m0 (x.1 + BitVec.ofNat 64 i) ∨ m0.dmem.get? (x.1 + BitVec.ofNat 64 i) = none :=
    fun x hx i hi => .inl (.inr (.inr ⟨x, hx, inRange_off hi (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> simp)⟩))
  match r, hr, hb with
  | 3, _, hb =>
    cases hb
    refine ⟨fun i hi => hk.getRt (hnX (reg m0 .rdi, 24) (by simp) i hi) ((hmr (reg m0 .rdi, 24) (by simp)).1 i hi),
        (objs_offStack hpre rdi_objs).1,
      fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h, fun _ => hxs (reg m0 .rdi, 24) (by simp)⟩
    rw [post_regions] at hb2
    match r2, hne, hb2 with
    | 0, _, hb2 => cases hb2; exact hfr (reg m0 .rdi, 24) (by simp)
    | 1, _, hb2 => cases hb2; exact hfa.2.1
    | 2, _, hb2 => cases hb2; exact form_got hpre (x := (reg m0 .rdi, 24)) (by simp)
    | 4, _, hb2 => cases hb2; exact hfa.1
    | 3, hne, _ => exact absurd rfl hne
  | 4, _, hb =>
    cases hb
    refine ⟨fun i hi => hk.getRt (hnX (reg m0 .rsi, 24) (by simp) i hi) ((hmr (reg m0 .rsi, 24) (by simp)).1 i hi),
        (objs_offStack hpre rsi_objs).1,
      fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd (by decide) h, fun _ => hxs (reg m0 .rsi, 24) (by simp)⟩
    rw [post_regions] at hb2
    match r2, hne, hb2 with
    | 0, _, hb2 => cases hb2; exact hfr (reg m0 .rsi, 24) (by simp)
    | 1, _, hb2 => cases hb2; exact hfa.2.2
    | 2, _, hb2 => cases hb2; exact form_got hpre (x := (reg m0 .rsi, 24)) (by simp)
    | 3, _, hb2 => cases hb2; exact apart_symm hfa.1
    | 4, hne, _ => exact absurd rfl hne

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- **From the entry to `post`**: the pushes and `add_scaled(&self, &other)`; a failed allocation in it ends at a
stop entry. -/
theorem entry_step (hp : Placed code k) (has : AddScaledSpec rt Sr) (hS : formAddStack Sr ≤ S)
    (hpre : FormAddPre rt S σ0 f g tf tg m0) :
    Eventually (step1 Host.exe) (fun st => (∃ gh, At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) post
      (PPost rt S σ0 f g tf tg m0) gh st (rtRel (σX σ0 (gone tf tg)).own)) ∨ AtStop st) ⟨m0, Host.addrOf k⟩ := by
  have hS128 : 128 ≤ S := by unfold formAddStack at hS; omega
  have hSr : addScaledStack Sr + 128 ≤ S := by unfold formAddStack at hS; unfold addScaledStack; omega
  have hC := ctx hpre hS128
  have hA := (entry_at (k := k) hpre hS128).toRel (rel := rtRel (σX σ0 (gone tf tg)).own)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hok : callOk2 [] [] [] entry post 3 wEntry.S0 [(0, 0, 128)] [] [] = true := by decide +kernel
  have hw := callOk2_within hok
  have h0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136) := by
    rw [entry_regions]; rfl
  have h1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdx, 24) := by
    rw [entry_regions]; rfl
  have hoff : ∀ p, ¬scratchRet m0 S p → st1.data.dmem.get? p = m0.dmem.get? p :=
    fun p hp' => leaf_off hpre hS128 hm hA.wf h0 hw (by decide) hp'
  have hk : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = reg m0 .rsi := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 4) rfl]
    show g0 m0 4 = _
    rw [g0, entryG_low (by decide)]
    exact fixedG_reg m0 128 .rsi
  have hrsi : reg st1.data .rsi = reg m0 .rdx := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 1 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1]
    exact BitVec.add_zero _
  have hdf : st1.data.df = false := (df_leaf hm).trans hpre.2.1
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (has (addScaledStack Sr) σ0 f g tf tg le_rfl) (as_pre hpre hSr hrsp hk hoff hdf hrdi hrsi) rfl
    (σ := []) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 128)]) (clim := []) (cp := []) hok
    (Rc := fun a => σ0.own a ∨ scratch st1.data (addScaledStack Sr) a ∨
      (InRange (reg st1.data .rdi) 24 a ∨ InRegions (formBlocks tf) a) ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 hQ
  have hg : gC [] [] [] (entry.envAt k (g0 m0) m0) st2.data = g0 m0 := rfl
  rw [hg]
  obtain ⟨σ', n, hpost, -⟩ := id hQ
  have hxs : ∀ p, InRange (reg st1.data .rdi) 24 p → InRegions (xs m0) p := fun p h =>
    ⟨(reg m0 .rsi, 24), by simp [xs], by rw [← hrdi]; exact h⟩
  have not_rc : ∀ p, Mine (xs m0) (σX σ0 (gone tf tg)) S m0 p → ¬(σ0.own p ∨
      scratch st1.data (addScaledStack Sr) p ∨ (InRange (reg st1.data .rdi) 24 p ∨ InRegions (formBlocks tf) p)) :=
    fun p hmine h => by
      rcases h with h | h | h | ⟨b, hb, hin⟩
      · exact hmine.2.1 (.inl h)
      · exact hmine.2.2.1 (callee_out hC hSr hrsp h).2.2
      · exact hmine.2.2.2 (hxs _ h)
      · exact hmine.2.1 (.inr ⟨b, List.mem_append_left _ hb, hin⟩)
  refine ⟨CallEff.of_rt_give hpost hk.toRel (fun a h => .inl (.inl h)) (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1)
      (fun a h => .inr h) (fun a h => h.elim (fun h => .inl (.inr (.inr (hxs a h))))
        fun ⟨b, hb, hin⟩ => .inl (.inl (.inr ⟨b, List.mem_append_left _ hb, hin⟩)))
      (fun a h => ⟨.inr h, h.elim fun b ⟨hb, hin⟩ => .inl (.inr ⟨b, List.mem_append_left _ hb, hin⟩)⟩)
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    nofun, fresh_post hpre hS128 ((Kept.toRel (rel := rtRel σ0.own) hk).trans_rt hpost.keepGive (fun _ h => .inl h)
      fun a h => .inl (h.imp_right fun ⟨b, hb, hin⟩ => ⟨b, List.mem_append_left _ hb, hin⟩)), nofun, nofun,
    fun a h => h.elim (fun h => .inl (by
      exact covered_all (ex := exOf [] []) (fun _ _ => rfl)
        (by decide +kernel : (entry.dirty ++ [(0, 0, 128)] ++ []).all (covered [] (exOf [] []) entry post) = true) h))
            (fun h => .inr (.inl h)),
    post_mem hpre hSr hrsp hk hoff hrdi hQ⟩
  rw [entry_regions] at hr
  match r, hr with
  | 0, hr =>
    cases hr
    obtain ⟨-, hno, hout⟩ := frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2
    rcases h with h | h | h | ⟨b, hb, hin⟩
    · exact hno (.inl h)
    · have := (callee_out hC hSr hrsp h).2.1
      have := (frame_in hC hi).1
      omega
    · exact hout (.inr (.inr (hxs _ h)))
    · exact hno (.inr ⟨b, List.mem_append_left _ hb, hin⟩)
  | 1, hr =>
    cases hr
    exact not_rc _ (other_mine hpre hS128 hi) h
  | 2, hr =>
    cases hr
    exact not_rc _ (got_mine hpre hi) h

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
