module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Callee

/-!
# `limb`'s result

The last `add` writes the result, which is outside the frame. Every region of a cut is apart from the result
(`res_out`), so a cut's facts hold with the result an outer memory (`AtL.widen`, the outer memory `Out 640
[(RDI, 24)]`). `add`'s precondition with the result and two frame forms (`formAddPreR`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- A range apart from `b`'s `l` bytes has none of its bytes there. -/
theorem notIn_of_apart {a b : BitVec 64} {n l : Nat} (hnw : NoWrap a n) (hnwb : NoWrap b l) (hap : Apart a n b l) :
    ∀ i < n, ¬InRange b l (a + BitVec.ofNat 64 i) := fun i hi hin => by
  unfold NoWrap at hnw
  rw [inRange_iff hnwb, toNat_add_ofNat _ _ (by omega)] at hin
  unfold Apart at hap
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 d1 : MachineData} {cp : Caps}

/-- The outer memory with the result. -/
abbrev OutR (S : Nat) (σ0 : RtState) (m0 : MachineData) : BitVec 64 → Prop := Out 640 [(reg m0 .rdi, 24)] σ0 S m0

/-- At a cut of `limb`, the result an outer memory. -/
abbrev AtR (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 640 (OutR S σ0 m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- The result: off the stack, none of the runtime's, apart from the GOT slots, data memory, not wrapping. -/
theorem res_facts (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    OffStack m0 S (reg m0 .rdi) 24 ∧ (∀ i < 24, ¬σ0.own (off (reg m0 .rdi) i)) ∧ GotApart (reg m0 .rdi) 24 ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ NoWrap (reg m0 .rdi) 24 := by
  have hR := (h.2.2.2.2.2.2.2.2.2.1.1 (reg m0 .rdi, 24) List.mem_cons_self)
  exact ⟨hR.1, hR.2.1, hR.2.2, h.2.2.2.2.2.2.2.2.1, hR.1.1⟩

/-- **The captures are apart from the result.** -/
theorem cap_res (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    ∀ q ∈ capRegs m0 cp, ∀ i < q.2, ¬InRange (reg m0 .rdi) 24 (q.1 + BitVec.ofNat 64 i) := fun q hq =>
  notIn_of_apart (hcp.2.2.2.2.2.2.2.2.2 q hq).1.1 (res_facts h).2.2.2.2 (hcp.2.2.2.2.2.2.2.2.2 q hq).2.1

/-- **The label regions are apart from the result.** -/
theorem lab_res (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    ∀ q ∈ labRegs, ∀ i < q.2, ¬InRange (reg m0 .rdi) 24 (q.1 + BitVec.ofNat 64 i) := by
  have hcon := h.2.2.2.2.2.2.2.2.2.2.1
  have hnwr := (res_facts h).2.2.2.2
  intro q hq
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.map_map] at hq
  rcases hq with rfl | rfl | hq
  · exact fun i hi => (res_facts h).2.2.1 "malloc" (by simp [runtimeSyms]) i hi
  · obtain ⟨-, hoff, hap, -⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    exact notIn_of_apart hoff.1 hnwr (hap (reg m0 .rdi, 24) List.mem_cons_self)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hT, hA, -⟩ := hcon.2 flushesRodata (by simp)
    have hm := lcpi_mem p hp
    obtain ⟨-, -, hnw, -⟩ := hT _ hm
    have hap := hA (reg m0 .rdi, 24) List.mem_cons_self _ hm
    have hlen : (wordsLE p.2).length = 32 := by
      simp only [lcpi, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hlen] at hnw hap
    have hap' : Apart (Kraken.label! p.1).toBitVec 32 (reg m0 .rdi) 24 := by
      unfold Apart at hap ⊢
      simp only at hap
      omega
    exact notIn_of_apart hnw hnwr hap'

/-- **A cut's regions are apart from the result**: the frame, the captures, the label regions. -/
theorem res_out (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 c P g st) (hc : Std c = true) (hg : GC m0 cp g) (hl : c.rs.length ≤ 21) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬InRange (reg m0 .rdi) 24 (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi
  have hr := regions_lt (B := c.toCut) hb
  rw [region_get hc (by omega)] at hb
  obtain ⟨g37, g32, g33, g34, g35, g36⟩ := hg
  have hcr : ∀ (ix gh n' : Nat) (q : BitVec 64 × Nat), rs0[ix]? = some (gh, n') → g gh = q.1 → n' = q.2 →
      q ∈ capRegs m0 cp → (rs0[ix]?).map (fun p => (g p.1, p.2)) = some (b, n) →
      ¬InRange (reg m0 .rdi) 24 (b + BitVec.ofNat 64 i) :=
    fun ix gh n' q hr' hgq hn hq hb' => by
      rw [hr'] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hgq]
      exact cap_res hcp h q hq i (by rw [← hn]; exact hi)
  match r, hr with
  | 0, _ =>
    simp only [rs0] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hS0, hS1⟩ := hC.stack
    have := hC.hS
    have hb17 : g 17 = frB 640 m0 := base17 hA
    rw [hb17]
    obtain ⟨⟨hnw, hap⟩, -⟩ := res_facts h
    intro hin
    rw [inRange_iff hnw, frame_toNat hC (j := i) hi] at hin
    unfold Apart at hap
    rw [rsp_sub hS0] at hap
    omega
  | 1, _ => exact hcr 1 37 32 (off (reg m0 .rsi) 8, 32) rfl g37 rfl (by simp [capRegs]) hb
  | 2, _ => exact hcr 2 32 8 (cp.pc, 8) rfl g32 rfl (by simp [capRegs]) hb
  | 3, _ => exact hcr 3 33 8 (cp.pv, 8) rfl g33 rfl (by simp [capRegs]) hb
  | 4, _ => exact hcr 4 34 8 (cp.pi, 8) rfl g34 rfl (by simp [capRegs]) hb
  | 5, _ => exact hcr 5 35 8 (cp.pf, 8) rfl g35 rfl (by simp [capRegs]) hb
  | 6, _ => exact hcr 6 36 1 (off (rspOf m0) 8, 1) rfl g36 rfl (by simp [capRegs]) hb
  | t + 7, _ =>
    have ht : t < 14 := by omega
    obtain ⟨hj', hr', -⟩ := rs0_lab t ht
    rw [show t + 7 = 7 + t by omega, hr'] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [base_lab hA hc ht]
    exact lab_res h _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩) i hi

/-- **A cut with the result an outer memory**: its regions are apart from the result. -/
theorem AtL.widen {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtL k S σ0 m0 c P g st)
    (hres : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬InRange (reg m0 .rdi) 24 (b + BitVec.ofNat 64 i)) :
    AtR k S σ0 m0 c P g st := by
  have hmono : ∀ a, Out 640 [] σ0 S m0 a → OutR S σ0 m0 a := fun a h =>
    h.imp_right (Or.imp_right fun h => absurd h not_inRegions_nil)
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame.mono fun a h => ?_, fun r b n hb hr i hi ho => ?_,
    fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp_left (hmono _), hA.p⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (hmono a h)))
    · exact .inr (.inr (.inr h))
  · rcases ho with ho | ho | ⟨q, hq, hin⟩
    · exact hA.outer r b n hb hr i hi (.inl ho)
    · exact hA.outer r b n hb hr i hi (.inr (.inl ho))
    · rw [List.mem_singleton] at hq
      subst hq
      exact hres r b n hb i hi hin

/-- **`add`'s precondition with the result**, entered at the frame's 16: the result RDI, the two forms the frame's
24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem formAddPreR (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hC : Ctx 640 S [] σ0 m0)
    {Sa : Nat} (hSa : formAddStack Sa + 624 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = frB 640 m0 + BitVec.ofNat 64 16) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
        (hkm : KeptMine σ0 S m0 d1)
    (hdf : d1.df = false) {os ox : Nat}
    (hw : ∀ w ∈ [(os, 24), (ox, 24)], 24 ≤ w.1 ∧ w.1 + w.2 ≤ 648)
    (hwp : [(os, 24), (ox, 24)].Pairwise fun w w' => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = reg m0 .rdi) (hrsi : reg d1 .rsi = frB 640 m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB 640 m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB 640 m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt (formAddStack Sa) σ f f2 tf tg d1 := by
  have hC' : Ctx (640 - 16) S [] σ0 m0 := ctx_sub hC (by decide)
  have hrsp' : rspOf d1 = rspOf m0 - BitVec.ofNat 64 (640 - 16) := hrsp.trans (frB_add hC (by decide))
  have hSr : formAddStack Sa + (640 - 16) ≤ S := hSa
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hfr : ∀ x : Nat, 16 ≤ x → frB 640 m0 + BitVec.ofNat 64 x =
      rspOf m0 - BitVec.ofNat 64 (640 - 16) + BitVec.ofNat 64 (x - 16) := fun x hx => by
    rw [← frB_add hC (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (x - 16) = x by omega]
  have hpos : ∀ x ∈ formBlocks tf ++ formBlocks tg, 0 < x.2 := fun x hx =>
    (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 :=
    fun x hx => ⟨(hbl x hx).1, (hbl x hx).2, hpos x hx⟩
  have h1 := hw (os, 24) (by simp)
  have h2 := hw (ox, 24) (by simp)
  simp only at h1 h2
  have hw' : ∀ w ∈ [(os - 16, 24), (ox - 16, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ 640 - 16 + 8 ∧ 0 < w.2 := by
    intro w hw0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw0
    rcases hw0 with rfl | rfl <;> simp only <;> omega
  have hwp' : [(os - 16, 24), (ox - 16, 24)].Pairwise
      fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1 := by
    show List.Pairwise _ ([(os, 24), (ox, 24)].map fun w : Nat × Nat => (w.1 - 16, w.2))
    refine List.pairwise_map.mpr (hwp.imp_of_mem fun {a b} ha hb hab => ?_)
    have h1 := (hw a ha).1
    have h2 := (hw b hb).1
    simp only at hab ⊢
    omega
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC' hSr hrsp' hrt hk0 hw' hwp' hnb (Kept.refl _) hbp
  have hws : ∀ w ∈ [(os - 16, 24), (ox - 16, 24)], 0 < w.2 ∧ w.1 + w.2 ≤ 640 - 16 + 8 :=
    fun w hw0 => ⟨(hw' w hw0).2.2, (hw' w hw0).2.1⟩
  have hbn : ∀ x ∈ formBlocks tf ++ formBlocks tg, NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx => (hnb x hx).2
  have hR := callee_rtPre_rt hC' hSr hrsp' hk0 hrt
  obtain ⟨h16, -⟩ := ret_callee hC' h.1.2.2.1 (by decide) hrt hrsp'
  have hc := fconsts_callee h hC' hSr hrsp' hrt hkm hws hbn
  have hcon := h.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨⟨hnwr, hapr⟩, hownr, hgotr, hmapr, -⟩ := res_facts h
  have hfa : [(reg d1 .rsi, 24), (reg d1 .rdx, 24)] = frameAreas (640 - 16) m0 [(os - 16, 24), (ox - 16, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrsi, hrdx, hfr os (by omega), hfr ox (by omega)]
  -- the result apart from the frame's forms, the callee's stack and the blocks
  have hresA : ∀ y ∈ frameAreas (640 - 16) m0 [(os - 16, 24), (ox - 16, 24)] ++
      stackRegion d1 (formAddStack Sa) :: (formBlocks tf ++ formBlocks tg), Apart (reg m0 .rdi) 24 y.1 y.2 := by
    have hlo := rsp_sub (x := rspOf m0) (n := 640 - 16) (by omega)
    unfold Apart at hapr
    rw [rsp_sub hS0] at hapr
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · simp only [frameAreas, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hy
      have hC'' := hC'
      rcases hy with rfl | rfl
      · unfold Apart
        rw [frame_toNat hC' (j := os - 16) (by omega)]
        omega
      · unfold Apart
        rw [frame_toNat hC' (j := ox - 16) (by omega)]
        omega
    · rcases List.mem_cons.mp hy with rfl | hy
      · unfold Apart stackRegion
        simp only
        rw [hrsp', rsp_sub (by rw [hlo]; omega), hlo]
        omega
      · exact Recs.newBlk_apart_entry (hnb y hy).2.1 (hpos y hy) (by decide) (fun i hi => hmapr i hi) hownr
  have hnotR : NotOwned σ [(reg m0 .rdi, 24)] := by
    rintro p ⟨r, hr, hp⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    rw [inRange_iff hnwr] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    rcases hrt.2 _ ho with h' | h'
    · exact hownr i hi h'
    · have := hmapr i hi
      unfold Unm at h'
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this
  unfold FormAddPre
  rw [show reg d1 .rsi = _ from hrsi, show reg d1 .rdx = _ from hrdx, hrdi]
  rw [hrsi, hrdx] at hfa
  refine ⟨hR, hdf, h16, hf, hfs, hg, hA3, fun r hr => ?_, fun p ⟨r, hr, hp⟩ => ?_, ⟨fun r hr => ?_, ?_⟩,
    fun c hc' => ?_, fun ts hts => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨fun i hi => hk0.getRt (hownr i hi) (hmapr i hi), hgotr⟩
    · exact hA1 r (by rw [← hfa]; exact hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnotR p ⟨_, List.mem_cons_self, hp⟩
    · exact hA2 p ⟨r, by rw [← hfa]; exact hr, hp⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hnwr
    · exact hA4.1 r (by rw [← hfa]; exact hr)
  · refine List.Pairwise.cons (fun y hy => hresA y ?_) ?_
    · rw [← hfa]; exact hy
    · rw [← hfa] at hA4; exact hA4.2
  · simp only [List.mem_singleton] at hc'
    subst hc'
    obtain ⟨hes, hoff, hap, hown⟩ := hc.1 (oneLabel, eNew 1 0 0) (by simp)
    refine ⟨hes, hoff, fun w hw0 => ?_, hown⟩
    rcases List.mem_cons.mp hw0 with rfl | hw0
    · exact (hcon.1 (oneLabel, eNew 1 0 0) (by simp)).2.2.1 (reg m0 .rdi, 24) List.mem_cons_self
    · exact hap w (by rw [← hfa]; exact hw0)
  · obtain ⟨hT, hTa, hTo⟩ := hc.2 ts (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hts ⊢; tauto)
    refine ⟨hT, fun b hb => ?_, hTo⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (hcon.2 ts (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hts ⊢; tauto)).2.1
        (reg m0 .rdi, 24) List.mem_cons_self
    · exact hTa b (by rw [← hfa]; exact hb)

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
