module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort

/-!
# `stack_offsets`: the call of `driftsort_main`

`sd_step`: from 21 sizes, `driftsort_main` by its contract (`DriftsortSpec`). It receives the
closure as a pointer, at RDX, to the locals' words `sizes`' pointer and length (`c`, 16 bytes), all
three on the frame above its return slot; it calls `malloc` and `free` through their GOT slots.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64.Coarsen (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wSd := run code (jumpTable code) cuts sd.i sd.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- Two ranges of different kinds are apart. -/
theorem kind_apart (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {σ : RtState}
    {b b2 : BitVec 64} {n n2 p q : Nat} (hn : 0 < n) (hn2 : 0 < n2) (hpq : p ≠ q) (hp : p < 3)
    (hq : q < 3) (h1 : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p)
    (h2 : ∀ i < n2, Kind σ0 S m0 σ (b2 + BitVec.ofNat 64 i) q) : Apart b n b2 n2 :=
  apart_of_disj hn hn2 h1 h2 (kind_disj hpre hS hpq hp hq)

/-- **The call of `driftsort_main`**: the order's buffer becomes the model's order, at `rd`; or the
sort stops. -/
theorem sd_step (hp : Placed code k) (hdrift : DriftsortSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) sd (PS false rt σ0 m0 sizes) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) rd (PR rt σ0 m0 sizes) g' st') ∨ AtStop st') st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, -, hnpos, σ1, hbuf, hF⟩ := hA.p
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hn8 := len8 hpre
  have h80 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 80) (by omega)
  have h3 : (g 3).toNat = sizes.length := by
    rw [show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]; exact (pre_parts hpre).2.2.2.1
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have h17 := base17 hA
  have hb0 : (sd.envAt k g st.data).regions[0]? = some (g 17, 88) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSd ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data :=
    rtAt_leaf (lim := [(0, 0, 80)]) hpre hS hA rfl hm (by decide +kernel) (by decide +kernel) hbuf.1
  have hnb1 : NewBlk σ0 m0 σ1 st1.data (g 26) (8 * sizes.length) := hbuf.2.2.1.kept hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (sd.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, h17]
    exact BitVec.add_zero _
  -- a byte outside the frame is kept by the leaf
  have hkeep : ∀ a, ¬FrHi m0 a → ¬((rspOf m0).toNat - 80 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 72) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 => hso a fun ha => by
    obtain ⟨q1, q2⟩ := inLim_frame hpre hS hA rfl (lim := [(0, 0, 80)]) (by decide) ha
    unfold FrHi at h1
    omega
  have hkeepM : ∀ {a}, Mine σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun {a} hmine => by
    rw [← mine_kept hpre hS hA (by decide +kernel) hmine]
    exact hkeep _ (fun h => kind_disj hpre hS (σ := σ1) (p := 0) (q := 1) (by decide) (by decide)
      (by decide) _ h hmine) fun h => hmine.2.2 (frame_stack hpre hS h.1 (by omega))
  -- the buffer's bytes
  have hbufb : ∀ i < 8 * sizes.length, InBuf σ0 m0 σ1 (g 26 + BitVec.ofNat 64 i) := fun i hi =>
    ⟨(hnb1.2.2 i hi).1, (hnb1.2.2 i hi).2⟩
  have hbufk : ∀ i < 8 * sizes.length,
      st1.data.dmem.get? (g 26 + BitVec.ofNat 64 i) = st.data.dmem.get? (g 26 + BitVec.ofNat 64 i) :=
    fun i hi => hkeep _ (fun h => kind_disj hpre hS (p := 0) (q := 2) (by decide) (by decide)
      (by decide) _ h (hbufb i hi)) (fun h => by
        obtain ⟨hm', ho, -⟩ := frame_ok hpre hS h.1 (by omega)
        rcases (hbufb i hi).1 with h' | h'
        · exact ho h'
        · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm')
  have hFr : UsizesAt st1.data.dmem (g 26) (List.range sizes.length) := by
    refine ⟨by have := hnb1.2.1; simpa using this, fun i hi => ?_⟩
    simp only [List.length_range] at hi
    rw [List.getElem_range]
    refine ProverAsm.Bus.X64.UsizeAt.of_eq (hF i hi) fun t ht => ?_
    rw [addr_add]; exact hbufk _ (by omega)
  -- `sizes`, read only
  have hsz : UsizesAt st1.data.dmem (reg m0 .rsi) sizes :=
    UsizesAt.of_eq (pre_parts hpre).2.2.1 fun i hi => hkeepM (sizes_mine hpre hi)
  -- the closure: a pointer to `sizes`' pointer and length in the locals
  have hw8 := Coarsen.usize_known (off := 8) (v := .var 4) hA.m hm hb0 (by decide) (by decide)
    (by decide +kernel)
  have hw16 := Coarsen.usize_known (off := 16) (v := .var 3) hA.m hm hb0 (by decide) (by decide)
    (by decide +kernel)
  have hw24 := Coarsen.usize_known (off := 24) (v := .ptr 0 8) hA.m hm hb0 (by decide) (by decide)
    (by decide +kernel)
  have e8 : g 17 + BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 72 := by
    rw [h17]; apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h80]; omega), h80, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
  have e24 : g 17 + BitVec.ofNat 64 24 = rspOf m0 - BitVec.ofNat 64 56 := by
    rw [h17]; apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [h80]; omega), h80, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega
  have h72 : (rspOf m0 - BitVec.ofNat 64 72).toNat = (rspOf m0).toNat - 72 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have h56 : (rspOf m0 - BitVec.ofNat 64 56).toNat = (rspOf m0).toNat - 56 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hrdx : reg st1.data .rdx = rspOf m0 - BitVec.ofNat 64 56 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.ptr 0 24) rfl, ← e24]
    show (sd.envAt k g st.data).base 0 + BitVec.ofInt 64 24 = _
    rw [Env.base_eq hb0]; rfl
  have hc8 : (Sym.ptr 0 8).eval (sd.envAt k g st.data) = rspOf m0 - BitVec.ofNat 64 72 := by
    rw [← e8]
    show (sd.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]; rfl
  have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
  have hrsi : (reg st1.data .rsi).toNat = sizes.length := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.var 3) rfl]; exact h3
  have hclos : UsizeAt st1.data.dmem (reg st1.data .rdx) (rspOf m0 - BitVec.ofNat 64 72).toNat ∧
      SizesRefAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 72) (reg m0 .rsi) sizes := by
    refine ⟨?_, ?_, ?_, hsz⟩
    · rw [hrdx, ← e24, ← hc8]; exact hw24
    · rw [← e8, ← h4]; exact hw8
    · rw [← e8, off, addr_add, ← h3]; exact hw16
  -- the closure's 8 bytes and its 16 bytes are the frame's, above the callee's return slot
  have hcl : ∀ i < 8, Kind σ0 S m0 σ1 (reg st1.data .rdx + BitVec.ofNat 64 i) 0 := fun i hi => by
    show FrHi m0 _
    rw [hrdx]
    unfold FrHi
    rw [toNat_add_ofNat _ _ (by omega), h56]
    omega
  have hcc : ∀ i < 16, Kind σ0 S m0 σ1 (rspOf m0 - BitVec.ofNat 64 72 + BitVec.ofNat 64 i) 0 :=
    fun i hi => by
      show FrHi m0 _
      unfold FrHi
      rw [toNat_add_ofNat _ _ (by omega), h72]
      omega
  have hmine : ∀ i < 8 * sizes.length, Kind σ0 S m0 σ1 (reg m0 .rsi + BitVec.ofNat 64 i) 1 :=
    fun i hi => sizes_mine hpre hi
  have hbk : ∀ i < 8 * sizes.length, Kind σ0 S m0 σ1 (reg st1.data .rdi + BitVec.ofNat 64 i) 2 :=
    fun i hi => by rw [hrdi]; exact hbufb i hi
  have hnwS : NoWrap (reg m0 .rsi) (8 * sizes.length) := (pre_parts hpre).2.2.1.1
  have hnwB : NoWrap (reg st1.data .rdi) (8 * sizes.length) := by rw [hrdi]; exact hnb1.2.1
  have hnwC : NoWrap (reg st1.data .rdx) 8 := by unfold NoWrap; rw [hrdx, h56]; omega
  have hnwC2 : NoWrap (rspOf m0 - BitVec.ofNat 64 72) 16 := by unfold NoWrap; rw [h72]; omega
  have hpos : 0 < 8 * sizes.length := by omega
  have hreg : Regions σ1 st1.data Sr [(reg st1.data .rdi, 8 * sizes.length),
      (reg m0 .rsi, 8 * sizes.length), (reg st1.data .rdx, 8)] := by
    refine kind_regions hpre hS hSr hrt1 hrsp (fun x hx => ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨hpos, hnwB, 2, by decide, hbk⟩
      · exact ⟨hpos, hnwS, 1, by decide, hmine⟩
      · exact ⟨Nat.succ_pos _, hnwC, 0, by decide, hcl⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨⟨hpos, hpos, 2, by decide, 1, by decide, by decide, hbk, hmine⟩,
        ⟨hpos, by decide, 2, by decide, 0, by decide, by decide, hbk, hcl⟩⟩,
        ⟨hpos, by decide, 1, by decide, 0, by decide, by decide, hmine, hcl⟩⟩
  -- with the closure's 16 bytes
  have hreg2 : Regions σ1 st1.data Sr [(rspOf m0 - BitVec.ofNat 64 72, 16),
      (reg st1.data .rdi, 8 * sizes.length), (reg m0 .rsi, 8 * sizes.length),
      (reg st1.data .rdx, 8)] := by
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx
      · exact kind_offStack hpre hS hSr hrt1 hrsp (p := 0) (by decide) (Nat.succ_pos _) hnwC2 hcc
      · exact hreg.1 x (by simpa using hx)
    · refine List.Pairwise.cons (fun y hy => ?_) hreg.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact kind_apart hpre hS (Nat.succ_pos _) hpos (by decide) (by decide) (by decide) hcc hbk
      · exact kind_apart hpre hS (Nat.succ_pos _) hpos (by decide) (by decide) (by decide) hcc hmine
      · unfold Apart; rw [hrdx, h56, h72]; omega
  -- the GOT slots of `malloc` and `free`
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hgot, -⟩, -⟩ := pre_parts hpre
  have hsub : driftsortGot.Sublist stackOffsetsGot := by decide
  have hgk : ∀ {l}, l ∈ driftsortGot → ∀ i < 8, Kind σ0 S m0 σ1 (gotAddr l + BitVec.ofNat 64 i) 1 :=
    fun hl i hi => got_mine hpre (hsub.subset hl) hi
  have hgot1 : GotOwn σ1 Sr [(reg st1.data .rdi, 8 * (List.range sizes.length).length),
      (reg m0 .rsi, 8 * sizes.length), (reg st1.data .rdx, 8)] driftsortGot st1.data := by
    simp only [List.length_range]
    refine ⟨⟨fun l hl => ?_, hgot.2.sublist hsub⟩, fun l hl i hi => mine_not_own hrt1
      (got_mine hpre (hsub.subset hl) hi)⟩
    obtain ⟨hby, hnw, -, har⟩ := hgot.1 l (hsub.subset hl)
    refine ⟨fun i hi => ?_, hnw,
      (kind_offStack hpre hS hSr hrt1 hrsp (p := 1) (by decide) (by decide) hnw (hgk hl)).1.2,
      fun a ha => ?_⟩
    · have hi8 : i < 8 := by simpa only [Int.toBytes_length] using hi
      rw [hkeepM (got_mine hpre (hsub.subset hl) hi8)]
      exact hby i hi
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact kind_apart hpre hS (Nat.succ_pos _) hpos (by decide) (by decide) (by decide) (hgk hl) hbk
      · exact har _ (by simp)
      · exact kind_apart hpre hS (Nat.succ_pos _) (Nat.succ_pos _) (by decide) (by decide) (by decide) (hgk hl)
          hcl
  have hPc : SortPre rt Sr σ1 (fun d e ↦ UsizeAt d e (rspOf m0 - BitVec.ofNat 64 72).toNat ∧
      SizesRefAt d (rspOf m0 - BitVec.ofNat 64 72) (reg m0 .rsi) sizes) 8 driftsortGot sizes
      (List.range sizes.length) (reg m0 .rsi) st1.data := by
    refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt1, by rw [hrdi]; exact hFr, by simpa using hrsi,
      fun x hx => List.mem_range.mp hx, hclos, hsz, by simpa using hreg, hgot1,
      (Coarsen.df_leaf hm).trans hdf⟩
  refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc
    (hdrift σ1 sizes (List.range sizes.length) (reg m0 .rsi) (rspOf m0 - BitVec.ofNat 64 72))
    ⟨hPc, by simpa using hreg2, List.nodup_range⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 10) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨
      InRange (reg st1.data .rdi) (8 * (List.range sizes.length).length) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => h.imp (fun h => ⟨_, h⟩) id
  intro st2 ⟨σ2, ys, hpost, hnown, hlive, hys, hperm, hsorted, hdf2⟩
  simp only [List.length_range] at hpost hnown ⊢
  have hbufG : ∀ a, InRange (reg st1.data .rdi) (8 * sizes.length) a → σ0.own a ∨ Unm m0 a :=
    fun a h => by
      obtain ⟨i, hi, rfl⟩ := inRange_elim h
      rw [hrdi]; exact (hbufb i hi).1
  refine ⟨CallEff.of_rtpost hpost hk0 (fun a h => (hrt1.2.2 a h).imp Or.inl id)
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) (fun a h => (hbufG a h).imp Or.inl id)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
        hrt1 hrsp (fun b n hb => by cases hb) (fun r b n hb i hi hG => ?_)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    hdf2, h27, by omega, σ2, ⟨⟨hpost.2.1, hpost.2.2.1, fun a h => ?_⟩, ?_, ?_, hbuf.2.2.2⟩, ?_⟩
  · -- the regions are not the buffer
    obtain ⟨hn0, hok⟩ := std_ok hpre hS (std_mem hA (fun r hr => by interval_cases r <;> rfl) rfl
      (regions_lt (B := sd.toCut) hb) hb)
    obtain ⟨j, hj, he⟩ := inRange_elim hG
    rw [hrdi] at he
    obtain ⟨hm', ho⟩ := hok i hi
    rw [he] at hm' ho
    rcases (hbufb j hj).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
  · rcases hpost.2.2.2.2 a h with h | h | h
    · exact hrt1.2.2 a h
    · exact .inr (ProverAsm.Bus.X64.unm_of_kept hk0 h)
    · exact hbufG a h
  · rw [hlive]; exact hbuf.2.1
  · refine ⟨fun i hi => hpost.1.2 _ (hnb1.1 i hi), hnb1.2.1, fun i hi => ⟨(hnb1.2.2 i hi).1, ?_⟩⟩
    refine hnown _ ?_
    rw [hrdi]
    unfold InRange
    show (g 26 + BitVec.ofNat 64 i - g 26).toNat < _
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hi
  · show UsizesAt st2.data.dmem (g 26) (offsetsOrder sizes)
    rw [← sorted_eq_order sizes hperm hsorted, ← hrdi]; exact hys

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
