module

public import ProverAsm.Bus.X64.LayoutTables.Col.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `col`: the entry

The entry cut (`Cut2.entry`: the frame, the result, `malloc`'s GOT slot, `E::ONE`, `E::GEN`) from
`ColPre` (`entry_at`); a callee entered 64 bytes below the entry's RSP (`callee_rtPre`,
`callee_out`); the constants' words (`one_words`, `gen_words`); and the walk to `malloc(8)`
(`entry_step`), which ends at `post1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutCol

set_option Elab.async false

@[expose] public section

/-- After the first `malloc`: the runtime at some `σ1`, and RAX (ghost 21) null with the live blocks as
they were, or the new live block of 8 bytes. -/
def P1 [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧ ((g 21 = 0 ∧ σ1.live = σ0.live) ∨
    (g 21 ≠ 0 ∧ σ1.live = (g 21, 8) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 21) 8 ∧ (g 21).toNat % 8 = 0))

/-! ## Constants -/

/-- An `E`'s byte. -/
theorem esAt_byte {d : DataMem} {a : BitVec 64} {x : E} (hx : EsAt d a [x]) {j : Nat} (hj : j < 24) :
    d.get? (a + BitVec.ofNat 64 j) = x.toBytes[j]? := by
  have hl : j < ([x].flatMap E.toBytes).length := by simp [E_toBytes_length]; omega
  rw [hx.2 j hl, ← List.getElem?_eq_getElem hl]
  simp

theorem one_bytes : ∀ j < 3, ∀ i < 8,
    (eNew 1 0 0).toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (if j = 0 then 1 else 0)) i) := by
  decide

theorem gen_bytes : ∀ j < 3, ∀ i < 8,
    eGen.toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (if j = 0 then 2 else 0)) i) := by
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 64 labs

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 64, 72), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (oneAddr, 24),
        (genAddr, 24)] := by
  show [(g0 m0 17, 72), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 24), (g0 m0 20, 24)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 64 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by
    rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 64 .rdi
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = oneAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  have h20 : g0 m0 20 = genAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs, gotLabs]⟩]; rfl
  rw [h17, h5, h18, h19, h20]

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S) {b : BitVec 64}
    {n : Nat} (h : Apart b n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 64) 72 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold Apart at h ⊢
  rw [rsp_sub hS0] at h
  rw [rsp_sub (by omega)]
  omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨⟨⟨-, -, hmapS⟩, -, -, -, -, -⟩, -, -, -, hmapR, ⟨hall, -⟩, hgs, hgo, hone, hgen⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -, hgaR⟩ := hall (reg m0 .rdi, 24) (by simp)
  have hmal : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hmal).2.1
  have hapG : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hmal i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have hgR : Apart (gotAddr "malloc") 8 (reg m0 .rdi) 24 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got hgaR (by norm_num) hj hmal hi he.symm
  obtain ⟨-, ⟨hnwO, hapO⟩, hORo, -⟩ := hone
  obtain ⟨-, ⟨hnwN, hapN⟩, hNR, -⟩ := hgen
  have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 64) 72 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 64) 72 := fun i hi => by
    have := hmapS (S - 64 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 + i) =
      rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hFR := apart_frame hpre hS hapR
  have hFG := apart_frame hpre hS hapG
  have hFO := apart_frame hpre hS hapO
  have hFN := apart_frame hpre hS hapN
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact hnwG
    | 3, hb => cases hb; exact hnwO
    | 4, hb => cases hb; exact hnwN
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact (hgs.1 _ hmal).1.1
    | 3, hb => cases hb; exact esAt_mapped (pre_parts hpre).2.2.2.2.2.2.2.2.1.1
    | 4, hb => cases hb; exact esAt_mapped (pre_parts hpre).2.2.2.2.2.2.2.2.2.1
  · have hro' : r ∉ [2, 3, 4] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFR hFG hFO hFN hgR hORo hNR
    dsimp only at hFR hFG hFO hFN hgR hORo hNR
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 4, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 1, 4, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'

omit [Host] in
/-- A constant's word at the entry. -/
theorem const_word {a : BitVec 64} {x : E} (hx : EsAt m0.dmem a [x]) {j v : Nat} (hj : j < 3)
    (hv : ∀ i < 8, x.toBytes[8 * j + i]? = some (byteOf (BitVec.ofNat 64 v) i)) :
    ∀ i < 8, m0.dmem.get? (a + BitVec.ofNat 64 (8 * j + i)) = some (byteOf (BitVec.ofNat 64 v) i) :=
  fun i hi => (esAt_byte hx (by omega)).trans (hv i hi)

/-- **At the entry.** -/
theorem entry_at (hpre : ColPre rt S σ0 m0) (hS : 64 ≤ S) :
    At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨-, hdf, -, -, -, -, hgs, -, hone, hgen⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_) hdf
  · have hb2 : ((Cut2.entry 64 [(5, 24)] labs labW 11 [2, 3, 4]).envAt k
        (entryG m0 64 labs) m0).base 2 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
    have hb3 : ((Cut2.entry 64 [(5, 24)] labs labW 11 [2, 3, 4]).envAt k
        (entryG m0 64 labs) m0).base 3 = oneAddr := entry_label_base (j := 1) (by decide)
    have hb4 : ((Cut2.entry 64 [(5, 24)] labs labW 11 [2, 3, 4]).envAt k
        (entryG m0 64 labs) m0).base 4 = genAddr := entry_label_base (j := 2) (by decide)
    simp only [labW, gotWords, List.mapIdx_cons, List.mapIdx_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hi ⊢
    · rw [hb2, Nat.zero_add]
      exact GotSlots.byte hgs (by simp [runtimeSyms]) hi
    · rw [hb3]; exact const_word hone.1 (j := 0) (by decide) (fun i hi => one_bytes 0 (by decide) i hi) i hi
    · rw [hb3]; exact const_word hone.1 (j := 1) (by decide) (fun i hi => one_bytes 1 (by decide) i hi) i hi
    · rw [hb3]; exact const_word hone.1 (j := 2) (by decide) (fun i hi => one_bytes 2 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 0) (by decide) (fun i hi => gen_bytes 0 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 1) (by decide) (fun i hi => gen_bytes 1 (by decide) i hi) i hi
    · rw [hb4]; exact const_word hgen.1 (j := 2) (by decide) (fun i hi => gen_bytes 2 (by decide) i hi) i hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    obtain ⟨hS0, hS1⟩ := stack_facts hpre
    have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
    match r, hr' with
    | 0, hr =>
      cases hr
      have hfr : (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 64 + i := by
        rw [toNat_add_ofNat _ _ (by omega), hlo]
      exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.2
    | 1, hr => cases hr; exact (res_mine hpre hi).not_out hpre
    | 2, hr => cases hr; exact (got_mine hpre hi).not_out hpre
    | 3, hr => cases hr; exact (const_mine hpre hone hi).not_out hpre
    | 4, hr => cases hr; exact (const_mine hpre hgen hi).not_out hpre

/-! ## A callee's stack -/

/-- A callee's stack, entered 64 bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hpre : ColPre rt S σ0 m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 56 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hpre : ColPre rt S σ0 m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 64 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 64 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 64 - Sr :=
    by rw [rsp_sub (by omega), h64]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega

/-- **A callee's stack is there**, entered 64 bytes below the entry's RSP. -/
theorem callee_stackOk (hpre : ColPre rt S σ0 m0) (hSr : Sr + 64 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h64 := rsp_sub (x := rspOf m0) (n := 64) (by omega)
  refine ⟨by rw [hd, h64]; omega, by rw [hd, h64]; omega, fun i hi => ?_⟩
  have := hk _ ((pre_rt hpre).1.2.2 (S - 64 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 64 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h64]; omega), rsp_sub (by omega), h64]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, entered 64 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : ColPre rt S σ0 m0) (hSr : Sr + 64 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 64) (hk : Kept m0.dmem d.dmem)
    (hrt : RtOk rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨-, -, -, -, -, -, -, hgo, -⟩ := pre_parts hpre
  refine ⟨callee_stackOk hpre hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => hgo l hl i hi (callee_stack hpre hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
  obtain ⟨hm, hn⟩ := stack_ok hpre hs
  rcases hrt.2 a ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- The runtime after a `malloc`: its invariant and live blocks, and what it owns, the entry's, what
was not data memory then. -/
theorem rtAt_of_malloc {σ σ' : RtState} {d d' : MachineData} (hk0 : Kept m0.dmem d.dmem)
    (hpost : RtPost rt Sr σ σ' (fun _ => False) d d') (hrt : RtOk rt σ0 m0 σ d) :
    RtOk rt σ0 m0 σ' d' := by
  refine ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩
  rcases hpost.2.2.2.2.1 a h with h | h | h
  · exact hrt.2 a h
  · exact .inr (unm_of_kept hk0 h)
  · exact h.elim

/-! ## `malloc(8)` -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S


/-- **From the entry to `post1`**: `malloc(8)` through the GOT. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 64 ≤ S)
    (hpre : ColPre rt S σ0 m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 64 (Out σ0 S m0) (Hp σ0 m0) post1 (P1 rt σ0 m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 64 ≤ S := by omega
  have hA := entry_at (k := k) hpre hS
  obtain ⟨hrt0, hdf, -⟩ := pre_parts hpre
  have hrt : RtOk rt σ0 m0 σ0 m0 := ⟨⟨hrt0.2.1, hrt0.2.2.1, hrt0.2.2.2.2.1⟩, fun a h => .inl h⟩
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hstd : Std0 entry = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (kept_frame hA hstd)]
    exact BitVec.add_zero _
  have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
    rtOk_leaf hpre hS hA hstd hm (lim := [(0, 0, 64)]) (by decide +kernel) (by decide +kernel) hrt
      fun r hr b n hb => absurd (regions_lt (B := entry.toCut) (g' := g0 m0) hb) (by
        simp [entry, Cut2.entry, Cut.entry, labs, gotLabs]; omega)
  have hPc := callee_rtPre hpre hSr hrsp hk1 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 21)]) (resM := []) (p := 5) (lim := [(0, 0, 64)])
    (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  have hpost := hal.1
  refine ⟨CallEff.of_rtpost hpost hk1 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), hdf2, σ1, rtAt_of_malloc hk1 hpost hrt1, ?_⟩
  · -- the callee's footprint misses the regions
    have hr5 : r < 5 := by
      have := regions_lt (B := entry.toCut) hr
      simpa [entry, Cut2.entry, Cut.entry, labs, gotLabs] using this
    have hno := reg0_not_own hpre hS hA hstd hrt hr5 hr hi
    rcases h with h | h | h
    · exact hno h
    · have ho := (callee_out hpre hSr hrsp h).2
      rcases reg0_cases hpre hA hstd hr5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
      · have hlo := rsp_sub (x := rspOf m0) (n := 64) (by omega)
        have hfr : (rspOf m0 - BitVec.ofNat 64 64 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 64 + i := by
          rw [toNat_add_ofNat _ _ (by omega), hlo]
        rw [hfr] at ho; omega
      · exact (hmine i hi).2.2 ho.2
    · exact h
  · -- after the call
    have h21 : gC [] [(.rax, 21)] [] (entry.envAt k (g0 m0) m0) st2.data 21 = reg st2.data .rax := rfl
    rw [h21]
    have hrdi : (reg st1.data .rdi).toNat = 8 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 8) rfl]; rfl
    rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
    · exact .inl ⟨h0, hl⟩
    · rw [hrdi] at hl hH hal8
      refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
        hal8 3 (by decide) (by decide)⟩
      rcases (hH.2.2 i hi).1 with h | h | h
      · exact .inl h
      · exact .inr (unm_of_kept hk1 h)
      · exact h.elim

end

end

end ProverAsm.Bus.X64.LayoutTables.Col
