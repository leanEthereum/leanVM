module

public import ProverAsm.Bus.X64.LayoutTables.Named.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Named.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1

/-!
# `named`: the entry and the buffer

The entry cut (`Cut2.entryGot`: the frame, the result, the GOT slots of `malloc` and `memcpy`) from `NamedPre`
(`entry_at`); `malloc(24 · n)` (`entry_step`); a null buffer stops, else the loop's head at the first name
(`pm_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Out Hp frame_ok frame_in blk_not_got apart_frame rtOk_leaf
  callee_rtPre_rt malloc_eff_rt df_leaf)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverX64V3Clmul.Verifier.TablesClosure1

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {cs : List String}
  {ps : List (BitVec 64)} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs syms)

/-- The entry's bases. -/
theorem entry_bases : Bases m0 (g0 m0) := by
  refine ⟨by rw [g0, entryG_low (by decide)]; rfl, by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 80 .rdi,
    ?_, ?_⟩
  · unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [syms, gotLabs]⟩]; rfl
  · unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [syms, gotLabs]⟩]; rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 80, 88), (reg m0 .rdi, 24), (gotAddr "malloc", 8), (gotAddr "memcpy", 8)] := by
  show [(g0 m0 17, 88), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  obtain ⟨h17, h5, h18, h19⟩ := entry_bases (m0 := m0)
  rw [h17, h5, h18, h19]

/-- A GOT slot of `syms`: a runtime slot, off the stack, apart from the result. -/
theorem got_facts (hpre : NamedPre rt S σ0 cs ps m0) {l : Label} (hl : l ∈ syms) :
    l ∈ runtimeSyms ∧ NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (gotAddr l) 8 (reg m0 .rdi) 24 := by
  obtain ⟨hrt, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hS0, hS1⟩ := hrt.1.1, hrt.1.2.1
  have hm := syms_runtime hl
  refine ⟨hm, (hrt.2.2.2.2.1.1 _ hm).2.1, apart_of_pt (by decide) (by omega) fun i hi j hj he =>
    hrt.2.2.2.2.2 _ hm i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj),
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      blk_not_got (hall _ List.mem_cons_self).2.2 (by norm_num) hj hm hi he.symm⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨⟨⟨-, -, hmapS⟩, -, -, -, hgs, -⟩, -, -, -, -, -, hmapR, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnwR, hapR⟩, -, -⟩ := hall _ List.mem_cons_self
  obtain ⟨hmM, hnwM, hapM, hRM⟩ := got_facts hpre (l := "malloc") (by simp [syms])
  obtain ⟨hmC, hnwC, hapC, hRC⟩ := got_facts hpre (l := "memcpy") (by simp [syms])
  have hlo := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 80) 88 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 80) 88 := fun i hi => by
    have := hmapS (S - 80 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 80 + i) =
      rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0,
          toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
        omega] at this
  have hFR := apart_frame hC hapR
  have hFM := apart_frame hC hapM
  have hFC := apart_frame hC hapC
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact hnwM
    | 3, hb => cases hb; exact hnwC
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact (hgs.1 _ hmM).1.1
    | 3, hb => cases hb; exact (hgs.1 _ hmC).1.1
  · have hro' : r ∉ [2, 3] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at hFR hFM hFC hRM hRC
    dsimp only at hFR hFM hFC hRM hRC
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 0, 3, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; rw [hlo]; omega
    | 1, 2, hb, hb' => cases hb; cases hb'; omega
    | 1, 3, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  obtain ⟨hrt, hdf, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (entryGot_words fun l hl i hi =>
    GotSlots.byte hrt.2.2.2.2.1 (got_facts hpre hl).1 hi) (fun r b sz hr i hi => ?_) hdf
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, sz) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (res_mine hpre hS hi).not_out hC
  | 2, hr => cases hr; exact (got_mine hpre (by simp [syms]) hi).not_out hC
  | 3, hr => cases hr; exact (got_mine hpre (by simp [syms]) hi).not_out hC

/-! ## `malloc(24 · n)` -/

sym_walk wE := run code jt cuts entry.i entry.S

/-- **From the entry to `pm`**: `malloc(24 · n)` through the GOT. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NamedPre rt S σ0 cs ps m0) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 cs) g st (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS : 80 ≤ S := by omega
  have hC := ctx hpre hS
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  obtain ⟨hrt0, hdf, -, hn, hn0, h63, -⟩ := pre_parts hpre
  have hrt : RtOk rt σ0 m0 σ0 m0 := rtOk_entry hrt0
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hno : ∀ r, 4 ≤ r → ∀ b n, (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) → False :=
    fun r hr b n hb => absurd (regions_lt (B := entry.toCut) hb) (by
      have : entry.rs.length = 4 := rfl
      omega)
  have hstd := std_cut (c := entry) (g := g0 m0) hpre hS (by decide +kernel) entry_bases
    fun x sz h => (hno 4 le_rfl _ _ (by show (entry.regions (g0 m0))[4]? = _; rw [Cut.regions_get, h]; rfl)).elim
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wE ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel (hm.kept_ro hA.wf)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstd.frame']
    exact BitVec.add_zero _
  have hrt1 : RtOk rt σ0 m0 σ0 st1.data :=
    rtOk_leaf hC hA hstd hm (lim := [(0, 0, 80)]) (by decide +kernel) (by decide +kernel) hrt
      fun r hr b n hb => (hno r (by omega) b n hb).elim
  have h3 : (g0 m0 3).toNat = cs.length := by
    rw [show g0 m0 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hn
  have hrdi : (reg st1.data .rdi).toNat = 24 * cs.length := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rfl]
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g0 m0 3) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g0 m0 3) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = _
    simp only [add_eq, mul_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h3]
    rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cs.length * 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : cs.length * 8 * 2 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : cs.length * 8 + cs.length * 8 * 2 < 2 ^ 64)]
    omega
  have hPc := callee_rtPre_rt hC hSr hrsp hk1 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; omega, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 20)]) (resM := []) (p := 4) (lim := [(0, 0, 80)])
    (clim := []) (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
  obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd (hm.kept_ro hA.wf) hrsp hrt1
    (fun r hr b n hb => (hno r (by omega) b n hb).elim) hal.1 hal.2.2
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 20)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), hdf2, σ1, hrt2, ?_⟩
  have h20 : gC [] [(.rax, 20)] [] (entry.envAt k (g0 m0) m0) st2.data 20 = reg st2.data .rax := rfl
  rw [h20]
  rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
  · exact .inl ⟨h0, hl⟩
  · rw [hrdi] at hl hH hal8
    exact .inr ⟨h0, hl, newBlk_of_handed_rt hk1 (fun a h => .inl h) hH, hal8 3 (by decide) (by omega)⟩

/-! ## The buffer -/

sym_walk wPm := run code jt cuts pm.i pm.S

/-- The edge from `pm` to the loop's head: name `0`'s `&str`, its slot, the index `0`. -/
def σP : List (Nat × Sym) := [(21, .var 4), (22, .var 20), (23, .lit 0)]

/-- **After `malloc(24 · n)`**: a null buffer stops at `handle_error`; else the loop's head at name `0`. -/
theorem pm_step (hp : Placed code k) (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 cs) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 cs m0 st' ∨
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lh (PH rt σ0 m0 cs 0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, σ1, hrt, hcase⟩ := hA.p
  have hpc0 : NStd pm = true := by decide +kernel
  have hg := base0 hA hpc0
  have hC := ctx hpre hS
  have hn0 := (pre_parts hpre).2.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have h0 : g 20 ≠ 0 := fun h => by
      have := (zero_test (.var 20) hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans hk
    have hsame : SameOutside st.data.dmem st'.data.dmem (InLim (pm.envAt k g st.data) []) :=
      hm.sameOutside_within hA.wf (by decide +kernel)
    have hrt' : RtOk rt σ0 m0 σ1 st'.data :=
      hrt.frame hsame hk (holeKept_of_match hm hA.wf rfl) (fun a ha => absurd ha (by rintro ⟨q, hq, -⟩; cases hq))
        fun l hl t ht ha => by obtain ⟨q, hq, -⟩ := ha; cases hq
    have hg' : Bases m0 (gOf σP (pm.envAt k g st.data)) := hg
    have hpos : Pos m0 cs 0 (gOf σP (pm.envAt k g st.data)) := by
      refine ⟨hn0, rfl, ?_, ?_, h0, h8⟩
      · show g 4 = reg m0 .rsi + BitVec.ofNat 64 (16 * 0)
        rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]
        simp
      · show g 20 = g 20 + BitVec.ofNat 64 (24 * 0)
        simp
    have hbuf := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := lh) hm hpc (σ := σP) (p := 4) (lim := []) (by decide +kernel)
      (loop_fresh hpre hS hg' hpos hk0 hbuf) mk_aliases (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hpos, σ1, [], rfl, hrt', by simp, fun j hj => absurd hj (by simp),
        [(g 20, 24 * cs.length)], .refl _, hl, fun b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          exact hbuf⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
