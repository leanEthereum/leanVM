module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Blk
import Elf.X64.Sym.Cfg.RtPost

/-!
# `from_iter<F192>`: the entry

The entry cut (`Cut2.entry`: the frame, the result, the iterator, `malloc`'s GOT slot and the table) from
`FoldHalvesPre` (`entry_at`), and its walk (`entry_step`): no pairs returns the empty `Vec`; else `malloc(24 n)`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off unm_of_kept)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Shim.Callees (rtpre_callee scratch_out)

set_option Elab.async false

@[expose] public section

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 labs

theorem tab0_byte : ∀ i (h : i < 8),
    reduceNibbles[i]'(by simp [reduceNibbles]; omega) = Sym.byteOf (BitVec.ofNat 64 tab0) i := by decide

theorem tab1_byte : ∀ i (h : i < 8),
    reduceNibbles[8 + i]'(by simp [reduceNibbles]; omega) = Sym.byteOf (BitVec.ofNat 64 tab1) i := by decide

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 24), (reg m0 .rsi, 24), (gotAddr "malloc", 8),
        (tabAddr, 16)] := by
  show [(g0 m0 17, 56), (g0 m0 5, 24), (g0 m0 4, 24), (g0 m0 18, 8), (g0 m0 19, 16)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rdi
  have h4 : g0 m0 4 = reg m0 .rsi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rsi
  have h18 : g0 m0 18 = gotAddr "malloc" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  have h19 : g0 m0 19 = tabAddr := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [labs]⟩]; rfl
  rw [h17, h5, h4, h18, h19]

/-- `malloc`'s GOT slot is apart from the result. -/
theorem got_apart (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) :
    Apart (reg m0 .rdi) 24 (gotAddr "malloc") 8 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨⟨hnw, -⟩, -, hg⟩ := hall _ (List.mem_cons_self ..)
  exact apart_symm (ProverAsm.Bus.X64.slot_apart hnw (by decide)
    fun i hi => hg "malloc" (by simp [runtimeSyms]) i hi)

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hrt, -, ⟨-, ⟨-, hnwT, -⟩, -, hapRT, -⟩, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  have hRI : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 24 := (List.pairwise_cons.mp hpw).1 (reg m0 .rsi, 24) (by simp)
  have hgot := got_apart hpre
  have hfr : ∀ i < 56, Frm m0 (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) := fun i hi =>
    frame_frm hpre hS hi
  -- the regions after the frame: bytes the function only reads
  have hmine : ∀ j b n, j ≠ 0 → (entry.envAt k (g0 m0) m0).regions[j]? = some (b, n) →
      0 < n ∧ NoWrap b n ∧ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
    intro j b n hj h
    rw [entry_regions] at h
    match j, h with
    | 1, h => cases h; exact ⟨by decide, (hall _ (List.mem_cons_self ..)).1.1, fun i hi => res_mine hpre hi⟩
    | 2, h => cases h; exact ⟨by decide, (hall (reg m0 .rsi, 24) (by simp)).1.1, fun i hi => it_mine hpre hi⟩
    | 3, h =>
      cases h
      exact ⟨by decide, (hrt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])).2.1, fun i hi => got_mine hpre hi⟩
    | 4, h => cases h; exact ⟨by decide, hnwT, fun i hi => tab_mine hpre hi⟩
  refine ⟨fun j b n hb => ?_, fun j b n hb i hi => ?_, fun j j' b b' n n' hro hne hb hb' => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [entry_regions] at hb; cases hb; rw [hlo]; omega
    · exact (hmine j b n (by omega) hb).2.1
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [entry_regions] at hb; cases hb
      exact (stack_ok hpre (frm_stack hpre hS (hfr i hi))).1
    · exact ((hmine j b n (by omega) hb).2.2 i hi).1
  · have hro' : j ∉ [2, 3, 4] := hro
    have hj : j = 0 ∨ j = 1 := by
      have hb0 := hb
      rw [entry_regions] at hb0
      have hlt : j < 5 := by have := (List.getElem?_eq_some_iff.mp hb0).1; simpa using this
      simp at hro'; omega
    rcases hj with rfl | rfl
    · rw [entry_regions] at hb; cases hb
      obtain ⟨hn', -, hm'⟩ := hmine j' b' n' (Ne.symm hne) hb'
      exact apart_frm_mine hpre hS (by decide) hn' hfr hm'
    · rcases Nat.eq_zero_or_pos j' with rfl | hj'
      · rw [entry_regions] at hb'; cases hb'
        obtain ⟨hn, -, hm⟩ := hmine 1 b n (by decide) hb
        exact apart_symm (apart_frm_mine hpre hS (by decide) hn hfr hm)
      · rw [entry_regions] at hb hb'
        cases hb
        match j', hb' with
        | 2, hb' => cases hb'; exact hRI
        | 3, hb' => cases hb'; exact hgot
        | 4, hb' => cases hb'; exact hapRT

/-- **At the entry.** -/
theorem entry_at (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hrt, hdf, ⟨htb, -⟩, -, -, -, -, -, -, -, -, hreg⟩ := pre_parts hpre
  have hgot := (ProverAsm.Bus.X64.gotAt_of_regions hrt hreg (syms := ["malloc"])
    (List.singleton_sublist.mpr (by simp [runtimeSyms]))).1
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun j b n hr i hi => ?_) hdf
  · have hb3 : ((Cut2.entry 48 [(5, 24), (4, 24)] labs labW 19 [2, 3, 4]).envAt k
        (entryG m0 48 labs) m0).base 3 = gotAddr "malloc" := entry_label_base (j := 0) (by decide)
    have hb4 : ((Cut2.entry 48 [(5, 24), (4, 24)] labs labW 19 [2, 3, 4]).envAt k
        (entryG m0 48 labs) m0).base 4 = tabAddr := entry_label_base (j := 1) (by decide)
    simp only [labW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp only at hi ⊢
      rw [hb3, Nat.zero_add]
      exact hgot.byte (by simp) hi
    · simp only at hi ⊢
      rw [hb4, Nat.zero_add, htb i (by simp [reduceNibbles]; omega), tab0_byte i hi]
      rfl
    · simp only at hi ⊢
      rw [hb4, htb (8 + i) (by simp [reduceNibbles]; omega), tab1_byte i hi]
      rfl
  · have hr' : (entry.envAt k (g0 m0) m0).regions[j]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match j, hr' with
    | 0, hr => cases hr; exact frm_not_out hpre hS (frame_frm hpre hS hi)
    | 1, hr => cases hr; exact (res_mine hpre hi).not_out hpre
    | 2, hr => cases hr; exact (it_mine hpre hi).not_out hpre
    | 3, hr => cases hr; exact (got_mine hpre hi).not_out hpre
    | 4, hr => cases hr; exact (tab_mine hpre hi).not_out hpre

/-- The runtime at the entry. -/
theorem rt_entry (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) : RtAt rt σ0 m0 σ0 m0 := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  exact ⟨hrt.2.1, ⟨hrt.2.2.1, hrt.2.2.2.2.1, rfl, rfl⟩, fun _ h => .inl h⟩

/-- **From the entry**: no pairs, the empty `Vec` returned; else after `malloc(24 n)`. -/
theorem entry_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 48 ≤ S)
    (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) :
    Eventually (step1 Host.exe) (fun st => Done rt S σ0 v r m0 st ∨
      ∃ g, At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 v ptr) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hS : 48 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  obtain ⟨hrt0, hdf, -, -, h0, h8, -, hev, hlt, -⟩ := pre_parts hpre
  have hstd : Std0 entry = true := by decide +kernel
  have hdo : DirtyOk entry = true := by decide +kernel
  have l0 := it_load hpre hS hA hstd hdo (o := 0) (by decide)
    (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h0)
  have l8 := it_load hpre hS hA hstd hdo (o := 8) (by decide) h8
  have hrt := rt_entry hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no pairs: the empty `Vec`
    have hL : v.length = 0 := (empty_test l0 l8 h8.1 hc.1).mp rfl
    have hout : outOf v r = [] := List.eq_nil_of_length_eq_zero (by rw [outOf_length, hL])
    obtain ⟨e1, e2, e3, -, hpost⟩ := exit_post hpre hS hA hstd hm hpc okEntryRet (by decide +kernel) hrt hdf
      (fun _ _ h => absurd h List.not_mem_nil)
    obtain ⟨w0, w8, w16⟩ := resOk_words resEntry
    have hb1 : (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [entry_regions]; rfl
    have u0 := ProverAsm.Bus.X64.LayoutTables.usize_leaf (off := 0) hm hb1 (by decide) (wordIn_find w0)
    have u8 := ProverAsm.Bus.X64.LayoutTables.usize_leaf (off := 8) hm hb1 (by decide) (wordIn_find w8)
    have u16 := ProverAsm.Bus.X64.LayoutTables.usize_leaf (off := 16) hm hb1 (by decide) (wordIn_find w16)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at u0
    refine .done _ (.inl (.inl ⟨e1, e2, σ0, BitVec.ofNat 64 8, hpost, ?_, ?_, .inl ⟨by rw [hL], rfl⟩, e3⟩))
    · rw [show (ProverAsm.Model.Bus.Balance.foldHalves r v.toArray).toList = [] from hout]
      exact ⟨⟨0, u0, u8, u16, le_refl _, by decide, by decide, by decide⟩,
        ⟨by unfold NoWrap; simp, fun i hi => by simp at hi⟩⟩
    · rw [hL]; exact u0
  · -- `malloc(24 n)`
    have hL : v.length ≠ 0 := fun h => by
      have := (empty_test l0 l8 h8.1 hc.1).mpr h
      cases this
    have hn : 0 < nOf v := by unfold nOf; omega
    have hnS := nS_eval l0 l8 hev hlt
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hlo := rsp_sub (x := rspOf m0) (n := 48) (by omega)
    have hb0 : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
      rw [entry_regions]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) regCall.2]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hrdi : (reg st1.data .rdi).toNat = 24 * nOf v := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi n24S regCall.1, n24S_eval hnS, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
      rtAt_frame hpre hS hA hstd hm wwCall (by decide) hrt
    have hPc := rtpre_callee (fpre hpre) hSr (by decide) hrsp hk1 hrt1.1 hrt1.got
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; omega, hm.df.trans hdf⟩ rfl
      (σ := σCall) (res := [(.rax, 25)]) (resM := []) (p := 5) (lim := [(0, 0, 48)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      okCall ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost hk1.toRel (fun a h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (scratch_out (fpre hpre) hSr hrsp h)) (fun a h => h.elim)
        (fun j b n hr i hi => hk1 _ (hA.wf.mapped j b n hr i hi)) (fun j b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 25)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's footprint misses the regions
      have hr' : (entry.envAt k (g0 m0) m0).regions[j]? = some (b, n) := hr
      rw [entry_regions] at hr'
      have hnot : ∀ a, (Frm m0 a ∨ Mine σ0 S m0 a) →
          ¬(σ0.own a ∨ scratch st1.data Sr a ∨ False) := fun a ha h => by
        rcases h with h | h | h
        · rcases ha with ha | ha
          · exact (stack_ok hpre (frm_stack hpre hS ha)).2 h
          · exact ha.2.1 h
        · have ho := scratch_out (old := []) (fpre hpre) hSr hrsp h
          rcases ha with ha | ha
          · exact frm_not_out hpre hS ha ho
          · exact ha.not_out hpre ho
        · exact h
      refine hnot _ ?_ h
      match j, hr' with
      | 0, hr => cases hr; exact .inl (frame_frm hpre hS hi)
      | 1, hr => cases hr; exact .inr (res_mine hpre hi)
      | 2, hr => cases hr; exact .inr (it_mine hpre hi)
      | 3, hr => cases hr; exact .inr (got_mine hpre hi)
      | 4, hr => cases hr; exact .inr (tab_mine hpre hi)
    · -- after the call
      have e20 : gC σCall [(.rax, 25)] [] (entry.envAt k (g0 m0) m0) st2.data 20 = ptr := by
        show (entry.envAt k (g0 m0) m0).load 2 0 8 = ptr
        rw [l0]; simp
      have e22 : gC σCall [(.rax, 25)] [] (entry.envAt k (g0 m0) m0) st2.data 22 = BitVec.ofNat 64 (nOf v) :=
        hnS
      have e25 : gC σCall [(.rax, 25)] [] (entry.envAt k (g0 m0) m0) st2.data 25 = reg st2.data .rax := rfl
      refine ⟨hdf2, e20, by rw [e22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hn, σ1,
        ⟨hpost.inv, ⟨hpost.apart, hpost.got, hpost.threads⟩, fun a h => ?_⟩, ?_⟩
      · rcases hpost.owns a h with h | h | h
        · exact .inl h
        · exact .inr (unm_of_kept hk1 h)
        · exact h.elim
      · rw [e25]
        rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal8, hl⟩
        · exact .inl ⟨h0, hl⟩
        · rw [hrdi] at hl hH hal8
          refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
            hal8 3 (by decide) (by omega)⟩
          rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact .inr (unm_of_kept hk1 h)
          · exact h.elim

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
