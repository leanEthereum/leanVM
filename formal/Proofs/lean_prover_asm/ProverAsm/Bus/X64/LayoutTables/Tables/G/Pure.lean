module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cols

/-!
# `tables`' phases B to G: a call of a function that writes only its stack

`g_pure`: a call from a cut `A` (no blocks being filled) to `B` of a function whose contract keeps the callee-saved
registers and changes memory only on its scratch stack (`value_column`). G's records are kept; the call's
registers `res` are ghosts at `B`, about which the contract's postcondition gives `Q`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A call that writes only its stack**, from a cut `A` (its born region the result's buffer alone) to `B`, which
keeps `A`'s regions: G's facts carried, the call's registers `res` ghosts, `Q` of them from the contract. -/
theorem g_pure {l : Label} {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.label! l) Pc Qc) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {A B : Cut2} (hA0 : Std0 A = true) (hB0 : Std0 B = true) {n : Nat} {r : GRecs}
    (hAl : LabsOk A = true) (hAb : A.born = [6]) (hBal : B.aliases = []) (hBb : B.bounds = alignedG)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 A (GFacts rt σ0 m0 n r []) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i)) {res : List (Reg64 × Nat)}
    (hok : callOk2 [] res [] A B A.rs.length Sy [(0, 0, 2064)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 2064)] ++ []).all (covered [] (exOf res []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hPc : StackOk st1.data Sr → Pc st1.data)
    (hQc : ∀ m', Qc st1.data m' →
      Saved st1.data m' ∧ SameOutside st1.data.dmem m'.dmem (scratch st1.data Sr) ∧ m'.df = st1.data.df)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    (hg : ∀ d2 j, (j = 17 ∨ j = 22 ∨ j = 46 ∨ (31 ≤ j ∧ j < 31 + n)) → gC [] res [] (A.envAt k g st.data) d2 j = g j)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Qc st1.data d2 → Q (gC [] res [] (A.envAt k g st.data) d2))
    (hAr : A.rs.take 10 = rsGb r.buf := by rfl) (hBr : B.rs = A.rs := by rfl) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtT k S σ0 m0 B (fun g d => GFacts rt σ0 m0 n r [] g d ∧ Q g) g' st2) st1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨⟨hdf, ⟨hrb, hcol⟩, σ, s, hrt, hperm, hnb, hat⟩, -⟩ := hA.p
  set E0 := A.envAt k g st.data with hE0
  have hb0 : E0.regions[0]? = some (fr0 m0, 2072) := frame_region hA hA0
  have hbase : E0.base 0 = fr0 m0 := Env.base_eq hb0
  have h46 : g 46 = (Kraken.label! constLabel).toBitVec := by
    have := hA.m.labels constLabel 8 (LabsOk.lookup hAl rfl)
    rwa [Env.base_eq (show E0.regions[8]? = some (g 46, 32) by
      show (A.regions g)[8]? = _
      rw [Cut.regions_get, ← List.take_append_drop 10 A.rs, hAr]
      rfl)] at this
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin Sy [(0, 0, 2064)] = true := callOk2_within hok
  have hs1 := hm.sameOutside_within hA.wf hw
  have hrsp1 : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [hbase]
    exact BitVec.add_zero _
  have hF := fun {a} (h : InLim E0 [(0, 0, 2064)] a) => frame_write hpre hS hA hA0 h
  have hrt1 : RtOk rt σ0 m0 σ st1.data :=
    RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ⟨(hF ha).1.not_own hrt, (hF ha).2.2⟩
  refine Eventually.mono (At2.call hA hm hpc hspec (hPc (rtPre_callee_stackOk_rt (pre_rt hpre) hSr hrsp1 hk0)) rfl
    (σ := []) (res := res) (resM := []) (p := A.rs.length) (lim := [(0, 0, 2064)])
    (clim := []) (cp := []) (Rc := fun a => scratch st1.data Sr a) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 hq
  obtain ⟨hsv, hso, hdf2⟩ := hQc st2.data hq
  have hblk : ∀ p, InRegions (r.rb g ++ s.blocks r) p → st2.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp => by
      have hnp := blk_safe (S := S) hpre (L := r.rb g ++ s.blocks r)
        (fun x hx => hnb x (by simpa only [List.nil_append] using hx)) hp
      exact (hso p fun h => hnp.2 (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1).trans
        (hs1 p fun h => hnp.1 (hF h).1)
  have hg22 : gC [] res [] E0 st2.data 22 = g 22 := hg st2.data 22 (by omega)
  have hB17 : gC [] res [] E0 st2.data 17 = rspOf m0 - BitVec.ofNat 64 2064 :=
    (hg st2.data 17 (by omega)).trans (base0 hA hA0).1
  have hB46 : gC [] res [] E0 st2.data 46 = (Kraken.label! constLabel).toBitVec := (hg st2.data 46 (by omega)).trans h46
  have hP : GFacts rt σ0 m0 n r [] (gC [] res [] E0 st2.data) st2.data := by
    refine ⟨?_, fun x hx => nomatch hx⟩
    unfold Stage
    refine ⟨hdf2.trans (hm.df.trans hdf), ⟨?_, fun i hi => ?_⟩, σ, s,
      RtOk.write hrt1 hso hsv.2 (holeKept_of_entry_rt hso hk0 fun a h =>
          rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1)
        fun a h => safe_stack hpre hrt1 (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1,
      ?_, fun x hx => ?_, ?_⟩
    · unfold ResultBuf at hrb ⊢
      rw [hg22]
      exact hrb
    · rw [hg st2.data (31 + i) (by omega)]
      exact hcol i hi
    · simp only [List.nil_append, GRecs.rb_eq (r := r) hg22]
      simpa only [List.nil_append] using hperm
    · simp only [List.nil_append, GRecs.rb_eq (r := r) hg22] at hx
      exact (hnb x (by simpa only [List.nil_append] using hx)).kept (hk1.trans hsv.2)
    · refine hat.move (fun p hp => hblk p (by
        obtain ⟨x, hx, hxp⟩ := hp
        exact ⟨x, List.mem_append_right _ hx, hxp⟩)) fun q hq => ?_
      have hq2 := hrec2 q hq
      have h1 : Same st.data.dmem st1.data.dmem (off (fr0 m0) q.1) (off (fr0 m0) q.1) q.2 :=
        untouched_same hm hb0 hq2 (List.all_eq_true.mp hun q hq)
      refine fun i hi => (hso _ fun h => ?_).trans (h1 i hi)
      rw [off, addr_add] at h
      exact (callee_out hpre hSr hrsp1 h).2 (frame_mine hpre hS (by omega)) rfl
  have hap : ∀ (r' : Nat) (b : BitVec 64) (n' : Nat), E0.regions[r']? = some (b, n') →
      ∀ i < n', ¬scratch st1.data Sr (b + BitVec.ofNat 64 i) := fun r' b n' hr i hi h => by
    have hr' : (A.regions g)[r']? = some (b, n') := hr
    by_cases hrb' : r' ∈ A.born
    · rw [hAb, List.mem_singleton] at hrb'
      subst hrb'
      rw [Cut.regions_get, ← List.take_append_drop 10 A.rs, hAr,
        show (rsGb r.buf ++ A.rs.drop 10)[6]? = some (22, rbSize r.buf) from rfl, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      cases hbf : r.buf
      · rw [hbf] at hi
        exact absurd hi (Nat.not_lt_zero _)
      have hN := hnb (g 22, 624) (by simp [hbf])
      rw [hbf] at hi
      exact NewBlk.not_stack hpre hN hi (rtPre_callee_scratch (pre_rt hpre) hSr hrsp1 h).2.1
    · exact hA.outer r' b n' hr' hrb' i hi (callee_out hpre hSr hrsp1 h).1
  exact ⟨⟨hso.mono fun a h => .inr (.inl h), fun a h => .inl (callee_out hpre hSr hrsp1 h).1, hap, Kept.toRel hsv.2,
      hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by rw [hBr]),
    (by rw [hBal]; exact fun q hq => by cases hq),
    (by rw [hBb]; exact alignedG_ok hpre hS hB0 (by rw [hBr]; exact hAr) hB17 hB46),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    hP, hQ st2.data hq⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
