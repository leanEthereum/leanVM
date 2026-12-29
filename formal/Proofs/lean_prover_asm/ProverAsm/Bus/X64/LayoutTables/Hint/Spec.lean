module

public import ProverAsm.Bus.X64.LayoutTables.Hint.Inner
public import ProverAsm.Heavy

/-!
# `keccak_columns`' `size_hint` meets its contract

The inner chain's count, 79, plus `inw`'s 27 and the counts' 30: `(136, Some(136))` (`columnsHint_spec`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Hint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint

set_option Elab.async false

@[expose] public section

/-- The regions, from the contract. -/
theorem geoO [Kraken.Labels] {p q : BitVec 64} {m : MachineData} (h : ColumnsHintPre p q m) : Geo 72 128 m := by
  obtain ⟨h1, h2, -, -, -, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h3, h4, mapped_words (n := 16) (f := fun i =>
    [1, 0, 30, 1, 0, 27, 1, p.toNat, 2, 0, 25, q.toNat, q.toNat + 288, 1, 0, 36].getD i 0) fun i hi => ?_, h6, h5⟩
  have := h2 i hi
  interval_cases i <;> exact this

/-- The facts after the call: the inner count in ghosts 18 to 20, memory changed only on the stack. -/
def PO (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18 = BitVec.ofNat 64 79 ∧ g 19 = BitVec.ofNat 64 1 ∧ g 20 = BitVec.ofNat 64 79) ∧ d.df = m.df ∧
    SameOutside m.dmem d.dmem (Wr 72 m)

section
variable [Host] {k : Nat} {p q : BitVec 64} {m d1 : MachineData}

/-- **The inner function's precondition** at the call: its chain is the words from 48. -/
theorem inner_pre (h : ColumnsHintPre p q m) (hsp : rspOf d1 = fb 48 m)
    (hdi : reg d1 .rdi = fb 48 m + BitVec.ofNat 64 8) (hsi : reg d1 .rsi = reg m .rsi + BitVec.ofNat 64 48)
    (hk : Kept m.dmem d1.dmem) (hs : SameOutside m.dmem d1.dmem (scratch m 72)) : InnerPre p q d1 := by
  have hG := geoO h
  have h1 := hG.stack.1
  have h2 := hG.stack.2.1
  have h48 := hG.fb_nat (F := 48) (by decide)
  have hnw : (reg m .rsi).toNat + 128 ≤ 2 ^ 64 := hG.chainOff.1
  have hap := hG.chainOff.2
  unfold Apart at hap
  rw [rsp_sub h1] at hap
  have hF := hG.frame_mapped (F := 72) (le_refl _)
  have hdi' : (reg d1 .rdi).toNat = (rspOf m).toNat - 40 := by
    rw [hdi, toNat_add_ofNat _ _ (by omega), h48]; omega
  have hsi' : (reg d1 .rsi).toNat = (reg m .rsi).toNat + 48 := by
    rw [hsi, toNat_add_ofNat _ _ (by omega)]
  have h72 := hG.fb_nat (F := 72) (le_refl _)
  have hfr : ∀ (b : BitVec 64) (o : Nat), b.toNat = (rspOf m).toNat - 72 + o → o < 80 →
      (d1.dmem.get? b).isSome := fun b o hb ho => by
    have := hk _ (hF o (by omega))
    rwa [show fb 72 m + BitVec.ofNat 64 o = b from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by omega), h72, hb])] at this
  have hword : ∀ i < 10, UsizeAt d1.dmem (off (reg d1 .rsi) (8 * i)) ((innerW p.toNat q.toNat).getD i 0) :=
    fun i hi => by
    have hw := h.2.1 (6 + i) (by omega)
    have e : off (reg d1 .rsi) (8 * i) = off (reg m .rsi) (8 * (6 + i)) := by
      rw [off, off, hsi, BitVec.add_assoc, ← BitVec.ofNat_add, show 48 + 8 * i = 8 * (6 + i) by omega]
    rw [e]
    refine UsizeAt.of_eq (n := _) ?_ fun t ht => hs _ fun hsc => ?_
    · convert hw using 1
      interval_cases i <;> rfl
    · have := hG.scratch_iff.mp hsc
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine ⟨⟨⟨?_, ?_, fun i hi => ?_⟩, fun i hi => ?_, ⟨?_, ?_⟩, mapped_words (n := 10) hword, ⟨?_, ?_⟩, ?_⟩, hword,
    h.2.2.1, h.2.2.2.1⟩
  · rw [hsp, h48]; omega
  · rw [hsp, h48]; omega
  · refine hfr _ (8 + i) ?_ (by omega)
    rw [hsp, toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), h48]; omega), rsp_sub (by omega), h48]
    omega
  · refine hfr _ (32 + i) ?_ (by omega)
    rw [toNat_add_ofNat _ _ (by omega), hdi']
    omega
  · unfold NoWrap; omega
  · unfold Apart; rw [hsp, rsp_sub (by omega), h48]; omega
  · unfold NoWrap; omega
  · unfold Apart; rw [hsp, rsp_sub (by omega), h48]; omega
  · unfold Apart; omega

/-- **To the call's return.** -/
theorem call_step {ki : Nat} (hp : Placed code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code ki) (h : ColumnsHintPre p q m) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m 48 (OutS 72 48 m) NoH c1 (PO m) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hG := geoO h
  have h1 := hG.stack.1
  have h2 := hG.stack.2.1
  have h48 := hG.fb_nat (F := 48) (by decide)
  have hw := h.2.1
  have hA := hG.entry_at (k := k) (F := 48) (by decide) (lw := chainO) (ret := 61) (fun w hm => by
    simp only [chainO, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, _, rfl, hw 0 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 1 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 2 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 3 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 4 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 5 (by decide)⟩
    · exact ⟨rfl, rfl, _, rfl, hw 6 (by decide)⟩)
  change At2 k m 48 _ _ entryO _ _ _ at hA
  have hreg : (entryO.envAt k (entryG m 48 []) m).regions =
      [(fb 48 m, 48 + 8), (reg m .rdi, 24), (reg m .rsi, 128)] := entry_regions
  have hb0 : (entryO.envAt k (entryG m 48 []) m).base 0 = fb 48 m := Env.base_eq (n := 56) (by rw [hreg]; rfl)
  have hb2 : (entryO.envAt k (entryG m 48 []) m).base 2 = reg m .rsi := Env.base_eq (n := 128) (by rw [hreg]; rfl)
  refine At2.walk hp hA (cuts := cutsO) (jt := jumpTable code) wO ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsp : rspOf st1.data = fb 48 m := by
    refine (hm.regs .rsp _ o_regs.1).trans ?_
    show (entryO.envAt k (entryG m 48 []) m).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hdi : reg st1.data .rdi = fb 48 m + BitVec.ofNat 64 8 := by
    refine (hm.regs .rdi _ o_regs.2.1).trans ?_
    show (entryO.envAt k (entryG m 48 []) m).base 0 + BitVec.ofInt 64 8 = _
    rw [hb0]
    rfl
  have hsi : reg st1.data .rsi = reg m .rsi + BitVec.ofNat 64 48 := by
    refine (hm.regs .rsi _ o_regs.2.2).trans ?_
    show (entryO.envAt k (entryG m 48 []) m).base 2 + BitVec.ofInt 64 48 = _
    rw [hb2]
    rfl
  have hs1 : SameOutside m.dmem st1.data.dmem (scratch m 72) :=
    (hm.sameOutside_within hA.wf (callOk2_within o_call)).mono fun a ha => by
      obtain ⟨x, hx, b, sz, hb, h3, h4⟩ := ha
      rw [List.mem_singleton] at hx
      subst hx
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h48] at h3 h4
      exact hG.scratch_iff.mpr ⟨by omega, by simp only at h4; omega⟩
  have hpre := inner_pre h hsp hdi hsi (hm.kept_ro hA.wf) hs1
  have hout : ∀ a, scratch st1.data 16 a → OutS 72 48 m a := fun a ha => by
    have := hpre.1.scratch_iff.mp ha
    rw [hsp, h48] at this
    exact hG.out_iff.mpr ⟨by omega, by omega⟩
  have hres : ∀ a, InRange (reg st1.data .rdi) 24 a →
      InLim (entryO.envAt k (entryG m 48 []) m) [(0, 8, 32)] a := fun a ha => by
    have hd : (reg st1.data .rdi).toNat = (rspOf m).toNat - 48 + 8 := by
      rw [hdi, toNat_add_ofNat _ _ (by omega), h48]
    rw [inRange_iff (by omega), hd] at ha
    refine ⟨(0, 8, 32), List.mem_singleton_self _, fb 48 m, 56, by rw [hreg]; rfl, ?_, ?_⟩
    · simp only [h48]; omega
    · simp only [h48]; omega
  refine Eventually.mono (At2.call (H' := NoH) (P' := PO m) (B := c1) (rel := none) hA hm hpc
    (inner_spec hpi p q) hpre rfl (σ := []) (res := []) (resM := resI) (p := 3) (lim := [(0, 0, 48)])
    (clim := [(0, 8, 32)]) (cp := []) (Rc := scratch st1.data 16) o_call fun st2 hq => ?_) fun st2 h => ⟨_, h⟩
  obtain ⟨hsv, r0, r8, r16, hso, hdf⟩ := hq
  refine ⟨⟨hso.mono fun a ha => ha.elim (fun ha => .inr (.inl ha)) fun ha => .inl (hres a ha),
      fun a ha => .inl (hout a ha), fun r b n hr i hi ha => ?_, hsv.2, hsv.1⟩,
    nofun, fresh2_none (by decide), nofun, nofun, fun a ha => ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact hA.outer r b n hr (by show r ∉ entryO.born; exact nofun) i hi (hout _ ha)
  · exact ha.elim (fun ha => .inl (covered_all (gC_gok _ _ _ _ _) o_cov ha)) False.elim
  · show word st2.data.dmem ((entryO.envAt k (entryG m 48 []) m).base 0 + BitVec.ofNat 64 8) = _
    rw [hb0, ← word_of_usizeAt r0, hdi, BitVec.add_zero]
  · show word st2.data.dmem ((entryO.envAt k (entryG m 48 []) m).base 0 + BitVec.ofNat 64 16) = _
    rw [hb0, ← word_of_usizeAt r8, hdi, BitVec.add_assoc]
    rfl
  · show word st2.data.dmem ((entryO.envAt k (entryG m 48 []) m).base 0 + BitVec.ofNat 64 24) = _
    rw [hb0, ← word_of_usizeAt r16, hdi, BitVec.add_assoc]
    rfl
  · exact hdf.trans hm.df
  · refine (hs1.trans hso).mono fun a ha => .inl ?_
    rcases ha with ha | ha | ha
    · exact ha
    · have := hG.out_iff.mp (hout a ha)
      exact hG.scratch_iff.mpr ⟨this.1, by omega⟩
    · obtain ⟨x, hx, b, sz, hb, h3, h4⟩ := hres a ha
      rw [List.mem_singleton] at hx
      subst hx
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h48] at h3 h4
      simp only at h3 h4
      exact hG.scratch_iff.mpr ⟨by omega, by omega⟩

/-- **To the return.** -/
theorem ret_step (hp : Placed code k) (h : ColumnsHintPre p q m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 48 (OutS 72 48 m) NoH c1 (PO m) g st) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ColumnsHintPost m st.data) st := by
  have hG := geoO h
  obtain ⟨⟨g18, g19, g20⟩, hdf, hsame⟩ := hA.p
  have hreg : (c1.envAt k g st.data).regions = [(fb 48 m, 48 + 8), (reg m .rdi, 24), (reg m .rsi, 128)] := by
    show [(g 17, 56), (g 5, 24), (g 4, 128)] = _
    rw [show g 5 = reg m .rdi from hA.fixed.regs .rdi, show g 4 = reg m .rsi from hA.fixed.regs .rsi,
      show g 17 = fb 48 m by rw [fb, ← hA.fixed.base]; exact (BitVec.add_sub_cancel _ _).symm]
  refine At2.walk hp hA (cuts := cutsO) (jt := jumpTable code) wC ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc c_exit
  have hv : ∀ i n, ([(18, 79), (19, 1), (20, 79)] : List (Nat × Nat)).lookup i = some n →
      (c1.envAt k g st.data).vars i = BitVec.ofNat 64 n := fun i n hi => by
    have := mem_of_lookup hi
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [g18, g19, g20]
  have hst : ∀ o v, (o, v) ∈ [(0, 136), (8, 1), (16, 136)] → o + 8 ≤ 24 → v < 2 ^ 64 →
      UsizeAt st'.data.dmem (reg m .rdi + BitVec.ofNat 64 o) v := fun o v hmem ho hv' =>
    stored_at (dv := none) hm nofun hv (List.all_eq_true.mp c_stored (o, v) hmem) (by rw [hreg]; rfl) ho hv'
  have hlen : keccakColumnsRs.length - 1 = 136 := by rw [keccakColumnsRs_length]
  refine .done _ ⟨e1, e2, ?_⟩
  unfold ColumnsHintPost
  rw [hlen]
  refine ⟨e3, ?_, hst 8 1 (by simp) (by decide) (by decide), hst 16 136 (by simp) (by decide) (by decide), ?_,
    hm.df.trans hdf⟩
  · have := hst 0 136 (by simp) (by decide) (by decide)
    rwa [show reg m .rdi + BitVec.ofNat 64 0 = reg m .rdi from BitVec.add_zero _] at this
  · exact (hsame.trans (hm.sameOutside_within hA.wf (exitOk_within c_exit))).mono fun a ha =>
      ha.elim id fun ha => hG.lim (F := 48) (by decide) (by rw [hreg]; rfl) (by rw [hreg]; rfl) (by decide) ha

/-- **`keccak_columns`' `size_hint` meets its contract.** -/
theorem columnsHint_spec {ki : Nat} (hp : Placed code k)
    (hpi : Placed ProverX64V3Clmul.Verifier.KeccakColumnsClosure2SizeHint2.code ki) : ColumnsHintSpec := by
  intro p q m h
  rw [show Kraken.label! columnsHintLabel = Host.addrOf (k + 0) from hp.label (by decide +kernel), Nat.add_zero]
  exact Eventually.bind (call_step hp hpi h) fun _ ⟨_, hA⟩ => ret_step hp h hA

end

#guard_axioms columnsHint_spec

end

end ProverAsm.Bus.X64.LayoutTables.Hint
