module

public import X86.Pilot.FvPHdPost4
public import X86.Pilot.FvPHdCnt

/-!
# `leanvm_fv_prove`'s guest: the step at 512

**`ghdOk`**: from 512 (every record read), `w512`: bytes left or the count's check failing is the model's `None`
(`cmp_rest`, `cmp_cnt` with `pop_iff`), the error at 1062 (`errG`, the instructions' buffer's `free` made first by
`own_ops`); else `Program::from` (`isaPre`, `isaFrom`'s contract) and the copy to 6152 (`fromRet`), the cut at 556.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks X86.Pilot.FvPMem
open X86.Pilot.DropCoord (szOf)
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- A word's test against zero, negated. -/
theorem leftZ [Labels] (env : Sym.Env) (o : Nat) :
    (SBool.not (SBool.cmp .eq .W64 (.load 0 o 8) (.lit 0))).eval env = !(env.load 0 o 8 == 0) := by
  simp [SBool.eval, CmpOp.apply, Sym.eval]

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms}

/-- **The step at 512.** -/
theorem ghdOk : GHdOk M k K Kn Kc := by
  intro hp hc m hpre st hA
  obtain ⟨r, rest, hrun, hrd, hhd, hops, hhs⟩ := hA.inv.got
  have hown := hA.inv.own
  have hk := hA.bd.kept
  -- The model.
  obtain ⟨g1, hhd1⟩ := hd_run hrun
  have hnH : nH m = r.1.getD 2 0 := by unfold nH; rw [hhd1]
  have hprog := prog_run hrun hnH
  have hlen := ops_len hrun
  have hN32 : r.2.1.length < 2 ^ 32 := by rw [hlen]; exact getD_lt (wordsR_lt hhd1) 1
  -- The words the walk tests.
  have hwf := E_wf hpre hk (Host.addrOf (k + 545)).toBitVec
  have l48 : (E m st.data (Host.addrOf (k + 545)).toBitVec).load 0 48 8 = BitVec.ofNat 64 r.2.1.length := by
    rw [hlen]; exact (E_load hpre hk _ (o := 32) (by decide)).trans (hhd.1 _ (List.mem_cons_self ..))
  have l10632 : (E m st.data (Host.addrOf (k + 545)).toBitVec).load 0 10632 8 = BitVec.ofNat 64 rest.length := by
    have h1 : word st.data.dmem (fa m 10616) = BitVec.ofNat 64 rest.length :=
      hrd.ws (10616, BitVec.ofNat 64 rest.length) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact (E_load hpre hk _ (o := 10616) (by decide)).trans h1
  -- The error's point.
  have hT0 : TP k K m 512 (optF (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488)) ++
      d4P (word st.data.dmem (fa m 6392)) (word st.data.dmem (fa m 6400)) ::
        optF (word st.data.dmem (fa m 6384)) (word st.data.dmem (fa m 6392)))
      (wsG (word st.data.dmem (fa m 480)) (word st.data.dmem (fa m 488)) (word st.data.dmem (fa m 6384))
        (word st.data.dmem (fa m 6392)) (word st.data.dmem (fa m 6400))) st :=
    ⟨hA.pc, hA.bd, own_ops hpre hown hhs.vec rfl (by unfold ptrAt; rw [FvPNode.fa_add])
      (by unfold lenAt; rw [FvPNode.fa_add]), fun p hp => by
        simp only [wsG, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> rfl⟩
  have herr : ∀ {st1 : MachineState} {lf : Leaf}, lf.Holds (E m st.data (Host.addrOf (k + 545)).toBitVec) k st1 →
      lf.stop = .at 1062 → lf.S.reg .rsp = some (.ptr 0 16) → lf.S.mem = [] → compiledOf (guestOf m) = none →
      Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st1 :=
    fun hh hst hsp hmem hnone => Eventually.mono (errG hp hpre (specs hc) hc.dHints
      (leafAt hpre hT0 hh hst hsp hmem).1 (ans_guest hnone)) fun _ h => .inr h
  have hm := (E_match hA.bd.rsp (Host.addrOf (k + 545)).toBitVec).withAlign (r := 0) (k := 4) (by
    obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
    have hal := hpre.al
    have h16 : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
      rw [toNat_below (by rw [n5]; omega), n5]; omega
    show (G m - 16#64).toNat % 2 ^ 4 = 0
    rw [h16]; omega)
  ok_split f512 with a0 m0 k0 a1 m1 k1 rg sp ww di si bx kp l0 l8 l16 l24 l32 l40 l48' l56 l64 l72 l80 l88 l96
  refine walk_then hp w512 hwf (by walk_ret) hA.pc hm
    ⟨fun st1 hh => ?_, fun st1 hh => ?_, fun st1 hh => ?_, trivial⟩
  · -- Bytes left.
    have h0 := hh.2.1.1
    dsimp only at h0
    rw [leftZ, l10632, Bool.not_eq_true', beq_eq_false_iff_ne] at h0
    have hne : rest ≠ [] := fun he => h0 (by rw [he]; rfl)
    exact herr hh rfl a0 m0 (cmp_rest hprog hne)
  · -- The count's check failed.
    have h0 := hh.2.1.1
    have h1 := hh.2.1.2.1
    dsimp only at h0 h1
    change cntS.eval _ = _ at h0
    rw [cnt_eval _ l48 hN32] at h0
    rw [leftZ, l10632, Bool.not_eq_false', beq_iff_eq] at h1
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hrd.le; have := hpre.gLt; omega)] at this)
    refine herr hh rfl a1 m1 (cmp_cnt (hr0 ▸ hprog) fun hc' => ?_)
    have := (FvPPop.pop_iff hN32).mpr hc'
    simp [this.1, this.2] at h0
  · -- `Program::from`.
    obtain ⟨hm1, hc1, hpc1⟩ := hh
    have h0 := hc1.1
    have h1 := hc1.2.1
    dsimp only at h0 h1
    change cntS.eval _ = _ at h0
    rw [cnt_eval _ l48 hN32] at h0
    rw [leftZ, l10632, Bool.not_eq_false', beq_iff_eq] at h1
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat h1
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hrd.le; have := hpre.gLt; omega)] at this)
    have hpop : (BitVec.ofNat 32 r.2.1.length).cpop.toNat = 1 ∧ r.2.1.length < 2 ^ 30 + 1 := by
      simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at h0
      exact ⟨h0.2, h0.1⟩
    have hcnt := (FvPPop.pop_iff hN32).mp hpop
    have hcmp := cmp_ok (c := ⟨r.1.getD 0 0, r.2.1, r.2.2.2⟩) (hr0 ▸ hprog) hcnt
    obtain ⟨ha, hbx, -⟩ := atFrom_of hpre hA.bd hm1
    -- The instructions' buffer: fresh since the entry.
    have hv := hops.vec
    have hla : lenAt st.data.dmem (fa m 480) = r.2.1.length := hops.len
    have hc0 : capAt st.data.dmem (fa m 480) ≠ 0 := fun h => by have := hv.le; rw [h, hla] at this; omega
    have hoc : word st.data.dmem (fa m 480) ≠ 0 := fun h => hc0 (by unfold capAt; rw [h]; rfl)
    obtain ⟨-, hlv, -⟩ := hv.own hc0
    have hpa : ptrAt st.data.dmem (fa m 480) = word st.data.dmem (fa m 488) := by
      unfold ptrAt; rw [FvPNode.fa_add]
    have hfo : PdOk K m st.data (frP (word st.data.dmem (fa m 488))) := hown.ok _ (by
      show _ ∈ [_] ++ _ ++ optF _ _
      exact List.mem_append_right _ (FvPNode.optF_mem hoc))
    have hfr : ∀ i < 40 * r.2.1.length,
        m.dmem.get? (ptrAt st.data.dmem (fa m 480) + BitVec.ofNat 64 i) = none := fun i hi => by
      rw [hpa]
      refine (frP_facts hfo).2 i ?_
      have hle := hv.le
      unfold szOf
      rw [← hpa, hlv, Option.getD_some]
      rw [hla] at hle
      omega
    have hw : WordsAt st.data.dmem (G m) [(48, iP m), (88, reg m .rcx), (256, oP m), (264, reg m .r9)] :=
      fun p hp => hhd.1 p (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with rfl | rfl | rfl | rfl <;> simp)
    exact call_leaf hpc1 hc.isa (isaPre hpre hA.bd ha hops hcnt hfr) fun st' hpc' hsp' hpost =>
      Eventually.mono (fromRet hp hpre hc.mc hA.bd hw hcmp hops hcnt.1 hcnt.2.2
        (own_ops hpre hown hhs.vec rfl (by unfold ptrAt; rw [FvPNode.fa_add])
          (by unfold lenAt; rw [FvPNode.fa_add])) hhs
        hfr ha hbx hpc' hsp' hpost)
        fun _ h => .inl h

/-- The guest's steps but 512's. -/
structure GLeft (M : Ms) (k K Kn Kc : Nat) : Prop where
  g0 : G0Ok M k K Kn Kc
  op : GOpOk M k K Kn Kc
  h0 : GH0Ok M k K Kn Kc
  hint : GHintOk M k K Kn Kc

/-- **The guest's steps** with 512's proved. -/
theorem gSteps (h : GLeft M k K Kn Kc) : GSteps M k K Kn Kc := ⟨h.g0, h.op, h.h0, h.hint, ghdOk⟩

end

end

end X86.Pilot.FvPHd
