module

public import ProverX64V3Clmul.Mle.EvalPar.Tail
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s tail, run (x86-64)

From the dispatch's end (directive 340, `AtDone`): `IN_TASK` cleared and the slots combined
(`comb_spec`), which leaves the run's memory `dz`; `free(slots)` with the value's low lanes saved in
the frame (447), reloaded (453); the value written to the result and `free(high)` (454, 462);
`free(low)` (463); the pops and `ret` (467): `tail_spec`, to `TailGoal`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Contract.Commit.MleEvalPar (mleValue)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.MultilinearMleEvalPar (code)

@[expose] public section

/-- **The tail's end**: back at the return address with RSP `8` above the entry's and `TailPost`,
or at a stop. -/
def TailGoal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (table : List K) (pt : List E) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TailPost rt S σ X lines table pt m0 st.data) ∨
    AtStop st

end

public section

/-- **The value at the result**, from its three limbs' words. -/
theorem bytes_of_limbs {d : DataMem} {a : BitVec 64} {v : BitVec 192} {x : E} (hnw : NoWrap a 24)
    (h0 : WordAt d a 8 (v.extractLsb' 0 64).toNat)
    (h1 : WordAt d (a + 8#64) 8 (v.extractLsb' 64 64).toNat)
    (h2 : WordAt d (a + 16#64) 8 (v.extractLsb' 128 64).toNat) (hx : decE v = x) :
    BytesAt d a x.toBytes := by
  subst hx
  exact MleEval.bytes_of_eAt hnw ⟨h0, h1, h2⟩

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **The tail**: from `AtDone`, the combine, the three frees, the value at the result, the pops and
`ret`: `TailGoal`. -/
theorem tail_spec (hp : Placed code k) (hfree : FreeSpec rt Sc) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp16 : (rspOf m0).toNat % 16 = 8) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {pt : List E} {table : List K} {p hi sl : BitVec 64} {dz : DataMem} {st : MachineState}
    (h : AtDone k rt S σ X lines m0 σc linesc pt table p hi sl dz st) :
    Eventually (step1 Host.exe) (TailGoal rt S σ X lines table pt m0) st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hmidz := h.mid
  have hdisp := hmidz.disp
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hdzit : dz.get? X.it = some 0 := by
    have := hdisp.pub.inTask.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hstk_it : ∀ q, scratchRet m0 S q → q ≠ X.it := fun q hq he ↦
    (hmidz.stack hb0 hq).2.2.1 (he ▸ hitS)
  have hfr_it : ∀ q, InRange (fb m0) 312 q → q ≠ X.it := fun q hq ↦ hstk_it q (hb0.fb_scratch hq)
  have hfbo : ∀ {o : Nat}, o < 312 → (fb m0 + BitVec.ofNat 64 o).toNat = (fb m0).toNat + o :=
    fun ho ↦ toNat_add (by omega)
  -- The frame's words of `dz`, at the machine's memory.
  have hwz : ∀ {o v : Nat}, o + 8 ≤ 312 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact h.agree _ (hfr_it _ (FillTab.inRange_add_of_lt (by omega)))
  have hword : ∀ {o v : Nat}, (fb m0 + BitVec.ofNat 64 o, v) ∈ doneWords m0 pt p hi X.T →
      WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v := fun hm ↦ h.words _ hm
  -- The slots' geometry.
  have hla := hmidz.frame.2.2.1
  obtain ⟨hslm, hslnw, -⟩ := hla.2.2 _ h.slots.live
  have hT1 : 1 ≤ X.T := by have := h.slots.pos; omega
  have hsl_it : ∀ q, InRange sl (128 * X.T) q → q ≠ X.it := fun q hq he ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hmidz.gf_not_shared hb0 (h.slots.gf j hj) (fun ⟨i, hi, hin⟩ ↦ h.slots.offLines i hi j hj hin)
      (he ▸ hitS)
  have hapF : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → Apart (fb m0) 312 a n :=
    fun hb ↦ EqTabSer.apart_of_out (by decide) hb.pos hFnw fun j hj hin ↦
      hb0.gf_not_stack (hb.gf j hj) (hb0.fb_scratch hin)
  have hfm : Mapped st.data.dmem (fb m0) 312 := fun i hi ↦ by
    rw [h.agree _ (hfr_it _ (FillTab.inRange_add_of_lt hi))]; exact hmidz.fb_mapped hb0 i hi
  have g : CGeo m0 sl X.T st.data.dmem :=
    ⟨hfm, hFnw, fun i hi ↦ by
      rw [h.agree _ (hsl_it _ (FillTab.inRange_add_of_lt hi))]; exact hslm i hi, hslnw,
      hapF h.slots, hT1⟩
  have hitF : Apart (fb m0) 312 X.it 1 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hfr_it _ hin (by obtain rfl : j = 0 := (by omega); exact BitVec.add_zero _)
  -- The combine.
  refine comb_spec hp h.pc h.rsp h.df h.r14 h.rbx h.r13 g h.T57 h.itMapped hitF hsl_it
    (hwz (by decide) (hword (o := 96) (v := 128 * X.T) (by simp [doneWords]))) fun st1 he1 hag1 hit1 ↦ ?_
  have hd1 : st1.data.dmem = dz := FillTab.dmem_ext fun q ↦ by
    by_cases hq : q = X.it
    · subst hq; rw [hit1, hdzit]
    · rw [hag1 q hq, h.agree q hq]
  have hmid1 : Mid rt S σ X lines m0 σc linesc st1.data := hmidz.congr hd1
  have hrbx1 : reg st1.data .rbx = (accOf dz sl X.T).extractLsb' 128 64 := by rw [he1.rbx, hd1]
  have hz1 : Z3 (st1.data.zmms.get512 .mm3) (accOf dz sl X.T) := hd1 ▸ he1.z3
  have hrsp1 : rspOf st1.data = fb m0 + 8#64 := he1.rsp
  -- The frame's words at a state equal to `dz` on the frame from `o`.
  have h152 : WordAt dz (fb m0 + BitVec.ofNat 64 152) 8 (reg m0 .rdi).toNat := hword (by simp [doneWords])
  -- `free(slots)`, XMM3's lanes saved at `F + 32`.
  obtain ⟨hwf1, hm1r⟩ := res_env hb0 hrsp16 hmid1 hrsp1 (by rw [hd1]; exact h152) (fun _ ↦ 0)
    (Host.addrOf (k + 453)).toBitVec
  set env1 : Env := { Env.ofMachine st1.data [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)]
    (fun _ ↦ 0) (Host.addrOf (k + 453)).toBitVec with roRegions := [1] } with henv1
  have hv1 : VecOk env1 (atoms2 .mm3) (st1.data.zmms.get512 .mm3) := vecOk_atoms_z3 rfl hz1
  have hm1 : Match env1 freeS st1.data := hm1r.withVregs (V := [(.mm3, atoms2 .mm3)]) ⟨hv1, trivial⟩
  have hL64 : env1.load 0 64 8 = BitVec.ofNat 64 X.T :=
    Trace.eval_load (by show WordAt st1.data.dmem _ 8 _; rw [hd1]; exact hword (o := 64) (v := X.T) (by simp [doneWords]))
  have hT64 : X.T < 2 ^ 64 := by have := h.T57; omega
  obtain ⟨hdi2, hsp2, hmem2, hkeep2, -⟩ := freeFacts
  refine walk_then hp wFree hwf1 (by simp [AllOf, Stop.RetOk, henv1]) he1.pc hm1
    ⟨fun st2 h2' ↦ ?_, fun st2 h2' ↦ ?_, trivial⟩
  · -- No slots: there are `T ≥ 1`.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h2'
    change CmpOp.apply .eq .W64 (env1.load 0 64 8) (BitVec.ofNat 64 0) = true at hc
    rw [hL64, Trace.eq_apply hT64 (by decide)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  obtain ⟨hm2, -, hpc2, hret2⟩ := h2'
  have hb0' : env1.regions[0]? = some (fb m0, 312) := rfl
  have hs12 : SameOutside st1.data.dmem st2.data.dmem (InRange (fb m0) 56) := fun q hq ↦
    hm2.get?_mem0_ro hwf1 (not_written_below (N := 56) hb0' (by rw [hmem2]; decide) (by decide) hfbW hq)
  have hk12 : Kept st1.data.dmem st2.data.dmem := hm2.kept_ro hwf1
  have hmid2 := hmid1.frame_writes hb0 hk12 fun q hq ↦ hs12 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hrsp2 : rspOf st2.data = fb m0 := by
    show st2.data.regs.get64 .rsp = _
    rw [hm2.regs _ _ hsp2]
    exact Trace.add_ofInt_zero _
  have hrdi2 : reg st2.data .rdi = sl := (hm2.regs _ _ hdi2).trans he1.r13
  have hrbx2 : reg st2.data .rbx = (accOf dz sl X.T).extractLsb' 128 64 :=
    (reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep2 (by simp)).trans hrbx1
  have hw40 : WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 ((accOf dz sl X.T).extractLsb' 0 64).toNat := by
    have := Trace.wordAt_of_bytesAt (hm2.bytesAt_write hb0' (o := 40) (n := 8) (v := .vreg .mm3 0) (by decide)
      (wroteAt_get (by rw [hmem2]; decide)))
    rwa [show (Sym.vreg .mm3 0).eval env1 = (accOf dz sl X.T).extractLsb' 0 64 from hz1.lane0] at this
  have hw48 : WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 48) 8 ((accOf dz sl X.T).extractLsb' 64 64).toNat := by
    have := Trace.wordAt_of_bytesAt (hm2.bytesAt_write hb0' (o := 48) (n := 8) (v := .vreg .mm3 1) (by decide)
      (wroteAt_get (by rw [hmem2]; decide)))
    rwa [show (Sym.vreg .mm3 1).eval env1 = (accOf dz sl X.T).extractLsb' 64 64 from hz1.lane1] at this
  -- The frame from offset `56` is `dz`'s at `st2`.
  have hwz2 : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 312 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add, hs12 _ fun hin ↦ by
      rw [Runtime.inRange_iff (by omega), hfbo (by omega)] at hin; omega, hd1]
  refine free_step hfree hb0 hmid2 h.slots hpc2 hrsp2 hrdi2 (hm2.df.trans he1.df)
    fun st3 σ1 hpc3 hrsp3 hdf3 hsv3 hlive1 hmid3 hframe3 hkeep3 ↦ ?_
  -- XMM3 reloaded (453).
  have hf23 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ by
    refine hframe3 _ ?_
    rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
    exact Runtime.inRange_add (by decide) (by omega)
  have hwz3 : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 312 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun ho1 ho2 hw ↦
    hf23 (by omega) ho2 (hwz2 ho1 ho2 hw)
  obtain ⟨hwf3, hm3⟩ := res_env hb0 hrsp16 hmid3 hrsp3 (hwz3 (by decide) (by decide) h152) (fun _ ↦ 0) 0
  obtain ⟨hv4, hsp4, hmem4, hkeep4⟩ := free1Facts
  refine walk_then hp wFree1 hwf3 (by simp [AllOf, Stop.RetOk]) (by rw [hpc3, hret2]) hm3
    ⟨fun st4 h4' ↦ ?_, trivial⟩
  obtain ⟨hm4, -, hpc4⟩ := h4'
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq_ro hwf3 hmem4
  have hrsp4 : rspOf st4.data = fb m0 + 8#64 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm4.regs _ _ hsp4]; rfl
  have hrbx4 : reg st4.data .rbx = (accOf dz sl X.T).extractLsb' 128 64 :=
    (reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkeep4 (by simp)).trans ((hsv3 .rbx rfl).trans hrbx2)
  have hz4 : Z3 (st4.data.zmms.get512 .mm3) (accOf dz sl X.T) :=
    z3_of_vecOk (hm4.vregs _ _ hv4) (by
      show Env.load _ 0 40 8 = _
      rw [Trace.eval_load (hf23 (by decide) (by decide) hw40), Trace.ofNat_toNat'])
      (by
        show Env.load _ 0 48 8 = _
        rw [Trace.eval_load (hf23 (by decide) (by decide) hw48), Trace.ofNat_toNat'])
  have hmid4 : Mid rt S σ X lines m0 σ1 linesc st4.data := hmid3.congr hd4
  have hwz4 : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 312 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun ho1 ho2 hw ↦ by
    rw [hd4]; exact hwz3 ho1 ho2 hw
  -- The value written to the result, `free(high)` (454).
  obtain ⟨hwf5, hm5r⟩ := res_env hb0 hrsp16 hmid4 hrsp4 (hwz4 (by decide) (by decide) h152) (fun _ ↦ 0)
    (Host.addrOf (k + 462)).toBitVec
  set env5 : Env := { Env.ofMachine st4.data [(fb m0, 312), (gotAddr "free", 8), (reg m0 .rdi, 24)]
    (fun _ ↦ 0) (Host.addrOf (k + 462)).toBitVec with roRegions := [1] } with henv5
  have hv5 : VecOk env5 (atoms2 .mm3) (st4.data.zmms.get512 .mm3) := vecOk_atoms_z3 rfl hz4
  have hm5 : Match env5 freeS st4.data := hm5r.withVregs (V := [(.mm3, atoms2 .mm3)]) ⟨hv5, trivial⟩
  have hHpos : 0 < hOf pt := by have := h.high.pos; omega
  have hW8pos : 0 < w8Of pt := by have := h.low.pos; omega
  have hH64 : hOf pt < 2 ^ 64 := by
    have := (hla.2.2 _ h.high.live).2.1; unfold NoWrap at this; omega
  have hW64 : w8Of pt < 2 ^ 64 := by
    have := (hla.2.2 _ h.low.live).2.1; unfold NoWrap at this; omega
  have hL104 : env5.load 0 104 8 = BitVec.ofNat 64 (hOf pt) :=
    Trace.eval_load (hwz4 (by decide) (by decide) (hword (o := 104) (v := hOf pt) (by simp [doneWords])))
  have hL112 : env5.load 0 112 8 = hi := by
    rw [Trace.eval_load (hwz4 (by decide) (by decide) (hword (o := 112) (v := hi.toNat) (by simp [doneWords]))), Trace.ofNat_toNat']
  obtain ⟨hdi5, hsp5, hmem5⟩ := free2Call
  refine walk_then hp wFree2 hwf5 (by simp [AllOf, Stop.RetOk, henv5]) hpc4 hm5
    ⟨fun st5 h5' ↦ ?_, fun st5 h5' ↦ ?_, trivial⟩
  · -- `high` has `hOf pt` elements.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h5'
    change CmpOp.apply .eq .W64 (env5.load 0 104 8) (BitVec.ofNat 64 0) = true at hc
    rw [hL104, Trace.eq_apply hH64 (by decide)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  obtain ⟨hm5', -, hpc5, hret5⟩ := h5'
  have hb5_0 : env5.regions[0]? = some (fb m0, 312) := rfl
  have hb5_2 : env5.regions[2]? = some (reg m0 .rdi, 24) := rfl
  have hout := hb0.out
  have hrnw : NoWrap (reg m0 .rdi) 24 := hout.2.1
  -- The result's bytes and the return slot are what the walk writes.
  have hs45 : SameOutside st4.data.dmem st5.data.dmem
      (fun q ↦ InRange (fb m0) 8 q ∨ InRange (reg m0 .rdi) 24 q) := fun q hq ↦
    hm5'.get?_mem0_ro hwf5 fun ⟨w, hw, b, sz, hb, hw1, hw2⟩ ↦ by
      rw [hmem5] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        simp only [env5, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
      · exact hq (.inl ((Runtime.inRange_iff (by omega)).mpr ⟨by omega, by simp at hw2; omega⟩))
      all_goals exact hq (.inr ((Runtime.inRange_iff hrnw).mpr ⟨by omega, by simp at hw1 hw2; omega⟩))
  have hk45 : Kept st4.data.dmem st5.data.dmem := hm5'.kept_ro hwf5
  have hmid5 : Mid rt S σ X lines m0 σ1 linesc st5.data := by
    refine hmid4.writes hk45 hs45 (fun q hq ↦ hq.elim (fun h' ↦ (hmid4.stack hb0 (hb0.fb_scratch (q := q)
      (by unfold InRange at h' ⊢; omega))).1) fun h' ↦
      (hmid4.area_mapped hout).isSome_of_inRange h')
      fun q hq ↦ ?_
    rcases hq with hq | hq
    · have hq0 : scratchRet m0 S q := hb0.fb_scratch (by unfold InRange at hq ⊢; omega)
      obtain ⟨-, h2', h3, h4⟩ := hmid4.stack hb0 hq0
      refine ⟨.inl (hb0.fb_scratch' (by unfold InRange at hq ⊢; omega)), h2', h4, h3, fun hin ↦ ?_⟩
      rw [Runtime.inRange_iff (by omega)] at hq
      rw [Runtime.inRange_iff (by rw [hfbo (by decide)]; omega), hfbo (by decide)] at hin
      omega
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      obtain ⟨o1, o2, o3⟩ := Area.off hout hj
      refine ⟨.inr (.inl hq), hmid4.not_own o1 o2 o3, FillTab.gotApart_byte hout.2.2.2.1 hrnw hj,
        hmid4.not_shared o1 o2 o3, fun hin ↦ hout.2.2.1 j hj (hb0.fb_scratch ?_)⟩
      rw [Runtime.inRange_iff (by rw [hfbo (by decide)]; omega), hfbo (by decide)] at hin
      rw [Runtime.inRange_iff hFnw]
      omega
  have hres : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, o + 8 ≤ 24 →
      wroteAt 2 o 8 v wFree2.S1.mem = true → v.eval env5 = x →
      WordAt st5.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 x.toNat := fun ho hw hv ↦ by
    have := Trace.wordAt_of_bytesAt (hm5'.bytesAt_write hb5_2 ho (wroteAt_get hw))
    rwa [hv] at this
  have hr0 := hres (o := 0) (v := .vreg .mm3 0) (x := (accOf dz sl X.T).extractLsb' 0 64) (by decide)
    (by rw [hmem5]; decide) (hz4.lane0)
  have hr1 := hres (o := 8) (v := .vreg .mm3 1) (x := (accOf dz sl X.T).extractLsb' 64 64) (by decide)
    (by rw [hmem5]; decide) (hz4.lane1)
  have hr2 := hres (o := 16) (v := .reg .rbx) (x := (accOf dz sl X.T).extractLsb' 128 64) (by decide)
    (by rw [hmem5]; decide) hrbx4
  have hrsp5 : rspOf st5.data = fb m0 := by
    show st5.data.regs.get64 .rsp = _
    rw [hm5'.regs _ _ hsp5]
    exact Trace.add_ofInt_zero _
  have hrdi5 : reg st5.data .rdi = hi := (hm5'.regs _ _ hdi5).trans hL112
  have hneHS : (hi, 24 * hOf pt) ≠ (sl, 128 * X.T) := fun he ↦ by
    have he' := (Prod.mk.inj he).1
    have h0 : InRange hi (24 * hOf pt) hi := by
      have := FillTab.inRange_add_of_lt (a := hi) (i := 0) h.high.pos; rwa [BitVec.add_zero] at this
    have h0' : InRange sl (128 * X.T) hi := by
      have := FillTab.inRange_add_of_lt (a := sl) (i := 0) h.slots.pos
      rw [BitVec.add_zero] at this; rw [he']; exact this
    exact h.slHigh hi h0 h0'
  have hhigh1 : Blk σ X lines m0 σ1 linesc hi (24 * hOf pt) :=
    ⟨h.high.pos, by rw [hlive1]; exact (List.mem_erase_of_ne hneHS).mpr h.high.live, h.high.gf,
      h.high.offLines⟩
  refine free_step hfree hb0 hmid5 hhigh1 hpc5 hrsp5 hrdi5 (hm5'.df.trans (hm4.df.trans hdf3))
    fun st6 σ2 hpc6 hrsp6 hdf6 hsv6 hlive2 hmid6 hframe6 hkeep6 ↦ ?_
  -- Back from `free(high)` (462) to `free(low)` (463).
  obtain ⟨hsp7, hmem7⟩ := free2bFacts
  refine fr_then hp wFree2b (by rw [hpc6, hret5]) hrsp6 (hmid6.fb_mapped hb0) hFnw (fun _ ↦ 0) 0
    (by simp [AllOf, Stop.RetOk]) ⟨fun st7 h7 hk7 hu7 ↦ ?_, trivial⟩
  obtain ⟨hm7, -, hpc7⟩ := h7
  have hd7 : st7.data.dmem = st6.data.dmem :=
    FillTab.dmem_ext fun q ↦ hu7 q fun ⟨w, hw, _⟩ ↦ by rw [hmem7] at hw; cases hw
  have hmid7 : Mid rt S σ X lines m0 σ2 linesc st7.data := hmid6.congr hd7
  have hrsp7 : rspOf st7.data = fb m0 + 8#64 := by
    show st7.data.regs.get64 .rsp = _
    rw [hm7.regs _ _ hsp7]; rfl
  have hf57 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → WordAt st5.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st7.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho1 ho2 hw ↦ hw.of_agree fun i hi ↦ by
    rw [hd7]
    refine hframe6 _ ?_
    rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
    exact Runtime.inRange_add (by decide) (by omega)
  have hwz7 : ∀ {o v : Nat}, 56 ≤ o → o + 8 ≤ 312 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st7.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho1 ho2 hw ↦
    hf57 (by omega) ho2 ((hwz4 ho1 ho2 hw).of_agree fun i hi ↦ by
      rw [FillDbl.addr_ofNat_add]
      refine hs45 _ fun hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ ?_
      · rw [Runtime.inRange_iff (by omega), hfbo (by omega)] at hq; omega
      · obtain ⟨j, hj, he⟩ := eq_add_of_inRange hq
        exact hout.2.2.1 j hj (by rw [← he]; exact hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega))))
  obtain ⟨hgw7, hgnw7, -⟩ := (hmid7.frame.2.2.2.2.2.1).1 "free" (by simp [runtimeSyms])
  have A02 : Apart (fb m0) 312 (gotAddr "free") 8 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hb0.rt.2.2.2.2.2 "free" (by simp [runtimeSyms]) j hj (hb0.fb_scratch hin)
  obtain ⟨hdi8, hsp8, hmem8⟩ := free3Facts
  refine got_then "free" hp wFree3 hpc7 hrsp7 (hmid7.fb_mapped hb0) hFnw hgw7 hgnw7 A02 (fun _ ↦ 0)
    (Host.addrOf (k + 467)).toBitVec (by simp [AllOf, Stop.RetOk])
    ⟨fun st8 h8 _ _ ↦ ?_, fun st8 h8 hk8 hu8 ↦ ?_, trivial⟩
  · -- `low` has `w8Of pt` blocks.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h8
    change CmpOp.apply .eq .W64 (Env.load _ 0 160 8) (BitVec.ofNat 64 0) = true at hc
    rw [Trace.eval_load (hwz7 (by decide) (by decide) (hword (o := 160) (v := w8Of pt) (by simp [doneWords]))),
      Trace.eq_apply hW64 (by decide)] at hc
    exact absurd (of_decide_eq_true hc) (by omega)
  obtain ⟨hm8, -, hpc8, hret8⟩ := h8
  have hs78 : SameOutside st7.data.dmem st8.data.dmem (InRange (fb m0) 8) := fun q hq ↦
    hu8 q (not_written_below (N := 8) rfl (by rw [hmem8]; decide) (by decide) hfbW hq)
  have hmid8 := hmid7.frame_writes hb0 hk8 fun q hq ↦ hs78 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hrsp8 : rspOf st8.data = fb m0 := by
    show st8.data.regs.get64 .rsp = _
    rw [hm8.regs _ _ hsp8]
    exact Trace.add_ofInt_zero _
  have hrdi8 : reg st8.data .rdi = p := by
    show st8.data.regs.get64 .rdi = p
    rw [hm8.regs _ _ hdi8]
    show Env.load _ 0 168 8 = p
    rw [Trace.eval_load (hwz7 (by decide) (by decide) (hword (o := 168) (v := p.toNat) (by simp [doneWords]))), Trace.ofNat_toNat']
  have hneLS : (p, 192 * w8Of pt) ≠ (sl, 128 * X.T) := fun he ↦ by
    have he' := (Prod.mk.inj he).1
    have h0 : InRange p (192 * w8Of pt) p := by
      have := FillTab.inRange_add_of_lt (a := p) (i := 0) h.low.pos; rwa [BitVec.add_zero] at this
    have h0' : InRange sl (128 * X.T) p := by
      have := FillTab.inRange_add_of_lt (a := sl) (i := 0) h.slots.pos
      rw [BitVec.add_zero] at this; rw [he']; exact this
    exact h.slLow p h0 h0'
  have hneLH : (p, 192 * w8Of pt) ≠ (hi, 24 * hOf pt) := fun he ↦ by
    have he' := (Prod.mk.inj he).1
    have h0 : InRange p (192 * w8Of pt) p := by
      have := FillTab.inRange_add_of_lt (a := p) (i := 0) h.low.pos; rwa [BitVec.add_zero] at this
    have h0' : InRange hi (24 * hOf pt) p := by
      have := FillTab.inRange_add_of_lt (a := hi) (i := 0) h.high.pos
      rw [BitVec.add_zero] at this; rw [he']; exact this
    exact h.lowHigh p h0 h0'
  have hlow2 : Blk σ X lines m0 σ2 linesc p (192 * w8Of pt) :=
    ⟨h.low.pos, by
      rw [hlive2, hlive1]
      exact (List.mem_erase_of_ne hneLH).mpr ((List.mem_erase_of_ne hneLS).mpr h.low.live),
      h.low.gf, h.low.offLines⟩
  refine free_step hfree hb0 hmid8 hlow2 hpc8 hrsp8 hrdi8 (hm8.df.trans (hm7.df.trans hdf6))
    fun st9 σ3 hpc9 hrsp9 hdf9 hsv9 hlive3 hmid9 hframe9 hkeep9 ↦ ?_
  -- The pops and `ret` (467).
  obtain ⟨hbx10, h1210, h1310, h1410, h1510, hbp10, hsp10, hmem10⟩ := exitFacts
  refine fr_then hp wExit (by rw [hpc9, hret8]) hrsp9 (hmid9.fb_mapped hb0) hFnw (fun _ ↦ 0) 0
    (by simp [AllOf, Stop.RetOk]) ⟨fun st10 h10 hk10 hu10 ↦ ?_, trivial⟩
  obtain ⟨hm10, -, hpc10⟩ := h10
  have hd10 : st10.data.dmem = st9.data.dmem :=
    FillTab.dmem_ext fun q ↦ hu10 q fun ⟨w, hw, _⟩ ↦ by rw [hmem10] at hw; cases hw
  have hmid10 := hmid9.congr hd10
  have hstk : StackOk m0 304 := StackOk.mono hb0.rt.1 (by omega)
  have hpush : ∀ j < 6, ∀ {o : Nat}, o = 256 + 8 * j →
      Env.load (Env.ofMachine st9.data [(fb m0, 312)] (fun _ ↦ 0) 0) 0 o 8 = reg m0 (pushedAt j) :=
    fun j hj o ho ↦ by
      subst ho
      rw [Trace.eval_load (hmid9.saves.push j hj), Trace.ofNat_toNat']
  -- No block newly live: the three freed.
  have hnew : NewLiveIn σ σ3 X.T lines linesc [] := by
    have hsub : ∀ {σa σb : RtState} {b0 : BitVec 64 × Nat}, σb.live = σa.live.erase b0 →
        NewLiveIn σa σb X.T linesc linesc [] := fun he ↦
      .of_sub fun b hb ↦ by rw [he] at hb; exact .inl (List.mem_of_mem_erase hb)
    have hlo : (p, 192 * w8Of pt) ∉ σ3.live := by
      rw [hlive3]; exact not_mem_erase hmid8.frame.2.2.1.2.1 h.low.pos
    have hhi : (hi, 24 * hOf pt) ∉ σ3.live := fun hm ↦ by
      rw [hlive3] at hm
      have hm1 := List.mem_of_mem_erase hm
      rw [hlive2] at hm1
      exact not_mem_erase hmid5.frame.2.2.1.2.1 h.high.pos hm1
    have hsl : (sl, 128 * X.T) ∉ σ3.live := fun hm ↦ by
      rw [hlive3] at hm
      have hm1 := List.mem_of_mem_erase hm
      rw [hlive2] at hm1
      have hm2 := List.mem_of_mem_erase hm1
      rw [hlive1] at hm2
      exact not_mem_erase hmid2.frame.2.2.1.2.1 h.slots.pos hm2
    refine (((h.fresh.trans (hsub hlive1)).trans (hsub hlive2)).trans (hsub hlive3)).weaken fun b hb hb2 ↦ ?_
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact absurd hb2 hlo
    · exact absurd hb2 hhi
    · exact absurd hb2 hsl
  -- The result's words, kept from the write.
  have hkeepR : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt st5.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt st10.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    have hj : o + i < 24 := by omega
    obtain ⟨o1, o2, o3⟩ := Area.off hout hj
    have hst : ¬ scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 (o + i)) := hout.2.2.1 _ hj
    have hnot : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n →
        ¬ InRange a n (reg m0 .rdi + BitVec.ofNat 64 (o + i)) := fun hb hin ↦
      hb.not_area hout hin (FillTab.inRange_add_of_lt hj)
    have hn8 : ¬ InRange (fb m0) 8 (reg m0 .rdi + BitVec.ofNat 64 (o + i)) := fun hin ↦
      hst (hb0.fb_scratch (by unfold InRange at hin ⊢; omega))
    rw [hd10, hkeep9 _ (hnot h.low) (hmid8.kept_at o1 o2 o3) (hmid8.not_own o1 o2 o3) hst, hs78 _ hn8, hd7,
      hkeep6 _ (hnot h.high) (hmid5.kept_at o1 o2 o3) (hmid5.not_own o1 o2 o3) hst]
  refine .done _ (.inl ⟨?_, ?_, ⟨⟨σ3, linesc, hmid10, hnew⟩, fun q hq ↦ ?_,
    hm10.df.trans hdf9, bytes_of_limbs hrnw ?_ ?_ ?_ h.val⟩⟩)
  · rw [hpc10]
    exact ProverX64V3Clmul.Calib.load_ret (m := st9.data) (rest := []) hstk fun j hj ↦ hmid9.saves.ret j hj
  · show st10.data.regs.get64 .rsp = _
    rw [hm10.regs _ _ hsp10]
    show fb m0 + BitVec.ofInt 64 312 = rspOf m0 + 8#64
    unfold fb stackBelow
    rw [show BitVec.ofInt 64 312 = BitVec.ofNat 64 304 + 8#64 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  · cases q <;> simp only [calleeSaved, Bool.false_eq_true] at hq
    · exact (hm10.regs _ _ hbx10).trans (hpush 0 (by decide) rfl)
    · exact (hm10.regs _ _ hbp10).trans (hpush 5 (by decide) rfl)
    · exact (hm10.regs _ _ h1210).trans (hpush 1 (by decide) rfl)
    · exact (hm10.regs _ _ h1310).trans (hpush 2 (by decide) rfl)
    · exact (hm10.regs _ _ h1410).trans (hpush 3 (by decide) rfl)
    · exact (hm10.regs _ _ h1510).trans (hpush 4 (by decide) rfl)
  · have := hkeepR (o := 0) (by decide) hr0
    rwa [BitVec.add_zero] at this
  · exact hkeepR (o := 8) (by decide) hr1
  · exact hkeepR (o := 16) (by decide) hr2

end

end ProverX64V3Clmul.Mle.EvalPar
