module

public import NativeRustcVmX64.Layout.PlacementsOf.Loop4
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PlacementsOf.Names
public import Bridge.NativeRustcVmX64.Code.Vm.StackOffsets.Names

/-!
# `placements_of` on x86-64

**`placementsOf_spec`**: rustc's `placements_of(kappas, placements)`, placed anywhere in the
program, meets `PlacementsOfPre`/`PlacementsOfPost` given `memset`'s and `stack_offsets`'
contracts. The prologue zeroes `block_cols` and `block_sizes` (`entry`); the first loop gathers the
stacked columns and their sizes (`loop1`); `stack_offsets` places them (`mid`); the second loop
copies their offsets into `offsets` (`loop2`, `to3`); the third writes every column's placement
(`loop3`, `turn3`); the fourth sums the stacked columns' sizes (`to4`, `loop4`), and `b34` to
`b36` store `Some((max(16, total_log), lanes))` at the result, the lanes the sum rounded up to
`2^(stack_log - 6)` (`finish`). Column by column the placements are the model's
(`NativeVm.Math.Layout.placementsOf_spec`, `plF`), the lanes the model's (`placementsOf_lanes`).
-/

namespace NativeRustcVmX64.Layout.PlacementsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.PlacementsOf NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Layout.BuildFrame
open NativeVm.Model NativeRustcVm.Layout LeanVM LeanVM.Protocol.Verifier NativeVm.Math.Layout
open LeanVM.Parameters
open NativeRustcVm (WordAt WordsAt wordOf)

public section

variable [Host] {k : Nat}

omit [Host] in
/-- **A placement kept** by a change apart from its 24 bytes. -/
theorem pl_keep {d d' : Mem 64} {X : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d d' X)
    {a : BitVec 64} {P : Option Placement} (hX : ∀ i < 24, ¬ X (off a i))
    (h : PlacementWAt d a P) : PlacementWAt d' a P := by
  have kw : ∀ {o : Nat} {v : UInt64}, o + 8 ≤ 24 → WordAt d (off a o) v → WordAt d' (off a o) v :=
    fun ho hw ↦ bytesAt_congr hw fun i hi ↦ by
      have hi8 : i < 8 := by simpa [NativeRustcVm.length_wordBytes] using hi
      rw [off_add]
      exact hs _ (hX _ (by omega))
  cases P with
  | none =>
    have h0 : WordAt d a 0 := h
    have := kw (o := 0) (by omega) (by rw [off_zero]; exact h0)
    rw [off_zero] at this
    exact this
  | some p =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have := kw (o := 0) (by omega) (by rw [off_zero]; exact h1)
    rw [off_zero] at this
    exact ⟨this, h2, h3, kw (by omega) h4, kw (by omega) h5⟩

/-- **`b34` to `b38`**: the lanes `(placed + 2^shift - 1) >> shift`, the result stored, the
epilogue. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hF : Facts m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.PlacementsOf.b34Offset)) (hI : I4 m0 108 st.data) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧
      PlacementsOfPost m0 s.data) st := by
  set L := log2Ceil (sumF (κ m0) 0) with hL
  set P := sumF (κ m0) 0 with hP
  have hL44 : L ≤ 44 := hF.L_le
  have hP' : P ≤ 210 * 2 ^ 36 := hF.sumF_le' 0
  have hrdx0 : (reg st.data .rdx).toNat = P := by rw [hI.rdx, psum_full]
  set sl := max 16 L with hsl
  -- `b34`: the shift `sl - 6`
  obtain ⟨hok4, hmem4, hcx4, hK4⟩ := ok_b34
  refine step0 hF (b34_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b34 nofun hpc hI.b hok4
    hmem4 fun st1 hm1 hpc1 hb1 hd1 ↦ ?_
  have hsh : ((Sym.bin .add .W64 (.reg .rax) (.lit 18446744073709551610)).eval
      (frameEnv m0 st.data 4352 [] (fun _ ↦ 0) 0)).toNat = sl - 6 :=
    (sub6_eval (reg st.data .rax) (by rw [hI.rax]; omega)).trans (by rw [hI.rax])
  have hcx1 : (reg st1.data .rcx).toNat = sl - 6 := by
    show (st1.data.regs.get64 .rcx).toNat = _; rw [hm1.regs .rcx _ hcx4]; exact hsh
  have hK1 := fun r (hr : r ∈ Reg64.rax :: .rdx :: cs) ↦ kreg hm1 hK4 hr
  simp only [PcOk] at hpc1
  obtain ⟨-, hno1⟩ := pc_of (P := ¬ sl - 6 < 64) hpc1 (by
    rw [SBool.eval, ult_eval, hsh, decide_not]; rfl)
  -- `b35`: `placed + 2^shift - 1`
  obtain ⟨hok5, hmem5, hdx5, hK5⟩ := ok_b35
  refine step0 hF (b35_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b35 nofun
    ((hno1 (by omega)).trans rfl) hb1 hok5 hmem5 fun st2 hm2 hpc2 hb2 hd2 ↦ ?_
  have hmask : ((Sym.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.reg .rcx))).eval
      (frameEnv m0 st1.data 4352 [] (fun _ ↦ 0) 0)).toNat = 2 ^ (sl - 6) - 1 :=
    mask_eval (reg st1.data .rcx) hcx1 (by omega)
  have hdx1 : ((Sym.reg .rdx).eval (frameEnv m0 st1.data 4352 [] (fun _ ↦ 0) 0)).toNat = P := by
    show (reg st1.data .rdx).toNat = _; rw [hK1 .rdx (by simp)]; exact hrdx0
  have hpow : 2 ^ (sl - 6) ≤ 2 ^ 38 := Nat.pow_le_pow_right (by native_decide) (by omega)
  simp only [PcOk] at hpc2
  obtain ⟨-, hno2⟩ := pc_of (P := 2 ^ 64 ≤ (2 ^ (sl - 6) - 1) + P) hpc2
    (by rw [addC_eval, hmask, hdx1])
  have hdx2 : (reg st2.data .rdx).toNat = (2 ^ (sl - 6) - 1) + P := by
    show (st2.data.regs.get64 .rdx).toNat = _
    rw [hm2.regs .rdx _ hdx5]
    show (BinOp.apply .add .W64 _ _).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    rw [hmask, hdx1]
    omega
  have hK2 := fun r (hr : r ∈ Reg64.rax :: .rcx :: cs) ↦ kreg hm2 hK5 hr
  -- `b36a`: the lanes, the result's address
  have hk36a : b36a.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.PlacementsOf.b36Offset) :=
    ((infix_take b36 2).trans b36_in_code (by simp [b36])).trans hp.1 (by simp [b36])
  have hk36b : b36b.IsInfixAt Host.prog (k + NativeRustcVmX64.Vm.PlacementsOf.b36Offset + b36a.length) :=
    ((infix_drop b36 2).trans b36_in_code (by simp [b36])).trans hp.1 (by simp [b36])
  obtain ⟨hok6, hmem6, hcx6, hdx6, hK6⟩ := ok_b36a
  refine step0 hF hk36a exit_b36a nofun ((hno2 (by omega)).trans rfl) hb2 hok6 hmem6
    fun st3 hm3 hpc3 hb3 hd3 ↦ ?_
  have hd := hd3.trans (hd2.trans hd1)
  set lanes := ((2 ^ (sl - 6) - 1) + P) >>> (sl - 6) with hlanes
  have hdx3 : (reg st3.data .rdx).toNat = lanes := by
    show (st3.data.regs.get64 .rdx).toNat = _
    rw [hm3.regs .rdx _ hdx6]
    show (BinOp.apply .shr .W64 (reg st2.data .rdx) (reg st2.data .rcx)).toNat = _
    have hcx2 : (reg st2.data .rcx).toNat = sl - 6 := by rw [hK2 .rcx (by simp)]; exact hcx1
    rw [shr_eval (reg st2.data .rdx) (reg st2.data .rcx) hcx2 (by omega), hdx2]
  have hcx3 : reg st3.data .rcx = oo m0 := by
    show st3.data.regs.get64 .rcx = _
    rw [hm3.regs .rcx _ hcx6]
    show (frameEnv m0 st2.data 4352 [] (fun _ ↦ 0) 0).load 0 16 8 = _
    rw [load_ofMachine (o := 16) rfl (by rw [hd2, hd1]; exact hI.out), UInt64.toBitVec_ofBitVec]
  have hax3 : (reg st3.data .rax).toNat = sl := by
    rw [kreg hm3 hK6 (by simp), hK2 .rax (by simp), hK1 .rax (by simp)]; exact hI.rax
  -- `b36b`: the result stored
  have hor := hF.or_
  have hon : (oo m0).toNat + 24 ≤ 2 ^ 64 := hor.2
  let env := Env.ofMachine st3.data [(oo m0, 24)] (fun _ ↦ 0) 0
  have hwf : env.WF := Env.wf_of ⟨⟨Mapped.keeps hor.1 hb3.fr.kept, hor.2⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env outS st3.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show reg st3.data .rcx = oo m0 + BitVec.ofInt 64 (0 : Nat)
      rw [hcx3, BitVec.ofInt_natCast, BitVec.add_zero], trivial⟩ trivial trivial trivial
  simp only [PcOk] at hpc3
  refine exec_at hk36b exit_b36b hwf nofun hpc3 hm fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hok7, hw0, hw1, hw2, hw3, hK7⟩ := ok_b36b
  have hok' := hok7
  simp only [AOk, Bool.and_eq_true] at hok'
  have hin : ∀ q, Written env (after b36b outS) q → NativeRustcVm.InRange (oo m0) 24 q :=
    fun q h ↦ by
      obtain ⟨w, hw, b, sz, hb', hq⟩ := written_in hwf hm4 hok'.2 h
      rw [hw0 w hw] at hb'
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact hq
  have hb4 : B m0 8 st4.data := hb3.of_written hF.stack (by native_decide) hwf hm4 hok7 (L := 4304)
    (by native_decide) slots_ge slots_le fun q h ↦ Or.inl ⟨Or.inr (hin q h), hF.R_frame (Or.inr (hin q h))⟩
  have hsame : NativeRustcVm.SameOutside st3.data.dmem st4.data.dmem (NativeRustcVm.InRange (oo m0) 24) :=
    fun q hq ↦ hm4.get?_mem0 hwf fun h ↦ hq (hin q h)
  have w0 := wordAt_write hm4 (r := 0) (o := 0) rfl (by native_decide) (fun t ht ↦ by simpa using hw1 t ht)
  have w8 := wordAt_write hm4 (r := 0) (o := 8) rfl (by native_decide) hw2
  have w16 := wordAt_write hm4 (r := 0) (o := 16) rfl (by native_decide) hw3
  rw [off_zero] at w0
  simp only [PcOk] at hpc4
  -- `b38`: the epilogue
  obtain ⟨hepi, hmem8⟩ := ok_b38
  refine hb4.done hF.stack (by native_decide) (b38_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b38
    (hpc4.trans (hp.label NativeRustcVmX64.Vm.PlacementsOf.label_25_at)) (match0 hb4) hepi hmem8
    fun st5 hm5 hpc5 hrsp5 hsv5 hd5 ↦ ⟨hpc5, hrsp5, ?_⟩
  have hsz : (natsOf m0 (reg m0 .rsi) columnCountW).size = 210 := by
    simp [natsOf, columnCountW, NativeRustcVm.wordsOf]
  obtain ⟨r2, r1s, r1⟩ := NativeVm.Math.Layout.placementsOf_spec _ hsz
  have r3 := placementsOf_lanes _ hsz
  rw [show Whir.minLogStack = 16 from rfl] at r2
  have hr2 : (NativeVm.Model.placementsOf (natsOf m0 (reg m0 .rsi) columnCountW)).2.1 = sl := r2
  have hr3 : (NativeVm.Model.placementsOf (natsOf m0 (reg m0 .rsi) columnCountW)).2.2 = lanes := by
    rw [r3, hr2]
    show (P + 2 ^ (sl - 6) - 1) >>> (sl - 6) = lanes
    have : 1 ≤ 2 ^ (sl - 6) := Nat.one_le_two_pow
    rw [show P + 2 ^ (sl - 6) - 1 = 2 ^ (sl - 6) - 1 + P by omega]
  have hlanes64 : lanes < 2 ^ 64 := by
    rw [hlanes]
    exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
  refine ⟨?_, by rw [hr2]; omega, ?_, by rw [hr3]; exact hlanes64, ?_, r1s, fun c hc ↦ ?_,
    fun q hq ↦ ?_, hsv5⟩
  · rw [hd5]
    have e : UInt64.ofBitVec ((Sym.lit 1).eval env) = 1 := rfl
    rw [e] at w0
    exact w0
  · rw [hd5, hr2, ← u64_of hax3]; exact w8
  · rw [hd5, hr3, ← u64_of hdx3]; exact w16
  · have hc' : c < 210 := by rw [r1s] at hc; exact hc
    have := r1 c hc'
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some] at this
    rw [this, hd5]
    refine pl_keep hsame (fun i hi h' ↦ ?_) (hd ▸ hI.pl c hc')
    have hin' : NativeRustcVm.InRange (pp m0) placementsBytes (off (off (pp m0) (24 * c)) i) := by
      rw [off_off]
      exact inRange_off_self (b := pp m0) (N := 5040) (j := 24 * c + i) (by omega) (by omega)
    exact not_inRange_of_apart hF.aop hF.or_.2 hF.pr.2 h' hin'
  · rw [hd5]
    exact hb4.same q fun h ↦ hq (or_assoc.mp h)

/-- **`placements_of` meets its contract.** -/
theorem placementsOf_spec (hp : Placed code k)
    (hms : Spec (label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hso : Spec (label NativeRustcVmX64.Vm.StackOffsets.entryLabel) StackOffsetsPre StackOffsetsPost) :
    Spec (label NativeRustcVmX64.Vm.PlacementsOf.entryLabel) PlacementsOfPre PlacementsOfPost := by
  intro m0 hpre
  have hF := Facts.of_pre hpre
  refine Eventually.bind (entry hp hms hF) fun s1 ⟨hpc1, hI1⟩ ↦ ?_
  refine Eventually.bind (loop1 hp hF (by native_decide) hpc1 hI1) fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  refine Eventually.bind (mid hp hms hso hF hpc2 hI2) fun s3 ⟨hpc3, hI3⟩ ↦ ?_
  refine Eventually.bind (loop2 hp hF (by native_decide) hpc3 hI3) fun s4 ⟨hpc4, hI4⟩ ↦ ?_
  refine Eventually.bind (to3 hp hF hpc4 hI4) fun s5 ⟨hpc5, hI5⟩ ↦ ?_
  refine Eventually.bind (loop3 hp hF (by native_decide) hpc5 hI5) fun s6 ⟨hpc6, hI6⟩ ↦ ?_
  refine Eventually.bind (to4 hp hF hpc6 hI6) fun s7 ⟨hpc7, hI7⟩ ↦ ?_
  refine Eventually.bind (loop4 hp hF hpc7 hI7) fun s8 ⟨hpc8, hI8⟩ ↦ ?_
  exact finish hp hF hpc8 hI8

end

end NativeRustcVmX64.Layout.PlacementsOf
