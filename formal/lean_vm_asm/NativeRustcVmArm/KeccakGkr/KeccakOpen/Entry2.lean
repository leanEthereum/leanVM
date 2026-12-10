module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Entry1
public import NativeRustcVmArm.KeccakGkr.KeccakOpen.FoldR01
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names

/-!
# `keccak_open`: the fold's start

`b4` saves the value and the result's address, then fills the `Scaled` with the first
slot-point coordinate. `b5` sets up the counters and buffers of the first round.
-/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open LeanVM.Parameters LeanVM.Protocol.Verifier
open NativeRustcVm (Region InAny)
open NativeRustcVm.Transcript (tstateBytes TStateAt)
open NativeRustcVm.KeccakGkr (rowsFlat rowsBytes)
open NativeRustcVm.Field (scaledBytes)
public section

variable {a : Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The rows' elements, one by one. -/
theorem elems_rows {d : DataMem} {p : BitVec 64} {sl : Array EW} {rows : Array (Array EW)}
    (hsz : rows.size = 64) (hrow : ∀ r < 64, (rows.getD r #[]).size = 64)
    (h : NativeRustcVm.EWsAt d p (rowsFlat rows)) : ElemsAt d p (Fr sl rows 0) 4096 := by
  have hl : (rowsFlat rows).length = 4096 := by
    rw [rowsFlat, NativeRustcVm.KeccakGkr.rowsFlat_length rows (fun r hr ↦ hrow r (by omega)),
      hsz]
  intro i hi
  have := NativeRustcVm.EWsAt.getElem h (i := i) (by omega)
  show NativeRustcVm.EWAt d _ ((rowsFlat rows).getD i 0)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact this

variable [Host] {k : Nat}

/-- Save the value, fill the first round's `Scaled` and enter the fold. -/
theorem fold_start (hp : Placed code k) (h : KeccakOpenPre a s c m0)
    (hfill : Spec (label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost)
    {s1 : TState} {sl : Array EW} {v : EW} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b4Offset))
    (hsw : Sw a c m0 s1 sl v st.data) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b6Offset) ∧
      LoopI ⟨a, s1, sl, v⟩ m0 (swOf c m0) 0 0 st'.data) st := by
  have ok := ok_of h
  have hn := ok.nums
  have hN := hn.hN
  have hlt := spN_lt m0
  let vars := varsOf v 0
  have hk : KAt m0 vars kF st.data := by
    refine KAt.of_reg hsw.body.sp fun p hp ↦ ?_
    simp only [kF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hsw.x20.trans (by simp [SC, Sym.eval, envR])
    · exact hsw.x21.trans (by simp [P, Sym.eval, envR])
  have hwf := wf_fold (vars := vars) ok hsw.body
  have hm := match_pS ok hk (by decide) hsw.sw
  refine exec_at (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  have h2208 : 2208 ≤ keccakOpenStack := by rw [stack_eq]; decide
  have hfw : (fbA m0).toNat + 2208 ≤ 2 ^ 64 := by rw [fbA_toNat (c := ⟨a, s1, sl, v⟩) hn]; omega
  have hwritten : ∀ q, Written (Env.ofMachine st.data (envR m0) vars) (after b4 (pS kF)) q →
      InRange (fbA m0) 32 q := fun _ hq ↦
    KeccakGkr.Written.inRange_le (r := 0) rfl hfw (by decide) (by decide +kernel) hq
  have frame_miss {q : BitVec 64} (hq : InRange (fbA m0) 32 q) :
      q.toNat < spN m0 ∧ spN m0 - 2208 ≤ q.toNat := by
    have hfb := fb_toNat (m0 := m0) (by omega)
    rw [inRange_nat (by rw [hfb]; omega), hfb] at hq
    omega
  have hb1 : Body m0 st1.data :=
    hsw.body.write_local (lo := 2112) h.1 h2208 slots_le (by decide) ok.wsOff hm hm1 hwf rfl
      all_slots (by decide) fun q hq ↦ .inr (by
        show InRange (fbA m0) 2112 q
        have hi := hwritten q hq
        unfold InRange at hi ⊢
        omega)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (fbA m0) 32) :=
    fun q hq ↦ hm1.sameOutside hwf q fun hq' ↦ hq (hwritten q hq')
  have hev0 := ewsAt_getD hsw.slot (i := 0) (by rw [hsw.sl_size]; decide)
  obtain ⟨l0, l1⟩ := KeccakGkr.load_ew (env := Env.ofMachine st.data (envR m0) vars)
    (r := 1) (o := 0) hev0
  have e0 : st1.data.regs.X0.toBitVec = scA m0 := (hm1.regs .X0 _ rfl).trans
    (by simp [Sym.eval, envR])
  have e1 : st1.data.regs.X1 = (sl.getD 0 0).c0 := UInt64.toBitVec_inj.mp ((hm1.regs .X1 _ rfl).trans l0)
  have e2 : st1.data.regs.X2 = (sl.getD 0 0).c1 := UInt64.toBitVec_inj.mp ((hm1.regs .X2 _ rfl).trans l1)
  have hw0 := Sumcheck.Match.wordAt_write hm1 (r := 0) (b := fbA m0) (sz := 2208) (o := 8)
    (v := .reg .X29) rfl (by decide) (by decide +kernel)
  have hw1 := Sumcheck.Match.wordAt_write hm1 (r := 0) (b := fbA m0) (sz := 2208) (o := 16)
    (v := .reg .X22) rfl (by decide) (by decide +kernel)
  have hwo := Sumcheck.Match.wordAt_write hm1 (r := 0) (b := fbA m0) (sz := 2208) (o := 24)
    (v := .reg .X19) rfl (by decide) (by decide +kernel)
  rw [show (Sym.reg .X29).eval _ = st.data.regs.X29.toBitVec from rfl,
    hsw.x29, UInt64.ofBitVec_toBitVec] at hw0
  rw [show (Sym.reg .X22).eval _ = st.data.regs.X22.toBitVec from rfl,
    hsw.x22, UInt64.ofBitVec_toBitVec] at hw1
  rw [show (Sym.reg .X19).eval _ = st.data.regs.X19.toBitVec from rfl,
    hsw.x19, UInt64.ofBitVec_toBitVec] at hwo
  have := hn.sW; have := hn.sS; have := hn.rW; have := hn.rS
  let cx : Cx := ⟨a, s1, sl, v⟩
  have hm1' : Mid cx m0 st1.data := by
    refine ⟨hb1, hw0, hw1, hwo, ?_, hsw.sl_size, ?_, ?_⟩
    · refine NativeRustcVm.BytesAt.of_sameOutside hsw.sw hs1 fun i hi hq ↦ ?_
      rw [NativeRustcVm.length_wordBytes] at hi
      unfold InRange at hq
      rw [NativeRustcVm.addr_add_add, show fbA m0 + BitVec.ofNat 64 (32 + i) - fbA m0 =
        BitVec.ofNat 64 (32 + i) by bv_omega, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)] at hq
      omega
    · refine NativeRustcVm.BytesAt.of_sameOutside hsw.slot hs1 fun i hi hq ↦ ?_
      rw [NativeRustcVm.length_ewsBytes, Array.length_toList, hsw.sl_size] at hi
      have hq' := frame_miss hq
      rw [toNat_add_ofNat' (by omega)] at hq'
      omega
    · refine ts_keep hn hsw.ts (hm1.kept hwf) hs1 fun q hq ↦ ?_
      have hq' := frame_miss hq
      exact .inl ⟨by omega, hq'.1⟩
  obtain ⟨hsz, hrow⟩ := NativeVm.Math.Keccak.slotWeights_size m0.regs.X2.toNat c
    m0.regs.X6.toNat m0.regs.X7.toNat
  have hrw1 := ElemsAt.keepN (elems_rows (sl := sl) hsz hrow hsw.rows) hs1
    (show (rwA m0).toNat + 16 * 4096 ≤ 2 ^ 64 by omega) fun q hq ↦ by
      have := frame_miss hq
      omega
  have hfs : scaledFillStack = 272 := by decide
  have hxW := hn.xW
  have hxS := hn.xS
  have eS := callee_toNat ok hb1 (n := scaledFillStack) (by rw [hfs]; decide)
  have hF : ScaledFillPre st1.data := by
    refine ⟨hb1.stackOk h.1 (by decide) (by decide), ?_, ?_⟩
    · rw [e0]
      exact ⟨Mapped.kept' ok.scM hb1.kept, hxW⟩
    · rw [e0]; unfold OffStack Apart
      rw [eS, hfs, NativeRustcVm.Field.scaledBytes_val]
      exact sep_stack hxS (by omega) (by omega)
  refine call_then hpc1 hfill hF fun st2 hpc2 hpost ↦ ?_
  obtain ⟨hscaled, hs2, hsv⟩ := hpost
  rw [e0, e1, e2] at hscaled
  rw [Changes, e0] at hs2
  have hb2 := hb1.call h.1 (n := scaledFillStack) (by decide) slots_le' ok.wsOff hs2
    (fun _ hq ↦ hq.elim (fun hq ↦ .inr ⟨_, mem_sc, hq⟩) Or.inl) hsv
  have hR : ∀ q, InRange (scA m0) scaledBytes q ∨
      InRange (stackBelow st1.data scaledFillStack) scaledFillStack q → Safe m0 q := by
    intro q hq
    rcases hq with hq | hq
    · rw [NativeRustcVm.Field.scaledBytes_val, inRange_nat hxW] at hq
      exact .inr (.inr (.inr hq))
    · rw [inRange_nat (by rw [eS]; omega), eS] at hq
      exact .inl ⟨by omega, by omega⟩
  have hmid2 := hm1'.keep hn hb2 hsv.2.2 hs2 hR
  have hrw2 := ElemsAt.keepN hrw1 hs2 (show (rwA m0).toNat + 16 * 4096 ≤ 2 ^ 64 by omega)
    fun q hq ↦ by
      have := hn.r_x; have := hn.rS
      rcases hq with hq | hq
      · rw [NativeRustcVm.Field.scaledBytes_val, inRange_nat hxW] at hq
        omega
      · rw [inRange_nat (by rw [eS]; omega), eS] at hq
        omega
  have hk1 : KAt m0 vars kF st1.data := by
    refine KAt.of_reg hb1.sp fun p hp ↦ ?_
    simp only [kF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact (hm1.regs .X20 SC rfl).trans rfl
    · exact (hm1.regs .X21 P rfl).trans rfl
  have hk2 := hk1.call (by decide) hsv
  have hpc2' : st2.pc = Host.addrOf (k + NativeRustcVmArm.Vm.KeccakOpen.b5Offset) :=
    hpc2.trans (by rw [Nat.add_assoc, b4_next])
  refine (zeroBlock hp ok (ks' := kS1) (by decide) rfl b5_in_code (List.cons_ne_nil _ _)
    run_b5 rfl (by decide) hpc2' hmid2 hk2).mono fun st3 ⟨hpc3, hmid3, hk3, hd3⟩ ↦ ?_
  refine ⟨hpc3.trans (by rw [Nat.add_assoc, b5_next]), hmid3, kO_zero hk3, ?_, hd3.symm ▸ hscaled⟩
  rw [hd3, F_zero]
  exact hrw2

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen
