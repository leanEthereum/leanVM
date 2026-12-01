module

public import X86.Pilot.NewCall0SKit9
public import X86.Pilot.HashTh

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's `th` call

`th_callS`: a call of `lean_sphincs::hash::th` from the frame (RSP at `R m + 8`, the bytes `st`'s but the stack's), the
seed the tuple's, the address 32 bytes in the frame, the message anywhere apart from the call's stack: back at the
return with `SH`, the output 16 bytes in the frame `thB` of seed, address and message, the callee-saved registers and
the frame outside the output and the call's stack.
-/

namespace X86.Pilot.NewCall0SKit12

open X86 X86.Sym X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit
  X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SBytes
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The seed through stack writes**: the tuple's first 16 bytes as at the entry. -/
theorem seed_stk (hpre : Pre m) (hP : PS m) {st : MachineState} (hB : SB m i d0 st) {d : DataMem}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d Y) (hY : ∀ q, Y q → StkY m q) :
    bytesOf d (sT m i) 16 = seedB m.dmem (sT m i) := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨-, tN, tZ, -, -⟩ := hP.tM i hB.rng.1 hB.rng.2
  unfold Apart at tZ
  unfold seedB
  refine List.map_congr_left fun j hj => ?_
  have hj' := List.mem_range.mp hj
  have ht : (sT m i + BitVec.ofNat 64 j).toNat = (sT m i).toNat + j := toNat_add_ofNat _ _ (by omega)
  have e := tuple_get hpre hP hB (j := j) (by omega)
  rw [hf _ fun hy => ?_, e]
  obtain ⟨y1, y2, -, -⟩ := hY _ hy
  have := hpre.kNw
  unfold NoWrap at this
  rw [ht] at y1 y2
  omega

/-- **A call of `th`** from the frame. -/
theorem th_callS {k p' : Nat} {env : Env} (hpre : Pre m) (hP : PS m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {oo oa : Nat} (hoo : 120 ≤ oo) (hoo' : oo + 16 ≤ 3376)
    (hxo : ∀ o' ∈ xbO, 16 + oo + 16 ≤ o' ∨ o' + 8 ≤ 16 + oo) (hoa : oa + 32 < 3376)
    {ms : BitVec 64} {n : Nat} (hmM : Mapped st1.data.dmem ms n) (hmL : ms.toNat + n < 2 ^ 64)
    (hmF : (R m).toNat + 16 ≤ ms.toNat ∨ ms.toNat + n ≤ (R m).toNat - 1080)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 oo) (hrsi : st1.data.regs.get64 .rsi = sT m i)
    (hrdx : st1.data.regs.get64 .rdx = SP m + BitVec.ofNat 64 oa) (hrcx : st1.data.regs.get64 .rcx = ms)
    (hr8 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 n)
    (hth : Spec (Labels.label X86.Code.F.Hash_th_f887c0e6.sym) HashTh.Pre HashTh.Post)
    (hpc1 : Stop.Ok env k st1 (.call X86.Code.F.Hash_th_f887c0e6.sym p')) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → SH m i d0 hs st2 →
      bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 oo) 16 =
        thB (seedB m.dmem (sT m i) ++ bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 oa) 32 ++
          bytesOf st1.data.dmem ms n) →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + oo ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + oo + 16 ∨ (R m).toNat - 1080 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hO : (SP m + BitVec.ofNat 64 oo).toNat = (R m).toNat + 16 + oo := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hA : (SP m + BitVec.ofNat 64 oa).toNat = (R m).toNat + 16 + oa := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hF : (HashTh.F st1.data).toNat = (R m).toNat - 1080 := by
    unfold HashTh.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hF' : HashTh.F st1.data = R m - BitVec.ofNat 64 1080 := by
    apply BitVec.eq_of_toNat_eq
    rw [hF, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  obtain ⟨tM, tN, tZ, -, -⟩ := hP.tM i hsh.sb.rng.1 hsh.sb.rng.2
  unfold Apart at tZ
  have hout : HashTh.outOf st1.data = SP m + BitVec.ofNat 64 oo := hrdi
  have hpk : HashTh.pkOf st1.data = sT m i := hrsi
  have had : HashTh.adOf st1.data = SP m + BitVec.ofNat 64 oa := hrdx
  have hms : HashTh.msOf st1.data = ms := hrcx
  have hml : HashTh.mlOf st1.data = n := by
    unfold HashTh.mlOf
    rw [hr8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show n < 2 ^ 64; omega)]
  have hrc : BytesAt st1.data.dmem (tbl rcL) rcBytes := fun j hj => by
    have hj' : j < 192 := by rw [rcBytes_length] at hj; exact hj
    have hnw := hP.rcNw
    unfold NoWrap at hnw
    rw [hf1 _ fun hy => ?_]
    · exact rc_at hP hsh.sb j hj
    obtain ⟨y1, y2, -, -⟩ := hY1 _ hy
    obtain ⟨ds, b, hf, hs⟩ := find_size' rcImg
    refine hP.imgK (tbl rcL + BitVec.ofNat 64 j) ⟨rcL, ds, b, hf, by rw [hs]; exact inRange_self' hj' (by decide)⟩
      ⟨(Z m, stack + KS + 8), by simp only [List.mem_cons, true_or], ?_⟩
    rw [inRange_iff g4]
    omega
  have hpre1 : HashTh.Pre st1.data := by
    refine ⟨by rw [hsp1, hR8]; omega, ?_, ?_, by rw [hsp1, hR8]; omega, hdf1.trans (hsh.sb.cf.df.trans hpre.df),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc, hP.rcNw, ?_⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hout]
      unfold NoWrap
      omega
    · rw [hout]
      unfold Apart
      omega
    · rw [hpk]
      exact fun j hj => tM.of_kept hkm j (by omega)
    · rw [hpk]
      omega
    · rw [hpk]
      unfold Apart
      omega
    · rw [had]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [had]
      omega
    · rw [had]
      unfold Apart
      omega
    · rw [hms, hml]
      exact hmM
    · rw [hms, hml]
      exact hmL
    · rw [hms, hml]
      unfold Apart
      omega
    · exact rc_apart hpre hP (by omega) (by omega) (by decide)
  refine call_leaf hpc1 hth hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hw0, hw1, hf2, hsv⟩ := hQ
  rw [hout] at hw0 hw1 hf2
  rw [hF'] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + oo ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + oo + 16 ∨ (R m).toNat - 1080 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), hO] at hq
        exact .inl hq
      · rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hq
        exact .inr (by omega)
  have hinp : HashTh.inp st1.data = seedB m.dmem (sT m i) ++ bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 oa) 32 ++
      bytesOf st1.data.dmem ms n := by
    unfold HashTh.inp
    rw [hpk, had, hms, hml, seed_stk hpre hP hsh.sb hf1 hY1]
  rw [hinp] at hw0 hw1
  refine cont st2 hpc2 (sh_stack hpre hsh (hf1.trans hfn) (fun q hq => ?_) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) hsp) (th_bytes (part_ok hpre.kMap hpre.kNw (hkm.trans hsv.2.1) (by omega) (by omega)).1
      hw0 hw1) hsv.1 hfn
  rcases hq with hq | hq | hq
  · exact hY1 q hq
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have := hxo o' ho'
    omega
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
    omega

end

end X86.Pilot.NewCall0SKit12
