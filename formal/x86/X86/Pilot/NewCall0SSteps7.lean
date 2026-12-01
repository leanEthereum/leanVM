module

public import X86.Pilot.NewCall0SSteps6
public import X86.Pilot.Finalize
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s counter and `finalize`

`s851`: the counter stored big endian at 136 (`bswap`) and 208 (`movbe`), its four bytes at 208 absorbed by the hasher
at 1216. `fin_call`: a call of `Hasher::finalize` on a hasher in the frame, its 32-byte output in the frame `k32` of
the hasher's input. `s858`: `Enc`'s digest at 2240.
-/

namespace X86.Pilot.NewCall0SSteps7

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3 X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps6
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- A frame walk's writes, missing the frame's words and the hints' header and above its return slot, are `StkY`. -/
theorem stk_wy (hpre : Pre m) {lim : List (Nat × Nat × Nat)} (hl : shLim lim = true)
    (hl8 : lim.all (fun q => decide (8 ≤ q.2.1)) = true) {q : BitVec 64} (h : WY m lim q) : StkY m q := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, hr, h1, h2⟩ := h
  have e8 := of_decide_eq_true (List.all_eq_true.mp hl8 r hr)
  simp only [shLim, Bool.and_eq_true] at hl
  have ha := List.all_eq_true.mp hl.1 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at ha
  have hh := List.all_eq_true.mp hl.2 r hr
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hh
  exact ⟨by omega, by omega, by omega, fun o ho => by have := ha.2 o ho; omega⟩

/-- **A call of `Hasher::finalize`** on the hasher at `SP m + o` with the output at `SP m + od`, both in the frame,
the output apart from the hints' header and the frame's words, from a machine at the call whose bytes are `st`'s but
the stack's. -/
theorem fin_call {k p' : Nat} {env : Env} (hpre : Pre m) (hP : PS m) {st st1 : MachineState} {hs : List Strm}
    (hsh : SH m i d0 hs st) {Y1 : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y1)
    (hY1 : ∀ q, Y1 q → StkY m q) (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {o od : Nat} (ho : 120 ≤ o) (ho' : o + 360 ≤ 3392)
    (hod : 120 ≤ od) (hod' : od + 48 ≤ 3392) (hdis : o + 344 ≤ od ∨ od + 32 ≤ o)
    (hxo : ∀ o' ∈ xbO, 16 + od + 32 ≤ o' ∨ o' + 8 ≤ 16 + od)
    (hrsi : st1.data.regs.get64 .rsi = SP m + BitVec.ofNat 64 o)
    (hrdi : st1.data.regs.get64 .rdi = SP m + BitVec.ofNat 64 od) {inp : List UInt8}
    (hv : HVs st1.data.dmem (SP m + BitVec.ofNat 64 o) inp)
    (hspec : Spec (Labels.label HashTh.finL) Finalize.Pre Finalize.Post)
    (hpc1 : Stop.Ok env k st1 (.call HashTh.finL p')) {Q : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + p') → rspOf st2.data = SP m →
      SH m i d0 hs st2 → bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 od) 32 = k32 inp →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
        q.toNat < (R m).toNat + 16 + od + 32 ∨ (R m).toNat - 648 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) →
      Eventually (stepX) Q st2) :
    Eventually (stepX) Q st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hS : (SP m + BitVec.ofNat 64 o).toNat = (R m).toNat + 16 + o := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hD : (SP m + BitVec.ofNat 64 od).toNat = (R m).toNat + 16 + od := by
    rw [sp_r, r_off hpre (by omega)]
    omega
  have hF : (Finalize.F st1.data).toNat = (R m).toNat - 648 := by
    unfold Finalize.F
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hF' : Finalize.F st1.data = R m - BitVec.ofNat 64 648 := by
    apply BitVec.eq_of_toNat_eq
    rw [hF, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hkm : Kept m.dmem st1.data.dmem := hsh.sb.cf.kept.trans hk1
  have hself : Finalize.selfOf st1.data = SP m + BitVec.ofNat 64 o := hrsi
  have hout : Finalize.outOf st1.data = SP m + BitVec.ofNat 64 od := hrdi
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
  have hn136 : Finalize.nOf st1.data < 136 := by
    unfold Finalize.nOf
    rw [hself, hv.blen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.len; omega)]
    exact hv.len
  have hpre1 : Finalize.Pre st1.data := by
    refine ⟨hn136, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hdf1.trans (hsh.sb.cf.df.trans hpre.df), ?_, ?_, ?_, hrc,
      hP.rcNw, ?_⟩
    · rw [hself]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hself]
      unfold NoWrap
      omega
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · rw [hout]
      unfold NoWrap
      omega
    · rw [hsp1, hR8]
      omega
    · exact (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1
    · unfold NoWrap
      omega
    · rw [hsp1, hR8]
      omega
    · rw [hself, hout]
      unfold Apart
      omega
    · rw [hself]
      unfold Apart
      omega
    · rw [hout]
      unfold Apart
      omega
    · exact rc_apart hpre hP (by omega) (by omega) (by decide)
  refine call_leaf hpc1 hspec hpre1 fun st2 hpc2 hsp2 hQ => ?_
  have hw := finalize_val (S := (updM zeroState [] inp).1) (bs := (updM zeroState [] inp).2)
    (by rw [hself]; exact hv) hQ
  obtain ⟨-, hf2, hsv⟩ := hQ
  rw [hout] at hw
  rw [hout, hF'] at hf2
  have hsp : rspOf st2.data = SP m := by
    rw [hsp2, hsp1, BitVec.add_assoc]
    rfl
  have hfn : SameOutside st1.data.dmem st2.data.dmem (fun q => (R m).toNat + 16 + od ≤ q.toNat ∧
      q.toNat < (R m).toNat + 16 + od + 32 ∨ (R m).toNat - 648 ≤ q.toNat ∧ q.toNat < (R m).toNat + 8) :=
    hf2.mono fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by omega), hD] at hq
        exact .inl hq
      · rw [inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hq
        exact .inr (by omega)
  refine cont st2 hpc2 hsp (sh_stack hpre hsh (hf1.trans hfn) (fun q hq => ?_) (hk1.trans hsv.2.1)
    (hsv.2.2.trans hdf1) hsp) (k32_bytes (part_ok hpre.kMap hpre.kNw (hkm.trans hsv.2.1) (by omega) (by omega)).1 hw)
    hsv.1 hfn
  rcases hq with hq | hq | hq
  · exact hY1 q hq
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have := hxo o' ho'
    omega
  · refine ⟨by omega, by omega, by omega, fun o' ho' => ?_⟩
    have : 832 ≤ o' := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
    omega

end

end X86.Pilot.NewCall0SSteps7
