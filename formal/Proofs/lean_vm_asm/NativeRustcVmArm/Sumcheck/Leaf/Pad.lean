module

public import NativeRustcVmArm.Sumcheck.Leaf.Call
public import NativeRustcVmArm.Sumcheck.RowsLeaf.Base

/-! Pad the last rate block, call the permutation and return the digest. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript NativeRustcVm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings NativeVm.Model LeanVM.Semantics
open NativeRustcVmArm.Sumcheck.RowsLeaf (add64)
open NativeRustcVm.Keccak
open Native.Keccak.Proof

@[expose] public section

abbrev width (r : RowsW) := r.zeros + r.row

def word (r : RowsW) (k i : Nat) : UInt64 := if i < width r then r.leafWord k i else 0

/-- The state after absorbing the 17 words of the last block, but before its padding. -/
def beforePad (r : RowsW) (k : Nat) : Nat → UInt64 :=
  Keccak.lane (xorRate (wordBlocks (word r k) (width r / 17))
    fun i ↦ word r k (17 * (width r / 17) + i))

end

public section

variable {m : MachineData}

theorem frameWF (h : StackOk m keccak256WordsLeafStack) {d : MachineData} (hb : Body m d) :
    (frameEnv m d 352 []).WF :=
  Env.wf_of ⟨⟨frame_map h hb.frame.kept, frame_nw h⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem frameMatch [Labels] (h : StackOk m keccak256WordsLeafStack) {d : MachineData} (hb : Body m d) :
    Match (frameEnv m d 352 []) frameS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_al h, trivial⟩
    (hb.frame.sp.trans (eval_ptr00 (F := 352) _ rfl).symm) trivial trivial trivial trivial

private theorem indexMask : ∀ n < 65,
    let x := BitVec.ofNat 64 (8 * n)
    let r := BinOp.apply .sub .W64 x (BinOp.apply .mul .W64
      (UnOp.apply (.ubfm 7 63) .W64 (BinOp.apply .umulh .W64 x 17361641481138401521)) 136)
    BinOp.apply .and .W64 r 248 = BitVec.ofNat 64 (8 * (n % 17)) ∧
      BinOp.apply .lslv .W64 1 (UnOp.apply (.ubfm 61 2) .W64 r) = 1#64 := by
  native_decide

private theorem rate_rem (w : Nat) : (8 * w) % 136 / 8 = w % 17 := by omega

private theorem padLane_of_words (w i : Nat) :
    padLane (8 * w) i = (if i = w % 17 then 1 else 0) ^^^ (if i = 16 then 0x8000000000000000 else 0) := by
  simp only [padLane, rate_rem, show 8 * ((8 * w) % 136 % 8) = 0 by omega]
  rfl

/-- Writing one lane changes only that lane in the state invariant. -/
theorem LanesAt.set {d d' : MachineData} {f : Nat → UInt64} {j : Nat} {v : UInt64}
    (h : LanesAt d.dmem m f) (hj : j < 25)
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem (NativeRustcVm.InRange (off (lb m) (8 * j)) 8))
    (hv : NativeRustcVm.WordAt d'.dmem (off (lb m) (8 * j)) v) :
    LanesAt d'.dmem m (fun i ↦ if i = j then v else f i) := by
  intro i hi
  by_cases hji : i = j
  · subst i; simpa only [↓reduceIte] using hv
  · simp only [hji, ↓reduceIte]
    refine NativeRustcVm.BytesAt.of_sameOutside (h i hi) hs fun t ht hq ↦ ?_
    rw [length_wordBytes] at ht
    rw [off_add, inRange_off_iff (by omega) (by omega)] at hq
    omega

/-- A symbolic 64-bit XOR is a word-wise XOR. -/
theorem word_bitvec (x y : UInt64) :
    UInt64.ofBitVec (BinOp.apply .eor .W64 x.toBitVec y.toBitVec) = x ^^^ y := by
  rw [← UInt64.toBitVec_inj]
  simp [BinOp.apply]

/-- An unshifted full-width address register is its original value. -/
theorem memExt0 (x : BitVec 64) :
    UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, BitVec.apply_mem_extend, BitVec.unsigned]

private theorem paddedState (r : RowsW) (k : Nat) :
    let j := width r % 17
    let f := beforePad r k
    let g := fun i ↦ if i = j then f j ^^^ 1 else f i
    keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ if i.val = 16 then g 16 ^^^ 0x8000000000000000 else g i) =
      finalState (word r k) (8 * width r) := by
  let j := width r % 17
  let f := beforePad r k
  let g := fun i ↦ if i = j then f j ^^^ 1 else f i
  change keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ if i.val = 16 then
    g 16 ^^^ 0x8000000000000000 else g i) = finalState (word r k) (8 * width r)
  have hdiv : 8 * width r / 136 = width r / 17 := by omega
  rw [finalState, hdiv]
  apply congrArg keccakF1600
  apply Vector.ext
  intro i hi
  have elem (A : KeccakState) : A[i] = Keccak.lane A i := by
    simp [Keccak.lane, Array.getD_eq_getD_getElem?, hi]
  rw [Vector.getElem_ofFn, elem, lane_xorRate _ _ hi, padLane_of_words]
  change (if i = 16 then g 16 ^^^ 0x8000000000000000 else g i) =
    (if i < 17 then Keccak.lane (wordBlocks (word r k) (width r / 17)) i ^^^
      (word r k (17 * (width r / 17) + i) ^^^
        ((if i = j then 1 else 0) ^^^ (if i = 16 then 0x8000000000000000 else 0)))
     else Keccak.lane (wordBlocks (word r k) (width r / 17)) i)
  have hf (i : Nat) (hi : i < 25) : f i =
      if i < 17 then Keccak.lane (wordBlocks (word r k) (width r / 17)) i ^^^
        word r k (17 * (width r / 17) + i)
      else Keccak.lane (wordBlocks (word r k) (width r / 17)) i :=
    lane_xorRate _ _ hi
  have hj : j < 17 := Nat.mod_lt _ (by native_decide)
  by_cases h16 : i = 16
  · subst i
    have hlt : 16 < 17 := by native_decide
    by_cases hJ : 16 = j
    · have hJ' : j = 16 := hJ.symm
      simp only [↓reduceIte, g, hJ', hf 16 (by native_decide), hlt, UInt64.xor_assoc]
    · simp only [↓reduceIte, g, hJ, hf 16 (by native_decide), hlt, UInt64.zero_xor, UInt64.xor_assoc]
  · by_cases hJ : i = j
    · subst i
      simp only [g, h16, ↓reduceIte, hf j (by omega), hj, UInt64.xor_zero, UInt64.xor_assoc]
    · simp only [g, h16, hJ, ↓reduceIte, hf _ hi, UInt64.xor_zero]

variable [Host] {c : Nat} {a : NativeRustcVm.Region} {q : BitVec 64} {rows : RowsW}

/-- The final padding changes the first byte after the words and the last byte of the rate. -/
theorem padFinish (hp : Placed code c) (h : Keccak256WordsLeafPre a q rows m)
    (hkf : Spec (Labels.label NativeRustcVmArm.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    {st : MachineState} (hpc : st.pc = Host.addrOf (c + b154Offset)) (hb : Body m st.data)
    (h20 : st.data.regs.X20.toBitVec = out m) (h29 : st.data.regs.X29.toBitVec = BitVec.ofNat 64 (8 * width rows))
    (hL : LanesAt st.data.dmem m (beforePad rows m.regs.X4.toNat)) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = retOf m ∧ Keccak256WordsLeafPost rows m s.data) st := by
  let j := width rows % 17
  let f := beforePad rows m.regs.X4.toNat
  have hj : j < 17 := Nat.mod_lt _ (by native_decide)
  have hW : width rows ≤ 64 := h.2.2.1.width_le
  have hfnw : (fb m).toNat + 352 ≤ 2 ^ 64 := frame_nw h.1
  have hLb : (lb m).toNat = (fb m).toNat + 56 := toNat_off (by omega)
  have hLn : (lb m).toNat + 200 ≤ 2 ^ 64 := by omega
  have hFn := frameWF h.1 hb
  have hm := frameMatch h.1 hb
  have hin := b154_in_code.trans hp.1 (by simp [b154])
  have hsplit : b154 = padInit ++ padOne ++ padCall := by native_decide
  rw [hsplit] at hin
  obtain ⟨hin01, hin2⟩ := List.IsInfixAt.append hin
  obtain ⟨hin0, hin1⟩ := List.IsInfixAt.append hin01
  refine exec_at hin0 exit_padInit hFn hpc hm fun st1 hm1 hp1 ↦ ?_
  obtain ⟨hok, hmem, h0, h8, h9, h11, h20s⟩ := ok_padInit
  have hb1 := hb.frameStep h.1 hFn hm1 hok (fun w hw ↦ by rw [hmem] at hw; cases hw)
  have hd1 := hm1.dmem_eq hFn hmem
  have hov := indexMask (width rows) (by omega)
  have hout1 : st1.data.regs.X0.toBitVec = lb m := hm1.regs .X0 _ h0
  have hx11 : st1.data.regs.X11.toBitVec = lb m := hm1.regs .X11 _ h11
  have hx8 : st1.data.regs.X8.toBitVec = BitVec.ofNat 64 (8 * j) := by
    have he : st1.data.regs.X8.toBitVec = _ := hm1.regs .X8 _ h8
    rw [he]
    simp only [padOffset, padRem, Sym.eval, Env.ofMachine_regs,
      show (st.data.regs.getXReg .X29).toBitVec = _ from h29]
    exact hov.1
  have hx9 : st1.data.regs.X9.toBitVec = 1#64 := by
    have he : st1.data.regs.X9.toBitVec = _ := hm1.regs .X9 _ h9
    rw [he]
    simp only [padMask, padRem, Sym.eval, Env.ofMachine_regs,
      show (st.data.regs.getXReg .X29).toBitVec = _ from h29]
    exact hov.2
  have houtR : st1.data.regs.X20.toBitVec = out m := (hm1.regs .X20 _ h20s).trans h20
  let l := off (lb m) (8 * j)
  have hlN : l.toNat = (lb m).toNat + 8 * j := toNat_off (by omega)
  let e1 := Env.ofMachine st1.data [(l, 8)]
  have hf1 : e1.WF := Env.wf_of ⟨⟨by
    rw [show l = off (fb m) (56 + 8 * j) from off_off _ _ _]
    exact mapped_off (frame_map h.1 hb1.frame.kept) (by omega), by
      show l.toNat + 8 ≤ 2 ^ 64
      omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hAddr : padAddr.eval e1 = l + BitVec.ofInt 64 0 := by
    change BinOp.apply .add .W64 st1.data.regs.X11.toBitVec
      (UnOp.apply (.memExtend ⟨.UXTX, .E0⟩) .W64 st1.data.regs.X8.toBitVec) = _
    rw [hx11, hx8, memExt0, add64, ofInt_zero64, BitVec.add_zero]
  have hm1a : Match e1 oneS st1.data :=
    match_ofMachine ⟨rfl, nofun, trivial⟩ rfl trivial trivial trivial ⟨hAddr, trivial⟩
  simp only [PcOk] at hp1
  refine exec_at hin1 exit_padOne hf1 hp1 hm1a fun st2 hm2 hp2 ↦ ?_
  obtain ⟨hk1, hw1, hW1, h01, h201⟩ := ok_padOne
  have hsv := Match.saved hm1a hm2 hf1 rfl hk1
  have hs1 := sameOutside_region hf1 hm2 (r := 0) rfl fun w hw ↦
    ⟨(hW1 w hw).1, Nat.zero_le _, (hW1 w hw).2⟩
  have hlFrame : l = off (fb m) (56 + 8 * j) := off_off _ _ _
  have hb2 : Body m st2.data :=
    ⟨hb1.frame.call_slots hsv hs1 (by
      rw [hlFrame]
      exact not_slot_out hfnw (by omega) slots_le fun p hp ↦ Or.inl (by
        have := slots_hi p hp; omega)), fun p hp ↦
      (hs1 p fun hq ↦ hp (stk_frame h.1 (inRange_of_off hfnw (by omega) (hlFrame ▸ hq)))).trans
      (hb1.same p hp)⟩
  have hv1 : NativeRustcVm.WordAt st2.data.dmem l (f j ^^^ 1) := by
    have hw := wordAt_write hm2 (r := 0) (o := 0) (show e1.regions[0]? = some (l, 8) from rfl)
      (by native_decide) hw1
    have hl : (Sym.load 0 0 8).eval e1 = (f j).toBitVec := by
      apply load_ofMachine (m := st1.data) (rs := [(l, 8)]) rfl
      rw [off_zero, hd1]
      exact hL j (by omega)
    have he : oneValue.eval e1 = BinOp.apply .eor .W64 (f j).toBitVec (1 : UInt64).toBitVec := by
      change BinOp.apply .eor .W64 ((Sym.load 0 0 8).eval e1) st1.data.regs.X9.toBitVec = _
      rw [hl, hx9]
      rfl
    rw [off_zero, he, word_bitvec] at hw
    exact hw
  let g : Nat → UInt64 := fun i ↦ if i = j then f j ^^^ 1 else f i
  have hL2 : LanesAt st2.data.dmem m g :=
    LanesAt.set (by rw [hd1]; exact hL) (by omega) hs1 hv1
  have h02 : st2.data.regs.X0.toBitVec = lb m := (hm2.regs .X0 _ h01).trans hout1
  have h202 : st2.data.regs.X20.toBitVec = out m := (hm2.regs .X20 _ h201).trans houtR
  have hf2 := frameWF h.1 hb2
  have hm2a := frameMatch h.1 hb2
  simp only [PcOk] at hp2
  have hp2' : st2.pc = Host.addrOf (c + b154Offset + (padInit ++ padOne).length) := by
    simpa only [List.length_append, Nat.add_assoc] using hp2
  refine exec_at hin2 exit_padCall hf2 hp2' hm2a fun st3 hm3 hp3 ↦ ?_
  obtain ⟨hok2, hw2, hW2, h03, h203⟩ := ok_padCall
  have hb3 := hb2.frameStep h.1 hf2 hm3 hok2 fun w hw ↦ ⟨(hW2 w hw).1, by have := (hW2 w hw).2.2; omega⟩
  have hR : off (fb m) 184 = off (lb m) (8 * 16) := by rw [off_off]
  have hs2 := sameOutside_touch hf2 hm3 (r := 0)
    (show (frameEnv m st2.data 352 []).regions[0]? = some (fb m, 352) from rfl) (by native_decide) hW2
  have hkeep : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (NativeRustcVm.InRange (off (lb m) (8 * 16)) 8) := by
    intro p hp'
    apply hs2 p
    rintro (⟨o, ho, ⟨hlo, hhi⟩, rfl⟩ | he)
    · apply hp'
      rw [← hR, inRange_off_iff (by omega) (by decide : 184 + 8 ≤ 2 ^ 64)]
      omega
    · exact he
  have hw3 : NativeRustcVm.WordAt st3.data.dmem (off (lb m) (8 * 16)) (g 16 ^^^ 0x8000000000000000) := by
    have he : (Sym.load 0 184 8).eval (frameEnv m st2.data 352 []) = (g 16).toBitVec :=
      load_ofMachine (o := 184) rfl (hR ▸ hL2 16 (by native_decide))
    have hv : highValue.eval (frameEnv m st2.data 352 []) = BinOp.apply .eor .W64
        (g 16).toBitVec (0x8000000000000000 : UInt64).toBitVec := by
      change BinOp.apply .eor .W64 ((Sym.load 0 184 8).eval _) _ = _
      rw [he]
      rfl
    have hw := wordAt_write hm3 (r := 0) (o := 184)
      (show (frameEnv m st2.data 352 []).regions[0]? = some (fb m, 352) from rfl) (by native_decide) hw2
    rw [hv, word_bitvec, hR] at hw
    exact hw
  have hL3 := LanesAt.set hL2 (show 16 < 25 by native_decide) hkeep hw3
  refine callKf h.1 h.2.1 hkf hp3 hb3 ((hm3.regs .X0 _ h03).trans h02) hL3
    fun st4 hp4 hb4 hL4 hs4 _ ↦ ?_
  have hp4' : st4.pc = Host.addrOf (c + b155Offset) := by
    rw [hp4]
    congr 1
  have hr20 : st4.data.regs.X20.toBitVec = out m :=
    (congrArg UInt64.toBitVec (hs4.1 .X20 rfl)).trans ((hm3.regs .X20 _ h203).trans h202)
  have hL4' : LanesAt st4.data.dmem m
      (Keccak.lane (finalState (word rows m.regs.X4.toNat) (8 * width rows))) := by
    change LanesAt st4.data.dmem m (Keccak.lane
      (keccakF1600 (Vector.ofFn fun i : Fin 25 ↦ if i.val = 16 then g 16 ^^^ 0x8000000000000000 else g i))) at hL4
    exact paddedState rows m.regs.X4.toNat ▸ hL4
  refine finish hp h hp4' hb4 hr20 hL4' ?_
  rw [hashWords_leafAt, keccak256Words_toList]
  rfl

end
end NativeRustcVmArm.Sumcheck.Leaf
