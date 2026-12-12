module

public import NativeRustcArm.WotsLeaf.Frame
public import NativeRustcArm.WotsLeaf.SumEval
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.Places

/-!
# The digit sum

`b1` computes the 36 digits' sum and spills the nibbles; it compares the sum with 340. On a
mismatch the function writes the tag `0` (`b32`); otherwise `b2` stores the digits at `F + 148`,
copies the key's layer, tree and leaf to `F + 124`, `F + 112` and `F + 108` and goes on to the
chains' loop at `b4` (`enc_sum`). `Ready`: what the chains start from.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The environment's regions of `b1` and `b2`: the frame and the key. -/
def regsK (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 2032), (keyA m0, 24)]

/-- At the start of the chains' loop (`b4`, chain 0). -/
structure Ready (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x10 : (m.regs.getXReg .X10).toBitVec = frA m0 + BitVec.ofNat 64 148
  x12 : (m.regs.getXReg .X12).toBitVec = BitVec.ofNat 64 0
  x13 : (m.regs.getXReg .X13).toBitVec = BitVec.ofNat 64 18
  x21 : (m.regs.getXReg .X21).toBitVec = BitVec.ofNat 64 136
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 384
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 832
  x27 : (m.regs.getXReg .X27).toBitVec = frA m0 + BitVec.ofNat 64 184
  x28 : (m.regs.getXReg .X28).toBitVec = frA m0 + BitVec.ofNat 64 1568
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 1936
  c80 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 80) (wordB (outA m0))
  c88 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 88) (wordB (sigA m0))
  c128 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 128) (wordB (keyA m0))
  c136 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 136) (wordB (seedA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c20 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 20) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c8 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 8) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  c124 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 124) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c112 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 112) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c108 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 108) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 148) (digOf m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

/-- The frame's bytes `b1` and `b2` write. -/
def Spill (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frA m0 + BitVec.ofNat 64 24) 56 p ∨ InRange (frA m0 + BitVec.ofNat 64 96) 32 p ∨
    InRange (frA m0 + BitVec.ofNat 64 148) 36 p

end

public section

variable [Labels]

omit [Labels] in
theorem baseK0 (m m0 : MachineData) : (Env.ofMachine m (regsK m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl
omit [Labels] in
theorem baseK1 (m m0 : MachineData) : (Env.ofMachine m (regsK m0)).base 1 = keyA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfK {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsK m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hmap := mapped_frame0 hpre
  have hkm : Mapped m0.dmem m0.regs.X2.toBitVec 24 := hpre.2.2.2.2.2.2.1
  have hkn : NoWrap m0.regs.X2.toBitVec 24 := hpre.2.2.2.2.2.2.2.1
  have hks := g.ks
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (hmap i hi), ?_⟩, ⟨fun i hi ↦ hk _ (hkm i hi), hkn⟩, trivial⟩ ?_
  · show (frA m0).toNat + 2032 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsK, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    dsimp only [keyA]
    omega

/-- A block's writes in the spill ranges of the frame stay in them. -/
theorem writtenK {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, okW w = true) {a : BitVec 64}
    (h : Written (Env.ofMachine m (regsK m0)) S a) : Spill m0 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  have hok := hS w hw
  simp only [okW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hr, ho1⟩, ho2⟩, ho3⟩ := hok
  rw [hr] at hb
  have hb' : (regsK m0)[0]? = some (frA m0, 2032) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rcases ho3 with (ho3 | ⟨ho3, ho4⟩) | ho3
  · left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right; right
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

omit [Labels] in
/-- **Bytes kept** outside the spill ranges. -/
theorem keep_spill {d d' : DataMem} {m0 : MachineData} {c : Nat} {bs : List UInt8}
    (hF : (frA m0).toNat + 2032 ≤ 2 ^ 64) (hcl : c + bs.length ≤ 2032)
    (hd : c + bs.length ≤ 24 ∨ (80 ≤ c ∧ c + bs.length ≤ 96) ∨ (128 ≤ c ∧ c + bs.length ≤ 148) ∨
      184 ≤ c)
    (hs : SameOutside d d' (Spill m0)) (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) :
    BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  intro i hi
  have hi' : c + i < 2032 := by omega
  have e : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e, hs]
  · rw [← e]; exact h i hi
  · rintro (hr | hr | hr)
    · rw [inRange_add_iff (by omega) (by omega) (by omega)] at hr
      omega
    · rw [inRange_add_iff (by omega) (by omega) (by omega)] at hr
      omega
    · rw [inRange_add_iff (by omega) (by omega) (by omega)] at hr
      omega

omit [Labels] in
/-- The spill ranges are among the bytes the body changes. -/
theorem chg_spill {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : Spill m0 p) : ChgW m0 p := by
  rcases h with h | h | h
  · exact chg_sub g (by omega) h
  · exact chg_sub g (by omega) h
  · exact chg_sub g (by omega) h

omit [Labels] in
theorem byteOf_ofNat_small (x : Nat) (h : x < 256) : byteOf (BitVec.ofNat 64 x) 0 = UInt8.ofNat x := by
  unfold byteOf
  have : x % 18446744073709551616 = x := Nat.mod_eq_of_lt (by omega)
  simp [BitVec.toNat_ofNat, this]

omit [Labels] in
theorem nib_u8 : ∀ n < 256,
    ((UInt8.ofNat n >>> (4 : Nat).toUInt8) &&& 15 = UInt8.ofNat (n / 16)) ∧
    ((UInt8.ofNat n >>> (0 : Nat).toUInt8) &&& 15 = UInt8.ofNat (n % 16)) := by
  decide +kernel

omit [Labels] in
/-- **A digit** is the nibble of the digest byte it is. -/
theorem digOf_getElem {m0 m : MachineData} (hd : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 184) (encOf m0))
    {i : Nat} (hi : i < 36) (h : i < (digOf m0).length) :
    (digOf m0)[i] = UInt8.ofNat (nibVal (Env.ofMachine m (regsK m0)) (0, 184 + i / 2, i % 2 == 0)) := by
  have hlen : (encOf m0).length = 32 := length_hashBytes _
  have hb : envByte (Env.ofMachine m (regsK m0)) 0 (184 + i / 2) = (encOf m0).getD (i / 2) 0 := by
    have := hd (i / 2) (by omega)
    rw [addr_add_add] at this
    unfold envByte
    rw [show (Env.ofMachine m (regsK m0)).mem0 = m.dmem from rfl, baseK0, this,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  have e2 : UInt8.ofNat ((encOf m0).getD (i / 2) 0).toNat = (encOf m0).getD (i / 2) 0 := by
    simp
  have hn := nib_u8 ((encOf m0).getD (i / 2) 0).toNat ((encOf m0).getD (i / 2) 0).toNat_lt
  rw [e2] at hn
  unfold nibVal
  rw [hb]
  simp only [digOf, Sphincs.digits, List.getElem_map, List.getElem_range]
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Nat.mul_zero, Nat.sub_zero]
    exact hn.1
  · simp only [h1, show ¬ ((1 : Nat) == 0) = true by decide, Nat.mul_one, Nat.sub_self]
    exact hn.2

end

public section

variable [Host] {k : Nat}

omit [Host] in
theorem slot_ge : ∀ q ∈ slotList, 1936 ≤ q.1 ∧ q.1 + 8 ≤ 2032 := by decide

omit [Host] in
theorem b1_ex : ∃ S E L, exec b1 s1 = some (S, .cond (.not (.cmp .eq .W64 E (.lit 340))) label_21) ∧
    sumNib E = some L ∧ L.Perm canon := by
  have h := b1_shape
  unfold b1Shape at h
  split at h
  · rename_i S e l hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · rename_i L hL
      exact ⟨S, e, L, by rw [hx, h.2], hL, of_decide_eq_true h.1⟩
    · exact absurd h.1 (by simp)
  · exact absurd h (by simp)

/-- **The digit sum.** -/
theorem enc_sum (hp : Placed code k) {m0 m : MachineData} (hpre : WotsLeafPre m0) (hH : H1 m0 m) :
    Eventually (step1 Host.exe)
      (fun st ↦
        (st.pc = Host.addrOf (k + b32Offset) ∧ Sphincs.codeword (encOf m0) = none ∧ Ep m0 st.data) ∨
        (st.pc = Host.addrOf (k + b4Offset) ∧ Sphincs.codeword (encOf m0) = some (digOf m0) ∧
          Ready m0 st.data))
      ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hk : Kept m0.dmem m.dmem := hH.kept
  have hwf := wfK hpre hk
  have hD : (digOf m0).length = 36 := by simp [digOf, Sphincs.digits]
  have hm : Match (Env.ofMachine m (regsK m0)) s1 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_
      ⟨?_, ?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0
      rw [baseK0, hH.sp]; simp
    · show (m.regs.getXReg .X29).toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 1936
      rw [baseK0]; exact hH.x29
    · show (m.regs.getXReg .X27).toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 184
      rw [baseK0]; exact hH.x27
    · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 832
      rw [baseK0]; exact hH.x26
    · show (Env.ofMachine m (regsK m0)).load 0 128 8 =
        (Env.ofMachine m (regsK m0)).base 1 + BitVec.ofInt 64 0
      rw [load_wordB (baseK0 m m0) hH.c128, baseK1]; simp
  obtain ⟨S, E, L, hx, hE, hP⟩ := b1_ex
  refine exec_then (hb1 hp) hx hwf hm fun st hm1 hpc ↦ ?_
  have hdig := hH.digest
  have hsum : ((digOf m0).map UInt8.toNat).sum = (L.map (nibVal (Env.ofMachine m (regsK m0)))).sum := by
    rw [(hP.map _).sum_eq]
    congr 1
    apply List.ext_getElem (by simp [hD, canon])
    intro i h1 h2
    simp only [List.length_map, hD] at h1
    have h3 : i < 36 := h1
    simp only [List.getElem_map, canon, List.getElem_range]
    rw [digOf_getElem hdig h3 (by omega)]
    rw [UInt8.toNat_ofNat']
    have := nibVal_le (Env.ofMachine m (regsK m0)) (0, 184 + i / 2, i % 2 == 0)
    omega
  have hS64 : ((digOf m0).map UInt8.toNat).sum < 2 ^ 64 := by
    have := sum_le_of_forall ((digOf m0).map UInt8.toNat) 255 (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      have := y.toNat_lt
      omega)
    simp only [List.length_map, hD] at this
    omega
  have hv := (eval_sumNib (Env.ofMachine m (regsK m0)) E L hE).1
  rw [← hsum] at hv
  have hcode : Sphincs.codeword (encOf m0) =
      if ((digOf m0).map UInt8.toNat).sum = 340 then some (digOf m0) else none := rfl
  have hcond : SBool.eval (Env.ofMachine m (regsK m0)) (.not (.cmp .eq .W64 E (.lit 340))) =
      !decide (((digOf m0).map UInt8.toNat).sum = 340) := by
    have hbeq : (BitVec.ofNat 64 ((digOf m0).map UInt8.toNat).sum == BitVec.ofNat 64 340) =
        decide (((digOf m0).map UInt8.toNat).sum = 340) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro hh
        have := congrArg BitVec.toNat hh
        simp only [BitVec.toNat_ofNat] at this
        rw [Nat.mod_eq_of_lt hS64, Nat.mod_eq_of_lt (by decide)] at this
        exact this
      · intro hh
        rw [hh]
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64]
    rw [hv, hbeq]
  simp only [Sym.PcOk, hcond] at hpc
  have hbr : (Env.ofMachine m (regsK m0)).regions[0]? = some (frA m0, 2032) := rfl
  have hsm0 : SameOutside m0.dmem m.dmem (ChgW m0) := hH.same
  by_cases h340 : ((digOf m0).map UInt8.toNat).sum = 340
  · -- the digits add up: `b2`
    simp only [h340, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    have hx2 := run_b2
    rw [after_eq hx] at hx2
    have hS2 := after_eq run_b2
    obtain ⟨r10, r12, r13, r21, r22, r26, r27, r28, r29, rsp⟩ := b2_regs
    rw [hS2] at r10 r12 r13 r21 r22 r26 r27 r28 r29 rsp
    have hmem2 := b2_mem
    rw [hS2] at hmem2
    have hdg2 := b2_digits
    rw [hS2] at hdg2
    have hcv := b2_cells
    rw [hS2] at hcv
    obtain ⟨d1, pc1⟩ := st
    simp only at hpc
    subst hpc
    rw [show k + b1Offset + b1.length = k + b2Offset by rw [Nat.add_assoc, b1_next]]
    refine exec_then (hb2 hp) hx2 hwf hm1 fun st2 hm2 hpc2 ↦ ?_
    have hmemB : ∀ w ∈ S.mem, okW w = true := by
      have := b1_mem
      rwa [after_eq hx] at this
    have hsame2 : SameOutside m.dmem st2.data.dmem (Spill m0) :=
      fun q hq ↦ hm2.get?_mem0 hwf fun hw ↦ hq (writtenK hpre hmem2 hw)
    have hcs : ∀ c (bs : List UInt8), BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs →
        c + bs.length ≤ 2032 → (c + bs.length ≤ 24 ∨ (80 ≤ c ∧ c + bs.length ≤ 96) ∨
          (128 ≤ c ∧ c + bs.length ≤ 148) ∨ 184 ≤ c) →
        BytesAt st2.data.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h hle hd ↦
      keep_spill hFn hle hd hsame2 h
    have hkey : keyOfMem m.dmem (keyA m0) = keyOfMem m0.dmem (keyA m0) :=
      keyOfMem_congr fun i hi ↦ hsm0 _ (not_chg (a := keyA m0) (n := 24) g g.k g.ok g.ks hi)
    have hk0 : keyA m0 + BitVec.ofNat 64 0 = keyA m0 := by simp
    have ev : ∀ r o n, Sym.eval (Env.ofMachine m (regsK m0)) (.load r o n) =
        (Env.ofMachine m (regsK m0)).load r o n := fun _ _ _ ↦ rfl
    refine .done _ (Or.inr ⟨?_, ?_, ?_⟩)
    · simp only [Sym.PcOk] at hpc2
      rw [hpc2]
      exact hp.label label_3_at
    · rw [hcode]; simp [h340]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm2.sp, rsp]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0 = _
        rw [baseK0]; simp
      · rw [hm2.regs .X10 _ r10]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 148 = _
        rw [baseK0]; rfl
      · rw [hm2.regs .X12 _ r12]; rfl
      · rw [hm2.regs .X13 _ r13]; rfl
      · rw [hm2.regs .X21 _ r21]; rfl
      · rw [hm2.regs .X22 _ r22]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 384 = _
        rw [baseK0]; rfl
      · rw [hm2.regs .X26 _ r26]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 832 = _
        rw [baseK0]; rfl
      · rw [hm2.regs .X27 _ r27]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 184 = _
        rw [baseK0]; rfl
      · rw [hm2.regs .X28 _ r28]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 1568 = _
        rw [baseK0]; rfl
      · rw [hm2.regs .X29 _ r29]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 1936 = _
        rw [baseK0]; rfl
      · exact hcs 80 _ hH.c80 (by simp [wordB]) (by simp [wordB])
      · exact hcs 88 _ hH.c88 (by simp [wordB]) (by simp [wordB])
      · exact hcs 128 _ hH.c128 (by simp [wordB]) (by simp [wordB])
      · exact hcs 136 _ hH.c136 (by simp [wordB]) (by simp [wordB])
      · intro q hq
        have h1 := slot_ge q hq
        have hl8 : (wordB (m0.regs.getXReg q.2).toBitVec).length = 8 := by simp [wordB]
        exact hcs q.1 _ (hH.slots q hq) (by omega) (by omega)
      · exact hcs 20 _ hH.c20 (by simp [layerW]) (by simp [layerW])
      · exact hcs 8 _ hH.c8 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
      · exact hcs 16 _ hH.c16 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
      · have := bytesAt_write_val hm2 hbr (by decide) hcv.1
        rw [ev, env_load_eq, baseK1, hk0] at this
        have e : layerW (keyOfMem m0.dmem (keyA m0)).layer = (List.range 4).map (byteOf
            (BitVec.ofNat 64 (leNat (bytesOf m.dmem (keyA m0) 1)))) := by rw [← hkey]; rfl
        rw [e]; exact this
      · have := bytesAt_write_val hm2 hbr (by decide) hcv.2.1
        rw [show Sym.eval (Env.ofMachine m (regsK m0)) (.un .rev .W64 (.load 1 8 8)) =
          UnOp.apply .rev .W64 ((Env.ofMachine m (regsK m0)).load 1 8 8) from rfl, bytes_rev64,
          uint64_ofBitVec_load, baseK1] at this
        have e : Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree = Sphincs.be64
            (UInt64.ofNat (leNat (bytesOf m.dmem (keyA m0 + BitVec.ofNat 64 8) 8))) := by
          rw [← hkey]; rfl
        rw [e]; exact this
      · have := bytesAt_write_val hm2 hbr (by decide) hcv.2.2
        rw [show Sym.eval (Env.ofMachine m (regsK m0)) (.un .rev .W32 (.load 1 16 4)) =
          UnOp.apply .rev .W32 ((Env.ofMachine m (regsK m0)).load 1 16 4) from rfl, bytes_rev32,
          uint32_ofNat_load, baseK1] at this
        have e : Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf = Sphincs.be32
            (UInt32.ofNat (leNat (bytesOf m.dmem (keyA m0 + BitVec.ofNat 64 16) 4))) := by
          rw [← hkey]; rfl
        rw [e]; exact this
      · intro i hi
        rw [hD] at hi
        rw [addr_add_add, hm2.mem 0 (frA m0) 2032 hbr (148 + i) (by omega)]
        unfold memByte
        have hok := hdg2
        simp only [digitsOk, List.all_eq_true, List.mem_range] at hok
        have hoki := hok i (by omega)
        split at hoki
        · rename_i v hw
          rw [hw]
          simp only [beq_iff_eq] at hoki
          have hv := (eval_sumNib (Env.ofMachine m (regsK m0)) v _ hoki).1
          show some (byteOf (Sym.eval _ v) 0) = _
          rw [hv, digOf_getElem hdig (by omega) (by omega)]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          rw [byteOf_ofNat_small _ (by have := nibVal_le (Env.ofMachine m (regsK m0)) (0, 184 + i / 2, i % 2 == 0); omega)]
        · exact absurd hoki (by simp)
      · exact same_chg hsm0 hsame2 (fun p hq' ↦ chg_spill g hq')
      · exact fun q hq ↦ hm2.kept hwf q (hk q hq)
  · -- the digits do not add up: the exit
    simp only [h340, decide_false, Bool.not_false, ↓reduceIte] at hpc
    have hsp : S.sp = .ptr 0 0 := by
      have := b1_sp
      rwa [after_eq hx] at this
    have hmemB : ∀ w ∈ S.mem, okW w = true := by
      have := b1_mem
      rwa [after_eq hx] at this
    have hsame1 : SameOutside m.dmem st.data.dmem (Spill m0) :=
      fun q hq ↦ hm1.get?_mem0 hwf fun hw ↦ hq (writtenK hpre hmemB hw)
    have hcs : ∀ c (bs : List UInt8), BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs →
        c + bs.length ≤ 2032 → (c + bs.length ≤ 24 ∨ (80 ≤ c ∧ c + bs.length ≤ 96) ∨
          (128 ≤ c ∧ c + bs.length ≤ 148) ∨ 184 ≤ c) →
        BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h hle hd ↦
      keep_spill hFn hle hd hsame1 h
    refine .done _ (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hpc]
      exact hp.label label_21_at
    · rw [hcode]; simp [h340]
    · rw [hm1.sp, hsp]
      show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0 = _
      rw [baseK0]; simp
    · exact hcs 80 _ hH.c80 (by simp [wordB]) (by simp [wordB])
    · intro q hq
      have h1 := slot_ge q hq
      have hl8 : (wordB (m0.regs.getXReg q.2).toBitVec).length = 8 := by simp [wordB]
      exact hcs q.1 _ (hH.slots q hq) (by omega) (by omega)
    · exact same_chg hsm0 hsame1 (fun p hq' ↦ chg_spill g hq')
    · exact fun q hq ↦ hm1.kept hwf q (hk q hq)

end

end NativeRustcArm.WotsLeaf
