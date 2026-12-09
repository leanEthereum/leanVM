module

public import NativeRustcArm.WotsLeaf.Frame
public import NativeRustcArm.WotsLeaf.Digits
public import NativeRustcArm.WotsLeaf.SumEval

/-!
# The digit sum

`b3` adds the 72 digits and compares with 142: on a mismatch the function writes the tag `0`
(`b34`); otherwise `b4` copies the digits to `F + 432`, sets the adrs cells and goes on to the
chains' loop at `b6` (`enc_sum`). `Ready`: what the chains start from.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The environment's regions of `b3` and `b4`: the frame and the key. -/
def regsK (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 3648), (keyA m0, 24)]

/-- At the start of the chains' loop (`b6`, chain 0). -/
structure Ready (m0 m : MachineData) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x7 : (m.regs.getXReg .X7).toBitVec = BitVec.ofNat 64 0
  x8 : (m.regs.getXReg .X8).toBitVec = sigA m0
  x10 : (m.regs.getXReg .X10).toBitVec = frA m0 + BitVec.ofNat 64 432
  x12 : (m.regs.getXReg .X12).toBitVec = BitVec.ofNat 64 18
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 704
  x26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 3184
  x27 : (m.regs.getXReg .X27).toBitVec = BitVec.ofNat 64 136
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 3552
  c384 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 384) (wordB (outA m0))
  c392 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 392) (wordB (sigA m0))
  slots : ∀ p ∈ slotList, BytesAt m.dmem (frA m0 + BitVec.ofNat 64 p.1)
    (wordB (m0.regs.getXReg p.2).toBitVec)
  c28 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 28) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c16 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 16) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c12 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 12) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  c416 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 416) (layerW (keyOfMem m0.dmem (keyA m0)).layer)
  c408 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 408) (Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree)
  c400 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 400) (Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf)
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 432) (digOf m0)
  same : SameOutside m0.dmem m.dmem (ChgW m0)
  kept : Kept m0.dmem m.dmem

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
  · show (frA m0).toNat + 3648 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsK, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    dsimp only [keyA]
    omega

/-- A block's writes in two ranges of the frame stay in them. -/
theorem writtenK {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 504 ∧ (w.off + w.n ≤ 384 ∨ 400 ≤ w.off))
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsK m0)) S a) :
    InRange (frA m0 + BitVec.ofNat 64 32) 352 a ∨ InRange (frA m0 + BitVec.ofNat 64 400) 104 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho1, ho2, ho3⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regsK m0)[0]? = some (frA m0, 3648) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rcases ho3 with ho3 | ho3
  · left
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega
  · right
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

end

public section

variable [Host] {k : Nat}

omit [Host] in
theorem b3_ex : ∃ S E, exec b3 s3 = some (S, .cond (.not (.cmp .eq .W64 E (.lit 142))) label_23) ∧
    sumLoads E = some ((List.range 72).map fun i ↦ (0, 1800 + i)) := by
  have h := b3_shape
  unfold b3Shape at h
  split at h
  · rename_i S e l hx
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨S, e, by rw [hx, h.2], h.1⟩
  · exact absurd h (by simp)

omit [Host] in
theorem slot_ge : ∀ q ∈ slotList, 3552 ≤ q.1 ∧ q.1 + 8 ≤ 3648 := by decide

/-- **The digit sum.** -/
theorem enc_sum (hp : Placed code k) {m0 m1 m : MachineData} (hpre : WotsLeafPre m0) (hH : H1 m0 m1)
    (hL : LI m0 m1 m 18) :
    Eventually (step1 Host.exe)
      (fun st ↦
        (st.pc = Host.addrOf (k + b34Offset) ∧ Sphincs.codeword (encOf m0) = none ∧ Ep m0 st.data) ∨
        (st.pc = Host.addrOf (k + b6Offset) ∧ Sphincs.codeword (encOf m0) = some (digOf m0) ∧
          Ready m0 st.data))
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hk : Kept m0.dmem m.dmem := fun q hq ↦ hL.kept q (hH.kept q hq)
  have hwf := wfK hpre hk
  have hsm0 : SameOutside m0.dmem m.dmem (ChgW m0) :=
    same_chg hH.same hL.same (fun p hp ↦ chg_sub g (by omega) hp)
  have hD : (digOf m0).length = 72 := by simp [digOf, Sphincs.digits]
  have hcm : ∀ c (bs : List UInt8), BytesAt m1.dmem (frA m0 + BitVec.ofNat 64 c) bs →
      (c + bs.length ≤ 1800 ∨ 1872 ≤ c) → c + bs.length ≤ 3648 →
      BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h hd hle ↦
    keep_frame hFn (k := 0) (o := 1800) (n := 72) (Nat.zero_le _) (by omega) hle
      (by omega) (fun q hq ↦ hL.same q (fun h ↦ hq (Or.inl h))) h
  have hdig : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (digOf m0) := by
    have := hL.digits
    rwa [show 4 * 18 = 72 from rfl, List.take_of_length_le (by omega)] at this
  have hc392 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 392) (wordB (sigA m0)) :=
    hcm 392 _ hH.c392 (by simp [wordB]) (by simp [wordB])
  have hc424 : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 424) (wordB (keyA m0)) :=
    hcm 424 _ hH.c424 (by simp [wordB]) (by simp [wordB])
  have hm : Match (Env.ofMachine m (regsK m0)) s3 m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_
      ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0
      rw [baseK0, hL.sp]; simp
    · show (m.regs.getXReg .X29).toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 3552
      rw [baseK0]; exact hL.x29
    · show (m.regs.getXReg .X21).toBitVec = (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 1800
      rw [baseK0]; exact hL.x21
    · show (Env.ofMachine m (regsK m0)).load 0 424 8 =
        (Env.ofMachine m (regsK m0)).base 1 + BitVec.ofInt 64 0
      rw [load_wordB (baseK0 m m0) hc424, baseK1]; simp
  obtain ⟨S, E, hx, hE⟩ := b3_ex
  refine exec_then (hb3 hp) hx hwf hm fun st hm1 hpc ↦ ?_
  have hsum : ((digOf m0).map UInt8.toNat).sum =
      (((List.range 72).map fun i ↦ (0, 1800 + i)).map fun ro ↦
        (envByte (Env.ofMachine m (regsK m0)) ro.1 ro.2).toNat).sum := by
    congr 1
    apply List.ext_getElem (by simp [hD])
    intro i h1 h2
    simp only [List.length_map, hD] at h1
    have := hdig i (by omega)
    rw [addr_add_add] at this
    simp only [List.getElem_map, List.getElem_range, envByte, baseK0, Env.ofMachine_mem0]
    rw [this]
    simp
  have hS64 : ((digOf m0).map UInt8.toNat).sum < 2 ^ 64 := by
    have := sum_le_of_forall ((digOf m0).map UInt8.toNat) 255 (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      have := y.toNat_lt
      omega)
    simp only [List.length_map, hD] at this
    omega
  have hv := eval_sumLoads (Env.ofMachine m (regsK m0)) E _ hE
  rw [← hsum] at hv
  have hcode : Sphincs.codeword (encOf m0) =
      if ((digOf m0).map UInt8.toNat).sum = 142 then some (digOf m0) else none := rfl
  have hcond : SBool.eval (Env.ofMachine m (regsK m0)) (.not (.cmp .eq .W64 E (.lit 142))) =
      !decide (((digOf m0).map UInt8.toNat).sum = 142) := by
    have hbeq : (BitVec.ofNat 64 ((digOf m0).map UInt8.toNat).sum == BitVec.ofNat 64 142) =
        decide (((digOf m0).map UInt8.toNat).sum = 142) := by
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
  by_cases h142 : ((digOf m0).map UInt8.toNat).sum = 142
  · -- the digits add up: `b4`
    simp only [h142, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    have hx4 := run_b4
    rw [after_eq hx] at hx4
    have hS4 := after_eq run_b4
    obtain ⟨r7, r8, r10, r12, r20, r22, r26, r27, r29, rsp⟩ := b4_regs
    rw [hS4] at r7 r8 r10 r12 r20 r22 r26 r27 r29 rsp
    have hmem4 := b4_mem
    rw [hS4] at hmem4
    have hdg4 := b4_digits
    rw [hS4] at hdg4
    have hcv := b4_cells
    rw [hS4] at hcv
    obtain ⟨d1, pc1⟩ := st
    simp only at hpc
    subst hpc
    rw [show k + b3Offset + b3.length = k + b4Offset by rw [Nat.add_assoc, b3_next]]
    refine exec_then (hb4 hp) hx4 hwf hm1 fun st4 hm4 hpc4 ↦ ?_
    have hsame4 : SameOutside m.dmem st4.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 32) 352 p ∨ InRange (frA m0 + BitVec.ofNat 64 400) 104 p) :=
      fun q hq ↦ hm4.get?_mem0 hwf fun hw ↦ hq (writtenK hpre hmem4 hw)
    have hcs : ∀ c (bs : List UInt8), BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs →
        (c + bs.length ≤ 32 ∨ (384 ≤ c ∧ c + bs.length ≤ 400) ∨ 504 ≤ c) → c + bs.length ≤ 3648 →
        BytesAt st4.data.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h hd hle ↦
      keep_two hFn (o1 := 32) (n1 := 352) (o2 := 400) (n2 := 104) (by omega) (by omega) hle
        (by omega) (by omega) hsame4 h
    have hbr : (Env.ofMachine m (regsK m0)).regions[0]? = some (frA m0, 3648) := rfl
    have hkey : keyOfMem m.dmem (keyA m0) = keyOfMem m0.dmem (keyA m0) :=
      keyOfMem_congr fun i hi ↦ hsm0 _ (not_chg (a := keyA m0) (n := 24) g g.k g.ok g.ks hi)
    have hk0 : keyA m0 + BitVec.ofNat 64 0 = keyA m0 := by simp
    have ev : ∀ r o n, Sym.eval (Env.ofMachine m (regsK m0)) (.load r o n) =
        (Env.ofMachine m (regsK m0)).load r o n := fun _ _ _ ↦ rfl
    refine .done _ (Or.inr ⟨?_, ?_, ?_⟩)
    · simp only [Sym.PcOk] at hpc4
      rw [hpc4]
      exact hp.label label_5_at
    · rw [hcode]; simp [h142]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hm4.sp, rsp]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0 = _
        rw [baseK0]; simp
      · rw [hm4.regs .X7 _ r7]; rfl
      · rw [hm4.regs .X8 _ r8, ev, load_wordB (baseK0 m m0) hc392]
      · rw [hm4.regs .X10 _ r10]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 432 = _
        rw [baseK0]; rfl
      · rw [hm4.regs .X12 _ r12]; rfl
      · rw [hm4.regs .X20 _ r20]
        exact hL.x20
      · rw [hm4.regs .X22 _ r22]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 704 = _
        rw [baseK0]; rfl
      · rw [hm4.regs .X26 _ r26]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 3184 = _
        rw [baseK0]; rfl
      · rw [hm4.regs .X27 _ r27]; rfl
      · rw [hm4.regs .X29 _ r29]
        show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 3552 = _
        rw [baseK0]; rfl
      · exact hcs 384 _ (hcm 384 _ hH.c384 (by simp [wordB]) (by simp [wordB])) (by simp [wordB]) (by simp [wordB])
      · exact hcs 392 _ hc392 (by simp [wordB]) (by simp [wordB])
      · intro q hq
        have h1 := slot_ge q hq
        have hl8 : (wordB (m0.regs.getXReg q.2).toBitVec).length = 8 := by simp [wordB]
        exact hcs q.1 _ (hcm q.1 _ (hH.slots q hq) (by omega) (by omega)) (by omega) (by omega)
      · exact hcs 28 _ (hcm 28 _ hH.c28 (by simp [layerW]) (by simp [layerW])) (by simp [layerW]) (by simp [layerW])
      · exact hcs 16 _ (hcm 16 _ hH.c16 (by simp [Sphincs.be64]) (by simp [Sphincs.be64])) (by simp [Sphincs.be64]) (by simp [Sphincs.be64])
      · exact hcs 12 _ (hcm 12 _ hH.c12 (by simp [Sphincs.be32]) (by simp [Sphincs.be32])) (by simp [Sphincs.be32]) (by simp [Sphincs.be32])
      · have := bytesAt_write_val hm4 hbr (by decide) hcv.1
        rw [ev, env_load_eq, baseK1, hk0] at this
        have e : layerW (keyOfMem m0.dmem (keyA m0)).layer = (List.range 4).map (byteOf
            (BitVec.ofNat 64 (leNat (bytesOf m.dmem (keyA m0) 1)))) := by rw [← hkey]; rfl
        rw [e]; exact this
      · have := bytesAt_write_val hm4 hbr (by decide) hcv.2.1
        rw [show Sym.eval (Env.ofMachine m (regsK m0)) (.un .rev .W64 (.load 1 8 8)) =
          UnOp.apply .rev .W64 ((Env.ofMachine m (regsK m0)).load 1 8 8) from rfl, bytes_rev64,
          uint64_ofBitVec_load, baseK1] at this
        have e : Sphincs.be64 (keyOfMem m0.dmem (keyA m0)).tree = Sphincs.be64
            (UInt64.ofNat (leNat (bytesOf m.dmem (keyA m0 + BitVec.ofNat 64 8) 8))) := by
          rw [← hkey]; rfl
        rw [e]; exact this
      · have := bytesAt_write_val hm4 hbr (by decide) hcv.2.2
        rw [show Sym.eval (Env.ofMachine m (regsK m0)) (.un .rev .W32 (.load 1 16 4)) =
          UnOp.apply .rev .W32 ((Env.ofMachine m (regsK m0)).load 1 16 4) from rfl, bytes_rev32,
          uint32_ofNat_load, baseK1] at this
        have e : Sphincs.be32 (keyOfMem m0.dmem (keyA m0)).leaf = Sphincs.be32
            (UInt32.ofNat (leNat (bytesOf m.dmem (keyA m0 + BitVec.ofNat 64 16) 4))) := by
          rw [← hkey]; rfl
        rw [e]; exact this
      · intro i hi
        rw [hD] at hi
        rw [addr_add_add, hm4.mem 0 (frA m0) 3648 hbr (432 + i) (by omega)]
        unfold memByte
        rw [hdg4 i hi]
        show some (byteOf ((Env.ofMachine m (regsK m0)).load 0 (1800 + i) 1) 0) = _
        rw [byteOf_load (by omega) (by omega)]
        have := hdig i (by omega)
        rw [addr_add_add] at this
        show some ((m.dmem.get? ((Env.ofMachine m (regsK m0)).base 0 + BitVec.ofNat 64 (1800 + i + 0))).getD 0) = _
        rw [baseK0, Nat.add_zero, this]
        rfl
      · exact same_chg hsm0 hsame4 (fun p hq' ↦ Or.elim hq' (fun h ↦ chg_sub g (by omega) h)
          (fun h ↦ chg_sub g (by omega) h))
      · exact fun q hq ↦ hm4.kept hwf q (hk q hq)
  · -- the digits do not add up: the exit
    simp only [h142, decide_false, Bool.not_false, ↓reduceIte] at hpc
    have hsp : S.sp = .ptr 0 0 := by
      have := b3_sp
      rwa [after_eq hx] at this
    have hmem3 : ∀ w ∈ S.mem, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 504 ∧
        (w.off + w.n ≤ 384 ∨ 400 ≤ w.off) := by
      have := b3_mem
      rwa [after_eq hx] at this
    have hsame3 : SameOutside m.dmem st.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 32) 352 p ∨ InRange (frA m0 + BitVec.ofNat 64 400) 104 p) :=
      fun q hq ↦ hm1.get?_mem0 hwf fun hw ↦ hq (writtenK hpre hmem3 hw)
    have hcs : ∀ c (bs : List UInt8), BytesAt m.dmem (frA m0 + BitVec.ofNat 64 c) bs →
        (c + bs.length ≤ 32 ∨ (384 ≤ c ∧ c + bs.length ≤ 400) ∨ 504 ≤ c) → c + bs.length ≤ 3648 →
        BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 c) bs := fun c bs h hd hle ↦
      keep_two hFn (o1 := 32) (n1 := 352) (o2 := 400) (n2 := 104) (by omega) (by omega) hle
        (by omega) (by omega) hsame3 h
    refine .done _ (Or.inl ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hpc]
      exact hp.label label_23_at
    · rw [hcode]; simp [h142]
    · rw [hm1.sp, hsp]
      show (Env.ofMachine m (regsK m0)).base 0 + BitVec.ofInt 64 0 = _
      rw [baseK0]; simp
    · exact hcs 384 _ (hcm 384 _ hH.c384 (by simp [wordB]) (by simp [wordB])) (by simp [wordB]) (by simp [wordB])
    · intro q hq
      have h1 := slot_ge q hq
      have hl8 : (wordB (m0.regs.getXReg q.2).toBitVec).length = 8 := by simp [wordB]
      exact hcs q.1 _ (hcm q.1 _ (hH.slots q hq) (by omega) (by omega)) (by omega) (by omega)
    · exact same_chg hsm0 hsame3 (fun p hp ↦ hp.elim (fun h ↦ chg_sub g (by omega) h)
        (fun h ↦ chg_sub g (by omega) h))
    · exact fun q hq ↦ hm1.kept hwf q (hk q hq)

end

end NativeRustcArm.WotsLeaf
