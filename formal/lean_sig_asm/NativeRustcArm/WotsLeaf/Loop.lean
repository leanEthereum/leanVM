module

public import NativeRustcArm.WotsLeaf.Enc1
public import NativeRustcArm.WotsLeaf.Digit

/-!
# The digit loop

`LI m0 m1 m j`: the machine `m` after `j` turns of the loop from the state `m1` after the hash
call: X8, X21, X22, the callee-saved registers X20 and X29, the digits `0 .. 4 j - 1` of the
codeword at `F + 1800`, no other change but there.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The encoding's digest. -/
def encOf (m0 : MachineData) : List UInt8 :=
  Sphincs.encoding (bytesOf m0.dmem (seedA m0) 18) (keyOfMem m0.dmem (keyA m0))
    (bytesOf m0.dmem (msgA m0) 18) (UInt32.ofNat m0.regs.X4.toNat)

/-- The 72 digits. -/
def digOf (m0 : MachineData) : List UInt8 := Sphincs.digits (encOf m0)

/-- The environment's regions of the blocks that work in the frame alone. -/
def regsF (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 3648)]

/-- After `j` turns of the digit loop. -/
structure LI (m0 m1 m : MachineData) (j : Nat) : Prop where
  sp : m.regs.SP.toBitVec = frA m0
  x8 : (m.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (4 * j)
  x20 : (m.regs.getXReg .X20).toBitVec = seedA m0
  x21 : (m.regs.getXReg .X21).toBitVec = frA m0 + BitVec.ofNat 64 1800
  x22 : (m.regs.getXReg .X22).toBitVec = frA m0 + BitVec.ofNat 64 (504 + j)
  x29 : (m.regs.getXReg .X29).toBitVec = frA m0 + BitVec.ofNat 64 3552
  same : SameOutside m1.dmem m.dmem (InRange (frA m0 + BitVec.ofNat 64 1800) (4 * j))
  kept : Kept m1.dmem m.dmem
  digits : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) ((digOf m0).take (4 * j))

end

public section

variable [Labels]

omit [Labels] in
theorem baseF (m m0 : MachineData) : (Env.ofMachine m (regsF m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl

theorem wfF {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsF m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame0 hpre i hi), ?_⟩, trivial⟩
    (List.pairwise_singleton _ _)
  show (frA m0).toNat + 3648 ≤ 2 ^ 64
  omega

omit [Labels] in
theorem inRange_sub {F : BitVec 64} {o o' n n' : Nat} {a : BitVec 64} (hF : F.toNat + 3648 ≤ 2 ^ 64)
    (hon : o + n ≤ 3648) (h : o ≤ o' ∧ o' + n' ≤ o + n)
    (hr : InRange (F + BitVec.ofNat 64 o') n' a) : InRange (F + BitVec.ofNat 64 o) n a := by
  rcases Nat.eq_zero_or_pos n' with hn | hn
  · subst hn
    exact absurd hr (by simp [InRange])
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)] at hr
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

/-- A block's writes inside bytes `o .. o + n` of the frame stay inside. -/
theorem writtenF {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState} {o n : Nat}
    (hon : o + n ≤ 3648) (hS : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsF m0)) S a) :
    InRange (frA m0 + BitVec.ofNat 64 o) n a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho1, ho2⟩ := hS w hw
  rw [hr] at hb
  have hb' : (regsF m0)[0]? = some (frA m0, 3648) := rfl
  have := Option.some.inj (hb.symm.trans hb')
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

omit [Labels] in
theorem findWrite_loop : ∀ j < 18, ∀ t < 4,
    findWrite 0 (1800 + 4 * j + t) (loopWrites j) = some (digitV t j, 0) := by
  decide +kernel

theorem eval_lByte {m0 m : MachineData} (j : Nat) :
    Sym.eval (Env.ofMachine m (regsF m0)) (lByte j) =
      BitVec.ofNat 64 ((m.dmem.get? (frA m0 + BitVec.ofNat 64 (504 + j))).getD 0).toNat := by
  show (Env.ofMachine m (regsF m0)).load 0 (504 + j) 1 = _
  rw [env_load_eq, baseF]
  show BitVec.ofNat 64 (leNat [(m.dmem.get? (frA m0 + BitVec.ofNat 64 (504 + j) + BitVec.ofNat 64 0)).getD 0]) = _
  rw [leNat_one]
  simp

end

public section

variable [Host] {k : Nat}

/-- **A turn of the digit loop.** -/
theorem turn (hp : Placed code k) {m0 m1 m : MachineData} {j : Nat} (hpre : WotsLeafPre m0)
    (hH : H1 m0 m1) (hL : LI m0 m1 m j) (hj : j < 18) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = (if j + 1 = 18 then Host.addrOf (k + b3Offset) else Host.addrOf (k + b2Offset)) ∧
        LI m0 m1 st.data (j + 1)) ⟨m, Host.addrOf (k + b2Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hk : Kept m0.dmem m.dmem := fun q hq ↦ hL.kept q (hH.kept q hq)
  have hwf := wfF hpre hk
  have hok := loopOk_all j hj
  unfold loopOk at hok
  rcases hx : exec b2 (loopInit j) with _ | ⟨S, x⟩
  · rw [hx] at hok; exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_cons, List.not_mem_nil,
    or_false] at hok
  obtain ⟨⟨⟨⟨⟨⟨hxe, h8⟩, h22⟩, h21⟩, hsp⟩, hmem⟩, hall⟩ := hok
  subst hxe
  have hm : Match (Env.ofMachine m (regsF m0)) (loopInit j) m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hL.sp]; simp
    · show (m.regs.getXReg .X8).toBitVec = BitVec.ofNat 64 (4 * j)
      exact hL.x8
    · show (m.regs.getXReg .X21).toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 1800
      rw [baseF]; exact hL.x21
    · show (m.regs.getXReg .X22).toBitVec =
        (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 ((504 + j : Nat) : Int)
      rw [baseF, BitVec.ofInt_natCast]; exact hL.x22
  refine exec_then (hb2 hp) hx hwf hm fun st hm' hpc ↦ ?_
  have hoff : ∀ w ∈ S.mem, w.r = 0 ∧ 1800 + 4 * j ≤ w.off ∧ w.off + w.n ≤ 1800 + 4 * j + 4 := by
    intro w hw
    rw [hmem] at hw
    simp only [loopWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have hsame : SameOutside m.dmem st.data.dmem (InRange (frA m0 + BitVec.ofNat 64 (1800 + 4 * j)) 4) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (writtenF hpre (by omega) hoff hw)
  have hkeep1 : Kept m.dmem st.data.dmem := hm'.kept hwf
  have hreg : ∀ r, r ∈ [XReg.X19, .X20, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30] →
      (st.data.regs.getXReg r).toBitVec = (m.regs.getXReg r).toBitVec := by
    intro r hr
    have := hall r (by simpa using hr)
    have h0 : (loopInit j).reg r = some (.reg r) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h0] at this
    exact hm'.regs r _ this
  refine .done _ ⟨?_, ?_⟩
  · simp only [Sym.PcOk, SBool.eval] at hpc
    rw [hpc]
    by_cases hj1 : j + 1 = 18
    · simp only [hj1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_assoc, b2_next]
    · simp only [hj1, ↓reduceIte, bne_iff_ne, ne_eq, not_false_eq_true]
      exact hp.label label_1_at
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hm'.sp, hsp]
      show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
      rw [baseF]; simp
    · rw [hm'.regs .X8 _ h8]
      show BitVec.ofNat 64 (4 * j + 4) = _
      rw [show 4 * (j + 1) = 4 * j + 4 by omega]
    · rw [hreg .X20 (by simp), hL.x20]
    · rw [hm'.regs .X21 _ h21]
      show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 1800 = _
      rw [baseF]; rfl
    · rw [hm'.regs .X22 _ h22]
      show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 ((505 + j : Nat) : Int) = _
      rw [baseF, BitVec.ofInt_natCast, show 504 + (j + 1) = 505 + j by omega]
    · rw [hreg .X29 (by simp), hL.x29]
    · intro q hq
      rw [hsame q (fun h ↦ hq (inRange_sub hFn (by omega) ⟨by omega, by omega⟩ h)),
        hL.same q (fun h ↦ hq (inRange_sub hFn (by omega) ⟨by omega, by omega⟩ h))]
    · exact fun q hq ↦ hkeep1 q (hL.kept q hq)
    · have hD : (digOf m0).length = 72 := by simp [digOf, Sphincs.digits]
      have hbr : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 3648) := rfl
      have hnewsame : SameOutside m.dmem st.data.dmem (fun p ↦
          InRange (frA m0 + BitVec.ofNat 64 (1800 + 4 * j)) 4 p ∨ InRange (frA m0 - BitVec.ofNat 64 0) 0 p) :=
        fun q hq ↦ hsame q fun h ↦ hq (Or.inl h)
      have hE : (encOf m0).length = 32 := length_hashBytes _
      have hdig : ∀ i (hi : i < 4), st.data.dmem.get? (frA m0 + BitVec.ofNat 64 (1800 + 4 * j) + BitVec.ofNat 64 i) =
          some ((digOf m0)[4 * j + i]'(by rw [hD]; omega)) := by
        intro i hi
        have hbyte : m.dmem.get? (frA m0 + BitVec.ofNat 64 (504 + j)) = some ((encOf m0)[j]'(by
            have : (encOf m0).length = 32 := length_hashBytes _
            omega)) := by
          have hnot : ¬InRange (frA m0 + BitVec.ofNat 64 1800) (4 * j) (frA m0 + BitVec.ofNat 64 (504 + j)) := by
            rcases Nat.eq_zero_or_pos j with h0 | h0
            · subst h0; simp [InRange]
            · rw [inRange_add_iff (by omega) (by omega) (by omega)]
              omega
          rw [hL.same _ hnot]
          have := hH.digest j (show j < (encOf m0).length by rw [hE]; omega)
          rwa [addr_add_add] at this
        rw [addr_add_add, hm'.mem 0 (frA m0) 3648 hbr (1800 + 4 * j + i) (by omega)]
        unfold memByte
        rw [hmem, findWrite_loop j hj i hi]
        show some (byteOf (Sym.eval (Env.ofMachine m (regsF m0)) (digitV i j)) 0) = _
        rw [digitV_byte _ hi j (eval_lByte j), hbyte]
        simp only [Option.getD_some]
        congr 1
        simp only [digOf, Sphincs.digits, List.getElem_map, List.getElem_range]
        rw [show (4 * j + i) / 4 = j by omega, show (4 * j + i) % 4 = i by omega, getElem_eq_getD]
      have hnew : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 (1800 + 4 * j))
          (((digOf m0).drop (4 * j)).take 4) := by
        intro i hi
        simp only [List.length_take, List.length_drop, hD] at hi
        rw [addr_add_add] at *
        have := hdig i (by omega)
        rw [addr_add_add] at this
        rw [this]
        simp
      have hold := keep_frame hFn (k := 0) (c := 1800) (o := 1800 + 4 * j) (n := 4) (Nat.zero_le _)
        (by omega) (by simp [hD]; omega) (.inl (by simp [hD])) hnewsame hL.digits
      have hcat := BytesAt.cat' hold hnew (by simp [hD]; omega)
      rw [show 4 * (j + 1) = 4 * j + 4 by omega, List.take_add]
      exact hcat

end

end NativeRustcArm.WotsLeaf
