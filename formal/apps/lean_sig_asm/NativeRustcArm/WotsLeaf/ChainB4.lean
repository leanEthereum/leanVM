module

public import NativeRustcArm.WotsLeaf.ChainHead

/-!
# `b4`: the digit and the signature's value
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

/-- **The loop head**: the signature's value at `F + 1512`; the digit 15 goes to `b3`, the others to
`b5`. -/
theorem head4 (hp : Placed code k) {m0 m : MachineData} {i : Nat} (hpre : WotsLeafPre m0)
    (hI : CI m0 m i) (hi : i < 36) :
    Eventually (step1 Host.exe)
      (fun st ↦ (digit m0 i = 15 ∧ st.pc = Host.addrOf (k + b3Offset) ∧
          CT m0 st.data i (sigVal m0 i)) ∨
        (digit m0 i < 15 ∧ st.pc = Host.addrOf (k + b5Offset) ∧
          CH m0 st.data i (digit m0 i) (sigVal m0 i)))
      ⟨m, Host.addrOf (k + b4Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hkp : Kept m0.dmem m.dmem := hI.kept
  have hwf := wfS hpre hkp
  have hok := ok4_all i hi
  unfold ok4 at hok
  rcases hx : exec b4 (sB4 i) with _ | ⟨S, x⟩
  · rw [hx] at hok; exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨hxe, hmem⟩, h19⟩, hsp⟩, hall⟩ := hok
  subst hxe
  have hsig : (Env.ofMachine m (regsS m0)).load 0 88 8 = sigA m0 := by
    rw [load_wordB (baseS0 m m0) hI.c88]
  have hm : Match (Env.ofMachine m (regsS m0)) (sB4 i) m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_
      ⟨?_, ?_, ?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsS m0)).base 0 + BitVec.ofInt 64 0
      rw [baseS0, hI.sp]; simp
    · show (m.regs.getXReg .X10).toBitVec = (Env.ofMachine m (regsS m0)).base 0 + BitVec.ofInt 64 148
      rw [baseS0, hI.x10]; rfl
    · exact hI.x12
    · exact hI.x13
    · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsS m0)).base 0 + BitVec.ofInt 64 832
      rw [baseS0, hI.x26]; rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (18 * i)) ((Env.ofMachine m (regsS m0)).load 0 88 8) =
        (Env.ofMachine m (regsS m0)).base 1 + BitVec.ofInt 64 (18 * i : Nat)
      rw [hsig, baseS1, BitVec.ofInt_natCast]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show (Env.ofMachine m (regsS m0)).load 0 88 8 = (Env.ofMachine m (regsS m0)).base 1 + BitVec.ofInt 64 0
      rw [hsig, baseS1]; simp
  refine exec_then (hb4 hp) hx hwf hm fun st hm' hpc ↦ ?_
  have hS4 : ∀ w ∈ S.mem, w.r = 0 ∧ ((96 ≤ w.off ∧ w.off + w.n ≤ 96 + 8) ∨
      (1512 ≤ w.off ∧ w.off + w.n ≤ 1512 + 18)) := by
    intro w hw
    rw [hmem] at hw
    simp only [w4, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp
  have hroam : SameOutside m.dmem st.data.dmem (Roam m0) := fun q hq ↦
    hm'.get?_mem0 hwf fun hw ↦ hq (by
      obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hw
      obtain ⟨hr, ho⟩ := hS4 w hw'
      rw [hr] at hb
      simp only [Env.ofMachine_regions] at hb
      have := Option.some.inj (hb.symm.trans (rfl : (regsS m0)[0]? = some (frA m0, 2032)))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      rcases ho with ho | ho
      · left
        rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
        omega
      · right; right; right; right; left
        rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
        omega)
  have hreg : ∀ r ∈ keptRegs, st.data.regs.getXReg r = m.regs.getXReg r := by
    intro r hr
    have := hall r (by simpa using hr)
    by_cases h26 : r = .X26
    · subst h26
      have h0 : (sB4 i).reg .X26 = some (.ptr 0 832) := rfl
      rw [h0] at this
      apply UInt64.toBitVec_inj.mp
      rw [hm'.regs .X26 _ this, hI.x26]
      show (Env.ofMachine m (regsS m0)).base 0 + BitVec.ofInt 64 832 = _
      rw [baseS0]; rfl
    · have h0 : (sB4 i).reg r = some (.reg r) := by
        simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h26 | rfl
      rw [h0] at this
      exact UInt64.toBitVec_inj.mp (hm'.regs r _ this)
  have hsp' : st.data.regs.SP = m.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp, hI.sp]
    show (Env.ofMachine m (regsS m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseS0]; simp
  have hCB : CB m0 st.data := CB.roam' hpre hI.toCB hroam hreg hsp' (hm'.kept hwf)
  have hdv : (st.data.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 (digit m0 i) := by
    rw [hm'.regs .X19 _ h19]
    exact eval_dig hI.digits hi
  -- the value
  have hmapS : Mapped m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hMs, -, -⟩ := (hpre : WotsLeafPre m0)
    intro t ht
    have := hkp _ (hMs (18 * i + t) (by omega))
    rwa [← addr_add_add] at this
  have hsg := bytesAt_bytesOf hmapS
  have hl' : (bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18).length = 18 := length_bytesOf _ _ _
  have hsgv : bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18 = sigVal m0 i := by
    apply bytesOf_congr
    intro t ht
    rw [addr_add_add]
    exact hI.same _ (not_chg (a := sigA m0) (n := 648) g g.g g.og g.gs (by omega))
  obtain ⟨c1, c2, c3, c96⟩ := w4_cov i hi
  rw [← hmem] at c1 c2 c3 c96
  have hb0 : (Env.ofMachine m (regsS m0)).regions[0]? = some (frA m0, 2032) := rfl
  have b1 := bytesAt_write_load hm' hb0 (by omega) c1 (bs := (((bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18)).drop 0).take 8)
    (by simp [hl']) (by omega) (by
      rw [Env.ofMachine_mem0, baseS1]; simpa using BytesAt.slice hsg 0 8)
  have b2 := bytesAt_write_load hm' hb0 (by omega) c2 (bs := (((bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18)).drop 8).take 8)
    (by simp [hl']) (by omega) (by
      rw [Env.ofMachine_mem0, baseS1, ← addr_add_add]; exact BytesAt.slice hsg 8 8)
  have b3 := bytesAt_write_load hm' hb0 (by omega) c3 (bs := (((bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18)).drop 16).take 2)
    (by simp [hl']) (by omega) (by
      rw [Env.ofMachine_mem0, baseS1, ← addr_add_add]; exact BytesAt.slice hsg 16 2)
  have hcur : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1512) (sigVal m0 i) := by
    have h23 := BytesAt.cat' b2 b3 (by simp [hl'])
    have h123 := BytesAt.cat' b1 h23 (by simp [hl'])
    have h3 := split3 (bytesOf m.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18) (a := 8) (b := 8) (c := 2)
      (by rw [hl'])
    simp only [show 8 + 8 = 16 from rfl] at h3
    rw [h3, hsgv] at h123
    exact h123
  have hc96 : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (BitVec.ofNat 64 i)) :=
    bytesAt_write_lit hm' hb0 (by omega) c96
  have hEl := length_endsBefore m0 (show i ≤ 36 by omega)
  have hends : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 832) (endsBefore m0 i) := by
    have hnew : SameOutside m.dmem st.data.dmem (fun p ↦
        InRange (frA m0 + BitVec.ofNat 64 96) 8 p ∨ InRange (frA m0 + BitVec.ofNat 64 1512) 18 p) :=
      fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (by
        obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hw
        obtain ⟨hr, ho⟩ := hS4 w hw'
        rw [hr] at hb
        simp only [Env.ofMachine_regions] at hb
        have := Option.some.inj (hb.symm.trans (rfl : (regsS m0)[0]? = some (frA m0, 2032)))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        rcases ho with ho | ho
        · left
          rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
          omega
        · right
          rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
          omega)
    exact keep_two hFn (o1 := 96) (n1 := 8) (o2 := 1512) (n2 := 18) (by omega) (by omega)
      (by omega) (by omega) (by omega) hnew hI.ends
  have hcnd : SBool.eval (Env.ofMachine m (regsS m0)) (c4 i) = decide (15 ≤ digit m0 i) := by
    have hd3 := digit_le m0 i
    have hv := eval_dig hI.digits hi
    simp only [c4, SBool.eval, CmpOp.apply, hv, Sym.eval, low_W64]
    generalize digit m0 i = d at hd3 ⊢
    interval_cases d <;> decide
  simp only [Sym.PcOk, hcnd] at hpc
  by_cases hd : digit m0 i = 15
  · refine .done _ (Or.inl ⟨hd, ?_, ⟨hCB, hc96, hcur, hends⟩⟩)
    rw [hpc]
    simp only [hd, Nat.le_refl, decide_true, ↓reduceIte]
    exact hp.label label_2_at
  · have hlt : digit m0 i < 15 := by have := digit_le m0 i; omega
    refine .done _ (Or.inr ⟨hlt, ?_, ⟨hCB, hdv, hc96, hcur, hends⟩⟩)
    rw [hpc]
    simp only [show ¬(15 ≤ digit m0 i) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [Nat.add_assoc, b4_next]

end

end NativeRustcArm.WotsLeaf
