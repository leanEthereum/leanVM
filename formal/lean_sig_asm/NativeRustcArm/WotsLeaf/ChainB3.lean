module

public import NativeRustcArm.WotsLeaf.ChainB5

/-!
# `b3`: chain `i`'s end stored, the loop goes on
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

public section

variable [Host] {k : Nat}

omit [Host] in
theorem endsBefore_succ (m0 : MachineData) (i : Nat) :
    endsBefore m0 (i + 1) = endsBefore m0 i ++ chainEnd m0 i := by
  unfold endsBefore
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp

/-- **`b3`**: the value is chain `i`'s end; on to chain `i + 1` (`b4`), or to `b35` after chain 35. -/
theorem step3 (hp : Placed code k) {m0 m : MachineData} {i : Nat} (hpre : WotsLeafPre m0)
    (hT : CT m0 m i (chainEnd m0 i)) (hi : i < 36) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = (if i + 1 = 36 then Host.addrOf (k + b35Offset) else Host.addrOf (k + b4Offset)) ∧
        CI m0 st.data (i + 1))
      ⟨m, Host.addrOf (k + b3Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 2032 ≤ 2 ^ 64 := by omega
  have hwf := wfF hpre hT.kept
  have hv := length_chainEnd m0 hi
  have hEl := length_endsBefore m0 (show i ≤ 36 by omega)
  have hok := ok3_all i hi
  unfold ok3 at hok
  rcases hx : exec b3 (sB3 i) with _ | ⟨S, x⟩
  · rw [hx] at hok; exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hxe, hmem⟩, h12⟩, h13⟩, h10⟩, hsp⟩, hall⟩ := hok
  subst hxe
  have hm0 : Match (Env.ofMachine m (regsF m0)) (init [(2032, true)] (.ptr 0 0) [(.X26, .ptr 0 832)]) m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hT.sp]; simp
    · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 832
      rw [baseF]; exact hT.x26
  have hm : Match (Env.ofMachine m (regsF m0)) (sB3 i) m := by
    refine Match.withWrite hm0 rfl (r := 0) (b := frA m0) (sz := 2032) rfl ?_
    intro j hj
    have := hT.c96 j (by simp [wordB]; omega)
    rw [addr_add_add] at this
    rw [this]
    simp [wordB, Sym.eval]
  refine exec_then (hb3 hp) hx hwf hm fun st hm' hpc ↦ ?_
  have hS3 : ∀ w ∈ S.mem, w.r = 0 ∧ ((96 ≤ w.off ∧ w.off + w.n ≤ 104) ∨
      (128 ≤ w.off ∧ w.off + w.n ≤ 132) ∨ (184 ≤ w.off ∧ w.off + w.n ≤ 528) ∨
      (832 ≤ w.off ∧ w.off + w.n ≤ 1480) ∨ (1512 ≤ w.off ∧ w.off + w.n ≤ 1928)) := by
    intro w hw
    rw [hmem] at hw
    simp only [w3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have hroam : SameOutside m.dmem st.data.dmem (Roam m0) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (written_roam hpre (regions := regsF m0) rfl hS3 hw)
  have hreg : ∀ r ∈ keptRegs, st.data.regs.getXReg r = m.regs.getXReg r := by
    intro r hr
    have := hall r (by simpa using hr)
    by_cases h26 : r = .X26
    · subst h26
      have h0 : (sB3 i).reg .X26 = some (.ptr 0 832) := rfl
      rw [h0] at this
      apply UInt64.toBitVec_inj.mp
      rw [hm'.regs .X26 _ this, hT.x26]
      show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 832 = _
      rw [baseF]; rfl
    · have h0 : (sB3 i).reg r = some (.reg r) := by
        simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h26 | rfl
      rw [h0] at this
      exact UInt64.toBitVec_inj.mp (hm'.regs r _ this)
  have hsp' : st.data.regs.SP = m.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp, hT.sp]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  have hCB : CB m0 st.data := CB.roam' hpre hT.toCB hroam hreg hsp' (hm'.kept hwf)
  have hbr : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 2032) := rfl
  -- the stored end
  obtain ⟨c1, c2, c3⟩ := w3_cov i hi
  rw [← hmem] at c1 c2 c3
  have b1 := bytesAt_write_load hm' hbr (by omega) c1 (bs := (chainEnd m0 i).take 8)
    (by simp [hv]) (by omega) (by
      rw [Env.ofMachine_mem0, baseF]; simpa using BytesAt.slice hT.cur 0 8)
  have b2 := bytesAt_write_load hm' hbr (by omega) c2 (bs := ((chainEnd m0 i).drop 8).take 8)
    (by simp [hv]) (by omega) (by
      rw [Env.ofMachine_mem0, baseF]
      have := BytesAt.slice hT.cur 8 8
      rw [addr_add_add] at this; exact this)
  have b3 := bytesAt_write_load hm' hbr (by omega) c3 (bs := ((chainEnd m0 i).drop 16).take 2)
    (by simp [hv]) (by omega) (by
      rw [Env.ofMachine_mem0, baseF]
      have := BytesAt.slice hT.cur 16 2
      rw [addr_add_add] at this; exact this)
  have hnewEnd : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 (832 + 18 * i)) (chainEnd m0 i) := by
    have h23 := BytesAt.cat' b2 b3 (by simp [hv])
    have h123 := BytesAt.cat' b1 h23 (by simp [hv])
    have h3 := split3 (chainEnd m0 i) (a := 8) (b := 8) (c := 2) (by rw [hv])
    simp only [show 8 + 8 = 16 from rfl, List.drop_zero] at h3
    rw [h3] at h123
    exact h123
  have hw2 : ∀ q, Written (Env.ofMachine m (regsF m0)) S q →
      InRange (frA m0 + BitVec.ofNat 64 96) 8 q ∨ InRange (frA m0 + BitVec.ofNat 64 184) 18 q ∨
        InRange (frA m0 + BitVec.ofNat 64 (832 + 18 * i)) 18 q := by
    intro q hq
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
    have hw' := hw
    rw [hmem] at hw'
    have hr : w.r = 0 := (hS3 w hw).1
    rw [hr] at hb
    simp only [Env.ofMachine_regions] at hb
    have := Option.some.inj (hb.symm.trans (rfl : (regsF m0)[0]? = some (frA m0, 2032)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    simp only [w3, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at h1 h2
      right; right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right; right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right; right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right; left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right; left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right; left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
  have holdEnds : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 832) (endsBefore m0 i) :=
    keep_three hFn (o1 := 96) (n1 := 8) (o2 := 184) (n2 := 18) (o3 := 832 + 18 * i) (n3 := 18)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (hw2 q hw)) hT.ends
  have hends : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 832) (endsBefore m0 (i + 1)) := by
    rw [endsBefore_succ]
    exact BytesAt.cat' holdEnds hnewEnd (by omega)
  refine .done _ ⟨?_, hCB, ?_, ?_, ?_, hends⟩
  · simp only [Sym.PcOk, SBool.eval] at hpc
    rw [hpc]
    by_cases h : i + 1 = 36
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      exact hp.label label_24_at
    · simp only [h, beq_iff_eq, ↓reduceIte]
      rw [Nat.add_assoc, b3_next]
  · rw [hm'.regs .X10 _ h10]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 148 = _
    rw [baseF]; rfl
  · rw [hm'.regs .X12 _ h12]; rfl
  · rw [hm'.regs .X13 _ h13]; rfl

end

end NativeRustcArm.WotsLeaf
