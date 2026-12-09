module

public import NativeRustcArm.WotsLeaf.ChainB7

/-!
# `b5`: chain `i`'s end stored, the loop goes on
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

/-- **`b5`**: the value is chain `i`'s end; on to chain `i + 1` (`b6`), or to `b37` after chain 71. -/
theorem step5 (hp : Placed code k) {m0 m : MachineData} {i : Nat} (hpre : WotsLeafPre m0)
    (hT : CT m0 m i (chainEnd m0 i)) (hi : i < 72) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = (if i + 1 = 72 then Host.addrOf (k + b37Offset) else Host.addrOf (k + b6Offset)) ∧
        CI m0 st.data (i + 1))
      ⟨m, Host.addrOf (k + b5Offset)⟩ := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hFn : (frA m0).toNat + 3648 ≤ 2 ^ 64 := by omega
  have hwf := wfF hpre hT.kept
  have hv := length_chainEnd m0 hi
  have hEl := length_endsBefore m0 (show i ≤ 72 by omega)
  have hok := ok5_all i hi
  unfold ok5 at hok
  rcases hx : exec b5 (sB5 i) with _ | ⟨S, x⟩
  · rw [hx] at hok; exact absurd hok Bool.false_ne_true
  rw [hx] at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hxe, hmem⟩, h7⟩, h8⟩, h10⟩, h12⟩, hsp⟩, hall⟩ := hok
  subst hxe
  have hm : Match (Env.ofMachine m (regsF m0)) (sB5 i) m := by
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, trivial⟩ ?_ ⟨?_, trivial⟩ trivial trivial trivial
    · show (frA m0).toNat % 16 = 0
      have := g.al
      omega
    · show m.regs.SP.toBitVec = (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0
      rw [baseF, hT.sp]; simp
    · exact hT.x19
  refine exec_then (hb5 hp) hx hwf hm fun st hm' hpc ↦ ?_
  have hS5 : ∀ w ∈ S.mem, w.r = 0 ∧ 504 ≤ w.off ∧ w.off + w.n ≤ 504 + 3048 := by
    intro w hw
    rw [hmem] at hw
    simp only [w5, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have hroam : SameOutside m.dmem st.data.dmem (Roam m0) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (roam_frame g (by omega)
      (written_fr hpre (regions := regsF m0) rfl (by omega) hS5 hw))
  have hreg : ∀ r ∈ keptRegs, st.data.regs.getXReg r = m.regs.getXReg r := by
    intro r hr
    have := hall r (by simpa using hr)
    have h0 : (sB5 i).reg r = some (.reg r) := by
      simp only [keptRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [h0] at this
    exact UInt64.toBitVec_inj.mp (hm'.regs r _ this)
  have hsp' : st.data.regs.SP = m.regs.SP := by
    apply UInt64.toBitVec_inj.mp
    rw [hm'.sp, hsp, hT.sp]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseF]; simp
  have hCB : CB m0 st.data := CB.roam' hpre hT.toCB hroam hreg hsp' (hm'.kept hwf)
  have hbr : (Env.ofMachine m (regsF m0)).regions[0]? = some (frA m0, 3648) := rfl
  -- the stored end
  obtain ⟨c1, c2, c3⟩ := w5_cov i hi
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
  have hnewEnd : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 (1800 + 18 * i)) (chainEnd m0 i) := by
    have h23 := BytesAt.cat' b2 b3 (by simp [hv])
    have h123 := BytesAt.cat' b1 h23 (by simp [hv])
    have h3 := split3 (chainEnd m0 i) (a := 8) (b := 8) (c := 2) (by rw [hv])
    simp only [show 8 + 8 = 16 from rfl, List.drop_zero] at h3
    rw [h3] at h123
    exact h123
  have hw2 : ∀ q, Written (Env.ofMachine m (regsF m0)) S q →
      InRange (frA m0 + BitVec.ofNat 64 504) 18 q ∨ InRange (frA m0 + BitVec.ofNat 64 (1800 + 18 * i)) 18 q := by
    intro q hq
    obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hq
    have hw' := hw
    rw [hmem] at hw'
    have hr : w.r = 0 := (hS5 w hw).1
    rw [hr] at hb
    simp only [Env.ofMachine_regions] at hb
    have := Option.some.inj (hb.symm.trans (rfl : (regsF m0)[0]? = some (frA m0, 3648)))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    simp only [w5, List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hq1 : ∀ o, (frA m0).toNat + o < 2 ^ 64 → o ≤ 3648 → True := fun _ _ _ ↦ trivial
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only at h1 h2
      right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      right
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
    · dsimp only at h1 h2
      left
      rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
      omega
  have holdEnds : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i) :=
    keep_two hFn (o1 := 504) (n1 := 18) (o2 := 1800 + 18 * i) (n2 := 18) (by omega) (by omega)
      (by omega) (by omega) (by omega)
      (fun q hq ↦ hm'.get?_mem0 hwf fun hw ↦ hq (hw2 q hw)) hT.ends
  have hends : BytesAt st.data.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 (i + 1)) := by
    rw [endsBefore_succ]
    exact BytesAt.cat' holdEnds hnewEnd (by omega)
  have hxx : ∀ r o, Sym.eval (Env.ofMachine m (regsF m0)) (.load r o 8) = (Env.ofMachine m (regsF m0)).load r o 8 :=
    fun _ _ ↦ rfl
  refine .done _ ⟨?_, hCB, ?_, ?_, ?_, ?_, hends⟩
  · simp only [Sym.PcOk, SBool.eval] at hpc
    rw [hpc]
    by_cases h : i + 1 = 72
    · simp only [h, beq_self_eq_true, ↓reduceIte]
      exact hp.label label_26_at
    · simp only [h, beq_iff_eq, ↓reduceIte]
      rw [Nat.add_assoc, b5_next]
  · rw [hm'.regs .X7 _ h7]; rfl
  · rw [hm'.regs .X8 _ h8, hxx, load_wordB (baseF m m0) hT.c392]
  · rw [hm'.regs .X10 _ h10]
    show (Env.ofMachine m (regsF m0)).base 0 + BitVec.ofInt 64 432 = _
    rw [baseF]; rfl
  · rw [hm'.regs .X12 _ h12]; rfl

end

end NativeRustcArm.WotsLeaf
