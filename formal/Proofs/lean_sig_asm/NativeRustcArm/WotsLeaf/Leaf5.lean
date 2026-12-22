module

public import NativeRustcArm.WotsLeaf.Leaf4
public import NativeRustcArm.WotsLeaf.Epi

/-!
# The leaf's copy to the output (`b41`)

`b41` copies the digits and the leaf to the output after the tag, through the frame's bytes at
`F + 984 .. F + 1044`, and jumps to the epilogue. The environment has the frame and the output as
regions. Each output byte is the tag or a byte of the digits at `F + 144` or of the digest at
`F + 1784` (`b41_out`, by `symByte`): **`stage41`**.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf
  NativeRustcArm.InlineTh

public section

variable [Labels]

/-- A block's writes in the output and the frame's bytes `984 .. 1044`. -/
theorem writtenO {m0 m : MachineData} (hpre : WotsLeafPre m0) {S : SState}
    (hS : ∀ w ∈ S.mem, (w.r = 1 ∧ w.off + w.n ≤ 61) ∨ (w.r = 0 ∧ 984 ≤ w.off ∧ w.off + w.n ≤ 1044))
    {a : BitVec 64} (h : Written (Env.ofMachine m (regsO m0)) S a) :
    InRange (outA m0) 61 a ∨ InRange (frA m0 + BitVec.ofNat 64 984) 60 a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  rcases hS w hw with ⟨hr, hn⟩ | ⟨hr, ho1, ho2⟩
  · rw [hr] at hb
    have hb' : (regsO m0)[1]? = some (outA m0, 61) := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
    left
    have ho' : (outA m0).toNat + 61 ≤ 2 ^ 64 := g.o
    rw [inRange_iff ho']
    omega
  · rw [hr] at hb
    have hb' : (regsO m0)[0]? = some (frA m0, 2336) := rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hb'))
    right
    rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
    omega

theorem keep_fo {m0 : MachineData} (hpre : WotsLeafPre m0) {d d' : DataMem} {c : Nat} {bs : List UInt8}
    (hc : c + bs.length ≤ 2336) (hd : c + bs.length ≤ 984 ∨ 1044 ≤ c)
    (hs : SameOutside d d' (fun p ↦ InRange (outA m0) 61 p ∨ InRange (frA m0 + BitVec.ofNat 64 984) 60 p))
    (h : BytesAt d (frA m0 + BitVec.ofNat 64 c) bs) : BytesAt d' (frA m0 + BitVec.ofNat 64 c) bs := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs0 := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hos := g.os
  have ho : (outA m0).toNat + 61 ≤ 2 ^ 64 := g.o
  have hq : (outA m0).toNat = m0.regs.X0.toBitVec.toNat := rfl
  intro i hi
  have e2 : frA m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i = frA m0 + BitVec.ofNat 64 (c + i) :=
    addr_add_add _ _ _
  rw [e2, hs]
  · rw [← e2]; exact h i hi
  · have hfi := toNat_add_ofNat' (a := frA m0) (i := c + i) (by omega)
    rintro (hr | hr)
    · rw [inRange_iff ho, hfi] at hr
      omega
    · rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega), hfi] at hr
      omega

theorem match41 {m0 m : MachineData} (hpre : WotsLeafPre m0) (hsp : m.regs.SP.toBitVec = frA m0)
    (hx19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1)
    (hx26 : (m.regs.getXReg .X26).toBitVec = frA m0 + BitVec.ofNat 64 1872)
    (hc : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 96) (wordB (outA m0))) :
    Match (Env.ofMachine m (regsO m0)) s41 m := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ Bool.noConfusion h, trivial⟩ ?_ ⟨?_, ?_, trivial⟩
    trivial trivial ⟨?_, trivial⟩
  · show (frA m0).toNat % 16 = 0
    have := g.al
    omega
  · show m.regs.SP.toBitVec = (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0
    rw [baseO0, hsp]; simp
  · exact hx19
  · show (m.regs.getXReg .X26).toBitVec = (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 1872
    rw [baseO0]; exact hx26
  · show (Env.ofMachine m (regsO m0)).load 0 96 8 = (Env.ofMachine m (regsO m0)).base 1 + BitVec.ofInt 64 0
    rw [load_wordB (baseO0 m m0) hc, baseO1]; simp

end

public section

variable [Host] {k : Nat}

/-- **`b41`**: the tag, the digits and the leaf at the output. -/
theorem stage41 (hp : Placed code k) {m0 m : MachineData} {D : List UInt8} (hpre : WotsLeafPre m0)
    (hL : LF m0 m) (hx19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 1)
    (hD : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1784) D) (hDl : D.length = 32) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b33Offset) ∧ Ep m0 st.data ∧
      BytesAt st.data.dmem (outA m0) (1 :: (digOf m0 ++ D.take 20)))
      ⟨m, Host.addrOf (k + b41Offset)⟩ := by
  have g := geo_of hpre
  have hwf := wfO hpre hL.kept
  refine exec_then (hb41 hp) run_b41 hwf (match41 hpre hL.sp hx19 hL.x26 hL.c96) fun st hm1 hpc => ?_
  have hm1' : Match (Env.ofMachine m (regsO m0)) (after b41 s41) st.data := by
    rw [after_eq run_b41]; exact hm1
  have hsp := b41_sp
  rw [after_eq run_b41] at hsp
  have hmem := b41_mem
  have hout := b41_out
  have hb1 : (Env.ofMachine m (regsO m0)).regions[1]? = some (outA m0, 61) := rfl
  have hso : SameOutside m.dmem st.data.dmem (fun p ↦ InRange (outA m0) 61 p ∨
      InRange (frA m0 + BitVec.ofNat 64 984) 60 p) :=
    fun q hq ↦ hm1'.get?_mem0 hwf fun hw ↦ hq (writtenO hpre hmem hw)
  have hD36 : (digOf m0).length = 40 := by simp [digOf, Sphincs.digits]
  have hD18 : (D.take 20).length = 20 := by simp [hDl]
  -- every output byte
  have hbyte : ∀ q (hq : q < 61), st.data.dmem.get? (outA m0 + BitVec.ofNat 64 q) =
      some ((expOut q).eval (Env.ofMachine m (regsO m0))) := by
    intro q hq
    rw [hm1'.mem 1 (outA m0) 61 hb1 q hq]
    simp only [outOk, List.all_eq_true, List.mem_range] at hout
    have hq' := hout q hq
    unfold memByte
    split at hq'
    · rename_i v t hw
      rw [hw]
      simp only [decide_eq_true_eq] at hq'
      show some (byteOf (Sym.eval (Env.ofMachine m (regsO m0)) v) t) = _
      rw [byteOf_eval_of_symByte 40 v t _ hq']
    · exact absurd hq' (by simp)
  have hmemAt : ∀ o, memAt (Env.ofMachine m (regsO m0)) 0 o = (m.dmem.get? (frA m0 + BitVec.ofNat 64 o)).getD 0 :=
    fun o ↦ by rw [memAt, show (Env.ofMachine m (regsO m0)).mem0 = m.dmem from rfl, baseO0]
  have hfin : BytesAt st.data.dmem (outA m0) (1 :: (digOf m0 ++ D.take 20)) := by
    intro i hi
    have hi55 : i < 61 := by simp at hi; omega
    rw [hbyte i hi55]
    congr 1
    unfold expOut
    by_cases h0 : i = 0
    · subst h0; simp [XB.eval, xorAll]
    · by_cases h37 : i < 41
      · have hi1 : i - 1 < (digOf m0).length := by omega
        have := hL.digits (i - 1) hi1
        rw [addr_add_add, show 144 + (i - 1) = 143 + i by omega] at this
        simp only [h0, h37, ↓reduceIte, XB.eval, xorAll, hmemAt, this]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp [List.getElem_append_left (show j < (digOf m0).length by omega)]
      · have hi2 : i - 41 < D.length := by omega
        have := hD (i - 41) hi2
        rw [addr_add_add] at this
        simp only [h0, h37, ↓reduceIte, XB.eval, xorAll, hmemAt, this]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 41 := ⟨i - 41, by omega⟩
        simp [List.getElem_append_right (show (digOf m0).length ≤ j + 40 by omega), hD36]
  refine .done _ ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hfin⟩
  · simp only [Sym.PcOk] at hpc
    rw [hpc]
    exact hp.label label_22_at
  · rw [hm1.sp, hsp]
    show (Env.ofMachine m (regsO m0)).base 0 + BitVec.ofInt 64 0 = _
    rw [baseO0]; simp
  · exact keep_fo hpre (by simp [wordB]) (Or.inl (by simp [wordB])) hso hL.c96
  · intro q hq
    have h1 : 2240 ≤ q.1 ∧ q.1 + 8 ≤ 2336 := by
      simp only [slotList, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> native_decide
    exact keep_fo hpre (by simp [wordB]; omega) (Or.inr (by omega)) hso (hL.slots q hq)
  · exact same_chg hL.same hso (fun p hp ↦ hp.elim (fun h ↦ Or.inl h) (fun h ↦ chg_sub g (by omega) h))
  · exact fun q hq ↦ hm1'.kept hwf q (hL.kept q hq)

end

end NativeRustcArm.WotsLeaf
