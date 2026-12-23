module

public import NativeRustcVmArm.KeccakGkr.InstanceWeights.Exec

/-! Read the selected mask and powers from memory and identify the three stored limbs. -/

namespace NativeRustcVmArm.KeccakGkr.InstanceWeights

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model LeanVM.Parameters
open NativeRustcVmArm.Arrays

public section

theorem xorN_congr {f g : Nat → BitVec 64} (M : Nat) {n : Nat} (h : ∀ b < n, f b = g b) :
    xorN f M n = xorN g M n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorN, ih fun b hb ↦ h b (by omega), h n (by omega)]

theorem iw_size (s : EW) : (keccakInstanceWeights s).size = 16 := by
  simp [keccakInstanceWeights, rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length]

theorem powers_size (b : EW) (n : Nat) : (powers b n).size = n := by
  unfold powers
  suffices ∀ (l : List Nat) (acc : Array EW × EW),
      (l.foldl (fun (acc : Array EW × EW) _ ↦ (acc.1.push acc.2, acc.2 * b)) acc).1.size =
        acc.1.size + l.length by
    rw [this]; simp
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; rw [List.foldl_cons, ih]; simp; omega

theorem powers_bytes_length (s : EW) : ((powers s 24).toList.flatMap NativeRustcVm.ewBytes).length = 576 := by
  have hl : (powers s 24).toList.length = 24 := by rw [Array.length_toList, powers_size]
  rw [NativeRustcVm.length_ewsBytes, hl]

theorem embed_length : (NativeRustcVm.Data.Item.bytes .rmfeEmbed).length = 128 := by native_decide

/-- The indexed little-endian load returns exactly the model's `RMFE_EMBED[j]`. -/
theorem maskLoad_eval {L : Labels} {env : Env} {j : Nat} (hj : j < 16)
    (hr : (env.regs .X11).toNat = j)
    (hmasks : NativeRustcVm.WordsAt env.mem0 (env.base 1) rmfeEmbedW.toList) :
    maskLoad.eval env = (rmfeEmbedW.getD j 0).toBitVec := by
  have hidx : (BitVec.ofInt 64 ((env.regs .X11).apply_mem_extend ⟨.UXTX, .E3⟩)).toNat = 8 * j := by
    simp only [BitVec.apply_mem_extend, BitVec.unsigned, Int.shiftLeft_eq, BitVec.toNat_ofInt, hr]
    omega
  have hj' : j < rmfeEmbedW.toList.length := by simpa [rmfeEmbedW, NativeVm.Equiv.rmfeEmbed_length] using hj
  have hh := NativeRustcVm.WordsAt.getElem hmasks hj'
  simp only [maskLoad, Sym.eval, UnOp.apply, hidx, Nat.zero_add]
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hj', Option.getD_some]
  exact NativeRustcVmArm.Sumcheck.load_word hh

/-- The three actual stores of the iteration encode the selected mask's model weight. -/
theorem item_write {L : Labels} {env : Env} {st : MachineData} {dst : BitVec 64}
    (hm : Match env (after NativeRustcVmArm.Vm.InstanceWeights.b6 (it 12)) st)
    (hreg : env.regions[2]? = some (dst, 24)) {s : EW} {j : Nat} (hj : j < 16)
    (hmask : maskLoad.eval env = (rmfeEmbedW.getD j 0).toBitVec)
    (hpow : NativeRustcVm.EWsAt env.mem0 (env.base 0 + BitVec.ofNat 64 powOff) (powers s 24).toList) :
    NativeRustcVm.EWAt st.dmem dst ((keccakInstanceWeights s).getD j 0) := by
  have hld : ∀ b < 24,
      let p := (powers s 24).getD b 0
      env.load 0 (powOff + 24 * b) 8 = p.c0.toBitVec ∧
        env.load 0 (powOff + 24 * b + 8) 8 = p.c1.toBitVec ∧
        env.load 0 (powOff + 24 * b + 16) 8 = p.c2.toBitVec := by
    intro b hb
    have hb' : b < (powers s 24).toList.length := by simpa [powers_size] using hb
    have h := NativeRustcVm.EWsAt.getElem hpow hb'
    rw [NativeRustcVm.addr_add_add] at h
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hb', Option.getD_some]
    exact load_ew h
  have hword (d : Nat) (hd : d ∈ [0, 8, 16]) (f : EW → UInt64)
      (hf : ∀ x y, f (x + y) = f x ^^^ f y) (h0 : f 0 = 0)
      (hl : ∀ b < 24, env.load 0 (powOff + 24 * b + d) 8 = (f ((powers s 24).getD b 0)).toBitVec) :
      NativeRustcVm.WordAt st.dmem (dst + BitVec.ofNat 64 d) (f ((keccakInstanceWeights s).getD j 0)) := by
    have hw := NativeRustcVmArm.Sumcheck.Match.wordAt_write hm hreg (o := d)
      (by simp at hd; omega) (wordW_findWrite (storeWords d hd))
    have he : (outExpr d).eval env = (f ((keccakInstanceWeights s).getD j 0)).toBitVec := by
      rw [outExpr_eval, hmask, iw_word s hj f hf h0]
      exact xorN_congr _ hl
    rwa [he, UInt64.ofBitVec_toBitVec] at hw
  rw [NativeRustcVm.ewAt_iff]
  refine ⟨?_, hword 8 (by native_decide) EW.c1 (fun _ _ ↦ rfl) rfl (fun b hb ↦ (hld b hb).2.1),
    hword 16 (by native_decide) EW.c2 (fun _ _ ↦ rfl) rfl (fun b hb ↦ (hld b hb).2.2)⟩
  have hw := hword 0 (by native_decide) EW.c0 (fun _ _ ↦ rfl) rfl (fun b hb ↦ (hld b hb).1)
  rwa [NativeRustcVm.addr_add_zero] at hw

end

end NativeRustcVmArm.KeccakGkr.InstanceWeights
