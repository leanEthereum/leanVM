module

public import NativeRustcArm.WotsLeaf.ChainHeadExec
public import NativeRustcArm.WotsLeaf.ChainKeep

/-!
# The chain loop's head `b6`

From `CI` (chain `i`) `b6` leaves the signature's value `v` at `F + 3128` (`CH`): a digit above 2
(the digit 3) goes to `b5`, the others to `b7`.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustc NativeRustcArm.Sym NativeRustcArm.Hasher NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- The frame and the signature. -/
def regsS (m0 : MachineData) : List (BitVec 64 × Nat) := [(frA m0, 3648), (sigA m0, 1296)]

/-- Chain `i`'s digit. -/
def digit (m0 : MachineData) (i : Nat) : Nat := ((digOf m0).getD i 0).toNat

/-- Chain `i`'s signature value. -/
def sigVal (m0 : MachineData) (i : Nat) : List UInt8 := bytesOf m0.dmem (sigA m0 + BitVec.ofNat 64 (18 * i)) 18

/-- After the head: chain `i`, digit `pos`, the value `v` at `F + 3128`. -/
structure CH (m0 m : MachineData) (i pos : Nat) (v : List UInt8) : Prop extends CB m0 m where
  x19 : (m.regs.getXReg .X19).toBitVec = BitVec.ofNat 64 i
  x28 : (m.regs.getXReg .X28).toBitVec = BitVec.ofNat 64 pos
  cur : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 3128) v
  ends : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 1800) (endsBefore m0 i)

end

public section

theorem digit_le (m0 : MachineData) (i : Nat) : digit m0 i ≤ 3 := by
  unfold digit digOf Sphincs.digits
  by_cases h : i < 72
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h, Option.map_some,
      Option.getD_some]
    have : ∀ b : UInt8, (b &&& 3).toNat ≤ 3 := by decide
    exact this _
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show (List.map _ (List.range 72)).length ≤ i by simp; omega)]

variable [Labels]

theorem written_fr {m0 m : MachineData} (hpre : WotsLeafPre m0) {regions : List (BitVec 64 × Nat)}
    (h0 : regions[0]? = some (frA m0, 3648)) {S : SState} {o n : Nat} (hon : o + n ≤ 3648)
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n) {a : BitVec 64}
    (h : Written (Env.ofMachine m regions) S a) : InRange (frA m0 + BitVec.ofNat 64 o) n a := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hr, ho1, ho2⟩ := hS w hw
  rw [hr] at hb
  simp only [Env.ofMachine_regions] at hb
  have := Option.some.inj (hb.symm.trans h0)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
  rw [inRange_iff (by rw [toNat_add_ofNat' (by omega)]; omega), toNat_add_ofNat' (by omega)]
  omega

theorem wfS {m0 m : MachineData} (hpre : WotsLeafPre m0) (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regsS m0)).WF := by
  have g := geo_of hpre
  have hf := frA_toNat g
  have hs := g.s
  have hl := m0.regs.SP.toBitVec.isLt
  have e : m0.regs.SP.toBitVec.toNat = m0.regs.SP.toNat := rfl
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hMs, hNs, -⟩ := hpre'
  have hgs := g.gs
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame0 hpre i hi), ?_⟩, ⟨fun i hi ↦ hk _ (hMs i hi), hNs⟩, trivial⟩ ?_
  · show (frA m0).toNat + 3648 ≤ 2 ^ 64
    omega
  · simp only [Env.ofMachine_regions, regsS, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, List.Pairwise.nil, and_true]
    refine ⟨?_, fun _ h ↦ h.elim⟩
    unfold Apart
    dsimp only [sigA]
    omega


omit [Labels] in
theorem length_th (seed a m : List UInt8) : (Sphincs.th seed a m).length = 18 := by
  simp [Sphincs.th, length_hashBytes]

omit [Labels] in
theorem length_chain (seed : List UInt8) (key : Sphincs.OtsKey) (i s n : Nat) (v : List UInt8)
    (hv : v.length = 18) : (Sphincs.chain seed key i s n v).length = 18 := by
  unfold Sphincs.chain
  generalize List.range' s n = l
  induction l generalizing v with
  | nil => exact hv
  | cons p l ih => exact ih _ (length_th _ _ _)

omit [Labels] in
theorem length_sigVal (m0 : MachineData) (i : Nat) : (sigVal m0 i).length = 18 :=
  length_bytesOf _ _ _

omit [Labels] in
theorem digestsOfMem_getD (m0 : MachineData) {i : Nat} (hi : i < 72) :
    (digestsOfMem m0.dmem (sigA m0) 72).getD i [] = sigVal m0 i := by
  simp [digestsOfMem, sigVal, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]

omit [Labels] in
theorem length_chainEnd (m0 : MachineData) {i : Nat} (hi : i < 72) : (chainEnd m0 i).length = 18 := by
  unfold chainEnd
  rw [digestsOfMem_getD m0 hi]
  exact length_chain _ _ _ _ _ _ (length_sigVal m0 i)

omit [Labels] in
theorem length_endsBefore (m0 : MachineData) {i : Nat} (hi : i ≤ 72) : (endsBefore m0 i).length = 18 * i := by
  induction i with
  | zero => rfl
  | succ n ih =>
    unfold endsBefore at *
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.length_append, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    rw [ih (by omega), length_chainEnd m0 (by omega)]
    omega

omit [Labels] in
theorem baseS0 (m m0 : MachineData) : (Env.ofMachine m (regsS m0)).base 0 = frA m0 :=
  Env.base_ofMachine m _ _ rfl

omit [Labels] in
theorem baseS1 (m m0 : MachineData) : (Env.ofMachine m (regsS m0)).base 1 = sigA m0 :=
  Env.base_ofMachine m _ _ rfl

/-- The digit's load is its byte. -/
theorem eval_dig {m0 m : MachineData} (hD : BytesAt m.dmem (frA m0 + BitVec.ofNat 64 432) (digOf m0))
    {i : Nat} (hi : i < 72) :
    Sym.eval (Env.ofMachine m (regsS m0)) (dig i) = BitVec.ofNat 64 (digit m0 i) := by
  have hDl : (digOf m0).length = 72 := by simp [digOf, Sphincs.digits]
  have h1 := hD i (by omega)
  rw [addr_add_add] at h1
  show (Env.ofMachine m (regsS m0)).load 0 (432 + i) 1 = _
  rw [env_load_eq, baseS0]
  show BitVec.ofNat 64 (leNat [(m.dmem.get? (frA m0 + BitVec.ofNat 64 (432 + i) + BitVec.ofNat 64 0)).getD 0]) = _
  rw [leNat_one, show frA m0 + BitVec.ofNat 64 (432 + i) + BitVec.ofNat 64 0 = frA m0 + BitVec.ofNat 64 (432 + i) by simp, h1]
  simp [digit, getElem_eq_getD]

end

end NativeRustcArm.WotsLeaf
