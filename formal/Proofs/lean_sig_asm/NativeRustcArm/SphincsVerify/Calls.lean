module

public import NativeRustcArm.SphincsVerify.Frame
public meta import NativeRustcArm.Spec.TreeFold
public meta import NativeRustcArm.SphincsVerify.Basic

/-!
# Calls from the frame

`sphincs_verify` calls `memset`, `memcpy`, `Hasher::update` and `Hasher::finalize` on the frame's
bytes (and `Hasher::update` on `r.msgPtr`). Their preconditions from the frame's offsets
(`Run.memset_pre`, `Run.memcpy_pre`, `Run.update_pre`, `Run.update_pre_msg`, `Run.finalize_pre`,
`Run.keccakF_pre`) and postconditions (`Run.memset_out`, `Run.memcpy_out`, `Run.update_out`,
`Run.update_out_msg`, `Run.finalize_out`, `Run.keccakF_out`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc

public section

/-- The bytes `bytesOf` reads where `BytesAt` holds. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

/-- `SameOutside` of a smaller set of changes. -/
theorem SameOutside.mono {d d' : DataMem} {R R' : BitVec 64 → Prop} (h : SameOutside d d' R)
    (hR : ∀ p, R p → R' p) : SameOutside d d' R' := fun p hp ↦ h p fun h' ↦ hp (hR p h')

theorem getXReg_X0 (m : MachineData) : m.regs.getXReg .X0 = m.regs.X0 := rfl
theorem getXReg_X1 (m : MachineData) : m.regs.getXReg .X1 = m.regs.X1 := rfl
theorem getXReg_X2 (m : MachineData) : m.regs.getXReg .X2 = m.regs.X2 := rfl
theorem getXReg_X3 (m : MachineData) : m.regs.getXReg .X3 = m.regs.X3 := rfl
theorem getXReg_X4 (m : MachineData) : m.regs.getXReg .X4 = m.regs.X4 := rfl
theorem getXReg_X5 (m : MachineData) : m.regs.getXReg .X5 = m.regs.X5 := rfl

namespace Run

variable (r : Run) [Labels]

omit [Labels] in
/-- The frame's byte `i` of the bytes at `a`. -/
theorem off_add (a i : Nat) : r.off a + BitVec.ofNat 64 i = r.off (a + i) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

/-- A frame byte outside `a .. a + n` is not in it. -/
theorem not_inRange_off (hpre : r.Pre) {a n o : Nat} (ha : a + n ≤ 16960) (ho : o < 16960)
    (h : o < a ∨ a + n ≤ o) : ¬InRange (r.off a) n (r.off o) := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have h1 := r.off_toNat hpre (a := a) (by omega)
  have h2 := r.off_toNat hpre (a := o) (by omega)
  unfold InRange
  rw [BitVec.toNat_sub, h1, h2]
  omega

/-- A frame byte is not in a callee's stack. -/
theorem not_inRange_below (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {N : Nat}
    (hN : N ≤ calleeStack) {o : Nat} (ho : o < 16960) :
    ¬InRange (stackBelow m N) N (r.off o) := by
  have hb := r.base_toNat hpre
  have := r.m0.regs.SP.toNat_lt
  have hl := r.stackBelow_toNat hpre hF hN
  have h2 := r.off_toNat hpre (a := o) (by omega)
  rw [calleeStack_eq] at hN
  unfold InRange
  rw [BitVec.toNat_sub, h2]
  omega

/-- What a call changes: the frame's bytes `a .. a + n` and the callee's `N` bytes of stack. -/
@[expose] def CallOut (m : MachineData) (a n N : Nat) (p : BitVec 64) : Prop :=
  InRange (r.off a) n p ∨ InRange (stackBelow m N) N p

/-- **The frame's invariant after a call** that changed `CallOut`. -/
theorem frame_of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) (hS : Saved m m')
    {a n N : Nat} (ha : a + n ≤ 16864) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : r.Frame m' :=
  hF.of_post hS hout fun _ hp ↦ hp.elim (r.inRange_off hpre ha) (r.inRange_below hpre hF hN)

theorem not_callOut (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a n N : Nat}
    (ha : a + n ≤ 16960) (hN : N ≤ calleeStack) {o : Nat} (ho : o < 16960)
    (h : o < a ∨ a + n ≤ o) : ¬r.CallOut m a n N (r.off o) :=
  fun hp ↦ hp.elim (r.not_inRange_off hpre ha ho h) (r.not_inRange_below hpre hF hN ho)

/-- **The frame's bytes a call did not change** are kept. -/
theorem bytesAt_of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {a n N : Nat}
    (ha : a + n ≤ 16960) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o : Nat} {bs : List UInt8}
    (ho : o + bs.length ≤ 16960) (hd : o + bs.length ≤ a ∨ a + n ≤ o)
    (h : BytesAt m.dmem (r.off o) bs) : BytesAt m'.dmem (r.off o) bs :=
  bytesAt_of_sameOutside h hout fun i hi ↦ by
    rw [off_add]
    exact r.not_callOut hpre hF ha hN (by omega) (by omega)

/-- `bytesOf` of the frame's bytes a call did not change. -/
theorem bytesOf_of_call (hpre : r.Pre) {m m' : MachineData} (hF : r.Frame m) {a n N : Nat}
    (ha : a + n ≤ 16960) (hN : N ≤ calleeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) {o k : Nat} (ho : o + k ≤ 16960)
    (hd : o + k ≤ a ∨ a + n ≤ o) : bytesOf m'.dmem (r.off o) k = bytesOf m.dmem (r.off o) k := by
  unfold bytesOf
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [hout _ (by rw [off_add]; exact r.not_callOut hpre hF ha hN (by omega) (by omega))]

/-! ## Preconditions -/

/-- **`memset(a, _, n)`**'s precondition. -/
theorem memset_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a n : Nat}
    (h0 : RegIs m .X0 (r.off a)) (h2 : m.regs.X2.toNat = n) (ha : a + n ≤ 16960) :
    MemsetPre m := by
  unfold MemsetPre
  rw [h2, ← getXReg_X0 m, h0]
  exact r.frame_mapped hpre hF ha

/-- **`memcpy(a, b, n)`**'s precondition. -/
theorem memcpy_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a b n : Nat}
    (h0 : RegIs m .X0 (r.off a)) (h1 : RegIs m .X1 (r.off b)) (h2 : m.regs.X2.toNat = n)
    (ha : a + n ≤ 16960) (hb : b + n ≤ 16960) (hd : a + n ≤ b ∨ b + n ≤ a) : MemcpyPre m := by
  simp only [MemcpyPre]
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1]
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ha
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF hb
  exact ⟨m1, m2, w1, w2, r.apart_off hpre ha hb hd⟩

/-- **`Hasher::update(a, b, n)`**'s precondition, the hasher at `a`. -/
theorem update_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a b n : Nat}
    (h0 : RegIs m .X0 (r.off a)) (h1 : RegIs m .X1 (r.off b)) (h2 : m.regs.X2.toNat = n)
    (ha : a + 344 ≤ 16960) (hb : b + n ≤ 16960) (hd : a + 344 ≤ b ∨ b + n ≤ a)
    (hh : ∃ x, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x) : UpdatePre m := by
  simp only [UpdatePre]
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1]
  have hN : updateStack ≤ calleeStack := by native_decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ha
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF hb
  exact ⟨r.stackOk hpre hF hN, r.rcAt hpre hF hN, hh, m1, w1, m2, w2, r.apart_off hpre ha hb hd,
    r.apart_off_below hpre hF ha hN, r.apart_off_below hpre hF hb hN, r.apart_rc hpre ha⟩

/-- **`wots_leaf(o, p, k, x, c, s)`**'s precondition: the output at `o`, the seed at `p`, the key
at `k`, the message at `x`, the signature's chains at `s`, all in the frame. -/
theorem wotsLeaf_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {o p k x s : Nat}
    (h0 : RegIs m .X0 (r.off o)) (h1 : RegIs m .X1 (r.off p)) (h2 : RegIs m .X2 (r.off k))
    (h3 : RegIs m .X3 (r.off x)) (h5 : RegIs m .X5 (r.off s))
    (ho : o + 61 ≤ 16960) (hp : p + 20 ≤ 16960) (hk : k + 24 ≤ 16960) (hx : x + 20 ≤ 16960)
    (hs : s + 800 ≤ 16960)
    (dp : o + 61 ≤ p ∨ p + 20 ≤ o) (dk : o + 61 ≤ k ∨ k + 24 ≤ o) (dx : o + 61 ≤ x ∨ x + 20 ≤ o)
    (ds : o + 61 ≤ s ∨ s + 800 ≤ o) (dpk : p + 20 ≤ k ∨ k + 24 ≤ p)
    (dpx : p + 20 ≤ x ∨ x + 20 ≤ p) (dkx : k + 24 ≤ x ∨ x + 20 ≤ k) : WotsLeafPre m := by
  simp only [WotsLeafPre]
  rw [← getXReg_X0 m, h0, ← getXReg_X1 m, h1, ← getXReg_X2 m, h2, ← getXReg_X3 m, h3,
    ← getXReg_X5 m, h5]
  have hN : wotsLeafStack ≤ calleeStack := le_rfl
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ho
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF hp
  obtain ⟨m3, w3⟩ := r.frame_mapped hpre hF hk
  obtain ⟨m4, w4⟩ := r.frame_mapped hpre hF hx
  obtain ⟨m5, w5⟩ := r.frame_mapped hpre hF hs
  exact ⟨r.stackOk hpre hF hN, r.rcAt hpre hF hN, m1, w1, m2, w2, m3, w3, m4, w4, m5, w5,
    r.apart_off_below hpre hF ho hN, r.apart_off_below hpre hF hp hN,
    r.apart_off_below hpre hF hk hN, r.apart_off_below hpre hF hx hN,
    r.apart_off_below hpre hF hs hN, r.apart_off hpre ho hp dp, r.apart_off hpre ho hk dk,
    r.apart_off hpre ho hx dx, r.apart_off hpre ho hs ds, r.apart_off hpre hp hk dpk,
    r.apart_off hpre hp hx dpx, r.apart_off hpre hk hx dkx, r.apart_rc hpre ho⟩

/-- **`tree_fold(o, s, k, l, p, n)`**'s precondition, `1 ≤ n ≤ 20`. -/
theorem treeFold_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {o s k l p n : Nat}
    (h0 : RegIs m .X0 (r.off o)) (h1 : RegIs m .X1 (r.off s)) (h2 : RegIs m .X2 (r.off k))
    (h3 : RegIs m .X3 (r.off l)) (h4 : RegIs m .X4 (r.off p)) (h5 : m.regs.X5.toNat = n)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 20)
    (ho : o + 20 ≤ 16960) (hs : s + 20 ≤ 16960) (hk : k + 24 ≤ 16960) (hl : l + 20 ≤ 16960)
    (hp : p + 20 * n ≤ 16960)
    (ds : o + 20 ≤ s ∨ s + 20 ≤ o) (dk : o + 20 ≤ k ∨ k + 24 ≤ o)
    (dp : o + 20 ≤ p ∨ p + 20 * n ≤ o) (dlk : l + 20 ≤ k ∨ k + 24 ≤ l) : TreeFoldPre m := by
  simp only [TreeFoldPre]
  rw [h5, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1, ← getXReg_X2 m, h2, ← getXReg_X3 m, h3,
    ← getXReg_X4 m, h4]
  have hN : treeFoldStack ≤ calleeStack := by native_decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ho
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF hs
  obtain ⟨m3, w3⟩ := r.frame_mapped hpre hF hk
  obtain ⟨m4, w4⟩ := r.frame_mapped hpre hF hl
  obtain ⟨m5, w5⟩ := r.frame_mapped hpre hF hp
  exact ⟨hn1, hn2, r.stackOk hpre hF hN, r.rcAt hpre hF hN, m1, w1, m2, w2, m3, w3, m4, w4, m5, w5,
    r.apart_off hpre ho hs ds, r.apart_off hpre ho hk dk, r.apart_off hpre ho hp dp,
    r.apart_off_below hpre hF ho hN, r.apart_off_below hpre hF hs hN,
    r.apart_off_below hpre hF hk hN, r.apart_off_below hpre hF hl hN,
    r.apart_off_below hpre hF hp hN, r.apart_off hpre hl hk dlk⟩

/-- **`Hasher::finalize(o, a)`**'s precondition, the hasher at `a`, the output at `o`. -/
theorem finalize_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {o a : Nat}
    (h0 : RegIs m .X0 (r.off o)) (h1 : RegIs m .X1 (r.off a)) (ho : o + 32 ≤ 16960)
    (ha : a + 344 ≤ 16960) (hd : o + 32 ≤ a ∨ a + 344 ≤ o)
    (hh : ∃ x, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x) : FinalizePre m := by
  simp only [FinalizePre]
  rw [← getXReg_X0 m, h0, ← getXReg_X1 m, h1]
  have hN : finalizeStack ≤ calleeStack := by native_decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ha
  obtain ⟨m2, w2⟩ := r.frame_mapped hpre hF ho
  exact ⟨r.stackOk hpre hF hN, r.rcAt hpre hF hN, hh, m1, w1, m2, w2, r.apart_off hpre ho ha hd,
    r.apart_off_below hpre hF ha hN, r.apart_off_below hpre hF ho hN, r.apart_rc hpre ho⟩

/-- **`keccak_f(a)`**'s precondition. -/
theorem keccakF_pre (hpre : r.Pre) {m : MachineData} (hF : r.Frame m) {a : Nat}
    (h0 : RegIs m .X0 (r.off a)) (ha : a + 200 ≤ 16960) : KeccakFPre m := by
  simp only [KeccakFPre]
  rw [← getXReg_X0 m, h0]
  have hN : keccakFStack ≤ calleeStack := by native_decide
  obtain ⟨m1, w1⟩ := r.frame_mapped hpre hF ha
  exact ⟨r.stackOk hpre hF hN, r.rcAt hpre hF hN, m1, w1, r.apart_off_below hpre hF ha hN,
    r.apart_rc hpre ha⟩

/-! ## Postconditions -/

omit [Labels] in
/-- **After `memset(a, c, n)`**: the `n` bytes `c`, the rest kept. -/
theorem memset_out {m m' : MachineData} {a n : Nat} (h0 : RegIs m .X0 (r.off a))
    (h2 : m.regs.X2.toNat = n) (h : MemsetPost m m') :
    BytesAt m'.dmem (r.off a) (List.replicate n m.regs.X1.toUInt8) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m a n 0) ∧ Saved m m' := by
  simp only [MemsetPost] at h
  rw [h2, ← getXReg_X0 m, h0] at h
  exact ⟨h.2.1, SameOutside.mono h.2.2.1 fun _ hp ↦ Or.inl hp, h.2.2.2⟩

omit [Labels] in
/-- **After `memcpy(a, b, n)`**: the `n` bytes from `b`, the rest kept. -/
theorem memcpy_out {m m' : MachineData} {a b n : Nat} (h0 : RegIs m .X0 (r.off a))
    (h1 : RegIs m .X1 (r.off b)) (h2 : m.regs.X2.toNat = n) (h : MemcpyPost m m') :
    BytesAt m'.dmem (r.off a) (bytesOf m.dmem (r.off b) n) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m a n 0) ∧ Saved m m' := by
  simp only [MemcpyPost] at h
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1] at h
  exact ⟨h.2.1, SameOutside.mono h.2.2.1 fun _ hp ↦ Or.inl hp, h.2.2.2⟩

omit [Labels] in
/-- **After `Hasher::update(a, b, n)`**: the hasher has absorbed the `n` bytes from `b` too, the
rest kept. -/
theorem update_out {m m' : MachineData} {a b n : Nat} (h0 : RegIs m .X0 (r.off a))
    (h1 : RegIs m .X1 (r.off b)) (h2 : m.regs.X2.toNat = n) (h : UpdatePost m m') :
    (∀ x, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x →
      Keccak.HasherHolds (bytesOf m'.dmem (r.off a) 344) (x ++ bytesOf m.dmem (r.off b) n)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m a 344 updateStack) ∧ Saved m m' := by
  simp only [UpdatePost] at h
  rw [h2, ← getXReg_X0 m, h0, ← getXReg_X1 m, h1] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

omit [Labels] in
/-- **After `Hasher::finalize(o, a)`**: the 32 bytes at `o` the hasher's digest, the rest kept. -/
theorem finalize_out {m m' : MachineData} {o a : Nat} (h0 : RegIs m .X0 (r.off o))
    (h1 : RegIs m .X1 (r.off a)) (h : FinalizePost m m') :
    BytesAt m'.dmem (r.off o) (Keccak.finalize (bytesOf m.dmem (r.off a) 344)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m o 32 finalizeStack) ∧ Saved m m' := by
  simp only [FinalizePost] at h
  rw [← getXReg_X0 m, h0, ← getXReg_X1 m, h1] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

omit [Labels] in
/-- **After `keccak_f(a)`**: the 200 bytes at `a` permuted, the rest kept. -/
theorem keccakF_out {m m' : MachineData} {a : Nat} (h0 : RegIs m .X0 (r.off a))
    (h : KeccakFPost m m') :
    BytesAt m'.dmem (r.off a) (Keccak.keccakF (bytesOf m.dmem (r.off a) 200)) ∧
      SameOutside m.dmem m'.dmem (r.CallOut m a 200 keccakFStack) ∧ Saved m m' := by
  simp only [KeccakFPost] at h
  rw [← getXReg_X0 m, h0] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

end Run

end

end NativeRustcArm.SphincsVerifyProof
