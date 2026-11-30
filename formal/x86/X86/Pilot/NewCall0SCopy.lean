module

public import X86.Pilot.NewCall0XCopy

/-!
# Bytes moved, through byte assemblies under truncations

`byteSrcY`: `NewCall0XCopy.byteSrcX` with `Sym.byteSrc`'s truncations, zero extensions and merges taken over its
forms too, so a byte assembly a narrow load built and a narrow store truncated is placed. `copyY` is `copyOk` over
it; `Match.copyY` makes it a fact about memory.
-/

namespace X86.Pilot.NewCall0SCopy

open X86 X86.Sym X86.Pilot.NewCall0XCopy

@[expose] public section

/-- Byte `t` of `v` as a byte of a region's initial memory. -/
def byteSrcY : Sym → Nat → Option (Nat × Nat)
  | .load r o w, t => if t < w ∧ w ≤ 8 then some (r, o + t) else none
  | .un .trunc w x, t => if t < w.bytes then byteSrcY x t else none
  | .un (.zext w') w x, t => if t < w'.bytes ∧ t < w.bytes then byteSrcY x t else none
  | .un (.bytes k 1) _ x, t => if t = 0 then byteSrcY x k else none
  | .bin .merge w x y, t => if t < w.bytes then byteSrcY y t else byteSrcY x t
  | .bin .add .W64 a (.bin .shl .W64 b (.lit 8)), t =>
    if isByte a then (if t = 0 then byteSrcY a 0 else if t < 8 then byteSrcY b (t - 1) else none) else none
  | _, _ => none

/-- `copyOk` over `byteSrcY`. -/
def copyY (ws : List Write) (d dOff s sOff n : Nat) : Bool :=
  (List.range n).all fun i => match findWrite d (dOff + i) ws with
    | some (v, t) => byteSrcY v t == some (s, sOff + i)
    | none => false

/-- Bytes copied byte by byte. -/
theorem cpy_bytes {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ j < n, d'.get? (a' + BitVec.ofNat 64 j) = some ((d.get? (a + BitVec.ofNat 64 j)).getD 0)) :
    bytesOf d' a' n = bytesOf d a n :=
  List.map_congr_left fun j hj => by rw [h j (List.mem_range.mp hj)]; rfl

variable [Labels] {env : Env}

/-- **A byte `byteSrcY` places is that byte of initial memory.** -/
theorem byteSrcY_eval {v : Sym} {t r o : Nat} (h : byteSrcY v t = some (r, o)) :
    byteOf (v.eval env) t = (env.mem0.get? (env.base r + BitVec.ofNat 64 o)).getD 0 := by
  unfold byteSrcY at h
  split at h
  · split at h
    · rename_i hw
      cases h
      exact byteOf_load hw.1 hw.2
    · cases h
  · split at h
    · rename_i ht
      rw [← byteSrcY_eval h]
      exact byteOf_trunc _ _ ht
    · cases h
  · split at h
    · rename_i ht
      rw [← byteSrcY_eval h]
      exact byteOf_zext _ _ _ ht.1 ht.2
    · cases h
  · split at h
    · rename_i ht
      subst ht
      rw [← byteSrcY_eval h]
      exact byteOf_bytes1 _ _
    · cases h
  · split at h
    · rename_i ht
      rw [← byteSrcY_eval h]
      exact byteOf_merge_lo _ _ _ ht
    · rename_i ht
      rw [← byteSrcY_eval h]
      exact byteOf_merge_hi _ _ _ ht
  · rename_i a b
    split at h
    · rename_i ha
      have hA : (a.eval env).toNat < 256 := by
        match a, ha with
        | .un (.bytes _ 1) _ _, _ =>
          show (X86.Sym.bytesOf _ _ 1).toNat < 256
          rw [X86.Sym.bytesOf, BitVec.toNat_ofNat]
          exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.mod_lt _ (by decide))
      have ev : (Sym.bin .add .W64 a (.bin .shl .W64 b (.lit 8))).eval env = a.eval env + b.eval env <<< 8 := by
        show BinOp.apply .add .W64 (a.eval env) (BinOp.apply .shl .W64 (b.eval env) (BitVec.ofNat 64 8)) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rfl
      rw [ev]
      split at h
      · rename_i ht
        subst ht
        rw [byteOf_asm0 hA]
        exact byteSrcY_eval h
      · split at h
        · rename_i ht0 ht
          obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
          rw [byteOf_asm hA (by omega)]
          exact byteSrcY_eval h
        · cases h
    · cases h
  · cases h

/-- **A copy**: where `copyY` holds of a state's writes, each byte of the destination range is the source range's
byte in initial memory. -/
theorem Match.copyY {S : SState} {m : MachineData} (hm : Match env S m) {d dOff s sOff n : Nat}
    (h : copyY S.mem d dOff s sOff n = true) {bd bs : BitVec 64} {szd szs : Nat}
    (hd : env.regions[d]? = some (bd, szd)) (hdn : dOff + n ≤ szd) (hs : env.regions[s]? = some (bs, szs))
    {i : Nat} (hi : i < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dOff + i)) =
      some ((env.mem0.get? (bs + BitVec.ofNat 64 (sOff + i))).getD 0) := by
  rw [hm.mem d bd szd hd (dOff + i) (by omega)]
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  unfold memByte
  split at hc
  · rename_i v t hf
    simp only [hf]
    rw [beq_iff_eq] at hc
    rw [byteSrcY_eval hc, Env.base_eq hs]
  · cases hc

end

end X86.Pilot.NewCall0SCopy
