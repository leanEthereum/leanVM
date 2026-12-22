module

public import NativeRustcArm.SphincsVerify.Digest.Call

/-!
# Bytes a block copies

A block that stores what it loaded (`copies`, `copy`), stores a literal (`bytesAt_lit`), and small
facts on bytes in memory: their concatenation (`bytesAt_append`), the bytes of a region (`wf_frame_ext`).
-/

namespace NativeRustcArm.SphincsVerifyProof.Digest

open NativeRustc NativeRustc.Sphincs NativeRustcArm.Sym

@[expose] public section

/-- Byte `i` of region `r` is stored from a load of the bytes `o' .. o' + n` of region `r'`. -/
def copies (ws : List Write) (r o r' o' n : Nat) : Bool :=
  (List.range n).all fun i =>
    match findWrite r (o + i) ws with
    | some (.load r'' off k, u) => r'' == r' && off + u == o' + i && decide (u < k) && decide (k ≤ 8)
    | _ => false

end

public section

/-- The concatenation of bytes in memory. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h1 : BytesAt d a xs)
    (h2 : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx]
    exact h1 i hx
  · rw [List.getElem_append_right (by omega)]
    have := h2 (i - xs.length) (by omega)
    rw [Sym.addr_add, show xs.length + (i - xs.length) = i by omega] at this
    exact this

/-- Bytes in memory are mapped. -/
theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi ↦ by rw [h i hi]; rfl

/-- **Bytes stored from loads**: where the newest write of each byte of `o .. o + n` in region
`r` is a load of the bytes `o' .. o' + n` of region `r'` (`copies`), they hold what those held. -/
theorem copy [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o r' o' n : Nat} {B : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (B, sz)) (hle : o + n ≤ sz) (hc : copies S.mem r o r' o' n = true)
    {bs : List UInt8} (hl : bs.length = n)
    (h : BytesAt env.mem0 (env.base r' + BitVec.ofNat 64 o') bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  intro i hi
  have hc := List.all_eq_true.mp hc i (List.mem_range.mpr (hl ▸ hi))
  rw [Sym.addr_add, hm.mem r B sz hb (o + i) (by omega)]
  unfold memByte
  split at hc
  · rename_i r'' off k u hf
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨rfl, hoff⟩, hu⟩, hk⟩ := hc
    rw [hf]
    simp only [Sym.eval, Option.some.injEq]
    rw [Sym.byteOf_load hu hk, hoff, ← Sym.addr_add, h i hi]
    rfl
  · cases hc

/-- **A store of a literal** `v` of `n` bytes: its bytes. -/
theorem bytesAt_lit [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r o n v : Nat} {B : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (B, sz))
    (ho : o + n ≤ sz) (hw : ∀ i < n, findWrite r (o + i) S.mem = some (.lit v, i)) {bs : List UInt8}
    (hbs : (List.range n).map (byteOf (BitVec.ofNat 64 v)) = bs) :
    BytesAt m.dmem (B + BitVec.ofNat 64 o) bs := by
  have := hm.bytesAt_write hb ho (v := .lit v) hw
  rwa [show Sym.eval env (.lit v) = BitVec.ofNat 64 v from rfl, hbs] at this

/-- **A frame and one more region** make a well-formed environment. -/
theorem Run.wf_frame_ext [Kraken.Labels] (r : Run) (hpre : r.Pre) {m : MachineData} (hF : r.Frame m)
    {x : BitVec 64} {k : Nat} (hm : Mapped m.dmem x k) (hw : NoWrap x k)
    (hA : Apart x k (stackBelow r.m0 sphincsStack) sphincsStack) (vars : Nat → BitVec 64) :
    (Env.ofMachine m [(r.base, 16960), (x, k)] vars).WF := by
  have h := r.frame_mapped hpre hF (a := 0) (n := 16960) (by decide)
  rw [Run.off_zero] at h
  refine Env.wf_of ⟨h, ⟨hm, hw⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  have := r.apart_off_ext hpre (a := 0) (n := 16960) (by decide) hA
  rw [Run.off_zero] at this
  exact this

theorem isInfixAt_take {α : Type} {a c : List α} {j : Nat} (h : a.IsInfixAt c j) (n : Nat) :
    (a.take n).IsInfixAt c j := by
  rw [← List.take_append_drop n a] at h
  exact (List.IsInfixAt.append h).1

theorem isInfixAt_drop {α : Type} {a c : List α} {j : Nat} (h : a.IsInfixAt c j) (n : Nat) :
    (a.drop n).IsInfixAt c (j + min n a.length) := by
  rw [← List.take_append_drop n a] at h
  have := (List.IsInfixAt.append h).2
  rw [List.length_take] at this
  exact this

end

end NativeRustcArm.SphincsVerifyProof.Digest
