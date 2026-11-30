module

public import X86.Pilot.NewCall0SBytes

/-!
# `__aggregate_with`'s witness task (`New_call`): 16-byte frame slots stored at a bounded index

A store at `o + 16 x` with `x` bounded by `n` (`SState.withBound`) leaves one conditional write per slot: slot `k`'s
words are the stored ones where `x = k`, else the slot's own. `slotOk` decides that shape on a walk's state;
`slot_bytes` gives slot `k`'s 16 bytes after the walk: the stored words' where `k` is the index, else the slot's
before; `slot_bytes_ld` for a store of frame bytes.
-/

namespace X86.Pilot.NewCall0SKit19

open X86 X86.Sym X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0XModel

@[expose] public section

/-- Slot `k`'s word at `p` after a store of `v` at index `x`. -/
def slotW (x : Sym) (k p : Nat) (v : Sym) : Sym := .ite (.cmp .eq .W64 x (.lit k)) v (.load 0 p 8)

/-- The `n` slots at `o` of region 0 after a store of the words `v0`, `v8` at index `x`. -/
def slotOk (S : SState) (x : Sym) (n o : Nat) (v0 v8 : Sym) : Bool :=
  (List.range n).all fun k => loadSym S.mem 0 (o + 16 * k) 8 == slotW x k (o + 16 * k) v0 &&
    loadSym S.mem 0 (o + 16 * k + 8) 8 == slotW x k (o + 16 * k + 8) v8

variable [Labels]

theorem eval_slotW {env : Env} {x v : Sym} {X k p : Nat} (hx : x.eval env = BitVec.ofNat 64 X) (hX : X < 2 ^ 64)
    (hk : k < 2 ^ 64) : (slotW x k p v).eval env = if X = k then v.eval env else env.load 0 p 8 := by
  have hcond : (SBool.cmp .eq .W64 x (.lit k)).eval env = decide (X = k) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hx]
    exact ofNat_beq hX hk
  by_cases h : X = k
  · simp only [slotW, Sym.eval, hcond, h, decide_true, ite_true]
  · simp only [slotW, Sym.eval, hcond, h, decide_false, Bool.false_eq_true, ite_false]

/-- **A slot after the store**: the stored words at the index, else its own bytes. -/
theorem slot_bytes {d d1 : MachineData} {b : BitVec 64} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d ((b, 3392) :: R) vars ret) S d1)
    (hwf : (Env.ofMachine d ((b, 3392) :: R) vars ret).WF)
    (hr : S.regions[0]? = some 3392) (hmap : Mapped d.dmem b 3392) (hmap1 : Mapped d1.dmem b 3392)
    {x v0 v8 : Sym} {n o X : Nat} (h : slotOk S x n o v0 v8 = true)
    (hx : x.eval (Env.ofMachine d ((b, 3392) :: R) vars ret) = BitVec.ofNat 64 X) (hXn : X < n)
    (ho : o + 16 * n ≤ 3392) {k : Nat} (hk : k < n) :
    bytesOf d1.dmem (b + BitVec.ofNat 64 (o + 16 * k)) 16 =
      if X = k then lo8 (v0.eval (Env.ofMachine d ((b, 3392) :: R) vars ret)) ++
        lo8 (v8.eval (Env.ofMachine d ((b, 3392) :: R) vars ret))
      else bytesOf d.dmem (b + BitVec.ofNat 64 (o + 16 * k)) 16 := by
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk'
  have e8 : ∀ p, b + BitVec.ofNat 64 p + BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (p + 8) := fun p => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have LD : ∀ p, p + 8 ≤ 3392 → (Env.ofMachine d ((b, 3392) :: R) vars ret).load 0 p 8 =
      word d.dmem (b + BitVec.ofNat 64 p) := fun p hp => load_eq (r := 0) rfl hmap hp
  have hn : n ≤ 2 ^ 64 := by omega
  have w0 := hm.word hwf (r := 0) (o := o + 16 * k) hr rfl (by omega)
  have w8 := hm.word hwf (r := 0) (o := o + 16 * k + 8) hr rfl (by omega)
  rw [hk'.1, eval_slotW hx (by omega) (by omega)] at w0
  rw [hk'.2, eval_slotW hx (by omega) (by omega)] at w8
  rw [bytes16 (mapped_shift hmap1 (o := o + 16 * k) (k := 16) (by omega)), e8, w0, w8]
  by_cases hXk : X = k
  · simp only [hXk, ite_true]
  · simp only [hXk, ite_false]
    rw [bytes16 (mapped_shift hmap (o := o + 16 * k) (k := 16) (by omega)), e8, LD _ (by omega), LD _ (by omega)]

/-- `slot_bytes` for a store of the frame's 16 bytes at `src`. -/
theorem slot_bytes_ld {d d1 : MachineData} {b : BitVec 64} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine d ((b, 3392) :: R) vars ret) S d1)
    (hwf : (Env.ofMachine d ((b, 3392) :: R) vars ret).WF)
    (hr : S.regions[0]? = some 3392) (hmap : Mapped d.dmem b 3392) (hmap1 : Mapped d1.dmem b 3392)
    {x : Sym} {n o src X : Nat} (h : slotOk S x n o (.load 0 src 8) (.load 0 (src + 8) 8) = true)
    (hx : x.eval (Env.ofMachine d ((b, 3392) :: R) vars ret) = BitVec.ofNat 64 X) (hXn : X < n)
    (ho : o + 16 * n ≤ 3392) (hs : src + 16 ≤ 3392) {k : Nat} (hk : k < n) :
    bytesOf d1.dmem (b + BitVec.ofNat 64 (o + 16 * k)) 16 =
      if X = k then bytesOf d.dmem (b + BitVec.ofNat 64 src) 16
      else bytesOf d.dmem (b + BitVec.ofNat 64 (o + 16 * k)) 16 := by
  rw [slot_bytes hm hwf hr hmap hmap1 h hx hXn ho hk]
  have LD : ∀ p, p + 8 ≤ 3392 → (Env.ofMachine d ((b, 3392) :: R) vars ret).load 0 p 8 =
      word d.dmem (b + BitVec.ofNat 64 p) := fun p hp => load_eq (r := 0) rfl hmap hp
  have e8 : b + BitVec.ofNat 64 src + BitVec.ofNat 64 8 = b + BitVec.ofNat 64 (src + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hXk : X = k
  · simp only [hXk, ite_true]
    rw [bytes16 (mapped_shift hmap (o := src) (k := 16) (by omega)), e8]
    show lo8 ((Env.ofMachine d ((b, 3392) :: R) vars ret).load 0 src 8) ++
      lo8 ((Env.ofMachine d ((b, 3392) :: R) vars ret).load 0 (src + 8) 8) = _
    rw [LD _ (by omega), LD _ (by omega)]
  · simp only [hXk, ite_false]

end

end X86.Pilot.NewCall0SKit19
