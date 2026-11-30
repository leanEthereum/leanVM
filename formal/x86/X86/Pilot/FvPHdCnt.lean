module

public import X86.Pilot.FvPHdModel
public import X86.Pilot.FvPHdWalks
public import X86.Pilot.FvPPop

/-!
# `leanvm_fv_prove`'s guest: the count's check

`cnt_eval`: `w512`'s test of the instruction count `n` (a `u32`) is `popcnt(n) = 1 ∧ n < 2 ^ 30 + 1` negated.
`wordsR_lt`: the header's words are `u32`s.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Pilot.FvPModel X86.Pilot.FvPHdWalks

@[expose] public section

/-- Two byte flags ANDed and tested. -/
theorem andflags (x y : BitVec 64) (u v : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 x (if u then BitVec.ofNat 64 1 else
      BitVec.ofNat 64 0)) (BinOp.apply .merge .W8 y (if v then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(u && v) := by
  cases u <;> cases v <;> simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow] <;> decide

/-- **The count's test.** -/
theorem cnt_eval [Labels] (env : Sym.Env) {n : Nat} (h : env.load 0 48 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    cntS.eval env = !(decide (n < 2 ^ 30 + 1) && decide ((BitVec.ofNat 32 n).cpop.toNat = 1)) := by
  have hl : low .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq
    simp [low, Nat.mod_eq_of_lt hn, Width.bits]
  simp only [cntS, SBool.eval, Sym.eval, h]
  rw [andflags]
  congr 2
  · simp only [CmpOp.apply, hl]
    rw [show low Width.W32 1073741825#64 = 1073741825#32 from by decide]
    simp [BitVec.ult, Nat.mod_eq_of_lt hn]
  · simp only [CmpOp.apply, UnOp.apply, hl]
    have e : ∀ x : BitVec 32, low Width.W32 (ext Width.W32 x) = x := fun x => by
      apply BitVec.eq_of_toNat_eq
      simp [low, ext, Width.bits]
    rw [e, show low Width.W32 1#64 = 1#32 from by decide]
    by_cases hx : (BitVec.ofNat 32 n).cpop.toNat = 1
    · have : (BitVec.ofNat 32 n).cpop = 1#32 := BitVec.eq_of_toNat_eq (by rw [hx]; rfl)
      rw [this]; rfl
    · rw [decide_eq_false hx, beq_eq_false_iff_ne]
      exact fun e => hx (by rw [e]; rfl)

theorem chunks_le : ∀ n (bs : List UInt8), ∀ c ∈ chunks 4 n bs, c.length ≤ 4
  | 0, _, c, h => by simp [chunks] at h
  | n + 1, bs, c, h => by
    simp only [chunks, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [List.length_take]; omega
    · exact chunks_le n _ c h

/-- **Words read are `u32`s.** -/
theorem wordsR_lt {n : Nat} {g g' : List UInt8} {w : List Nat} (h : (wordsR n).run g = some (w, g')) :
    ∀ x ∈ w, x < 2 ^ 32 := by
  obtain ⟨bs, g1, -, h2⟩ := run_bind.mp h
  obtain ⟨rfl, -⟩ := run_pure.mp h2
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
  have := natOfBytes_lt c
  have hl := chunks_le n bs c hc
  exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))

theorem getD_lt {l : List Nat} (h : ∀ x ∈ l, x < 2 ^ 32) (i : Nat) : l.getD i 0 < 2 ^ 32 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

end

end X86.Pilot.FvPHd
