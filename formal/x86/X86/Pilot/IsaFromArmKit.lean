module

public import X86.Pilot.IsaFromEntry2
public import X86.Sym.Gf2

/-!
# `Program::from`: the arms' values

`parts_tag`: an `Op` with tag `t`, its count `cnt t` and its exponents (`t`, then the `u32`s from offset 4).
`wd_tag`: its four words (`wdV`). `wdS_eval`: arm `t`'s stored word `q` (`IsaFromWalks.wdS`) evaluates to `wdV`, the
flag bytes' tests (`mdS`, `ocS`) and `SETcc`'s merge decided over the byte.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym

@[expose] public section

/-- One byte loaded. -/
theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 2 ^ 8 := by
  have h := loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

/-- The tag byte as `withKnownBytes` states it. -/
theorem get?_byteAt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    d.get? (a + BitVec.ofNat 64 (0 + 0)) = some (byteOf (BitVec.ofNat 64 (byteAt d a 0)) 0) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  have hw : wordN d (a + BitVec.ofNat 64 0) 1 = BitVec.ofNat 64 b.toNat := by
    unfold wordN
    rw [loadInt_of_get? _ _ 1 (fun _ => b) fun i hi => by
      rw [show i = 0 by omega, ← add_ofNat_add]
      exact hb, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast]
    simp [Nat.ofBytes, show List.range 1 = [0] from rfl]
  have hb256 := b.toNat_lt
  unfold byteAt
  rw [hw, hb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.ofNat_toNat]

/-- A walk's narrow load of a region. -/
theorem wordN_match [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + n ≤ sz) (hn : n ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) n = (loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The `Op` -/

/-- An `Op`'s words by its tag: `SET`'s immediate, `DEREF`'s mode flags, `KECCAK`'s bools and `out_cells` flags. -/
def wdV (d : DataMem) (a : BitVec 64) (t q : Nat) : BitVec 64 :=
  if t = 2 then (if q = 0 then word d (a + BitVec.ofNat 64 8) else if q = 1 then word d (a + BitVec.ofNat 64 16)
    else 0)
  else if t = 3 then (if q = 0 then flag (byteAt d a 1 = 1) else if q = 1 then flag (byteAt d a 1 = 2) else 0)
  else if t = 5 then (if q = 0 then BitVec.ofNat 64 (byteAt d a 2) else if q = 1 then BitVec.ofNat 64 (byteAt d a 3)
    else if q = 2 then flag (byteAt d a 1 ≠ 0) else flag (byteAt d a 1 = 2))
  else 0

theorem cnt_ge (t : Nat) : 2 ≤ cnt t ∧ cnt t ≤ 9 := by
  unfold cnt
  split <;> (try split) <;> omega

/-- **An `Op` with tag `t`**: its count and exponents. -/
theorem parts_tag {d : DataMem} {a : BitVec 64} {t : Nat} (ht : byteAt d a 0 = t) (h6 : t < 6) :
    (parts (opAt d a)).2.1 = cnt t ∧
      ∀ s < cnt t, (parts (opAt d a)).1.getD s 0 = if s = 0 then t else u32At d a (4 * s) := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by simp only [opAt, ht, parts, cnt]; rfl, fun s hs => ?_⟩
  all_goals
    simp +decide only [cnt, ite_true, ite_false] at hs
    simp only [opAt, ht, parts]
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
  · rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> rfl
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;> rfl
  · rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **An `Op`'s words.** -/
theorem wd_tag {d : DataMem} {a : BitVec 64} (ok : OpOk d a) {t : Nat} (ht : byteAt d a 0 = t) {q : Nat}
    (hq : q < 4) : (parts (opAt d a)).2.2.getD q 0 = wdV d a t q := by
  have h6 := ok.tag
  rw [ht] at h6
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp only [opAt, ht, parts, wdV] <;> try rfl
  all_goals first
    | (have hb := ok.deref ht
       rcases (by omega : byteAt d a 1 = 0 ∨ byteAt d a 1 = 1 ∨ byteAt d a 1 = 2) with h | h | h <;>
         simp [h, DerefMode.fPc, DerefMode.fFp])
    | (obtain ⟨h1, h2, h3⟩ := ok.keccak ht
       first
         | ((rcases (by omega : byteAt d a 2 = 0 ∨ byteAt d a 2 = 1) with h | h <;> simp [h, flag]); done)
         | ((rcases (by omega : byteAt d a 3 = 0 ∨ byteAt d a 3 = 1) with h | h <;> simp [h, flag]); done)
         | ((rcases (by omega : byteAt d a 1 = 0 ∨ byteAt d a 1 = 1 ∨ byteAt d a 1 = 2) with h | h | h <;>
             simp [h, OutCells.flags, flag]); done))

/-! ## The arms' words -/

theorem setS_eval [Labels] (E : Env) (c : SBool) : (setS c).eval E = flag (c.eval E) := by
  show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if c.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  cases c.eval E <;> rfl

theorem md_dec : ∀ b < 256, ∀ c < 3, (low .W8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)) ==
    low .W8 (BitVec.ofNat 64 c)) = decide (b = c) := by decide +kernel

theorem oc_dec : ∀ b < 256, (low .W8 (ext .W8 (low .W8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)) &&&
    low .W8 (UnOp.apply .trunc .W8 (BitVec.ofNat 64 b)))) == low .W8 (BitVec.ofNat 64 0)) = decide (b = 0) := by
  decide +kernel

theorem zx_dec : ∀ b < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by decide +kernel

/-- `mdS = c`: the byte at 1 is `c`. -/
theorem mdS_eq [Labels] {E : Env} {b : Nat} (hb : E.load 1 1 1 = BitVec.ofNat 64 b) (h8 : b < 256) {c : Nat}
    (hc : c < 3) : (SBool.cmp .eq .W8 mdS (.lit c)).eval E = decide (b = c) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (E.regs .rdx) (UnOp.apply .trunc .W8 (E.load 1 1 1)))
    (BitVec.ofNat 64 c) = _
  simp only [CmpOp.apply, BinOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow, hb]
  exact md_dec b h8 c hc

/-- `ocS = c`: the byte at 1 is `c` (the byte at 3 above it). -/
theorem ocS_eq [Labels] {E : Env} {b : Nat} (hb : E.load 1 1 1 = BitVec.ofNat 64 b) (h8 : b < 256) {c : Nat}
    (hc : c < 3) : (SBool.cmp .eq .W8 ocS (.lit c)).eval E = decide (b = c) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (E.load 1 3 1))
    (UnOp.apply .trunc .W8 (E.load 1 1 1))) (BitVec.ofNat 64 c) = _
  simp only [CmpOp.apply, BinOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow, hb]
  exact md_dec b h8 c hc

/-- `ocS & ocS = 0`: the byte at 1 is zero. -/
theorem ocS_zero [Labels] {E : Env} {b : Nat} (hb : E.load 1 1 1 = BitVec.ofNat 64 b) (h8 : b < 256) :
    (SBool.cmp .eq .W8 (.bin .and .W8 ocS ocS) (.lit 0)).eval E = decide (b = 0) := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (E.load 1 3 1))
    (UnOp.apply .trunc .W8 (E.load 1 1 1))) (BinOp.apply .merge .W8 (UnOp.apply (.zext .W8) .W32 (E.load 1 3 1))
    (UnOp.apply .trunc .W8 (E.load 1 1 1)))) (BitVec.ofNat 64 0) = _
  simp only [CmpOp.apply, BinOp.apply]
  rw [X86.Sym.Gf2.low8_replaceLow, hb]
  exact oc_dec b h8

/-- **Arm `t`'s word `q`** is `wdV`, from the instruction's bytes and words as the environment loads them. -/
theorem wdS_eval [Labels] {E : Env} {d : DataMem} {a : BitVec 64} {t q : Nat}
    (b1 : E.load 1 1 1 = BitVec.ofNat 64 (byteAt d a 1)) (b2 : E.load 1 2 1 = BitVec.ofNat 64 (byteAt d a 2))
    (b3 : E.load 1 3 1 = BitVec.ofNat 64 (byteAt d a 3)) (h1 : byteAt d a 1 < 256) (h2 : byteAt d a 2 < 256)
    (h3 : byteAt d a 3 < 256) (k0 : E.load 1 8 8 = word d (a + BitVec.ofNat 64 8))
    (k1 : E.load 1 16 8 = word d (a + BitVec.ofNat 64 16)) (ht : t < 6) (hq : q < 4) :
    (wdS t q).eval E = wdV d a t q := by
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with rfl | rfl | rfl | rfl <;>
    simp +decide only [wdS, wdV, ite_true, ite_false] <;> try rfl
  · exact k0
  · exact k1
  · rw [setS_eval, mdS_eq b1 h1 (by decide)]
  · rw [setS_eval, mdS_eq b1 h1 (by decide)]
  · show UnOp.apply (.zext .W8) .W32 (E.load 1 2 1) = _
    rw [b2, zx_dec _ h2]
  · show UnOp.apply (.zext .W8) .W32 (E.load 1 3 1) = _
    rw [b3, zx_dec _ h3]
  · rw [setS_eval]
    show flag (!(SBool.cmp .eq .W8 (.bin .and .W8 ocS ocS) (.lit 0)).eval E) = _
    rw [ocS_zero b1 h1]
    cases h : decide (byteAt d a 1 = 0) <;> simp_all
  · rw [setS_eval, ocS_eq b1 h1 (by decide)]

end

end X86.Pilot.IsaFrom
