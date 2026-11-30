module

public import X86.Pilot.LeafBalanceLayerChi
public import X86.Pilot.LeafBalanceLW
public import X86.Spec.Bytes

/-!
# `prove_balance`: the tops popped, the pieces

The step `stepS` as `stepOf`, the tops' offsets (`offS_eval`), the traps' conditions, a byte of a word (`wordN1_mod`),
the levels' blocks before and after a pop (`levBlks_pop`), the tops (`popL_getD`), and `FW` for walks that write
`LC`'s ranges but miss the fixed words (`limFix`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLW
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- **The step the walk computes.** -/
theorem stepS_eval [Labels] (E : Env) {len mu : Nat} (h12 : E.regs .r12 = BitVec.ofNat 64 len) (hlen : len < 2 ^ 64)
    (hmu : E.load 0 112 1 = BitVec.ofNat 64 (mu % 256)) :
    stepS.eval E = BitVec.ofNat 64 (if len = 0 ∧ mu % 2 = 1 then 1 else 2) := by
  have c1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)).eval E = decide (len = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, h12]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen] at this
      exact this
    · intro h; rw [h]
  have c2 : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 112 1) (.lit 1)) (.lit 0)).eval E = decide (mu % 2 = 0) := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hmu]
    simp only [low, ext, Width.bits]
    have : ((BitVec.ofNat 64 (mu % 256)).setWidth 8 &&& (BitVec.ofNat 64 1).setWidth 8).toNat = mu % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.and_one_is_mod]
      omega
    generalize (BitVec.setWidth 8 (BitVec.ofNat 64 (mu % 256)) &&& BitVec.setWidth 8 1#64) = X at this ⊢
    have e : BitVec.setWidth 8 (BitVec.setWidth 64 X) = X := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have := X.isLt
      omega
    rw [e, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      rw [h] at this
      simp at this
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [this, h]
      rfl
  have c1' : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0))).eval E =
      !decide (len = 0) := by
    show (!(SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r12) (.reg .r12)) (.lit 0)).eval E) = _
    rw [c1]
  unfold stepS ne12 ev80
  simp only [Sym.eval, c1', c2]
  simp only [BinOp.apply, UnOp.apply, Gf2.low8_replaceLow]
  by_cases h1 : len = 0 <;> rcases Nat.mod_two_eq_zero_or_one mu with h2 | h2 <;> simp [h1, h2] <;> decide

/-- **A top's offset**: `48 (len - 1)`. -/
theorem offS_eval [Labels] (E : Env) (t : Nat) {len : Nat} (hl : E.load 0 (1776 + 24 * t) 8 = BitVec.ofNat 64 len)
    (h1 : 1 ≤ len) (h2 : 48 * len < 2 ^ 64) : (offS t).eval E = BitVec.ofNat 64 (48 * (len - 1)) := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BinOp.apply .sub .W64 (E.load 0 (1776 + 24 * t) 8)
    (BitVec.ofNat 64 1)) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (E.load 0 (1776 + 24 * t) 8)
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  rw [hl]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  have e1 : (2 ^ 64 - 1 % 2 ^ 64 + len % 2 ^ 64) % 2 ^ 64 = len - 1 := by omega
  rw [e1]
  omega

/-- An empty level's trap. -/
theorem zeroS_of [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = true) : x.eval E = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self, beq_iff_eq] at h
  exact h

/-- A `None` top's trap. -/
theorem negS_of [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 x (.lit 18446744073709551615)).eval E = true) :
    x.eval E = BitVec.ofNat 64 18446744073709551615 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
  exact h

/-- One byte of a word. -/
theorem wordN1_mod {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2 ^ 64)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 (v % 256) := by
  have hb : ∀ i < 1, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 1 _ hb, Option.getD_some]
  simp [Int.ofBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  rw [show ((v : Int) % 256) = ((v % 256 : Nat) : Int) by omega]
  exact BitVec.ofInt_natCast ..

/-- **The levels' blocks of `n + 1` levels**: the first `n`'s, then the top's. -/
theorem levBlks_pop (d : DataMem) (v : BitVec 64) {n : Nat} (hn : lenAt d v = n + 1) :
    levBlks d v = (blkR d v 48 :: (List.range n).flatMap fun i => lvBlks d (at' (ptrAt d v) (48 * i))) ++
      lvBlks d (at' (ptrAt d v) (48 * n)) := by
  unfold levBlks
  rw [hn, List.range_succ, List.flatMap_append]
  simp

/-- A tree's top. -/
theorem popL_getD (ls : List (List (List V × Ones))) (t : Nat) :
    ((popL ls).rows.getD t [], (popL ls).ones.getD t []) =
      (((ls.getD t []).getLast?.map (·.1)).getD [], ((ls.getD t []).getLast?.map (·.2)).getD []) := by
  unfold popL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ls[t]? <;> rfl

theorem getLast_pair {l : List (List V × Ones)} {n : Nat} (hn : l.length = n + 1) :
    ((l.getLast?.map (·.1)).getD [], (l.getLast?.map (·.2)).getD []) = l[n]'(by omega) := by
  rw [List.getLast?_eq_getElem?, hn, Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)]
  rfl

/-- The offsets a walk must not write: the fixed words. -/
def avoidF : List (Nat × Nat) := [(80, 88), (176, 192), (400, 408), (656, 664)]

/-- A walk's write ranges in region 0 missing the fixed words. -/
def limFix (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => p.1 == 0 && decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 2400) &&
    avoidF.all fun r => decide (p.2.2 ≤ r.1) || decide (r.2 ≤ p.2.1)

theorem limFix_mem {lim : List (Nat × Nat × Nat)} (h : limFix lim = true) {p : Nat × Nat × Nat} (hp : p ∈ lim) :
    24 ≤ p.2.1 ∧ p.2.2 ≤ 2400 ∧ ∀ r ∈ avoidF, p.2.2 ≤ r.1 ∨ r.2 ≤ p.2.1 := by
  have := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1.1.2, this.1.2, this.2⟩

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

theorem fwF_stack (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true)
    {q : BitVec 64} (hq : FW m lim q) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  obtain ⟨l1, l2, -⟩ := limFix_mem hlim hp
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, -⟩ := b0_toNat hpre hK
  rw [inStack_iff hpre]
  omega

theorem fwF_fix (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) :
    ∀ p ∈ fixW m, ∀ i < 8, ¬FW m lim (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi ⟨w, hw, h1, h2⟩
  obtain ⟨-, -, l3⟩ := limFix_mem hlim hw
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have ho : p.1 = 48 ∨ p.1 = 144 ∨ p.1 = 152 ∨ p.1 = 368 ∨ p.1 = 624 := by
    simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  have e : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (B m).toNat + (p.1 + i) := by
    rw [b_add]; exact fa_toNat hpre (by omega)
  rw [e] at h1 h2
  rcases ho with ho | ho | ho | ho | ho
  · have a := l3 (80, 88) (by simp [avoidF]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (176, 192) (by simp [avoidF]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (176, 192) (by simp [avoidF]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (400, 408) (by simp [avoidF]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]
  · have a := l3 (656, 664) (by simp [avoidF]); simp only [] at a; omega_only [h1, h2, e0, eB, a, ho, hi]

theorem fwF_sv (hpre : Pre C I K m) (hK : 32 ≤ K) {lim : List (Nat × Nat × Nat)} (hlim : limFix lim = true) :
    ∀ p ∈ svWs m, ∀ i < 8, ¬FW m lim (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi ⟨w, hw, h1, h2⟩
  obtain ⟨-, l2, -⟩ := limFix_mem hlim hw
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  obtain ⟨e0, -⟩ := b0_toNat hpre hK
  have ho : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, sa_toNat hpre (by omega)] at h1 h2
  omega

end

end

end X86.Pilot.LeafBalanceLayer
