module

public import NativeRustcX64.TreeFold.Call
public import Bridge.NativeRustcX64.Code.Sphincs.TreeFold.Names

/-!
# Steps of `tree_fold`'s loop (x86-64): what blocks and calls write

A block's writes lie in region 0, the frame (`written_region0`); a callee writes its area and the
stack below its return address (`callee_R_ok`); neither reaches the loop's slots.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

/-- The writes of a block in region 0 lie in the frame at offsets `Q` allows. -/
theorem written_region0 {env : Env} {S : SState} {p b : BitVec 64} {sz : Nat}
    (hr : env.regions[0]? = some (b, sz)) {Q : Nat → Nat → Prop}
    (hS : ∀ w ∈ S.mem, w.r = 0 ∧ Q w.off w.n) (hw : Written env S p) :
    ∃ o n, Q o n ∧ b.toNat + o ≤ p.toNat ∧ p.toNat < b.toNat + o + n := by
  obtain ⟨w, hw, b', sz', hb, h1, h2⟩ := hw
  obtain ⟨hwr, hq⟩ := hS w hw
  rw [hwr, hr] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨w.off, w.n, hq, h1, h2⟩

/-- A frame address that is not a slot, below the pushed registers, is in the stack and not a slot. -/
theorem zone_ok {m0 : MachineData} (g : Geo m0) {p : BitVec 64} {lo hi : Nat}
    (h : (fr m0).toNat + lo ≤ p.toNat ∧ p.toNat < (fr m0).toNat + hi) (hhi : hi ≤ 544)
    (hd : hi ≤ 15 ∨ (42 ≤ lo ∧ hi ≤ 64) ∨ (88 ≤ lo ∧ hi ≤ 544)) :
    Stk m0 p ∧ ¬InvSlot m0 p := by
  have hf := fr_toNat g
  have := g.s
  rw [stk_iff g]
  unfold InvSlot
  omega

/-- A callee's area in the hasher or the frame's scratch, and its stack below the frame. -/
theorem callee_R_ok {m0 st : MachineData} (g : Geo m0) (hsp : reg st .rsp = fr m0) {n' : Nat}
    (hn' : n' ≤ 672) {a : BitVec 64} {len lo : Nat} (ha : a.toNat = (fr m0).toNat + lo)
    (hlo : 88 ≤ lo) (hhi : lo + len ≤ 544) :
    ∀ p, (InRange a len p ∨ InRange (stackBelow st n') n' p) → Stk m0 p ∧ ¬InvSlot m0 p := by
  have hf := fr_toNat g
  have := g.s
  have := g.s8
  have hB := below_frame (st := st) g hsp hn'
  intro p hp
  rw [stk_iff g]
  unfold InvSlot
  rcases hp with hp | hp
  · rw [inRange_iff (by omega)] at hp
    omega
  · rw [inRange_iff (by omega)] at hp
    omega

/-- A loader slot is apart from the stack. -/
theorem got_key [Kraken.Labels] {m0 : MachineData} (hpre : TreeFoldPre m0) (g : Geo m0) {l : Label}
    (hl : l ∈ ["memcpy", "memset"]) : (gotAddr l).toNat + 8 + 1264 ≤ (rspOf m0).toNat ∨
      (rspOf m0).toNat + 8 ≤ (gotAddr l).toNat := by
  have hgot := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hB0 := stackBelow_add (m := m0) (n := treeFoldStack) g.s
  have hu : treeFoldStack = 1264 := rfl
  have := (hgot.1 l hl).2.2.1
  have e0 : (rspOf m0 - BitVec.ofNat 64 treeFoldStack).toNat = (stackBelow m0 treeFoldStack).toNat := rfl
  unfold Apart at this
  omega

theorem got_nowrap [Kraken.Labels] {m0 : MachineData} (hpre : TreeFoldPre m0) {l : Label}
    (hl : l ∈ ["memcpy", "memset"]) : (gotAddr l).toNat + 8 ≤ 2 ^ 64 :=
  (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 l hl).2.1

theorem not_inRange_hasher {m0 st : MachineData} (g : Geo m0) (hrdi : reg st .rdi = fr m0 + 200#64)
    (hrdx : (reg st .rdx).toNat = 344) {c i : Nat} (h : c + i < 200) :
    ¬InRange (reg st .rdi) (reg st .rdx).toNat (fr m0 + BitVec.ofNat 64 c + BitVec.ofNat 64 i) := by
  have hf := fr_toNat g
  have := g.s8
  have hh : (fr m0 + 200#64).toNat = (fr m0).toNat + 200 := toNat_add_ofNat' (by omega)
  rw [hrdi, hrdx]
  intro hin
  rw [inRange_iff (by omega), slot_toNat g (by omega), hh] at hin
  omega

/-- Where a callee's writes lie: below the frame, or in its area. -/
theorem callee_R_bounds {m0 st : MachineData} (g : Geo m0) (hsp : reg st .rsp = fr m0) {n' : Nat}
    (hn' : n' ≤ 672) {a : BitVec 64} {len lo : Nat} (ha : a.toNat = (fr m0).toNat + lo)
    (hl : lo + len ≤ 600) {p : BitVec 64} (hp : InRange a len p ∨ InRange (stackBelow st n') n' p) :
    p.toNat < (fr m0).toNat ∨ ((fr m0).toNat + lo ≤ p.toNat ∧ p.toNat < (fr m0).toNat + lo + len) := by
  have hf := fr_toNat g
  have := g.s
  have := g.s8
  have hB := below_frame (st := st) g hsp hn'
  rcases hp with hp | hp
  · rw [inRange_iff (by omega)] at hp
    omega
  · rw [inRange_iff (by omega)] at hp
    omega

theorem ofNat_add_one (z : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (z + 1) := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, BitVec.ofNat_add]

/-- The sibling at level `z`. -/
@[expose] def sibOf (m : MachineData) (z : Nat) : List UInt8 := bytesOf m.dmem (pAt m + BitVec.ofNat 64 (20 * z)) 20

theorem getD_pathOf (m : MachineData) {z : Nat} (hz : z < nOf m) : (pathOf m).getD z [] = sibOf m z := by
  simp [pathOf, digestsOfMem, sibOf, List.getD_eq_getElem?_getD, List.getElem?_range hz]

variable [Host] {k : Nat}

theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by decide)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb7 (hp : Placed code k) : b7.IsInfixAt Host.prog (k + b7Offset) :=
  b7_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_1 (hp : Placed code k) : Kraken.Labels.label! label_1 = Host.addrOf (k + label_1Offset) :=
  hp.label label_1_at

end

end NativeRustcX64.TreeFold
