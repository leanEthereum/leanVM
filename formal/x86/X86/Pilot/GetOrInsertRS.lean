module

public import X86.Pilot.GetOrInsertRL

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop, an entry put back

After `slot` gives the new table's slot `jr` for old slot `i`'s key, `wS` writes the entry there: `RC (i + 1)` at the
head (`rStore`).
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

/-- Old slot `i`'s key and value word. -/
def keyI (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + 8))
def valI (m : MachineData) (i : Nat) : BitVec 64 := word m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + 16))
/-- Its slot in the new table. -/
def jr (m : MachineData) (i : Nat) : Nat := slotT (rehashT (tOf m) (szOf m) i) (szOf m) (keyI m i)

/-- What the call and the store write: `slot`'s return slot, the new slot `j`. -/
def XS (m : MachineData) (Q : BitVec 64) (j : Nat) (q : BitVec 64) : Prop :=
  ((G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 16) ∨
    ((Q + BitVec.ofNat 64 (24 * j)).toNat ≤ q.toNat ∧ q.toNat < (Q + BitVec.ofNat 64 (24 * j)).toNat + 24)

section
variable [AllocModel]

theorem szOf_pow {m : MachineData} (hpre : Pre m) : szOf m = 2 ^ (szOf m).log2 := by
  obtain ⟨e, he⟩ := newSize_pow (n := nOf m) (if h0 : nOf m = 0 then .inl h0 else .inr (hpre.pow h0))
  exact pow_log2 he

theorem jr_lt {m : MachineData} (hpre : Pre m) (i : Nat) : jr m i < szOf m := by
  have hp := szOf_pow hpre
  have : 16 ≤ szOf m ∧ 24 * szOf m < 2 ^ 63 := by
    have := hpre.big
    unfold szOf newSize magic at *
    omega
  exact slotT_lt (n := szOf m) hp (by omega) (by omega)

theorem XS_G {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {j : Nat} (hj : j < szOf m) {o w : Nat}
    (ho : o + w ≤ 176) (h16 : 16 ≤ o) {b : Nat} (hb : b < w) :
    ¬XS m Q j (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 b) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qW := N.qW
  have qnw := N.qnw
  have ha : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (G m).toNat + o + b := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  unfold XS
  rw [ha, toNat_add_ofNat _ _ (by omega)]
  omega

theorem XS_H {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {j : Nat} (hj : j < szOf m) {o : Nat} (ho : o + 8 ≤ 32)
    {b : Nat} (hb : b < 8) : ¬XS m Q j (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 b) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have hW := N.hW
  have qh := N.qh
  have hnw := N.hnw
  have qnw := N.qnw
  have ha : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (selfOf m).toNat + o + b := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  unfold XS
  rw [ha, toNat_add_ofNat _ _ (by omega)]
  omega

theorem XS_slot {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {j j' b : Nat} (hj : j < szOf m) (hj' : j' < szOf m)
    (hne : j' ≠ j) (hb : b < 24) : ¬XS m Q j (Q + BitVec.ofNat 64 (24 * j' + b)) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have qW := N.qW
  have qnw := N.qnw
  unfold XS
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

theorem XS_base {m : MachineData} {Q : BitVec 64} (N : NQ m Q) {j : Nat} (hj : j < szOf m) {b : Nat} (hb : b < size) :
    ¬XS m Q j (base + BitVec.ofNat 64 b) := by
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have kG := N.kG
  have qG := N.qG
  have bnw := N.bnw
  have qnw := N.qnw
  unfold XS
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

variable [XHostV]

/-- The store's environment: the frame, the new slot `j`. -/
abbrev ES (m : MachineData) (Q : BitVec 64) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 176), (Q + BitVec.ofNat 64 (24 * j), 24)] (fun _ => 0) 0

omit [XHostV] in
theorem ES_wf {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData}
    (hF : Fresh m.dmem d0.dmem Q (24 * szOf m)) (hk : Kept m.dmem d.dmem) (hk0 : Kept d0.dmem d.dmem) {j : Nat}
    (hj : j < szOf m) : (ES m Q j d).WF := by
  have N := nq_of hpre hF
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have qW := N.qW
  have qnw := N.qnw
  have hqj : (Q + BitVec.ofNat 64 (24 * j)).toNat = Q.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
  have m0 := (stk hpre hk (b := G m) (n := 176) (by omega) (by omega)).1
  have m1 : Mapped d.dmem (Q + BitVec.ofNat 64 (24 * j)) 24 := (hF.2.2.1.shift (by omega)).of_kept hk0
  env_auto

theorem ES_match {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {j : Nat} {d : MachineData}
    (hsp : rspOf d = G m + BitVec.ofNat 64 16) (h15 : reg d .r15 = Q) (hax : reg d .rax = BitVec.ofNat 64 j) :
    Match (ES m Q j d) SS d := by
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gal := g.al
  unfold SS
  refine Match.withAlias ?_ ?_
  · match_auto [hsp]
  · show BinOp.apply .add .W64 (reg d .r15) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (reg d .rax)
      (BinOp.apply .mul .W64 (reg d .rax) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq (b := Q + BitVec.ofNat 64 (24 * j)) (n := 24) rfl, h15, hax]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofInt, Width.bits]
    omega

end

end

end X86.Pilot.GetOrInsert
