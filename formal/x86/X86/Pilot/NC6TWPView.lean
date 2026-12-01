module

public import X86.Pilot.TWPDisp
public import X86.Pilot.NC6Kit

/-!
# `New_call_6` under `write_pairs`' dispatch: the task's view of the closure

At a range's entry `m1` from a dispatch entry `md` that `write_pairs` makes from its entry `m` (`TWP.DAt`), the
closure's words the task reads are `write_pairs`' frame words (`TWP.clW`), so its inputs are `write_pairs`' (`view`).
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Cfg (lt64)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

/-- Chunk `i`'s rows: `min(3200, len - 3200 i)`. -/
def rL (m : MachineData) (i : Nat) : Nat := min 3200 (len m - 3200 * i)

/-- The task's inputs at its entry `m1`, as `write_pairs`' at its entry `m`. -/
structure View (m : MachineData) (q : BitVec 64) (s e : Nat) (m1 : MachineData) : Prop where
  s : NC6Model.sOf m1 = s
  e : NC6Model.eOf m1 = e
  cl : NC6Model.clOf m1 = B0 m + BitVec.ofNat 64 216
  nP : NC6Model.nP m1 = B0 m + BitVec.ofNat 64 120
  bP : NC6Model.bP m1 = B0 m + BitVec.ofNat 64 128
  fc : NC6Model.fc m1 = B0 m + BitVec.ofNat 64 200
  sl : NC6Model.slP m1 = q
  nN : NC6Model.nN m1 = nC m
  bN : NC6Model.bN m1 = nT m
  vP : NC6Model.vP m1 = B0 m + BitVec.ofNat 64 168
  cP : NC6Model.cP m1 = B0 m + BitVec.ofNat 64 136
  oP : NC6Model.oP m1 = outP m
  wd : NC6Model.wd m1 = 3200
  oLen : NC6Model.oLen m1 = len m
  cnt : NC6Model.cnt m1 = nC m
  sm : NC6Model.smP m1 = reg m .rsi
  src : NC6Model.srcP m1 = reg m .rdx
  eqP : NC6Model.eqP m1 = reg m .r9
  eqN : NC6Model.eqN m1 = (TWP.eqN m).toNat

theorem View.lo {m m1 : MachineData} {q : BitVec 64} {s e : Nat} (hv : View m q s e m1) (b : Nat) :
    NC6Model.lo m1 b = blk m b := by
  unfold NC6Model.lo blk
  rw [hv.nN, hv.bN, Nat.mul_comm]

theorem View.rowsA {m m1 : MachineData} {q : BitVec 64} {s e : Nat} (hv : View m q s e m1) (i : Nat) :
    NC6Model.rowsA m1 i = rowA m i := by
  unfold NC6Model.rowsA rowA
  rw [hv.oP, hv.wd, show 16 * (3200 * i) = 51200 * i by omega]

theorem View.rowsL {m m1 : MachineData} {q : BitVec 64} {s e : Nat} (hv : View m q s e m1) (i : Nat) :
    NC6Model.rowsL m1 i = rL m i := by
  unfold NC6Model.rowsL rL
  rw [hv.wd, hv.oLen]

theorem View.slotA {m m1 : MachineData} {q : BitVec 64} {s e : Nat} (hv : View m q s e m1) (b : Nat) :
    NC6Model.slotA m1 b = q + BitVec.ofNat 64 (64 * b) := by
  unfold NC6Model.slotA
  rw [hv.sl]

section
variable [AllocModel] [XHostV]

/-- **The task's view** at a range's entry. -/
theorem view {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat} (h : TWP.Pre D X m)
    (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1) (hs : s < e) (he : e ≤ nOf md) :
    View m q s e m1 := by
  have hN := nums h
  have r16 := hN.r16
  have bN := hN.bN
  have zR := hN.zR
  have z336 := hN.z336
  have c57 := hN.c57
  have t128 := hN.t128
  have l60 := hN.l60
  have hn : NoWrap (B0 m + BitVec.ofNat 64 120) 136 := by
    unfold NoWrap
    rw [b0add h (by decide)]
    omega
  have hw : ∀ o, 120 ≤ o → o + 8 ≤ 256 → ∀ v, (o, v) ∈ clW m q → word m1.dmem (B0 m + BitVec.ofNat 64 o) = v :=
    fun o h1 h2 v hv => by
      have e1 : B0 m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 120 + BitVec.ofNat 64 (o - 120) := by
        rw [← add_ofNat_add, Nat.add_sub_cancel' h1]
      rw [e1, word_of_agree hn (by omega) fun p hp => hi.shared p (.inl (.inl hp)), ← e1]
      exact hD.words _ hv
  have hnd : nOf md = nT m := hD.n
  have hcl : NC6Model.clOf m1 = B0 m + BitVec.ofNat 64 216 := hi.data.trans hD.data
  have hcw : ∀ o, o + 8 ≤ 40 → NC6Model.cw m1 o = word m1.dmem (B0 m + BitVec.ofNat 64 (216 + o)) := fun o _ => by
    unfold NC6Model.cw
    rw [hcl, ← add_ofNat_add]
  have hfc : NC6Model.fc m1 = B0 m + BitVec.ofNat 64 200 := by
    unfold NC6Model.fc
    rw [hcw 24 (by decide)]
    exact hw 240 (by decide) (by decide) _ (by simp [clW])
  have hvP : NC6Model.vP m1 = B0 m + BitVec.ofNat 64 168 := by
    unfold NC6Model.vP
    rw [hfc]
    exact hw 200 (by decide) (by decide) _ (by simp [clW])
  have hcP : NC6Model.cP m1 = B0 m + BitVec.ofNat 64 136 := by
    unfold NC6Model.cP
    rw [hfc, ← add_ofNat_add]
    exact hw 208 (by decide) (by decide) _ (by simp [clW])
  have hvw : ∀ o, o + 8 ≤ 32 → NC6Model.vw m1 o = word m1.dmem (B0 m + BitVec.ofNat 64 (168 + o)) := fun o _ => by
    unfold NC6Model.vw
    rw [hvP, ← add_ofNat_add]
  have hkw : ∀ o, o + 8 ≤ 32 → NC6Model.kw m1 o = word m1.dmem (B0 m + BitVec.ofNat 64 (136 + o)) := fun o _ => by
    unfold NC6Model.kw
    rw [hcP, ← add_ofNat_add]
  have hnP : NC6Model.nP m1 = B0 m + BitVec.ofNat 64 120 := by
    unfold NC6Model.nP; rw [hcw 8 (by decide)]; exact hw 224 (by decide) (by decide) _ (by simp [clW])
  have hbP : NC6Model.bP m1 = B0 m + BitVec.ofNat 64 128 := by
    unfold NC6Model.bP; rw [hcw 16 (by decide)]; exact hw 232 (by decide) (by decide) _ (by simp [clW])
  refine ⟨?_, ?_, hcl, hnP, hbP, hfc, ?_, ?_, ?_, hvP, hcP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (reg m1 .rsi).toNat = s; rw [hi.start]; exact lt64 (by omega)
  · show (reg m1 .rdx).toNat = e; rw [hi.stop]; exact lt64 (by omega)
  · unfold NC6Model.slP; rw [hcw 32 (by decide)]; exact hw 248 (by decide) (by decide) _ (by simp [clW])
  · unfold NC6Model.nN; rw [hnP, hw 120 (by decide) (by decide) (BitVec.ofNat 64 (nC m)) (by simp [clW])]
    exact lt64 (by omega)
  · unfold NC6Model.bN; rw [hbP, hw 128 (by decide) (by decide) (BitVec.ofNat 64 (nT m)) (by simp [clW])]
    exact lt64 (by omega)
  · unfold NC6Model.oP; rw [hvw 0 (by decide)]; exact hw 168 (by decide) (by decide) _ (by simp [clW])
  · unfold NC6Model.wd; rw [hvw 8 (by decide), hw 176 (by decide) (by decide) (BitVec.ofNat 64 3200) (by simp [clW])]
    rfl
  · unfold NC6Model.oLen; rw [hvw 16 (by decide), hw 184 (by decide) (by decide) (reg m .r8) (by simp [clW])]
    rfl
  · unfold NC6Model.cnt
    rw [hvw 24 (by decide), hw 192 (by decide) (by decide) (BitVec.ofNat 64 (nC m)) (by simp [clW])]
    exact lt64 (by omega)
  · unfold NC6Model.smP; rw [hkw 0 (by decide)]; exact hw 136 (by decide) (by decide) _ (by simp [clW])
  · unfold NC6Model.srcP; rw [hkw 8 (by decide)]; exact hw 144 (by decide) (by decide) _ (by simp [clW])
  · unfold NC6Model.eqP; rw [hkw 16 (by decide)]; exact hw 152 (by decide) (by decide) _ (by simp [clW])
  · unfold NC6Model.eqN; rw [hkw 24 (by decide), hw 160 (by decide) (by decide) (TWP.eqN m) (by simp [clW])]

end

end

end X86.Pilot.NC6TWP
