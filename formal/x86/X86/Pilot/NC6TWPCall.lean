module

public import X86.Pilot.NC6TWPPre2

/-!
# `New_call_6` under `write_pairs`' dispatch: each `pair_values` call is a `CallAt`
-/

namespace X86.Pilot.NC6TWP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
open X86.Cfg (lt64)
open X86.End (stackWin)
open X86.Pilot.TransposeProg (mapped_in)
open X86.Pilot.TWP (Ix fam DAt nC nT blk rowA rowN len outP B0 clW nums b0add)

@[expose] public section

variable [AllocModel] [XHostV] {D : Nat} {X : Ix} {m md m1 : MachineData} {q : BitVec 64} {s e : Nat}

omit [AllocModel] [XHostV] in
/-- A byte of the task's stack window, widened from the 12528 bytes below the return address. -/
theorem k12536 {p : BitVec 64} (hs : StackOk m1 12528) (h : InRange (NC6Model.K m1) 12528 p) :
    InRange (NC6Model.K m1) 12536 p := by
  obtain ⟨k1, k2, -⟩ := hs
  have e1 : (NC6Model.K m1).toNat = (rspOf m1).toNat - 12528 := toNat_below k1
  rw [inRange_iff (by rw [e1]; omega), e1] at h
  rw [inRange_iff (by rw [e1]; omega), e1]
  omega

/-- An input's byte is not one the task writes. -/
theorem ro_notXT (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) (hv : View m q s e m1) {p : BitVec 64} (hp : X.ro m p) : ¬NC6Model.XT m1 p := by
  obtain ⟨h1, -, h3⟩ := h.ro p hp
  unfold NC6Model.XT
  rw [hv.s, hv.e, hv.slotA, hv.lo, hv.lo]
  rintro (hk | hq | ⟨i, i1, i2, hc⟩)
  · exact hi.apart p (win hA (k12536 (stackOk1 hA hi) hk)) (.inl (.inr hp))
  · rw [slot1_none hD hs he hq] at h1
    exact absurd h1 (by decide)
  · rw [hv.rowsA, hv.rowsL] at hc
    exact h3 (TWP.rows_out (nums h).oN (chunk_in h i1 i2 hc))

/-- **Each `pair_values` call** the task makes for chunk `i` is a `CallAt`. -/
theorem callAt_of (hA : Adapt D X) (h : TWP.Pre D X m) (hD : DAt D X m q md) (hi : TaskIn (fam X m q) md s e m1)
    (hs : s < e) (he : e ≤ nOf md) (hv : View m q s e m1) {i : Nat} (h1 : blk m s ≤ i) (h2 : i < blk m e)
    {c : MachineData} (hsh : NC6Model.Shape m1 i c) (hk : Kept m1.dmem c.dmem)
    (hfr : SameOutside m1.dmem c.dmem (NC6Model.XT m1)) : CallAt X m i c := by
  have hN := nums h
  have oN := hN.oN
  have c2 := hN.c2
  have hT : e ≤ nT m := by rw [← hD.n]; exact he
  have hiC : i < nC m := Nat.lt_of_lt_of_le h2 (by rw [← TWP.blk_top (by omega)]; exact TWP.blk_mono m hT)
  have hiE : i < (TWP.eqN m).toNat := Nat.lt_of_lt_of_le hiC (hA.eqLen m h)
  have hst := stackOk1 hA hi
  obtain ⟨k1, k2, k3⟩ := hst
  have eB : (rspOf c).toNat = (rspOf m1).toNat - 304 := by
    rw [hsh.rsp]; exact toNat_below (by omega)
  have eKN : (NC6Model.K m1).toNat = (rspOf m1).toNat - 12528 := toNat_below k1
  have eK : rspOf c - BitVec.ofNat 64 12224 = NC6Model.K m1 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_below (by omega), eB, eKN]
    omega
  have hwin : ∀ p, InRange (rspOf c - BitVec.ofNat 64 12224) 12472 p →
      InRange (stackWin (fam X m q).S m1) ((fam X m q).S + 8) p := fun p hp => by
    rw [eK, inRange_iff (by rw [eKN]; omega), eKN] at hp
    exact win hA (by rw [inRange_iff (by rw [eKN]; omega), eKN]; omega)
  have eNw := hA.eqNw m h
  have heq : ∀ o, o + 8 ≤ 16 * (TWP.eqN m).toNat →
      word m1.dmem (reg m .r9 + BitVec.ofNat 64 o) = word m.dmem (reg m .r9 + BitVec.ofNat 64 o) := fun o ho =>
    word_congr fun j hj => by
      rw [← add_ofNat_add]
      exact ro_agree hA h hD hi (hA.eqRo m h _ (inRange_add eNw (by omega)))
  have h3i : 3200 * i < len m := by omega
  have hcN : NoWrap (rowA m i) (16 * rL m i) := by
    have e1 : (rowA m i).toNat = (outP m).toNat + 51200 * i := toNat_add_ofNat _ _ (by omega)
    unfold NoWrap rL at *
    rw [e1]
    omega
  have hcm : ∀ p, InRange (rowA m i) (16 * rL m i) p → (m1.dmem.get? p).isSome := fun p hp => by
    have hin := chunk_in h h1 h2 hp
    rw [out_agree h hD hi hin]
    exact mapped_in h.oMap (TWP.rows_out oN hin)
  refine ⟨by omega, ?_, ?_, ?_, hsh.rsi.trans hv.sm, hsh.rdx.trans hv.src, hsh.rcx, hsh.r8.trans (hv.rowsA i),
    hsh.r9.trans (by rw [hv.rowsL]), ?_, ?_, hsh.df, fun j hj => hk _ (hcm _ (inRange_add hcN hj)),
    fun p hp hin => hi.apart p (hwin p hin) (.inl (.inr hp)),
    fun p hp hin => hi.apart p (hwin p hin) (.inr (.inr (chunk_in h h1 h2 hp))),
    fun p hp => (hfr p (ro_notXT hA h hD hi hs he hv hp)).trans (ro_agree hA h hD hi hp)⟩
  · rw [eK]; exact fun j hj => hk _ (k3 j (by omega))
  · rw [eK]; unfold NoWrap; rw [eKN]; omega
  · rw [hsh.rsp]; exact hsh.rdi
  · rw [hsh.rsp, hsh.e0]
    unfold NC6Model.eqw
    rw [hv.eqP, Nat.mul_zero, Nat.add_zero]
    exact heq _ (by omega)
  · rw [hsh.rsp, hsh.e1]
    unfold NC6Model.eqw
    rw [hv.eqP, Nat.mul_one]
    exact heq _ (by omega)

end

end X86.Pilot.NC6TWP
