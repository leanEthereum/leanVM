module

public import NativeRustcArm.XmssVerify.Callee

/-!
# `xmss_verify`: the frame and a caller's buffer as a block's regions

A block of `xmss_verify` runs in an environment whose region 0 is the frame; a block that reads a
caller's buffer has that buffer as region 1 (`regsX`, `regsX_wf`): one caller's buffer per
environment, so that nothing is asked of the three buffers' positions relative to one another.
A block that reads two of them is split (`infix_take`, `infix_drop`). The frame's alignment
(`frame16`), the entry's SP (`sp_eq`), and `Common` after a block (`Common.block`).
-/

namespace NativeRustcArm.Xmss.XmssVerify

open NativeRustcArm.Sym NativeRustcArm LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame and `n` bytes of a caller's buffer at `a` as an environment's regions. -/
def regsX (m₀ : MachineData) (a : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  [(ad m₀ fb, 3424), (a, n)]

theorem infix_take {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k) :
    (l.take n).IsInfixAt m k := by
  obtain ⟨t, ht⟩ := h
  refine ⟨l.drop n ++ t, ?_⟩
  rw [← List.append_assoc, List.take_append_drop, ht]

theorem infix_drop {α : Type} {l m : List α} {k n : Nat} (h : l.IsInfixAt m k)
    (hn : n ≤ l.length) : (l.drop n).IsInfixAt m (k + n) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t, ?_⟩
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length hn]

section
variable [Labels] {w : XmssInput} {m₀ : MachineData}

theorem frame16 (P : Pre w m₀) : (ad m₀ fb).toNat % 16 = 0 := by
  rw [P.ad_toNat (by rw [fb_eq]; omega), P.loNat, fb_eq]
  have := P.sp16
  have := P.spLe
  have : m₀.regs.SP.toBitVec.toNat = m₀.regs.SP.toNat := rfl
  omega

/-- The frame and the first `k` bytes of a caller's buffer are an environment's regions. -/
theorem regsX_wf (P : Pre w m₀) {m : MachineData} (hk : Kept m₀.dmem m.dmem) {a : BitVec 64}
    {n : Nat} (E : Ext m₀ a n) (hmap : Mapped m₀.dmem a n) {k : Nat} (hkn : k ≤ n)
    (vars : Nat → BitVec 64 := fun _ => 0) : (Env.ofMachine m (regsX m₀ a k) vars).WF :=
  Env.wf_of ⟨⟨(P.mapped.sub (i := fb) (k := 3424) (by rw [fb_eq])).kept hk,
      P.ad_nw (o := fb) (s := 3424) (by rw [fb_eq])⟩,
    ⟨fun i hi => hk _ (hmap i (Nat.lt_of_lt_of_le hi hkn)),
      show NoWrap a k by have := E.nw; unfold NoWrap at *; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by
      have h1 := E.apart
      have h2 := E.nw
      have h3 := P.ad_toNat (o := fb) (by rw [fb_eq]; omega)
      show Apart (ad m₀ fb) 3424 a k
      unfold Apart NoWrap at *
      rw [h3, fb_eq]
      omega))

omit [Labels] in
theorem sp_eq (m₀ : MachineData) : ad m₀ fb + BitVec.ofInt 64 3424 = m₀.regs.SP.toBitVec := by
  unfold ad lo stackBelow
  rw [BitVec.add_assoc, show BitVec.ofNat 64 fb + BitVec.ofInt 64 3424 =
    BitVec.ofNat 64 xmssVerifyStack by decide, BitVec.sub_add_cancel]

/-- **A block keeps `Common`** when it keeps SP and X29 and writes only the frame (region 0)
outside the save area. -/
theorem Common.block (P : Pre w m₀) {m m' : MachineData} (C : Common m₀ m)
    {rest : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {S S' : SState}
    (hwf : (Env.ofMachine m ((ad m₀ fb, 3424) :: rest) vars).WF)
    (hm₀ : Match (Env.ofMachine m ((ad m₀ fb, 3424) :: rest) vars) S m)
    (hm : Match (Env.ofMachine m ((ad m₀ fb, 3424) :: rest) vars) S' m') (hsp : S'.sp = S.sp)
    {v : Sym} (h29 : S.reg .X29 = some v) (h29' : S'.reg .X29 = some v)
    (hw : writesIn S' [0] = true) (hsave : ∀ x, 3328 ≤ x → x < 3424 → findWrite 0 x S'.mem = none) :
    Common m₀ m' where
  sp := by rw [Match.sp_eq hm₀ hm hsp]; exact C.sp
  x29 := by rw [Match.reg_eq hm₀ hm h29 h29']; exact C.x29
  save j hj t ht := by
    rw [length_regBytes] at ht
    have := C.save j hj t (by rw [length_regBytes]; exact ht)
    rw [show fb + 3328 + 8 * j = fb + (3328 + 8 * j) by omega, ← ad_add, addr_add_addr] at this ⊢
    rw [hm.mem 0 _ 3424 rfl _ (by omega)]
    unfold memByte
    rw [hsave _ (by omega) (by omega)]
    exact this
  same := (C.same.trans (hm.sameOutside_in hwf hw)).mono fun p hp => hp.elim id fun ⟨r, hr, b, sz, hb, hin⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact P.inRange_lo (by rw [fb_eq]) hin
  kept := C.kept.trans (hm.kept hwf)

end

end

end NativeRustcArm.Xmss.XmssVerify
