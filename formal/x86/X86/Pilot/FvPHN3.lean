module

public import X86.Pilot.FvPHN2

/-!
# `leanvm_fv_prove`'s guest: the new group's element, `w296`'s environment

`E296`: the frame and the new element (`n` groups). `E296_wf`, `m296`. `XN`: `w296`'s writes (the frame's words 24
and 6400, the element); `xn_of`, `xn_fa` (the other frame bytes kept), `xn_fresh`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPHCWalks

@[expose] public section

/-- `w296`'s frame writes. -/
def lim296 : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 6416, 6424)]

section
variable [XHost] [AllocModel]

/-- The environment from 296: the frame, the new element (`n` groups before it). -/
def E296 (m d : MachineData) (n : Nat) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (eAt (ptrAt d.dmem (fa m 6384)) n, 32)] (fun _ => 0) ret

/-- `w296`'s writes. -/
def XN (m : MachineData) (e : BitVec 64) (q : BitVec 64) : Prop := FW m lim296 q ∨ InRange e 32 q

variable {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] in
/-- The new element: in the groups' block, mapped, not wrapping, not data memory at the entry, apart from the
blocks but the groups'. -/
theorem elN_ok {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (hroom : hs.length < capAt d (fa m 6384)) :
    Mapped d (eAt (ptrAt d (fa m 6384)) hs.length) 32 ∧ NoWrap (eAt (ptrAt d (fa m 6384)) hs.length) 32 ∧
      (∀ i < 32, m.dmem.get? (eAt (ptrAt d (fa m 6384)) hs.length + BitVec.ofNat 64 i) = none) ∧
      Apart (eAt (ptrAt d (fa m 6384)) hs.length) 32 base size := by
  obtain ⟨-, hE⟩ := hints_own hS hh (by omega)
  exact own_sub hE (o := 32 * hs.length) (w := 32) (by dsimp only; omega) (by decide)

theorem E296_wf (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) {F : List (BitVec 64 × Nat)}
    {hs : List (Nat × List HintV)} (hS : HS m d.dmem F) (hh : HintsAt d.dmem (fa m 6384) hs)
    (hroom : hs.length < capAt d.dmem (fa m 6384)) (ret : BitVec 64) : (E296 m d hs.length ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := elN_ok hS hh hroom
  have r0 := reg0 hpre (Kept.refl m.dmem)
  refine Env.wf_of ⟨reg0 hpre hk, ⟨h1, h2⟩, trivial⟩
    (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  exact (ByteVecKit.fresh_apart h3 h2 r0.1 (by decide) (by decide)).symm

theorem m296 (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hsp : rspOf d = G m) {n : Nat}
    (h15 : reg d .r15 = BitVec.ofNat 64 (32 * n)) (ret : BitVec 64) : Match (E296 m d n ret) S296 d := by
  have h0 : Match (E296 m d n ret) (init [19680, 32] [(.rsp, .ptr 0 16)]) d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (eval_ptr (env := E296 m d n ret) rfl 16).symm), trivial⟩ trivial trivial trivial
  refine h0.withAlias ?_
  show BinOp.apply .add .W64 ((Sym.load 0 (6392 + 16) 8).eval (E296 m d n ret)) (reg d .r15) =
    eAt (ptrAt d.dmem (fa m 6384)) n + BitVec.ofInt 64 0
  rw [show (Sym.load 0 (6392 + 16) 8).eval (E296 m d n ret) = word d.dmem (fa m 6392) from
    ldW hpre hk _ ret (o := 6392) (by decide), h15, ← ptr_fa]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

omit [AllocModel] in
/-- **`w296`'s writes**. -/
theorem xn_of {d d' : MachineData} {n : Nat} {ret : BitVec 64} (hwf : (E296 m d n ret).WF)
    (hnw : NoWrap (eAt (ptrAt d.dmem (fa m 6384)) n) 32) {S : SState} (hm : Match (E296 m d n ret) S d')
    (hww : writesWithin S [(0, 40, 48), (0, 6416, 6424), (1, 0, 4), (1, 8, 32)] = true) :
    SameOutside d.dmem d'.dmem (XN m (eAt (ptrAt d.dmem (fa m 6384)) n)) := by
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  have e0 : (E296 m d n ret).regions[0]? = some (G m - 16#64, 19680) := rfl
  have e1 : (E296 m d n ret).regions[1]? = some (eAt (ptrAt d.dmem (fa m 6384)) n, 32) := rfl
  rcases hp with rfl | rfl | rfl | rfl
  · rw [e0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨(0, 40, 48), by simp [lim296], h1, h2⟩
  · rw [e0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨(0, 6416, 6424), by simp [lim296], h1, h2⟩
  · rw [e1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact .inr (by rw [inRange_iff hnw]; omega)
  · rw [e1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at h1 h2
    exact .inr (by rw [inRange_iff hnw]; omega)

/-- **The other frame bytes** are not written. -/
theorem xn_fa (hpre : Pre K Kn M m) {e : BitVec 64} (he : ∀ i < 32, m.dmem.get? (e + BitVec.ofNat 64 i) = none)
    {o : Nat} (ho : o < 19608) (ho' : (o < 24 ∨ 32 ≤ o) ∧ (o < 6400 ∨ 6408 ≤ o)) : ¬XN m e (fa m o) := by
  rintro (h | h)
  · refine FvPG.fw_off hpre h (by decide) (o := o) (n := 1) (by omega) (fun p hp => ?_) (by unfold InRange; simp)
    simp only [lim296, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> omega
  · exact ByteVecKit.fresh_not he (frD hpre ho) h

/-- **`w296`'s writes**: off the entry's data memory but the frame's words. -/
theorem xn_fresh (hpre : Pre K Kn M m) {e : BitVec 64} {q : BitVec 64} (hq : m.dmem.get? q = none)
    (hx : XN m e q) : InRange e 32 q := by
  rcases hx with h | h
  · have := (FvPG.fw_data hpre h (by decide)).1
    rw [hq] at this
    cases this
  · exact h

end

end

end X86.Pilot.FvPH
