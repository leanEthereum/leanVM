module

public import X86.Pilot.FvPHC6

/-!
# `leanvm_fv_prove`'s guest: the new group's `RHint`, its tag and owned vector; the point 296

`half274`: two `u32` stores, the word they make. `rec274`: after a walk from 274 storing the record (`recW`), the
block's tag is the record's and its owned vector the one `VR` names. `A296`: at 296, the record stored in the pending
block at R14, the groups' vector with room.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPGOpWalks (tr)
open X86.Pilot.FvPHCWalks

@[expose] public section

theorem ev_trunc32 [Labels] (env : Sym.Env) (x : Sym) :
    ((Sym.un .trunc .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (x.eval env))).toNat = _
  rw [toNat_ext, toNat_low]

/-- **Two `u32` stores** in region 1: the word they make. -/
theorem half274 [Labels] {env : Sym.Env} {S : SState} {d1 : MachineData} (hm : Match env S d1) (hwf : env.WF)
    {R : BitVec 64} (hb : env.regions[1]? = some (R, 40)) {o : Nat} (ho : o + 8 ≤ 40) {x y : Sym}
    (h1 : loadSym S.mem 1 o 4 = .un .trunc .W32 x) (h2 : loadSym S.mem 1 (o + 4) 4 = .un .trunc .W32 y) :
    (word d1.dmem (R + BitVec.ofNat 64 o)).toNat =
      (x.eval env).toNat % 2 ^ 32 + 2 ^ 32 * ((y.eval env).toNat % 2 ^ 32) := by
  obtain ⟨a1, b1⟩ := Match.loadSym hm hwf hb (o := o) (n := 4) (by omega) (by decide)
  obtain ⟨a2, b2⟩ := Match.loadSym hm hwf hb (o := o + 4) (n := 4) (by omega) (by decide)
  rw [h1] at a1 b1
  rw [h2] at a2 b2
  rw [add_ofNat_add] at a2
  rw [word_halves a1 a2 b1 b2, ev_trunc32, ev_trunc32]

section
variable [XHost] [AllocModel] (k K : Nat) (m : MachineData)

/-- **At 296**: the record stored in the pending block at R14 (its tag, its owned vector the pending one), the
groups' vector with room for a group more; RBP the groups' count, R15 its element offset; the record decodes. -/
structure A296 (j : Nat) (hd : List Nat) (ops : List (List Nat)) (l : Nat) (hs : List (Nat × List HintV))
    (rest : List UInt8) (pc : Nat) (h : HintV) (rest2 : List UInt8) (st : MachineState) : Prop where
  pc' : st.pc = Host.addrOf (k + 296)
  bd : Body K m st
  hl : HL m j hd ops l hs rest st.data.dmem
  room : hs.length < capAt st.data.dmem (fa m 6384)
  step : (hStep (hd.getD 1 0) l hs).run rest = some ((pc, pushHint hs pc h), rest2)
  rd : RdAt m st.data.dmem rest2
  s56 : wordN st.data.dmem (fa m 56) 4 = BitVec.ofNat 64 j
  s80 : wordN st.data.dmem (fa m 80) 4 = BitVec.ofNat 64 pc
  pc32 : pc < 2 ^ 32
  t16 : h.w.getD 0 0 < 16
  nw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc
  vec : ∃ cap ptr, HS m st.data.dmem (vb st.data.dmem cap ptr ++ [(reg st.data .r14, 40)]) ∧
    Drop4.tg st.data.dmem (reg st.data .r14) = h.w.getD 0 0 ∧
    Drop4.rblk st.data.dmem (reg st.data .r14) = vb st.data.dmem cap ptr
  rbp : reg st.data .rbp = BitVec.ofNat 64 hs.length
  r15 : reg st.data .r15 = BitVec.ofNat 64 (32 * hs.length)
  dec : RDec st.data.dmem (reg st.data .r14) h

end

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The stored `RHint`** after a walk from 274: its tag the record's, its owned vector the one `VR` names. -/
theorem rec274 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) {ret : BitVec 64}
    (hwf : (E274 m st.data ret).WF) {S : SState} (hr : recW S = true) (hrg : S.regions = [19680, 40])
    {d1 : MachineData} (hm : Match (E274 m st.data ret) S d1) {cap ptr : BitVec 64}
    (hvr : VR d0 (h.w.getD 0 0) cap ptr) (hsz : ∀ q, szOf d1.dmem q = szOf st.data.dmem q) :
    Drop4.tg d1.dmem (reg st.data .rax) = h.w.getD 0 0 ∧
      Drop4.rblk d1.dmem (reg st.data .rax) = vb st.data.dmem cap ptr := by
  have hk := hA.bd.kept
  have hr' := hr
  unfold recW at hr'
  ok_split hr' with t0 t4 t8 t12 t16 t20 t24 t32 t36
  have hb1 : (E274 m st.data ret).regions[1]? = some (reg st.data .rax, 40) := rfl
  have lN : ∀ o w, o + 16 + w ≤ 19680 →
      (Sym.load 0 (o + 16) w).eval (E274 m st.data ret) = wordN st.data.dmem (fa m o) w :=
    fun o w hw => ldN hpre hk _ ret hw
  have lW : ∀ o, o + 24 ≤ 19680 →
      (Sym.load 0 (o + 16) 8).eval (E274 m st.data ret) = word st.data.dmem (fa m o) :=
    fun o hw => ldW hpre hk _ ret hw
  have htg : Drop4.tg d1.dmem (reg st.data .rax) = h.w.getD 0 0 := by
    have h0 := FvPG.wN_r hm hwf (r := 1) hb1 (o := 0) (n := 4) (by decide) (by decide)
    rw [BitVec.add_zero, t0, lN 96 4 (by decide), hA.s96] at h0
    unfold Drop4.tg
    rw [h0, BitVec.toNat_ofNat]
    have := hA.t16
    omega
  have fin : ∀ {s : BitVec 64}, capOf d1.dmem s = cap → ptrOf d1.dmem s = ptr →
      bufB d1.dmem s = vb st.data.dmem cap ptr := fun {s} hc hp => by
    unfold bufB vb; rw [hc, hp, hsz]
  have w16 := half274 hm hwf hb1 (o := 16) (by decide) (x := .reg .rbx) (y := .load 0 40 8) t16 t20
  have w24 : word d1.dmem (reg st.data .rax + BitVec.ofNat 64 24) = reg d0 .rbx := by
    rw [Sym.Match.word hm hwf (r := 1) (by rw [hrg]; rfl) hb1 (o := 24) (by decide), t24, lW 16 (by decide),
      hA.s16]
  refine ⟨htg, ?_⟩
  unfold Drop4.rblk
  rw [htg]
  unfold VR at hvr
  by_cases c1 : h.w.getD 0 0 = 4 ∨ h.w.getD 0 0 = 6 ∨ h.w.getD 0 0 = 7
  · have hcl : Drop4.cls (h.w.getD 0 0) = some 16 := by
      unfold Drop4.cls; rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
    rw [hcl] at hvr ⊢
    obtain ⟨hc, hp⟩ := hvr
    refine fin ?_ ?_
    · apply BitVec.eq_of_toNat_eq
      unfold capOf
      rw [w16, hc, lW 24 (by decide), hA.s24]
      show (reg st.data .rbx).toNat % 2 ^ 32 + _ = _
      rw [hA.rbx]
      rfl
    · show word d1.dmem (reg st.data .rax + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = ptr
      rw [← add_ofNat_add, w24, hp]
  · by_cases c2 : h.w.getD 0 0 = 15
    · have hcl : Drop4.cls (h.w.getD 0 0) = some 8 := by
        unfold Drop4.cls
        rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_left_of_eq_true _ _ (eq_true c2)]
      rw [hcl] at hvr ⊢
      obtain ⟨hc, hp⟩ := hvr
      refine fin ?_ ?_
      · apply BitVec.eq_of_toNat_eq
        unfold capOf
        rw [half274 hm hwf hb1 (o := 8) (by decide) (x := .reg .r13) (y := .reg .r12) t8 t12, hc]
        show (reg st.data .r13).toNat % 2 ^ 32 + 2 ^ 32 * ((reg st.data .r12).toNat % 2 ^ 32) = _
        rw [hA.r12]
        have := hA.r13
        unfold lo32 at this ⊢
        rw [this]
      · apply BitVec.eq_of_toNat_eq
        show (word d1.dmem (reg st.data .rax + BitVec.ofNat 64 8 + BitVec.ofNat 64 8)).toNat = _
        rw [← add_ofNat_add, w16, hp, lW 24 (by decide), hA.s24]
        show (reg st.data .rbx).toNat % 2 ^ 32 + _ = _
        rw [hA.rbx]
        rfl
    · have hcl : Drop4.cls (h.w.getD 0 0) = none := by
        unfold Drop4.cls
        rw [ite_eq_right_of_eq_false _ _ (eq_false c1), ite_eq_right_of_eq_false _ _ (eq_false c2)]
      rw [hcl] at hvr ⊢
      show [] = vb st.data.dmem cap ptr
      unfold vb
      rw [hvr]
      rfl

end

end

end X86.Pilot.FvPH
