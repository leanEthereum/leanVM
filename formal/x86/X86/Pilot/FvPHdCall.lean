module

public import X86.Pilot.FvPHdErr2
public import X86.Pilot.PSumImg
public import X86.Cfg.Tac2

/-!
# `leanvm_fv_prove`'s guest: `Program::from`'s call

`AtFrom`: `w512`'s call leaf is `Program::from`'s entry: RSP the call slot, RDI the result's slot at 11792, RSI the
compiled program built at 1920 (the instructions' and hints' headers copied, the empty vectors), the walk's writes
within the slot and the 120 bytes at 1920; RBX the slot, RBP and R12 to R15 kept (`atFrom_of`). `img_at`: the image
is loaded wherever only writable bytes and bytes not data memory at the entry changed.
-/

namespace X86.Pilot.FvPHd

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOut X86.Pilot.FvPHdWalks

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The image is loaded** where only writable bytes and bytes not data memory at the entry changed. -/
theorem img_at (hpre : Pre K Kn M m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none)) : ImageLoaded d :=
  Loaded.of_sameOutside hpre.image hf ((DataTree.All.and hpre.image (PSumImg.imgAll hpre.imgSep)).imp
    fun _ _ _ ⟨hd, hs⟩ i hi hw => by
      rcases hw with h | h
      · exact hs i hi h
      · have := SOCImg.DirsAt.mapped hd i hi
        rw [h] at this
        exact absurd this (by decide))

/-- The walk's writes before `Program::from`: the call slot, the compiled program at 1920. -/
def WrF (m : MachineData) (q : BitVec 64) : Prop := InRange (G m - 8#64) 8 q ∨ InRange (fa m 1920) 120 q

/-- **`Program::from`'s entry** after 512's memory `d`. -/
structure AtFrom (m : MachineData) (d : DataMem) (mc : MachineData) : Prop where
  rsp : rspOf mc = G m - 8#64
  rdi : reg mc .rdi = fa m 11792
  rsi : reg mc .rsi = fa m 1920
  df : mc.df = false
  wr : SameOutside d mc.dmem (WrF m)
  kept : Kept d mc.dmem
  w0 : word mc.dmem (fa m 1920) = word d (fa m 480)
  w8 : word mc.dmem (fa m 1928) = word d (fa m 488)
  w16 : word mc.dmem (fa m 1936) = word d (fa m 496)
  w24 : word mc.dmem (fa m 1944) = word d (fa m 6384)
  w32 : word mc.dmem (fa m 1952) = word d (fa m 6392)
  w40 : word mc.dmem (fa m 1960) = word d (fa m 6400)
  w48 : word mc.dmem (fa m 1968) = 0
  w56 : word mc.dmem (fa m 1976) = 8
  w64 : word mc.dmem (fa m 1984) = 0
  w72 : word mc.dmem (fa m 1992) = 0
  w80 : word mc.dmem (fa m 2000) = 4
  w88 : word mc.dmem (fa m 2008) = 0

/-- **`Program::from`'s entry** from `w512`'s call leaf. -/
theorem atFrom_of (hpre : Pre K Kn M m) {st st1 : MachineState} (hbd : Body K m st) {ret : BitVec 64}
    (hm1 : Match (E m st.data ret) w512.S2 st1.data) :
    AtFrom m st.data.dmem st1.data ∧ reg st1.data .rbx = fa m 11792 ∧
      ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hk := hbd.kept
  have hwf := E_wf hpre hk ret
  ok_split f512 with a0 m0 k0 a1 m1 k1 rg sp ww di si bx kp l0 l8 l16 l24 l32 l40 l48 l56 l64 l72 l80 l88 l96
  have hr0 : w512.S2.regions[0]? = some 19680 := by rw [rg]; rfl
  have hb0 : (E m st.data ret).regions[0]? = some (G m - 16#64, 19680) := rfl
  have wd : ∀ o, o + 8 ≤ 19680 → word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) =
      (loadSym w512.S2.mem 0 o 8).eval (E m st.data ret) := fun o ho => Sym.Match.word hm1 hwf hr0 hb0 ho
  have ld' : ∀ o, o + 24 ≤ 19680 → (Sym.load 0 (o + 16) 8).eval (E m st.data ret) = word st.data.dmem (fa m o) :=
    fun o ho => E_load hpre hk ret ho
  have wf : ∀ o, word st1.data.dmem (fa m o) = word st1.data.dmem (G m - 16#64 + BitVec.ofNat 64 (o + 16)) :=
    fun o => by rw [fa_ptr]
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ sp).trans ((E_base _ _ _ 8).trans (by bv_omega))
  refine ⟨⟨hsp1, (hm1.regs .rdi _ di).trans ((E_base _ _ _ _).trans (fa_ptr m 11792)),
    (hm1.regs .rsi _ si).trans ((E_base _ _ _ _).trans (fa_ptr m 1920)), hm1.df.trans (hbd.df.trans hpre.stk.df), ?_,
    hm1.kept hwf,
    by rw [wf, wd _ (by decide), l0]; exact ld' 480 (by decide),
    by rw [wf, wd _ (by decide), l8]; exact ld' 488 (by decide),
    by rw [wf, wd _ (by decide), l16]; exact ld' 496 (by decide),
    by rw [wf, wd _ (by decide), l24]; exact ld' 6384 (by decide),
    by rw [wf, wd _ (by decide), l32]; exact ld' 6392 (by decide),
    by rw [wf, wd _ (by decide), l40]; exact ld' 6400 (by decide),
    by rw [wf, wd _ (by decide), l48]; rfl, by rw [wf, wd _ (by decide), l56]; rfl,
    by rw [wf, wd _ (by decide), l64]; rfl, by rw [wf, wd _ (by decide), l72]; rfl,
    by rw [wf, wd _ (by decide), l80]; rfl, by rw [wf, wd _ (by decide), l88]; rfl⟩,
    (hm1.regs .rbx _ bx).trans ((E_base _ _ _ _).trans (fa_ptr m 11792)), fun r hr => ?_⟩
  · refine (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp', b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    have hb' : b = G m - 16#64 := by
      rcases hp' with rfl | rfl <;>
        · change [(G m - 16#64, 19680)][0]? = some (b, sz) at hb
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
          exact hb.1.symm
    subst hb'
    have h8 := FvPNode.g8_nat hpre
    have h16 : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
      rw [toNat_below (by rw [n5]; omega_only [n1, n2]), n5]; omega_only [n1, n2]
    have f1 := FvPNode.fa_nat hpre (o := 1920) (by decide)
    rcases hp' with rfl | rfl
    · dsimp only at h1 h2
      rw [h16] at h1 h2
      exact .inl (by rw [inRange_iff (by rw [h8]; omega_only [n2, n3, n1]), h8]; omega_only [h1, h2, n2, n1])
    · dsimp only at h1 h2
      rw [h16] at h1 h2
      exact .inr (by rw [inRange_iff (by rw [f1]; omega_only [n2, n3, n1]), f1]; omega_only [h1, h2, n2, n1])
  · have hk' := List.all_eq_true.mp kp r hr
    exact hm1.regs r (.reg r) (beq_iff_eq.mp hk')

end

end

end X86.Pilot.FvPHd
