module

public import X86.Pilot.FoldReduceCall

/-!
# `fold_reduce`: the combine loop and `free`

A turn (`wL`) ORs slot `j`'s tag into R15 and, when R15's bit was clear, takes its index into R12: `Option::or`
(`enc_step`). It goes back to the head (`Head (j + 1)`) or, after the last slot, frees the buffer (`freeStep`, `At47`).
-/

namespace X86.Pilot.FoldReduce

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

/-- `Option::or`, as the loop computes it. -/
theorem enc_step {a b : Option Nat} {t i t' i' : BitVec 64} (ha : Enc a t i) (hb : Enc b t' i') :
    (a.isSome = true → Enc (a.or b) (t ||| t') i) ∧ (a.isSome = false → Enc (a.or b) (t ||| t') i') := by
  have h := enc_or ha hb
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · have ht : t = 1 := by rw [ha.1, hs]; rfl
    rw [ht] at h ⊢
    exact h
  · have ht : t = 0 := by rw [ha.1, hs]; rfl
    rw [ht] at h ⊢
    exact h

/-- The loop's bit test reads whether the accumulator holds an index. -/
theorem bit_of {a : Option Nat} {t i : BitVec 64} (ha : Enc a t i) :
    (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 t (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = a.isSome := by
  rw [ha.1]
  cases a <;> simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] <;> decide

theorem nxt_eq (p : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (p + BitVec.ofNat 64 (16 * j)) = p + BitVec.ofNat 64 (16 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * j + 16 = 16 * (j + 1) by omega]

theorem ne_of_lt' {p : BitVec 64} {a b : Nat} (h : a < b) (h0 : 0 < a) (hp : p.toNat + b ≤ 2 ^ 64) :
    p + BitVec.ofNat 64 a ≠ p + BitVec.ofNat 64 b := fun he ↦ by
  have e := congrArg BitVec.toNat he
  rw [toNat_add_ofNat _ _ (by omega), BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at e
  by_cases hb : p.toNat + b < 2 ^ 64
  · rw [Nat.mod_eq_of_lt hb] at e
    omega
  · rw [show p.toNat + b = 2 ^ 64 by omega, Nat.mod_self] at e
    omega

theorem accE_succ (m : MachineData) (j : Nat) :
    accE m (j + 1) = (accE m j).or (firstIn (predB m) (blockAt (nE m) (nb m) j) (blockAt (nE m) (nb m) (j + 1))) :=
  blocksFirst_succ _ _ _

section
variable [AllocModel] [XHostV]

/-- After `free` (47): the result in `(R15, R12)`. -/
structure At47 (D k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  acc : Enc (resE m) (reg st.data .r15) (reg st.data .r12)
  cf : CallFrame m (B0 m) (wsA m) st.data
  lv : ∀ q, live st.data.dmem q = live m.dmem q ∨ live st.data.dmem q = none
  f : SameOutside m.dmem st.data.dmem (Fr D m)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

/-- **`free(buffer)`**, from a turn's last leaf. -/
theorem freeStep {D k j : Nat} (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData}
    (h : Pre D m) {p : BitVec 64} {st : MachineState} (hH : Head D k m p j st) {E : Env} {st1 : MachineState}
    (hww : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hpc1 : Stop.Ok E k st1 (.call "free" 47)) (hsp : rspOf st1.data = B0 m) (hdi : reg st1.data .rdi = p)
    (hacc : Enc (resE m) (reg st1.data .r15) (reg st1.data .r12)) (hcf1 : CallFrame m (B0 m) (wsA m) st1.data)
    (hcs : reg st1.data .rbp = reg m .rbp ∧ reg st1.data .r13 = reg m .r13) :
    Eventually stepX (At47 D k m) st1 := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hw := h.wNw
  have hg := h.wG
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hw bg
  unfold Apart at hg
  unfold Z at hw hg
  have hown := hH.own
  have pnw := hown.1
  have hb8 : ∀ q, InRange (B0 m) 8 q → InRange (K D m) (Z D) q := fun q hq ↦ by
    have := inN (b0n.mono (by decide)) hq
    refine (inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_
    rw [kN]
    unfold Z
    lia
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hww fun i hi hx ↦
    not_inRange_of_apart (b0g.mono (m := 8) (by decide) (Nat.le_refl _)).symm base_nw (b0n.mono (by decide)) hi hx
  have eWin : (Alloc.win st1.data).toNat = (B0 m).toNat - stack := by
    unfold Alloc.win
    rw [toNat_below (by rw [hsp, bN]; lia), hsp]
  have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
    mapped_sub h.wMap h.wNw (by rw [eWin, kN, bN]; lia) (by rw [eWin, kN, bN]; unfold Z; lia)
  have wNw : NoWrap (Alloc.win st1.data) (stack + 8) := by unfold NoWrap; rw [eWin, bN]; lia
  have hn0 : 0 < 16 * nb m := by have := hN.nb1; omega
  have wAp : Apart p (16 * nb m) (Alloc.win st1.data) (stack + 8) :=
    apart_of_notIn hn0 (by omega) fun q hq hk ↦ RustAlloc.not_fresh hown (mapped_in wM hk) hq
  have hP : Alloc.FreePre st1.data := by
    refine ⟨⟨by rw [hsp, bN]; lia, wM.of_kept (hcf1.kept), wNw, ?_, hcf1.df.trans h.df⟩, .inr ⟨16 * nb m, ?_⟩⟩
    · unfold Apart
      rw [eWin, bN]
      lia
    · rw [hdi]
      exact ⟨(hl1 p).trans hH.lvp, hown.2.2.1.of_kept hk1, pnw, hown.2.2.2, wAp⟩
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (16 * nb m) := by rw [hdi, hl1]; exact hH.lvp
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hH.p0
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q ↦ InRange (reg st1.data .rdi) (16 * nb m) q ∨
    InRange base size q ∨ InRange (Alloc.win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (16 * nb m))
    (fun d' hq ↦ ?_) (fun w hw j hj hx ↦ ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 ↦ .done _ ?_
  · have h' := hq.2 (16 * nb m) hlv hnz
    exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
  · have ho := wsA_le w hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx
    · rw [hdi] at hx
      exact RustAlloc.not_fresh hown (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have := inN (by rw [eWin, bN]; lia) hx
      rw [hb, eWin] at this
      omega
  obtain ⟨-, hl2, hlq, hfr2, -⟩ := hq.2 (16 * nb m) hlv hnz
  have hinP : ∀ q, InRange (reg st1.data .rdi) (16 * nb m) q → m.dmem.get? q = none := fun q hq' ↦ by
    rw [hdi] at hq'
    exact fresh_none hown hq'
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0 ↦
    hcfo.kept q (fun hr ↦ by rw [hinP q hr] at hq0; exact absurd hq0 (by decide)) hq0
  refine ⟨hpc2, by rw [hsp2, hsp], ?_, CallFrame.rebase hcfo rfl hkm2, fun q ↦ ?_, ?_,
    (hcs2 .rbp rfl).trans hcs.1, (hcs2 .r13 rfl).trans hcs.2⟩
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs2 .r15 rfl,
      show reg st2.data .r12 = reg st1.data .r12 from hcs2 .r12 rfl]
    exact hacc
  · by_cases hq' : q = reg st1.data .rdi
    · rw [hq']
      exact .inr hl2
    · rw [hlq q hq', hl1]
      refine .inl (hH.lv q ?_)
      rw [← hdi]
      exact hq'
  · refine ((hH.f.trans hww).trans hfr2).mono fun q hq' ↦ ?_
    rcases hq' with (hq' | hq') | hq' | hq' | hq'
    · exact hq'
    · exact .inl (hb8 q hq')
    · exact .inr (.inr (hinP q hq'))
    · exact .inr (.inl hq')
    · refine .inl ?_
      have := inN (wNw.mono (by omega)) hq'
      rw [eWin, bN] at this
      refine (inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_
      rw [kN]
      unfold Z
      lia

end

end

end X86.Pilot.FoldReduce
