module

public import X86.Pilot.IsaFromIvEntry

/-!
# `Program::from`: from `malloc(9)` to the IV loop's head

`toIv`: the call `malloc(9)` (libc's, nonnull), the walk writing the tag and the vector, the IV loop's head at word 0.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From_3aa22174

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Back from `malloc(9)`: the block `p` and what the call kept. -/
structure AtB (k : Nat) (m : MachineData) (P : BitVec 64) (d : MachineData) (p : BitVec 64) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 203)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rax : reg st.data .rax = p
  rbx : reg st.data .rbx = BitVec.ofNat 64 9
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  p0 : p ≠ 0
  fresh : Fresh d.dmem st.data.dmem p 9
  lv : live st.data.dmem p = some 9
  lvk : ∀ q, (d.dmem.get? q).isSome → live st.data.dmem q = live d.dmem q
  kept : Kept d.dmem st.data.dmem
  df : st.data.df = d.df
  fr : SameOutside d.dmem st.data.dmem (fun q => InRange p 9 q ∨ InRange base size q ∨
    ((B G m).toNat + 8 ≤ q.toNat + stack ∧ q.toNat < (B G m).toNat + 8))

/-- **`malloc(9)`**. -/
theorem toB {k : Nat} (hml : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {st : MachineState} (hA : AtM k m P st) :
    Eventually (stepX) (fun st' => ∃ p, AtB k m P st.data p st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have kg := hpre.kG
  unfold Apart at kg
  have hM := hA.mid
  have hk := hM.cf.kept
  have hsp : (rspOf st.data).toNat = (B G m).toNat + 8 := by rw [hA.rsp, bo hpre (by decide)]
  have hwin : (win st.data).toNat = (B G m).toNat + 8 - stack := by
    unfold win
    rw [toNat_below (by omega_only [hsp, hB, h0]), hsp]
  obtain ⟨wm, wn⟩ := part_ok hpre.kMap hpre.kNw hk (b := win st.data) (n := stack + 8)
    (by omega_only [hwin, hK, hB, h0]) (by omega_only [hwin, hK, hB, h0])
  have hBase : MallocPre st.data :=
    ⟨by omega_only [hsp, hB, h0], wm, wn, by unfold Apart; omega_only [hwin, hK, hB, h0, kg],
      hM.cf.df.trans hpre.df⟩
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) ⟨hA.ip, hA.ret⟩ hml hBase
    fun st1 hpc1 hsp1 hQ => .done _ ⟨reg st1.data .rax, ?_⟩
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hQ
  obtain ⟨hF, -, hadd, hfr⟩ := hok hnz
  have h9 : (reg st.data .rdi).toNat = 9 := by rw [hA.rdi]; rfl
  rw [h9] at hF hadd hfr
  have hwn := wn.mono (Nat.le_add_right stack 8)
  refine ⟨hpc1, by rw [hsp1, hA.rsp, BitVec.add_assoc]; rfl, rfl, (hsv.1 .rbx rfl).trans hA.rbx,
    (hsv.1 .r14 rfl).trans hA.r14, (hsv.1 .r15 rfl).trans hA.r15, hnz, hF, hadd.1, fun q hq => hadd.2 q fun he => ?_,
    hsv.2.1, hsv.2.2, hfr.mono fun q hq => ?_⟩
  · rw [he] at hq
    have := hF.2.1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this] at hq
    exact absurd hq (by decide)
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [inRange_iff hwn] at hq
      exact .inr (.inr ⟨by omega_only [hq, hwin, hB, h0], by omega_only [hq, hwin, hB, h0]⟩)

end

end

end X86.Pilot.IsaFrom
