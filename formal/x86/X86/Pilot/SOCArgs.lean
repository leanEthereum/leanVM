module

public import X86.Pilot.SOCS0

/-!
# `stack_open::commit`: `commit_words`' arguments at its call

`commit_words`' model reads the message only below its length (lane major, whole lanes), so its codeword and tree
are those of `argsOf m` though the walk has written the frame (`cwM_congr`, `node_congr`); its other arguments are
`argsOf m`'s (`args_eq`).
-/

namespace X86.Pilot.SOCS0

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.SOCModel X86.Pilot.SOCCuts X86.Pilot.SOCKit
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WhirCommit (Args)

@[expose] public section

/-- A lane-major codeword reads the message only below its length. -/
theorem cw0_congr (a : Args) (f : Nat → BitVec 64) (hrw : 0 < a.rw) (hmr : 0 < a.mr) (hml : a.ml = a.rw * a.mr)
    (hlm : a.lm = true) (h : ∀ i < a.ml, f i = a.msg i) : ({ a with msg := f } : Args).cw0 = a.cw0 := by
  funext w
  show f (a.laneIx (w % a.rw) + w / a.rw % a.mr * a.stride) = a.msg (a.laneIx (w % a.rw) + w / a.rw % a.mr * a.stride)
  apply h
  simp only [Args.laneIx, Args.stride, hlm, ite_true, Nat.mul_one]
  have ht : w % a.rw < a.rw := Nat.mod_lt _ hrw
  have hx : w / a.rw % a.mr < a.mr := Nat.mod_lt _ hmr
  have h1 : (a.rw - 1 - w % a.rw) * a.mr + a.mr ≤ a.rw * a.mr := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem cwM_congr (a : Args) (f : Nat → BitVec 64) (hrw : 0 < a.rw) (hmr : 0 < a.mr) (hml : a.ml = a.rw * a.mr)
    (hlm : a.lm = true) (h : ∀ i < a.ml, f i = a.msg i) : ({ a with msg := f } : Args).cwM = a.cwM := by
  funext i
  unfold Args.cwM
  rw [cw0_congr a f hrw hmr hml hlm h]
  rfl

theorem node_congr (a : Args) (f : Nat → BitVec 64) (hrw : 0 < a.rw) (hmr : 0 < a.mr) (hml : a.ml = a.rw * a.mr)
    (hlm : a.lm = true) (h : ∀ i < a.ml, f i = a.msg i) : ({ a with msg := f } : Args).node = a.node := by
  have hr : ({ a with msg := f } : Args).rowBytes = a.rowBytes := by
    funext i
    unfold Args.rowBytes
    rw [cwM_congr a f hrw hmr hml hlm h]
  have hl : ({ a with msg := f } : Args).leafSt = a.leafSt := by
    funext i
    unfold Args.leafSt
    rw [hr]
    rfl
  funext k
  induction k with
  | zero => funext t; exact congrFun hl t
  | succ k ih => funext t; simp only [Args.node, ih]

section
variable [XHostV] [AllocModel]

/-- **`commit_words`' arguments at the call**: `argsOf m`'s, the message read from the memory at the call. -/
theorem args_eq {K : Nat} {m d : MachineData} (hpre : Pre K m) (c : C0 m d) :
    WhirCommit.argsOf d = { argsOf m with msg := fun i => word d.dmem (stP m + BitVec.ofNat 64 (8 * i)) } := by
  have nl64 := hpre.nl64
  have lnrt := hpre.lnrt
  have hrw : (reg d .rcx).toNat = nLanes m := by rw [c.rcx, BitVec.toNat_ofNat]; omega
  have hlw : (reg d .r8).toNat = 64 := by rw [c.r8]; rfl
  have hld : (reg d .r9).toNat = lnOf m - 6 + rtOf m := by rw [c.r9, BitVec.toNat_ofNat]; omega
  have hlir : (word d.dmem (rspOf d + BitVec.ofNat 64 8)).toNat = rtOf m := by
    rw [c.rsp]; exact congrArg BitVec.toNat c.w8
  have hml : WhirCommit.mlOf d = stN m := by unfold WhirCommit.mlOf; rw [c.rdx]; rfl
  have hlm : ((d.dmem.get? (rspOf d + BitVec.ofNat 64 16)).getD 0 != 0) = true := by
    obtain ⟨hB, hS1, hS2, h0, h8⟩ := geo hpre
    obtain ⟨bM, -, -⟩ := stackPart hpre (b := at' (B m) 16) (n := 8) (by rw [bN hpre (by decide)]; omega)
      (by rw [bN hpre (by decide)]; omega)
    have := byteOf_word (bM.of_kept c.cf.kept) c.w16 (i := 0) (by decide)
    rw [BitVec.add_zero] at this
    rw [c.rsp]
    show ((d.dmem.get? (at' (B m) 16)).getD 0 != 0) = true
    rw [this]
    decide
  have hmsg : WhirCommit.msgP d = stP m := c.rsi
  unfold WhirCommit.argsOf
  rw [hrw, hlw, hld, hlir, hml, hlm, hmsg]
  rfl

end

end

end X86.Pilot.SOCS0
