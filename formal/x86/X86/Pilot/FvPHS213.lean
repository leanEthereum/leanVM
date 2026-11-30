module

public import X86.Pilot.FvPHS250

/-!
# `leanvm_fv_prove`'s guest: the push's head (213), its conditions and match

`c0_eval` .. `c3_eval`: `w213`'s conditions. `eT_eval`, `eR_eval`: the last element and the elements' end from the
groups' count and pointer. `m213`: the match at 213 with `n' + 1` groups. `VR.congr`: `VR` through the registers it
reads.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks

@[expose] public section

section
variable [Labels]

theorem c0_eval (env : Sym.Env) : c0.eval env = (env.load 0 6416 8 == 0#64) := by
  show (low .W64 (BinOp.apply .and .W64 (env.load 0 6416 8) (env.load 0 6416 8)) == low .W64 (BitVec.ofNat 64 0)) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem c1_eval (env : Sym.Env) : c1.eval env = (eT.eval env == 0#64) := by
  show (low .W64 (BinOp.apply .and .W64 (eT.eval env) (eT.eval env)) == low .W64 (BitVec.ofNat 64 0)) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem c2_eval (env : Sym.Env) : c2.eval env = !(low .W32 (env.load 1 0 4) == low .W32 (env.regs .rdi)) := rfl

theorem c3_eval (env : Sym.Env) : c3.eval env = !(env.load 1 24 8 == env.load 1 8 8) := by
  show (!(low .W64 (env.load 1 24 8) == low .W64 (env.load 1 8 8))) = _
  simp only [low_W64]

omit [Labels] in
theorem beqF {x y : BitVec 64} (h : x.toNat ≠ y.toNat) : (x == y) = false :=
  beq_eq_false_iff_ne.mpr fun e => h (congrArg BitVec.toNat e)

section
variable {env : Sym.Env} {P : BitVec 64} {n' : Nat}

theorem eE_eval (h1 : env.load 0 6416 8 = BitVec.ofNat 64 (n' + 1)) (h2 : env.load 0 40 8 = P) :
    eE.eval env = P + BitVec.ofNat 64 (32 * (n' + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 5)) (env.load 0 40 8) = _
  rw [h1, h2]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 by decide, BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [Width.bits]
  omega

theorem eT_eval (h1 : env.load 0 6416 8 = BitVec.ofNat 64 (n' + 1)) (h2 : env.load 0 40 8 = P) :
    eT.eval env = eAt P n' + BitVec.ofInt 64 0 := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (eE.eval env) = _
  rw [eE_eval h1 h2]
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold eAt
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

theorem eR_eval (h1 : env.load 0 6416 8 = BitVec.ofNat 64 (n' + 1)) (h2 : env.load 0 40 8 = P) :
    eR.eval env = eAt P n' + BitVec.ofInt 64 32 := by
  have e := eE_eval h1 h2
  show BinOp.apply .add .W64 (env.load 0 40 8) (BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 5)) = _
  have e' : BinOp.apply .add .W64 (env.load 0 40 8) (BinOp.apply .shl .W64 (env.load 0 6416 8)
      (BitVec.ofNat 64 5)) = eE.eval env := by
    show _ = BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 0 6416 8) (BitVec.ofNat 64 5)) (env.load 0 40 8)
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm]
  rw [e', e]
  unfold eAt
  rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

end

end

/-- `VR` through the registers it reads. -/
theorem VR.congr {d d1 : MachineData} {t : Nat} {cap ptr : BitVec 64} (h9 : reg d1 .r9 = reg d .r9)
    (h10 : reg d1 .r10 = reg d .r10) (h11 : reg d1 .r11 = reg d .r11) (h13 : reg d1 .r13 = reg d .r13)
    (hbx : reg d1 .rbx = reg d .rbx) (hv : VR d t cap ptr) : VR d1 t cap ptr := by
  unfold VR at hv ⊢
  rw [h9, h10, h11, h13, hbx]
  exact hv

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [AllocModel] in
theorem E213_base (m d : MachineData) (n' : Nat) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (E213 m d n' ret) = G m - 16#64 + BitVec.ofNat 64 o := eval_ptr rfl o

/-- **The match at 213**, `n' + 1` groups. -/
theorem m213 (hpre : Pre K Kn M m) {n' : Nat} {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = G m) (h6400 : word st.data.dmem (fa m 6400) = BitVec.ofNat 64 (n' + 1))
    (h24 : word st.data.dmem (fa m 24) = ptrAt st.data.dmem (fa m 6384)) (ret : BitVec 64) :
    Match (E213 m st.data n' ret) S213 st.data := by
  have h0 : Match (E213 m st.data n' ret) (init [19680, 32] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans ((BitVec.sub_add_cancel _ _).symm.trans
      (E213_base m st.data n' ret 16).symm), trivial⟩ trivial trivial trivial
  have l1 : (E213 m st.data n' ret).load 0 6416 8 = BitVec.ofNat 64 (n' + 1) :=
    (ldW hpre hk _ _ (o := 6400) (by decide)).trans h6400
  have l2 : (E213 m st.data n' ret).load 0 40 8 = ptrAt st.data.dmem (fa m 6384) :=
    (ldW hpre hk _ _ (o := 24) (by decide)).trans h24
  exact (h0.withAlias (eT_eval l1 l2)).withAlias (eR_eval l1 l2)

end

end

end X86.Pilot.FvPH
