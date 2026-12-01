module

public import X86.Auto.PfxMem

/-!
# `path_fold`: reading the leaf's memory

The words and bytes the walk wrote to the frame before the call, as the terms the leaf's state gives them: the
turn's bit test, a byte of a stored 4-byte word.
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot

@[expose] public section

theorem evBit (e x : BitVec 64) (hz : x.toNat < 16) :
    CmpOp.apply .bit .W64 e (UnOp.apply (.zext .W8) .W32 (UnOp.apply .trunc .W32
      (BinOp.apply .add .W64 x (BitVec.ofNat 64 0)))) = e.toNat.testBit x.toNat := by
  have h : (UnOp.apply (.zext .W8) .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 x (BitVec.ofNat 64 0)))).toNat
      = x.toNat := by
    simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
    simp
    omega
  simp only [CmpOp.apply, low_W64, h, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), BitVec.testBit_toNat]

section
variable [XHostV] {k : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {d : MachineData}

/-- **A narrow word of the frame** at a leaf: the walk's symbolic load there. -/
theorem leafMem (hA : At2H k m0 168 O cS P g st) (hm : Match (cS.envAt k g st.data) S d) {o n : Nat}
    (hle : o + n ≤ 176) (hn : n ≤ 8) :
    wordN d.dmem (fb m0 168 + BitVec.ofNat 64 o) n = (loadSym S.mem 0 o n).eval (cS.envAt k g st.data) := by
  have hb : (cS.envAt k g st.data).regions[0]? = some (g 17, 176) := by
    show (cS.regions g)[0]? = _
    rw [Cut.regions_get, show cS.rs[0]? = some (17, 176) from rfl]
    rfl
  have e : fb m0 168 = g 17 := (Fixed.frame hA.fixed).symm
  rw [e]
  exact wordN_leaf hm hA.wf hb hle hn

end

end

end X86.Auto.Pfx
