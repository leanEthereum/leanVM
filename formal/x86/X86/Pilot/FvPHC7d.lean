module

public import X86.Pilot.FvPHC7
public import X86.Pilot.FvPHRec

/-!
# `leanvm_fv_prove`'s guest: the new group's record's `u32`s

`st274`: after a walk from 274 storing the record (`recW`, `recW2`), the block's ten `u32`s are the record's
(`rvOf` of the registers at 264), for `rdec_of`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHCWalks
open X86.Pilot.FvPGOpWalks (tr)

@[expose] public section

theorem ev_tr32 [Labels] (env : Sym.Env) (x : Sym) :
    ((Sym.un .trunc .W32 x).eval env).toNat = (x.eval env).toNat % 2 ^ 32 := by
  show (ext .W32 (low .W32 (x.eval env))).toNat = _
  rw [toNat_ext, toNat_low]

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- **The block's `u32`s after the store**: the record's. -/
theorem st274 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {d0 : MachineData} {st : MachineState} (hA : A274 k K m j hd ops l hs rest pc h rest2 d0 st) {ret : BitVec 64}
    (hwf : (E274 m st.data ret).WF) {S : SState} (hr : recW S = true) (hr2 : recW2 S = true) {d1 : MachineData}
    (hm : Match (E274 m st.data ret) S d1) :
    ∀ i < 10, Mem.loadInt d1.dmem (reg st.data .rax + BitVec.ofNat 64 (4 * i)) 4 =
      some (((rvOf m st.data.dmem d0 (h.w.getD 0 0)).getD i 0 : Nat) : Int) := by
  have hk := hA.bd.kept
  have hr' := hr
  unfold recW at hr'
  ok_split hr' with t0 t4 t8 t12 t16 t20 t24 t32 t36
  have hr2' := hr2
  unfold recW2 at hr2'
  ok_split hr2' with u24 u28
  have hb1 : (E274 m st.data ret).regions[1]? = some (reg st.data .rax, 40) := rfl
  have lN : ∀ o w, o + 16 + w ≤ 19680 →
      (Sym.load 0 (o + 16) w).eval (E274 m st.data ret) = wordN st.data.dmem (fa m o) w :=
    fun o w hw => ldN hpre hk _ ret hw
  have lW : ∀ o, o + 24 ≤ 19680 →
      (Sym.load 0 (o + 16) 8).eval (E274 m st.data ret) = word st.data.dmem (fa m o) :=
    fun o hw => ldW hpre hk _ ret hw
  have ht := hA.t16
  have hbx := (reg d0 .rbx).isLt
  intro i hi
  obtain ⟨a, b⟩ := Match.loadSym hm hwf (r := 1) (b := reg st.data .rax) hb1 (o := 4 * i) (n := 4)
    (by omega) (by decide)
  rw [a]
  refine congrArg (fun x : Nat => some (x : Int)) ?_
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, rvOf, lo32, List.getD_cons_zero, List.getD_cons_succ] at b ⊢
  · rw [t0, lN 96 4 (by decide), hA.s96, BitVec.toNat_ofNat]
    omega
  · rw [t4, lN 64 4 (by decide)] at b ⊢
    omega
  · rw [t8, ev_tr32]
    have := hA.r13
    unfold lo32 at this
    exact this
  · rw [t12, tr, FvPG.ev_tr]
    show (reg st.data .r12).toNat % 2 ^ 32 = _
    rw [hA.r12]
  · rw [t16, tr, FvPG.ev_tr]
    show (reg st.data .rbx).toNat % 2 ^ 32 = _
    rw [hA.rbx]
  · rw [t20, ev_tr32, lW 24 (by decide), hA.s24]
  · rw [u24, FvPG.ev_bytes, lW 16 (by decide), hA.s16]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rw [u28, FvPG.ev_bytes, lW 16 (by decide), hA.s16]
    simp only [Nat.reduceMul, Nat.reducePow]
    omega
  · rw [t32, ev_tr32, lW 40 (by decide), hA.s40]
  · rw [t36, lN 72 4 (by decide)] at b ⊢
    omega

end

end

end X86.Pilot.FvPH
