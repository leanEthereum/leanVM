module

public import X86.Pilot.PSumElem2
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: an element turn, the step

`el_acc`: every leaf of `w64` holds the sums with the turn's term added (`psums_succ`, the products' lanes
`rvZ_lane`, `rvI_lane` over the elements' words). `elemOk`: the next element, the next chunk (the cursors moved by
`32 width`), or the sums' end (the length copy rewritten with its own value, by `afterNew`).
-/

namespace X86.Pilot.PSumElem

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.ADCallees (blkR InAny)
open X86.Pilot.LayerMulAdd (pxor mulP mulE tVal tV_val)
open X86.Pilot.PSumMul (RZ RI rvZ_lane rvI_lane)

@[expose] public section

theorem xor_ev (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by
  simp only [BinOp.apply, low_W64, ext_W64]

section
variable [AllocModel] [XHost]

/-- **The turn's term added** at every leaf. -/
theorem el_acc {k : Nat} {m : MachineData} {g : G} {c j : Nat} {st : MachineState} (hA : At64 k m g c j st)
    {ret : BitVec 64} {S : SState} {d : MachineData} (hm' : Match (EL m st (ix (wOf m) c j) ret) S d)
    (dx : S.reg .rdx = some (.bin .xor .W64 (.reg .rdx) (.vlane RZ 0)))
    (cx : S.reg .rcx = some (.bin .xor .W64 (.reg .rcx) (.vlane RZ 1)))
    (r12 : S.reg .r12 = some (.bin .xor .W64 (.reg .r12) (.vlane RI 0)))
    (bx : S.reg .rbx = some (.bin .xor .W64 (.reg .rbx) (.vlane RI 1))) :
    Acc (psums m g (c * wOf m + j + 1)) d := by
  have f := elF hA
  have ia := f.ia
  have ib := f.ib
  let E := EL m st (ix (wOf m) c j) ret
  have hl : ∀ (r : Nat) (p : BitVec 64) (x : Nat), E.regions[r]? = some (p + BitVec.ofNat 64 (16 * x), 16) →
      Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * x)) 16 → ∀ h < 2, E.load r (8 * h) 8 = tw st.data.dmem p x h :=
    fun r p x hr hM h hh => (load_eq (m := st.data) (vars := fun _ => 0) (ret := ret) hr hM (by omega)).trans
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl)
  have m1 : Mapped st.data.dmem (ptrAt st.data.dmem (aV m) + BitVec.ofNat 64 (16 * ix (wOf m) c j)) 16 :=
    f.ma.shift (by omega)
  have m2 : Mapped st.data.dmem (ptrAt st.data.dmem (bV m) + BitVec.ofNat 64 (16 * ix (wOf m) c j)) 16 :=
    f.mb.shift (by omega)
  have m3 : Mapped st.data.dmem (ptrAt st.data.dmem (aV m) + BitVec.ofNat 64 (16 * (ix (wOf m) c j + wOf m))) 16 :=
    f.ma.shift (by omega)
  have m4 : Mapped st.data.dmem (ptrAt st.data.dmem (bV m) + BitVec.ofNat 64 (16 * (ix (wOf m) c j + wOf m))) 16 :=
    f.mb.shift (by omega)
  have l10 : E.load 1 0 8 = tw st.data.dmem (ptrAt st.data.dmem (aV m)) (ix (wOf m) c j) 0 :=
    hl 1 _ _ rfl m1 0 (by decide)
  have l18 : E.load 1 8 8 = tw st.data.dmem (ptrAt st.data.dmem (aV m)) (ix (wOf m) c j) 1 :=
    hl 1 _ _ rfl m1 1 (by decide)
  have l20 : E.load 2 0 8 = tw st.data.dmem (ptrAt st.data.dmem (bV m)) (ix (wOf m) c j) 0 :=
    hl 2 _ _ rfl m2 0 (by decide)
  have l28 : E.load 2 8 8 = tw st.data.dmem (ptrAt st.data.dmem (bV m)) (ix (wOf m) c j) 1 :=
    hl 2 _ _ rfl m2 1 (by decide)
  have l30 : E.load 3 0 8 = tw st.data.dmem (ptrAt st.data.dmem (aV m)) (ix (wOf m) c j + wOf m) 0 :=
    hl 3 _ _ rfl m3 0 (by decide)
  have l38 : E.load 3 8 8 = tw st.data.dmem (ptrAt st.data.dmem (aV m)) (ix (wOf m) c j + wOf m) 1 :=
    hl 3 _ _ rfl m3 1 (by decide)
  have l40 : E.load 4 0 8 = tw st.data.dmem (ptrAt st.data.dmem (bV m)) (ix (wOf m) c j + wOf m) 0 :=
    hl 4 _ _ rfl m4 0 (by decide)
  have l48 : E.load 4 8 8 = tw st.data.dmem (ptrAt st.data.dmem (bV m)) (ix (wOf m) c j + wOf m) 1 :=
    hl 4 _ _ rfl m4 1 (by decide)
  have gf : ∀ (v : BitVec 64) (l : List P) (x : Nat), vecP st.data.dmem v = l → x < lenAt st.data.dmem v →
      l.getD x z0 = (tw st.data.dmem (ptrAt st.data.dmem v) x 0, tw st.data.dmem (ptrAt st.data.dmem v) x 1) :=
    fun v l x hv hx => by rw [← hv]; exact elP_getD hx
  have ga := gf _ _ (ix (wOf m) c j) hA.rd.ea (by have := f.la; omega)
  have ga1 := gf _ _ (ix (wOf m) c j + wOf m) hA.rd.ea f.la
  have gb := gf _ _ (ix (wOf m) c j) hA.rd.eb (by have := f.lb; omega)
  have gb1 := gf _ _ (ix (wOf m) c j + wOf m) hA.rd.eb f.lb
  have ht := term_eq (s := psums m g (c * wOf m + j)) ga ga1 gb gb1
  rw [psums_succ hA.lt hA.jlt]
  unfold ix at ht
  rw [ht]
  obtain ⟨a1, a2, a3, a4⟩ := hA.acc
  have z0 := rvZ_lane E (k := 0) (by decide)
  have z1 := rvZ_lane E (k := 1) (by decide)
  have i0 := rvI_lane E (k := 0) (by decide)
  have i1 := rvI_lane E (k := 1) (by decide)
  simp only [PSumMul.L, l10, l18, l20, l28, l30, l38, l40, l48] at z0 z1 i0 i1
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (hm'.regs .rdx _ dx).trans ?_
    show BinOp.apply .xor .W64 (reg st.data .rdx) ((RZ.eval E).extractLsb' (64 * 0) 64) = _
    rw [xor_ev, z0, a1]; rfl
  · refine (hm'.regs .rcx _ cx).trans ?_
    show BinOp.apply .xor .W64 (reg st.data .rcx) ((RZ.eval E).extractLsb' (64 * 1) 64) = _
    rw [xor_ev, z1, a2]; rfl
  · refine (hm'.regs .r12 _ r12).trans ?_
    show BinOp.apply .xor .W64 (reg st.data .r12) ((RI.eval E).extractLsb' (64 * 0) 64) = _
    rw [xor_ev, i0, a3]; rfl
  · refine (hm'.regs .rbx _ bx).trans ?_
    show BinOp.apply .xor .W64 (reg st.data .rbx) ((RI.eval E).extractLsb' (64 * 1) 64) = _
    rw [xor_ev, i1, a4]; rfl

end

end

end X86.Pilot.PSumElem
