module

public import X86.Auto.FRecTh1C
public import X86.Auto.FRecFr2
public import X86.Pilot.AutoPathFoldFProgram
public meta import X86.Auto.FRecCuts
public meta import X86.Sym

/-!
# `fors_recover`: the call to `path_fold`, its precondition

`path_fold(leaf, s, path, hints, node)` for tree `c`: the leaf's block at RSI (the accumulator), the output the frame's
root slot (RDI), `s` (RDX, the leaves' word `c`), the tree's path (RCX), the hints (R8), the node closure (R9, in the
frame: the seed's pointer, `&idx`, `&c`). Its cells as pieces of the caller's: the window with the return slot, the
leaf's block and the output, the hints' header, the closure, the path, the seed, `idx` and `c`.
-/

namespace X86.Auto.FRec

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt dgB)
open X86.Auto.PfF (adrsF nmA spNodes hintsF foldF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Auto.FRecC (cE cH cS cC cL cP cK vC vL vP vK)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {hs : List Strm} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem fit_hintsF' {n : Nat} {hs : List Strm} (h : NewCall0XPacked.Fit (n + 10) hs) (pk : List UInt8)
    (idx c s : Nat) (sib : Nat → Dg) (leaf : Dg) :
    ∀ z ≤ 10, NewCall0XPacked.Fit (n + 10 - z) (hintsF hs pk idx c s sib leaf z)
  | 0, _ => h
  | z + 1, hz => NewCall0XPacked.fit_push (by
      rw [show n + 10 - (z + 1) + 1 = n + 10 - z by omega]
      exact fit_hintsF' h pk idx c s sib leaf z (by omega)) _ _

omit [XHostV] [AllocModel] in
/-- The streams' slack after `c` trees. -/
theorem fit_hintsC (hf : NewCall0XPacked.Fit 240 hs) (m : MachineData) :
    ∀ c ≤ 24, NewCall0XPacked.Fit (240 - 10 * c) (hintsC hs m c)
  | 0, _ => hf
  | c + 1, hc => by
    have := fit_hintsF' (n := 240 - 10 * (c + 1)) (hs := hintsC hs m c) (by
      rw [show 240 - 10 * (c + 1) + 10 = 240 - 10 * c by omega]
      exact fit_hintsC hf m c (by omega)) (pkB m) (idxF m) c (sF m c) (sibF m c) (leafF m c) 10 (Nat.le_refl _)
    rw [show 240 - 10 * (c + 1) + 10 - 10 = 240 - 10 * (c + 1) by omega] at this
    exact this

/-- **The call's leaf**: the head's invariant with the leaf's block. -/
theorem pfIL1 (hpre : PreV hs m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 hs m) 560 (allocO m 560 cW ++ J) cL (IL hs m) g st)
    (hm : Match (cL.envAt k g st.data) vL.S0 st1.data) : IL hs m g st1.data := by
  obtain ⟨hI, hcur, h20⟩ := id hA.p
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := hm.regs .r14 (.reg .r14) (by decide +kernel)
  have hrs := rootsSame hA rfl hm (by decide +kernel)
  rw [rootA_eq hA.fixed.base (rfl : rspOf (E0 hs m) = rspOf m)] at hrs
  have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
  have hkp := frameSame hA rfl hm (lo := 112) (hi := 512) (by omega) (by decide +kernel)
  refine ⟨InvH.step hpre hI hfr (hm.kept hA.wf) hrs h14, ?_, h20⟩
  have hb : (cL.envAt k g st.data).regions[0]? = some (g 17, 568) := by
    show (cL.regions g)[0]? = _
    rw [Cut.regions_get]
    rfl
  have hn := hA.wf.noWrap 0 (g 17) 568 hb
  have hf17 : g 17 = rspOf m - BitVec.ofNat 64 560 := Fixed.frame (m0 := E0 hs m) hA.fixed
  have hc : curA m = g 17 + BitVec.ofNat 64 112 := by
    rw [hf17, fr_add hpre (o := 112) (x := 448) (by omega)]
    rfl
  rw [← hcur, hc]
  have hw : Wi (g 17 + BitVec.ofNat 64 112, 16) (g 17 + BitVec.ofNat 64 112, 512 - 112) :=
    ⟨Nat.le_refl _, by dsimp only; omega⟩
  have hnw' : NoWrap (g 17 + BitVec.ofNat 64 112) (512 - 112) := by
    unfold NoWrap at hn ⊢
    rw [toNat_add_ofNat _ _ (by omega_only [hn])]
    omega_only [hn]
  exact PfF.dgAt_keep (hkp.sub hw hnw') (nowrap_within hw hnw')

end

end

end X86.Auto.FRec
