module

public import X86.Auto.ViewETabKit
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`'s `map_collect` over view-native invariants

From `IB` to `IC`: `map_collect(1 << n, |i| high[i >> 10] * low[i % low.len()])` into the caller's header, its cells
matched from the views (the two headers are frame cells, the two slices the blocks), its precondition by `preW` and
`ambV`, its effect framed with the result fresh.
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {k D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem elV {d : DataMem} {h p : BitVec 64} {c l : Nat} {f : Nat → El} (hv : VecV decPair d h p c l f) {i : Nat}
    (hi : i < l) : ETW.elV d p i = f i := hv.get i hi

/-- **`map_collect`**, `IB` to `IC`. -/
theorem mcE (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (hmc : MCSpec D)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hA : At2H k m 96 (Ow D m ++ J) cB (IB D m) g st) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (Nx k D m cC (IC D m)) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hh, hV, hL, hH⟩ := id hA.p
  refine At2H.walkFs hx hp hA wB (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  obtain ⟨hV1, hk1⟩ := leafR hpre hA rfl hl.1 (by decide +kernel) hV
  have h := hpre.old
  have hrs := rspF hA rfl hl.1 (by decide +kernel)
  have hdi : ETW.outOf st1.data = EqTableSerial.outOf m :=
    (At2H.argP hl.1 (r := 1) rfl .rdi 0 (by decide +kernel)).trans (by rw [BitVec.add_zero, Fixed.rdi hA.fixed]; rfl)
  have hdx : ETW.hOf st1.data = Fb m + BitVec.ofNat 64 32 := At2H.reg0 hA rfl hl.1 (r := .rdx) 32 (by decide +kernel)
  have hcx : ETW.lOf st1.data = Fb m + BitVec.ofNat 64 8 := At2H.reg0 hA rfl hl.1 (r := .rcx) 8 (by decide +kernel)
  have hn58 := h.n58
  have hn1 : ETW.nOf st1.data = 2 ^ nOf m := by
    unfold ETW.nOf; rw [At2H.argShl1 hl.1 .rsi 18 (by decide +kernel) (by rw [h18]; unfold nOf at hn58; omega), h18]
    rfl
  have hia : inTaskAddr st1.data = inTaskAddr m := by unfold inTaskAddr; rw [hfs1, hfs]
  have hF := hFb hpre
  have hsp := h.sp
  have hz := z_eq D m
  have hK : stack + ETW.Kw D + 96 ≤ stack + cw D m := by unfold cw ETW.Kw; omega
  have hpw : 2 ^ nOf m = 2 ^ (nOf m - 10) * 1024 := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  -- the contents at the call: the headers' words, the tables
  have hL1 := hL.keepV hV.sep hk1 1 5
  have hH1 := hH.keepV hV.sep hk1 2 6
  have hhP : ETW.ptrV st1.data.dmem (ETW.hOf st1.data) = hh := by rw [hdx]; exact hH1.ptrEq
  have hlP : ETW.ptrV st1.data.dmem (ETW.lOf st1.data) = q := by rw [hcx]; exact hL1.ptrEq
  have hhL : ETW.lenV st1.data.dmem (ETW.hOf st1.data) = hn m := by rw [hdx]; exact hH1.lenEq
  have hlL : ETW.lenV st1.data.dmem (ETW.lOf st1.data) = 1024 := by rw [hcx]; exact hL1.lenEq
  obtain ⟨htA, ht0, ht1⟩ := twV hpre hV1 FieldMul.tableAddr (by simp [tbls])
  have hr : All2 (WIn (ownE D m ++ [(q, 16384), (hh, 16 * hn m)] ++ roS m)) [2, 1, 6, 5, 11] (ETW.ro st1.data) := by
    cells [hhP, hhL, hlP, hlL, hdx, hcx]
  have hS : Sep st1.data.dmem [(W (ETW.Kw D) st1.data, stack + ETW.Kw D + 8), (ETW.outOf st1.data, 24)]
      (ETW.ro st1.data ++ statics st1.data) := hV1.sep.sub (I := [0, 4]) (J := [2, 1, 6, 5, 11] ++ [12, 13])
    (by decide) (by cells [hdi]; exact winW hpre hrs (by omega)) (hr.append (by cells [hia])) (by decide)
  have hit : ∀ x ∈ ETW.ro st1.data, ¬ InRange x.1 x.2 (inTaskAddr st1.data) := hia ▸ hV1.sep.notInAll
    (List.mem_append_right _ (statics_it m)) hr fun j c hc hl hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, List.length_append, ownE] at hj hl
      rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp at hl
      cases hc
      exact hpre.ti
  refine At2H.callV hA hJ (win hpre) hmc mcOk rfl (K := stack + ETW.Kw D) (by omega) hl
    (fun hdf => ⟨preW hS (by rw [hrs, hF]; omega) (hdf.trans h.df) (by rw [hrs, hF]; have := h.al; omega)
      (by rw [hn1]; exact Nat.two_pow_pos _) (by rw [hn1]; exact EqTableSerial.pow_lt hn58)
      (by
        rw [hn1, hhL, hpw]; unfold hn; have := Nat.two_pow_pos (nOf m - 10)
        generalize 2 ^ (nOf m - 10) = A at *; omega)
      (by rw [hlL]; decide) htA ht0 ht1 h.z32 hit, ambV ha (hfs1.trans hfs) hV1 hS⟩) (fun _ hq => postW hq)
    (fun c hc a ha => by
      rw [List.mem_singleton.mp hc, hdi] at ha
      exact At2H.inLimR hA (r := 1) rfl (List.mem_singleton_self _) (Nat.le_refl _)
        (by rw [Fixed.rdi hA.fixed, BitVec.add_zero]; exact ha)) fun st2 hq => ?_
  obtain ⟨hV2, hk2⟩ := hV1.call (postW hq).1 (I := [0, 4]) (by cells [hdi]; exact winW0 hpre hrs (by omega))
    hq.2.2.2.2.1 hq.2.2.2.2.2.1 (by rw [hn1]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  obtain ⟨p1, p2, p3, p4, -, -, p7, -, -⟩ := hq
  rw [hn1] at hV2 p7
  rw [hdi, hn1] at p1 p2
  refine ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, hh, _, hV2, hL1.keepV hV1.sep hk2 1 5,
    hH1.keepV hV1.sep hk2 2 6, p4, VecV.ofWords p3 p1 (by unfold ETW.blk; rw [hdi]) p2 (lenB hpre) (Nat.le_refl _)
      fun j hj => (tblV p7 j hj).trans ?_⟩
  have hj' : j < 2 ^ nOf m := hj
  rw [EqTab.eqTab_ge _ (by omega)]
  unfold ETW.val
  rw [hhP, hlP, hlL, elV hH1 (by unfold hn; rw [hpw] at hj'; generalize 2 ^ (nOf m - 10) = A at hj' ⊢; omega),
    elV hL1 (Nat.mod_lt _ (by decide))]
  rfl

end

end

end X86.Auto.ETab
