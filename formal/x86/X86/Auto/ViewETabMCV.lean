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
/-- An entry of a table read through `ETW.elV`. -/
theorem elV_tbl {d : DataMem} {x : BitVec 64} {f : Nat → El} {N : Nat} (ht : TblAt d x f N) {i : Nat} (hi : i < N) :
    ETW.elV d x i = f i := by
  unfold ETW.elV
  rw [(ht i hi).1, (ht i hi).2]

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
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (2 ^ nOf m) :=
    (hl.1.regs .rsi (.bin .shl .W64 (.lit 1) (.var 18)) (by decide +kernel)).trans (by
      rw [ev_bin, ev_lit, ev_var, vars_envAt, h18, EqTableSerial.shlR _ _ (by unfold EqTableSerial.nOf at hn58; omega)]
      unfold EqTableSerial.nOf
      congr 1
      simp)
  have hp58 := EqTableSerial.pow_lt hn58
  have hn1 : ETW.nOf st1.data = 2 ^ nOf m := by unfold ETW.nOf; rw [hsi, BitVec.toNat_ofNat]; omega
  have hia : inTaskAddr st1.data = inTaskAddr m := by unfold inTaskAddr; rw [hfs1, hfs]
  have hF := hFb hpre
  have hsp := h.sp
  have hz := z_eq D m
  have hK : stack + ETW.Kw D + 96 ≤ stack + cw D m := by unfold cw ETW.Kw; omega
  have hpw : 2 ^ nOf m = 2 ^ (nOf m - 10) * 1024 := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  have hnl : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  -- the contents at the call: the headers' words, the tables
  have hL1 := LowC.keep hV (List.mem_cons_self ..) (hk1 1 _ rfl (by decide)) (hk1 5 _ rfl (by decide)) hL
  have hH1 := HighC.keep hV (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (hk1 2 _ rfl (by decide))
    (hk1 6 _ rfl (by decide)) hH
  have hhP : ETW.ptrV st1.data.dmem (ETW.hOf st1.data) = hh := by unfold ETW.ptrV; rw [hdx]; exact hH1.2.1.2.1
  have hlP : ETW.ptrV st1.data.dmem (ETW.lOf st1.data) = q := by unfold ETW.ptrV; rw [hcx]; exact hL1.2.1.2.1
  have hhL : ETW.lenV st1.data.dmem (ETW.hOf st1.data) = hn m := by
    unfold ETW.lenV; rw [hdx, hH1.2.1.2.2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hnl
  have hlL : ETW.lenV st1.data.dmem (ETW.lOf st1.data) = 1024 := by unfold ETW.lenV; rw [hcx, hL1.2.1.2.2]; rfl
  have hro : ∀ c ∈ roT m, SameOn m.dmem st1.data.dmem c := fun c hc => hV1.ro c (List.mem_append_left _ hc)
  obtain ⟨htA, ht0, ht1⟩ := twAt hpre hro FieldMul.tableAddr (by simp [tbls])
  have hS : Sep st1.data.dmem [(W (ETW.Kw D) st1.data, stack + ETW.Kw D + 8), (ETW.outOf st1.data, 24)]
      (ETW.ro st1.data ++ statics st1.data) := hV1.sep.sub (I := [0, 4]) (J := [2, 1, 6, 5, 11, 12, 13]) (by decide)
    (.cons ⟨_, rfl, winW hpre hrs (by omega)⟩ (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ .nil))
    (.cons ⟨_, rfl, by rw [hdx]; exact wi_refl _⟩ (.cons ⟨_, rfl, by rw [hcx]; exact wi_refl _⟩
      (.cons ⟨_, rfl, by rw [hhP, hhL]; exact wi_refl _⟩ (.cons ⟨_, rfl, by rw [hlP, hlL]; exact wi_refl _⟩
        (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, wi_refl _⟩ (.cons ⟨_, rfl, by rw [hia]; exact wi_refl _⟩ .nil)))))))
    (by decide)
  have hit : ∀ x ∈ ETW.ro st1.data, ¬ InRange x.1 x.2 (inTaskAddr st1.data) := fun x hx => by
    rw [hia]
    have hT := List.mem_append_right (roT m) (statics_it m)
    simp only [ETW.ro, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [hdx]; exact hV1.sep.notIn hT (List.mem_of_getElem? (i := 2) rfl)
    · rw [hcx]; exact hV1.sep.notIn hT (List.mem_of_getElem? (i := 1) rfl)
    · rw [hhP, hhL]; exact hV1.sep.notIn hT (List.mem_of_getElem? (i := 6) rfl)
    · rw [hlP, hlL]; exact hV1.sep.notIn hT (List.mem_of_getElem? (i := 5) rfl)
    · exact hpre.ti
  refine At2H.callV hA hJ (win hpre) hmc mcOk rfl (K := stack + ETW.Kw D) (by omega) hl
    (fun hdf => ⟨preW hS (by rw [hrs, hF]; omega) (hdf.trans h.df) (by rw [hrs, hF]; have := h.al; omega)
      (by rw [hn1]; exact Nat.two_pow_pos _) (by rw [hn1]; exact EqTableSerial.pow_lt hn58)
      (by
        rw [hn1, hhL, hpw]; unfold hn; have := Nat.two_pow_pos (nOf m - 10)
        generalize 2 ^ (nOf m - 10) = A at *; omega)
      (by rw [hlL]; decide) htA ht0 ht1 h.z32 hit, ambV ha (hfs1.trans hfs) hV1
      (List.mem_append_right _ (statics_nt m)) (List.mem_append_right _ (statics_it m)) hS (List.mem_cons_self ..)
      (List.mem_append_right _ (statics_nt _)) (List.mem_append_right _ (statics_it _))⟩) (fun _ hq => postW hq)
    (fun c hc a ha => by
      rw [List.mem_singleton.mp hc, hdi] at ha
      exact At2H.inLimR hA (r := 1) rfl (List.mem_singleton_self _) (Nat.le_refl _)
        (by rw [Fixed.rdi hA.fixed, BitVec.add_zero]; exact ha)) fun st2 hq => ?_
  obtain ⟨hV2, hk2⟩ := hV1.call (postW hq).1 (I := [0, 4]) (.cons ⟨_, rfl, winW0 hpre hrs (by omega)⟩
    (.cons ⟨_, rfl, by rw [hdi]; exact wi_refl _⟩ .nil)) hq.2.2.2.2.1 hq.2.2.2.2.2.1
    (by rw [hn1]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  obtain ⟨p1, p2, p3, p4, -, -, p7, -, -⟩ := hq
  rw [hn1] at hV2 p7
  rw [hdi, hn1] at p1 p2
  refine ⟨⟨by auto_ghosts; exact h18, by auto_ghosts; exact h19, h16⟩, q, hh, _, hV2,
    LowC.keep hV1 (List.mem_cons_self ..) (hk2 1 _ rfl (by decide)) (hk2 5 _ rfl (by decide)) hL1,
    HighC.keep hV1 (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (hk2 2 _ rfl (by decide))
      (hk2 6 _ rfl (by decide)) hH1, p3, p4, ⟨p1, by unfold ETW.blk; rw [hdi], p2⟩, fun j hj => ?_⟩
  have hj' : j < 2 ^ nOf m := hj
  rw [EqTab.eqTab_ge _ (by omega)]
  have := p7 j hj
  unfold ETW.val at this
  rwa [hhP, hlP, hlL, elV_tbl hH1.2.2 (by unfold hn; rw [hpw] at hj'; generalize 2 ^ (nOf m - 10) = A at hj' ⊢; omega),
    elV_tbl hL1.2.2 (Nat.mod_lt _ (by decide))] at this

end

end

end X86.Auto.ETab
