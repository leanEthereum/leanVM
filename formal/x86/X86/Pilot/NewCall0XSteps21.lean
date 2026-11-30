module

public import X86.Pilot.NewCall0XSteps20
public import X86.Pilot.NewCall0XKit22

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's index loop's end

`from174d`: the last window (`w174d`): the power and the length 4 stored, the empty hints' header at 176, then
`Hints::push(lx_index)` of the index vector (`ph_callV`, the windows vector kept apart from the new hints' blocks),
back at 199. `s174` over the four walks.
-/

namespace X86.Pilot.NewCall0XSteps21

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit
  X86.Pilot.ADCallees X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit4
  X86.Pilot.NewCall0XKit11 X86.Pilot.NewCall0XKit21 X86.Pilot.NewCall0XKit22 X86.Pilot.NewCall0XPacked
  X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XSteps17 X86.Pilot.NewCall0XSteps20 X86.Pilot.NewCall0XW153

@[expose] public section

theorem name15 [XHost] {m : MachineData} (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonL 15)).toBitVec (nm "lx_index") := Loaded.bytesAt h (by decide +kernel)

theorem size15 : ((X86.Code.image.find (anonL 15)).map fun p => usizes p.1) = some 8 := by decide +kernel

variable [AllocModel] [XHost] {d0 : DataMem}

omit [AllocModel] [XHost] in
/-- No block of the empty hints. -/
theorem dsep_nil {d : DataMem} {v e : BitVec 64} (hc : capAt d v = 0) : DSep d v e [] := fun x hx hne _ => by
  simp only [hBlksOf, hBlks, List.length_nil, List.range_zero, List.flatMap_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  subst hx
  simp only [blkR, blkAt, hc, ↓reduceIte] at hne
  exact absurd rfl hne

/-- **The last window and `lx_index`'s push** (174 to 199). -/
theorem from174d {k : Nat} (hp : Placed code k) (hph : STHLv.PH 328) {m : MachineData} (hpre : Pre m) (hx : PX m)
    {i : Nat} (h0 : M0 m i d0) {st : MachineState} (hX : X174 k m i d0 3 st) :
    Eventually (stepX) (X199 k m i d0) st := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xb
  have hlen : lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) = 3 := by
    have := congrArg List.length hX.vw.2.1
    rwa [vecV_len, lxWin_len (by omega)] at this
  obtain ⟨hwf, hm, aRQ⟩ := env174_ok hpre hX (Host.addrOf (k + 199)).toBitVec
  obtain ⟨Q, hQ⟩ : ∃ Q, ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) = Q := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, capAt st.data.dmem (SP m + BitVec.ofNat 64 824) = c := ⟨_, rfl⟩
  simp only [env174] at hwf hm
  rw [hQ] at hwf hm aRQ
  have hr := hX.room
  rw [hc] at hr
  have fbw := hX.vw.2.2 (by rw [hc]; omega)
  rw [hQ, hc] at fbw
  have hsc : 64 ≤ c * 16 := by omega
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have fnw := fbw.nw
  unfold NoWrap at fnw
  have aRQ' := aRQ
  unfold Apart at aRQ'
  have aQR : Apart Q (c * 16) (R m) 3392 := apart_fresh fbw.pos (by decide) fbw.nw fbw.fresh (mapR hpre hB.k0).1
  unfold Apart at aQR
  have rgQ := fbw.rg
  unfold Apart at rgQ
  have kG := hpre.kG
  unfold Apart at kG
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  let E := Env.ofMachine st.data [(R m, 3392), (Q, 16 * (3 + 1))] (fun _ => 0) (Host.addrOf (k + 199)).toBitVec
  ok_split w174d_ok with bx cx dx si di bp sp r14 r13 r15 ra l192 l200 l208 l856 le48 le56 ww rg
  walk_open hp w174d hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrq : ∀ {o : Nat}, o < 3392 → (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := fun h => r_off hpre h
  have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ((R m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
      ((R m).toNat + 192 ≤ q.toNat ∧ q.toNat < (R m).toNat + 216) ∨
      ((R m).toNat + 856 ≤ q.toNat ∧ q.toNat < (R m).toNat + 864) ∨
      (Q.toNat + 48 ≤ q.toNat ∧ q.toNat < Q.toNat + 64) :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ⟨h1, h2⟩)
      · simp only [Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr (.inl ⟨h1, h2⟩))
      · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr (.inr ⟨h1, h2⟩))
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hy => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega_only [hbnw, hj])
    dsimp only at hy
    rw [e] at hy
    rcases hy with hy | hy | hy | hy
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, kG, g0, g2, g3, hK, hj]
    · omega_only [hy, rgQ, hj, hsc]
  have hinQ : ∀ q, Q.toNat + 48 ≤ q.toNat → q.toNat < Q.toNat + 64 → InRange Q (c * 16) q :=
    fun q h1 h2 => by rw [inRange_iff fbw.nw]; omega_only [h1, h2, hsc]
  have hB1 : XB m i d0 (vst st st1) := by
    refine xb_vst hpre hB hf1 (fun q hq => ?_) (fun q hq o ho => ?_) (hm1.kept hwf) hm1.df fun q _ => by rw [hlv1]
    · rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inr (.inr (fresh_at fbw.fresh (hinQ q h1 h2)))
    · have h832 : (o = 832 ∨ 1072 ≤ o) ∧ o + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (by omega_only [h2, h832])
      · exact .inl (by omega_only [h2, h832])
      · omega_only [h1, h2, h832]
      · exact fresh_xbO hpre hB fbw.pos fbw.nw fbw.fresh (hinQ q h1 h2) o ho
  have hkf : ∀ o, 16 ≤ o → o < 3392 → (o < 192 ∨ 216 ≤ o) → (o < 856 ∨ 864 ≤ o) →
      st1.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 h4 => hf1 _ fun h => by
    dsimp only at h
    rw [hrq h2] at h
    rcases h with h | h | h | h
    · omega_only [h, h1]
    · omega_only [h, h3]
    · omega_only [h, h4]
    · omega_only [h, aRQ', h2]
  have hwk : ∀ o, o + 8 ≤ 840 ∨ 848 ≤ o → 200 ≤ o → o + 8 ≤ 3376 →
      word st1.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o h2 h0 h3 => word_congr fun j hj => by
      rw [sp_add]
      exact hkf _ (by omega) (by omega) (by omega) (by omega)
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hT : E.load 0 32 8 = xT m i := (hld 16 (by decide)).trans (hX.ws (16, _) List.mem_cons_self)
  have hI : E.load 0 40 8 = BitVec.ofNat 64 (idxN m.dmem (xT m i)) :=
    (hld 24 (by decide)).trans (hX.ws (24, _) (List.mem_cons_of_mem _ List.mem_cons_self))
  -- The index vector, kept; the windows vector, one more entry.
  obtain ⟨hVi1, hpi1, hci1⟩ := vat_keepY hpre hB hf1 hX.vi (X := (Q, 64)) (fun j hj h => by
      rw [sp_add, hrq (by omega)] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega_only [h1, h2, hj]
      · omega_only [h1, h2, hj]
      · omega_only [h1, h2, hj]
      · omega_only [h1, h2, aRQ', hj]) (fbw.nw.mono hsc) (fun q hq => by
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · exact .inr (by rw [inRange_iff (fbw.nw.mono hsc)]; omega_only [h1, h2])) (fun h1 _ => by
      have := hX.vsep h1 (by rw [hc]; omega)
      rw [hQ, hc] at this
      exact this.mono (Nat.le_refl _) hsc) fun _ => by rw [hlv1]
  have hpw : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hwk 832 (by decide) (by decide) (by decide)
  have hcw : word st1.data.dmem (SP m + BitVec.ofNat 64 824) = word st.data.dmem (SP m + BitVec.ofNat 64 824) :=
    hwk 824 (by decide) (by decide) (by decide)
  have hcap1 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = capAt st.data.dmem (SP m + BitVec.ofNat 64 824) := by
    unfold capAt; rw [hcw]
  have hlw : lenAt st1.data.dmem (SP m + BitVec.ofNat 64 824) = 4 := by
    unfold lenAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, sp_r,
      hm1.word hwf (r := 0) (o := 16 + (824 + 16)) (sz := 3392) (by rw [rg]; rfl) rfl (by omega), l856]
    rfl
  have hbk : ∀ j < capAt st.data.dmem (SP m + BitVec.ofNat 64 824) * 16,
      (j < 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) ∨
        16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) + 16 ≤ j) →
      st1.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j) =
        st.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j) := fun j hj hj' => by
    rw [hQ]
    rw [hc] at hj
    rw [hlen] at hj'
    have e : (Q + BitVec.ofNat 64 j).toNat = Q.toNat + j := toNat_add_ofNat _ _ (by omega_only [fnw, hj])
    refine hf1 _ fun h => ?_
    dsimp only at h
    rw [e] at h
    rcases h with h | h | h | h
    · omega_only [h, aQR, hj]
    · omega_only [h, aQR, hj]
    · omega_only [h, aQR, hj]
    · omega_only [h, hj']
  have hbm : ∀ j, 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) ≤ j →
      j < 16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824) + 16 →
      (st1.data.dmem.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) + BitVec.ofNat 64 j)).isSome :=
      fun j h1 h2 => by
    rw [hQ]
    rw [hlen] at h1 h2
    exact hm1.kept hwf _ (fbw.map j (by omega))
  have hbx : word128 st1.data.dmem (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 824) +
      BitVec.ofNat 64 (16 * lenAt st.data.dmem (SP m + BitVec.ofNat 64 824))) =
      cnt m.dmem (idxN m.dmem (xT m i) >>> (8 * 3) % 256) := by
    rw [hQ, hlen]
    unfold word128
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
      hm1.word hwf (r := 1) (o := 16 * 3 + 8) (sz := 16 * (3 + 1)) (by rw [rg]; rfl) rfl (by omega), le56,
      hm1.word hwf (r := 1) (o := 16 * 3) (sz := 16 * (3 + 1)) (by rw [rg]; rfl) rfl (by omega), le48]
    exact hX.rbx
  have hVw1 := vat_push hX.vw hcw hpw (by rw [hlw, hlen]) (by rw [hlen, hc]; exact hr) hbk hbm hbx (by rw [hlv1])
  rw [← lxWin_take _ _ (by omega), List.take_of_length_le (by simp [lxWin])] at hVw1
  rw [List.take_of_length_le (by simp [lxIdx])] at hVi1
  -- The empty hints at 176.
  have hw176 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (SP m + BitVec.ofNat 64 (176 + o)) =
      (loadSym w174d.S0.mem 0 (16 + (176 + o)) 8).eval E := fun o ho => by
    rw [sp_r]
    exact hm1.word hwf (r := 0) (o := 16 + (176 + o)) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)
  have hH1 : HAt d0 st1.data.dmem (SP m + BitVec.ofNat 64 176) [] := by
    refine hat_nil ?_ ?_
    · unfold capAt
      have := hw176 0 (by decide)
      rw [l192] at this
      rw [this]
      rfl
    · unfold lenAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hw176 16 (by decide)
      rw [l208] at this
      rw [this]
      rfl
  have hc176 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = 0 := by
    unfold capAt
    have := hw176 0 (by decide)
    rw [l192] at this
    rw [this]
    rfl
  have hVW1 : VSep st1.data.dmem (SP m + BitVec.ofNat 64 848) (SP m + BitVec.ofNat 64 824) := fun h1 h2 => by
    rw [hci1] at h1
    rw [hcap1] at h2
    rw [hci1, hpi1, hcap1, hpw]
    exact hX.vsep h1 h2
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  refine ph_callV hph hpre hx h0 (st := vst st st1) (st1 := st1) hB1 hH1 (fit_nil (by decide)) (ov := 848)
    (by decide) (by decide) hVi1 (dsep_nil hc176) (ow := 824) (by decide) (by decide) hVw1 (dsep_nil hc176) hVW1
    (SameOutside.refl _ _) (Kept.refl _) rfl hsp1
    ((reg_of hm1 di).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)) size15 (name15 hx.img)
    (by decide +kernel) (by decide) (by decide) (NewCall0XSteps5.lab_lt hx (j := 15) (by simp))
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ (NewCall0XSteps5.lab_lt hx (j := 15) (by simp))))
    (reg_of hm1 dx) ((reg_of hm1 cx).trans ((eval_ptr rfl 864).trans (sp_r m 848).symm)) hpc1
    fun st2 hpc2 hB2 hH2 hcs hFK hW2 hD2 => .done _ ⟨hpc2, ⟨hB2, hH2⟩, ws_keep hX.ws fun p hp j hj => ?_, hW2, hD2,
      (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ?_), (hcs .r14 rfl).trans ((reg_of hm1 r14).trans hT),
      (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ?_), (hcs .rbp rfl).trans ((reg_of hm1 bp).trans hI)⟩
  · have hp1 : p.1 = 16 ∨ p.1 = 24 := by
      simp only [tbT, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp
    exact (hFK _ (by omega) (by omega) (by omega)).trans (hkf _ (by omega) (by omega) (by omega) (by omega))
  · show BinOp.apply .add .W64 (E.load 0 32 8) (BitVec.ofNat 64 32) = _
    rw [hT]
    simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 (E.load 0 32 8) (BitVec.ofNat 64 16) = _
    rw [hT]
    simp only [BinOp.apply, low_W64, ext_W64]

/-- **The window's push, the loop's end** (174 to 153 or 199). -/
theorem s174 {k : Nat} (hp : Placed code k) (hph : STHLv.PH 328) : S174 k := by
  intro m hpre hx i d0 s st h0 hX
  have hs := hX.lt
  obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  · exact Eventually.mono (from174g hp w174a w174a_ok (by decide) hpre hX) fun _ h => .inl h
  · exact Eventually.mono (from174g hp w174b w174b_ok (by decide) hpre hX) fun _ h => .inl h
  · exact Eventually.mono (from174g hp w174c w174c_ok (by decide) hpre hX) fun _ h => .inl h
  · exact Eventually.mono (from174d hp hph hpre hx h0 hX) fun _ h => .inr h

end

end X86.Pilot.NewCall0XSteps21
