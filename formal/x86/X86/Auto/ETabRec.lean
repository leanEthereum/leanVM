module

public import X86.Auto.ETabEntry
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`: the recursive call

`high = eq_table(&r[10..])` into the frame's slot at 32: its precondition is ours over `r[10..]` (`EqTab.Pre` with
`n - 10`, its window `Z D (n - 10)` bytes below the call, 112 less than ours, `Amb` there), by the recursion's
hypothesis (`PostS`); back at `cB` with `high`'s block, header and table (`InvB`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)
open X86.End (numThreadsAddr inTaskAddr stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

/-- A reduction table at a later state whose window and output lie inside ours. -/
theorem tblAt {d : MachineData} (hpre : Pre D m) (hs : SameOutside m.dmem d.dmem (WinE D m))
    (hk : Kept m.dmem d.dmem) {T : BitVec 64} (ht : Tbl D m T) (hlo : (K D m).toNat ≤ (K D d).toNat)
    (hhi : (K D d).toNat + (Z D (nOf d) + 8) ≤ (K D m).toNat + (Z D (nOf m) + 8))
    (ho1 : (K D m).toNat ≤ (EqTableSerial.outOf d).toNat)
    (ho2 : (EqTableSerial.outOf d).toNat + 24 ≤ (K D m).toNat + (Z D (nOf m) + 8)) : Tbl D d T := by
  have e := agreeW (o := 0) hpre hs ht.map ht.nw ht.o ht.win ht.g (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
  exact ⟨ht.map.of_kept hk, ht.nw, ht.al, by rw [e]; exact ht.w0,
    by rw [agreeW (o := 8) hpre hs ht.map ht.nw ht.o ht.win ht.g (by omega)]; exact ht.w1,
    apart_in ht.win hlo hhi, ht.g, apart_in ht.win ho1 ho2⟩

/-- `eq_table`'s label. -/
abbrev selfL : Label := X86.Code.F.Multilinear_eq_table_522dbc3e.sym

/-- What the recursion's hypothesis gives: our contract below `n` variables. -/
abbrev IH (D : Nat) (m : MachineData) : Prop :=
  Spec (Labels.label selfL) (fun d => (Pre D d ∧ Amb (Z D (nOf d)) d) ∧ nOf d < nOf m) (PostS D)

/-- **The recursive call**: `high = eq_table(&r[10..])`, back at `cB`. -/
theorem recStep (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (ih : IH D m)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hJa : JAll m J st.data.dmem) (hA : At2H k m 96 (Ow D m ++ J) cA (InvA m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧ JAll m J' st2.data.dmem ∧
      At2H k m 96 (Ow D m ++ J') cB (InvB m) g' st2) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hL, hR⟩ := id hA.p
  refine At2H.walkFs hx hp hA wA (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  have hw := win hpre
  have h := hpre.old
  have hz := h.sp
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hzr := EqTab.z_rec D (n := nOf m) (by omega)
  have hzs : stack + D + 176 ≤ Z D (nOf m - 10) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hm := hl.1
  have hdi : reg st1.data .rdi = Fb m + BitVec.ofNat 64 32 :=
    (hm.regs .rdi (.ptr 0 (32 : Nat)) (by decide +kernel)).trans (ev_frA hA rfl 32)
  have hsi : reg st1.data .rsi = reg m .rsi + BitVec.ofNat 64 160 :=
    (hm.regs .rsi (.bin .add .W64 (.lit 160) (.var 19)) (by decide +kernel)).trans
      (by rw [ev_bin, ev_var, ev_lit, vars_envAt, h19, ap_add, BitVec.add_comm])
  have hdx : reg st1.data .rdx = reg m .rdx + BitVec.ofNat 64 18446744073709551606 :=
    (hm.regs .rdx (.bin .add .W64 (.var 18) (.lit 18446744073709551606)) (by decide +kernel)).trans
      (by rw [ev_bin, ev_var, ev_lit, vars_envAt, h18, ap_add])
  have hn1 : nOf st1.data = nOf m - 10 := by
    unfold EqTableSerial.nOf at *
    rw [hdx, BitVec.toNat_add]
    unfold reg at *
    simp only [BitVec.toNat_ofNat]
    omega
  have hs : SameOutside m.dmem st1.data.dmem (WinE D m) :=
    leafSame hA hJ hw rfl rfl rfl (by decide +kernel) (At2H.leafFoot hA hm)
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
  have heq := leafKeep hA rfl hm (by decide +kernel)
  have hrs : rspOf st1.data = Fb m :=
    (hm.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans (by rw [ev_frA hA rfl 0]; exact BitVec.add_zero _)
  -- the numbers
  have hrN := h.rNw
  unfold NoWrap at hrN
  have hn58 := h.n58
  have hal := h.al
  have hr16 : 16 * nOf m = 16 * (nOf m - 10) + 160 := by omega
  have hrP : rP st1.data = rP m + BitVec.ofNat 64 160 := hsi
  have hrPN : (rP st1.data).toNat = (rP m).toNat + 160 := by rw [hrP, toNat_add_ofNat _ _ (by omega)]
  have hON : (EqTableSerial.outOf st1.data).toNat = (rspOf m).toNat - 64 := by
    unfold EqTableSerial.outOf; rw [hdi, toNat_add_ofNat _ _ (by omega), hFb]; omega
  have hcw : Z D (nOf st1.data) ≤ stack + cw D m := by rw [hn1]; unfold cw; unfold Z at hzr ⊢; omega
  have hia : inTaskAddr st1.data = inTaskAddr m := by
    unfold inTaskAddr; rw [hfs1, hfs]
  have hfr : Mapped m.dmem (Fb m) 104 := mapped_sub h.wMap h.wNw (by omega) (by omega)
  -- the registry and the frame's words above the return slot as at the cut
  have hreg : ∀ a, InRange base size a → st1.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha => heq a fun hx => by
    have hg := h.wG
    unfold Apart at hg
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    rw [inRange_iff (by omega), hFb] at hx
    rw [inRange_iff hb] at ha
    omega
  have hl1 : live st1.data.dmem = live st.data.dmem := live_congr fun i hi => hreg _ (by
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
    omega)
  refine (At2H.callOAt hA hJ hw ih recOk rfl (K := Z D (nOf st1.data)) hcw hl
    (fun hk hf hdf hr hK0 hWm hWn hWg => ?_) (fun st2 hf hq => ?_)).mono fun st2 ⟨J', hJ', hJJ, hB⟩ =>
      ⟨J', _, hJ', jallCall hJa (leafNone hpre hA rfl rfl (by decide +kernel) hm) hJJ, hB⟩
  · -- `eq_table(&r[10..])`'s precondition
    have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 96 := by rw [hr]; exact hFb
    have hKd : (K D st1.data).toNat = (rspOf m).toNat - 96 - Z D (nOf st1.data) := by
      unfold K; rw [toNat_below (by omega), hr1]
    rw [hn1] at hKd
    have hO := (show Mapped m.dmem (EqTableSerial.outOf st1.data) 24 by
      unfold EqTableSerial.outOf; rw [hdi]
      exact mapped_sub h.wMap h.wNw (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
    have hlo : (K D m).toNat ≤ (K D st1.data).toNat := by rw [hKd]; omega
    have hhi : (K D st1.data).toNat + (Z D (nOf st1.data) + 8) ≤ (K D m).toNat + (Z D (nOf m) + 8) := by
      rw [hKd, hn1]; omega
    have ho1 : (K D m).toNat ≤ (EqTableSerial.outOf st1.data).toNat := by rw [hON]; omega
    have ho2 : (EqTableSerial.outOf st1.data).toNat + 24 ≤ (K D m).toNat + (Z D (nOf m) + 8) := by rw [hON]; omega
    have hrw := h.rW
    have hrg := h.rG
    have hwg := h.wG
    unfold Apart at hrw hrg hwg
    refine ⟨⟨⟨⟨hK0, by rw [hr1]; omega, hWm, hWn, hWg, by rw [hn1]; omega, hO.of_kept hk,
      by unfold NoWrap; omega,
      by unfold Apart; rw [hKd, hON, hn1]; omega, by unfold Apart; rw [hON]; omega, ?_,
      by unfold NoWrap; rw [hrPN, hn1]; omega,
      by unfold Apart; rw [hrPN, hKd, hn1]; omega, by unfold Apart; rw [hrPN, hn1]; omega,
      by unfold Apart; rw [hrPN, hON, hn1]; omega, tblAt hpre hs hk h.t1 hlo hhi ho1 ho2,
      tblAt hpre hs hk h.t2 hlo hhi ho1 ho2, tblAt hpre hs hk h.t3 hlo hhi ho1 ho2, hdf.trans h.df, h.z32⟩,
      tblAt hpre hs hk hpre.tm hlo hhi ho1 ho2, apart_in ha.numWin ho1 ho2,
      by rw [hia]; exact fun hi => ha.inTaskWin ((inRange_iff hwn).mpr (by
        have := (inRange_iff (by unfold NoWrap at *; omega)).mp hi; omega)),
      by rw [hia]; exact hpre.ti⟩, ambAt hpre ha hs (hfs1.trans hfs) (fun x y hxy => ?_) hlo hhi⟩,
      by rw [hn1]; omega⟩
    · rw [hrP, hn1]
      exact (mapped_sub h.rMap h.rNw (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).of_kept hk
    · rw [hl1] at hxy
      by_cases hx : x = q
      · rw [hx, hL.b.lv] at hxy
        obtain rfl := (Option.some.inj hxy).symm
        refine .inr fun p hp => ?_
        rw [hx] at hp
        have h' := (inRange_iff hL.b.fr.1).mp hp
        obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
        exact hL.b.fr.2.1 i hi
      · exact .inl (by rw [← hR x (by simpa using hx)]; exact hxy)
  · -- back from the recursive call: `high`'s header at frame offset 32, its block and table
    obtain ⟨⟨p1, p2, p3, p4, p5, p6, -, p8, p9, p10⟩, p11⟩ := hq
    have hO : EqTableSerial.outOf st1.data = Fb m + BitVec.ofNat 64 32 := hdi
    have hln : lenOf st1.data = hn m := by unfold lenOf hn; rw [hn1]
    have hsz : szOf st1.data = 16 * hn m := by unfold szOf; rw [hln]
    rw [hO, hln] at p1 p2
    rw [hsz] at p5 p6 p11
    rw [hn1, hln] at p8
    have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
    have hb := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hb
    have hwg := h.wG
    unfold Apart at hwg
    have hKd : (K D st1.data).toNat = (rspOf m).toNat - 96 - Z D (nOf m - 10) := by
      unfold K; rw [hn1, hrs, toNat_below (by rw [hFb]; omega), hFb]
    have hFb8 : (Fb m).toNat + 104 ≤ 2 ^ 64 := by omega
    -- a byte that is data memory at the cut, outside the return slot, `high`'s header, the callee's window and the
    -- registry, is kept
    have hk2 : ∀ a, ¬ InRange (Fb m) 8 a → ¬ InRange (Fb m + BitVec.ofNat 64 32) 24 a →
        ¬ InRange (K D st1.data) (Z D (nOf st1.data)) a → ¬ InRange base size a → (st.data.dmem.get? a).isSome →
        st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 h3 h4 h5 =>
      (p9 a fun hx => by
        rcases hx with hx | hx | hx | hx
        · rw [hO] at hx; exact h2 hx
        · exact h3 hx
        · exact h4 hx
        · rw [heq a h1] at hx
          rw [hx] at h5
          cases h5).trans (heq a h1)
    have h32 : (Fb m + BitVec.ofNat 64 32).toNat = (Fb m).toNat + 32 := toNat_add_ofNat _ _ (by omega)
    have hKn : (K D st1.data).toNat + Z D (nOf st1.data) ≤ 2 ^ 64 := by rw [hKd, hn1]; omega
    -- the frame's words from 8 to 32 are kept
    have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 32 →
        word st2.data.dmem (Fb m + BitVec.ofNat 64 o) = word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      word_congr fun i hi => by
        have ht : (Fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (Fb m).toNat + o + i := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
        refine hk2 _ (fun h' => ?_) (fun h' => ?_) (fun h' => ?_) (fun h' => ?_) ?_
        · have := (inRange_iff (by omega)).mp h'; omega
        · have := (inRange_iff (by omega)).mp h'; omega
        · have := (inRange_iff hKn).mp h'; rw [hn1] at this; omega
        · have := (inRange_iff hb).mp h'; omega
        · exact hA.kept _ (winByte hpre (by omega) (by omega))
    -- a block fresh at the entry is kept
    have hblk : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ a, InRange x n a →
        st2.data.dmem.get? a = st.data.dmem.get? a := fun x n hx a ha => by
      have h' := (inRange_iff hx.1).mp ha
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      have h0 := hx.2.1 i hi
      have hw0 : ¬ ((K D m).toNat ≤ (x + BitVec.ofNat 64 i).toNat ∧
          (x + BitVec.ofNat 64 i).toNat < (K D m).toNat + (Z D (nOf m) + 8)) := fun ⟨h1, h2⟩ => by
        have := winByte hpre h1 h2
        rw [h0] at this
        cases this
      refine hk2 _ (fun h' => hw0 ?_) (fun h' => hw0 ?_) (fun h' => hw0 ?_)
        (fun h' => not_in_apart hx.1 base_nw hx.2.2.2 ha h') (hx.2.2.1 i hi)
      · have := (inRange_iff (by omega)).mp h'; omega
      · have := (inRange_iff (by omega)).mp h'; omega
      · have := (inRange_iff hKn).mp h'; rw [hn1] at this; omega
    have hbw : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ o, o + 8 ≤ n →
        word st2.data.dmem (x + BitVec.ofNat 64 o) = word st.data.dmem (x + BitVec.ofNat 64 o) := fun x n hx o ho =>
      word_congr fun i hi => hblk x n hx _ (inRange_off hx.1 (by omega))
    have hbt : ∀ (x : BitVec 64) (N : Nat) (f : Nat → El), Alloc.Fresh m.dmem st.data.dmem x (16 * N) →
        TblAt st.data.dmem x f N → TblAt st2.data.dmem x f N := fun x N f hx ht j hj => by
      have e : x + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (16 * j + 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, hbw x _ hx _ (by omega), hbw x _ hx _ (by omega), ← e]
      exact ht j hj
    -- the result: `high`
    have hst1 : ∀ i < 16384, (st1.data.dmem.get? (q + BitVec.ofNat 64 i)).isSome := fun i hi => by
      have h0 := hL.b.fr.2.1 i hi
      rw [heq _ fun h' => by
        have := (inRange_iff (by omega)).mp h'
        have := winByte hpre (a := q + BitVec.ofNat 64 i) (by omega) (by omega)
        rw [h0] at this
        cases this]
      exact hL.b.fr.2.2.1 i hi
    have hhp : 0 < hn m := Nat.two_pow_pos _
    have hqh : Apart q 16384 (EqTableSerial.blk st1.data st2.data) (16 * hn m) :=
      apartNone hst1 p5.2.1 (by omega) (by omega)
    have hq0 : q ≠ EqTableSerial.blk st1.data st2.data := fun he => by
      unfold Apart at hqh
      rw [he] at hqh
      omega
    have hb0 : (EqTableSerial.blk st1.data st2.data) ∉ [q] := by simpa using hq0.symm
    have hr0 : (cA.envAt k g st.data).regions[0]? = some (g 17, 104) := by
      show (cA.regions g)[0]? = _
      rw [Cut.regions_get]
      rfl
    refine ⟨fun a ha => p9 a fun hx => ha ?_, p10, ⟨⟨?_, ?_, h16⟩, q, EqTableSerial.blk st1.data st2.data,
      ⟨⟨hL.b.ne, hL.b.al, ⟨hL.b.fr.1, hL.b.fr.2.1, fun i hi => by
        rw [hblk _ _ hL.b.fr _ (DispatchKit.inRange_self hL.b.fr.1 hi)]; exact hL.b.fr.2.2.1 i hi, hL.b.fr.2.2.2⟩,
        by rw [p11.keep q hq0, hl1]; exact hL.b.lv, hL.b.was⟩, ?_, hbt q 1024 _ hL.b.fr hL.t⟩,
      ⟨⟨p3, p4, ⟨p5.1, fun i hi => none_of_kept hk1 (p5.2.1 i hi), p5.2.2.1, p5.2.2.2⟩, p6,
        by rw [← hR _ hb0, ← hl1]; exact p11.was⟩, ⟨p1, ?_, p2⟩, ?_⟩, hqh, fun x hx => ?_⟩⟩
    · rcases hx with hx | hx | hx | hx
      · rw [hO] at hx
        have := (inRange_iff (by omega)).mp hx
        have hg17 : (g 17).toNat = (rspOf m).toNat - 96 := by rw [Fixed.frame hA.fixed]; exact hFb
        refine .inl ⟨(0, 32, 56), List.mem_singleton_self _, g 17, 104, hr0, ?_, ?_⟩
        all_goals dsimp only; omega
      · exact .inr (.inl hx)
      · exact .inr (.inr (.inl hx))
      · exact .inr (.inr (.inr (.inl hx)))
    · auto_ghosts
      exact h18
    · auto_ghosts
      exact h19
    · obtain ⟨e1, e2, e3⟩ := hL.hd
      refine ⟨by rw [hfw 8 (by omega) (by omega)]; exact e1, ?_, ?_⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e2 ⊢
        rw [hfw 16 (by omega) (by omega)]
        exact e2
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e3 ⊢
        rw [hfw 24 (by omega) (by omega)]
        exact e3
    · unfold EqTableSerial.blk
      rw [hO]
    · intro j hj
      rw [← EqTab.eqTab_congr (nOf m - 10) (r := rV st1.data) (fun i hi => ?_) j]
      · exact p8 j hj
      · unfold rH EqTableSerial.rV
        have e : rP st1.data + BitVec.ofNat 64 (16 * i) = rP m + BitVec.ofNat 64 (16 * (i + 10)) := by
          rw [hrP, BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
          omega
        rw [e, agreeW hpre hs h.rMap h.rNw h.rO h.rW h.rG (o := 16 * (i + 10)) (by omega), BitVec.add_assoc,
          ← BitVec.ofNat_add, agreeW hpre hs h.rMap h.rNw h.rO h.rW h.rG (by omega)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [p11.keep x hx.2, hl1, hR x (by simpa using hx.1)]

end

end

end X86.Auto.ETab
