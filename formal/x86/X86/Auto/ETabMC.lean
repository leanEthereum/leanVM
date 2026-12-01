module

public import X86.Auto.ETabRec
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`: `map_collect`

`map_collect(1 << n, |i| high[i >> 10] * low[i % low.len()])` into the caller's header, by its contract (`ETW`,
a hypothesis here: `Stable_parallel_map_collect_3911ab6d`); back at `cC` with the result's block, header and table
(`eqTab r n`, by `eqTab_ge`).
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

/-- `map_collect`'s label. -/
abbrev mcL : Label := X86.Code.F.Stable_parallel_map_collect_3911ab6d.sym

/-- `map_collect`'s contract on one thread. -/
abbrev MCSpec (D : Nat) : Prop :=
  Spec (Labels.label mcL) (fun d => ETW.Pre D d ∧ Amb (stack + ETW.Kw D) d) (ETW.Post D)

/-- **`map_collect`**: the result in the caller's header, back at `cC`. -/
theorem mcStep (hp : Placed code k) (hx : ExtFs) (hpre : Pre D m) (ha : Amb (Z D (nOf m)) m) (hmc : MCSpec D)
    {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState} (hJ : J1 m J)
    (hJa : JAll m J st.data.dmem) (hA : At2H k m 96 (Ow D m ++ J) cB (InvB m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J' g', J1 m J' ∧ JAll m J' st2.data.dmem ∧
      At2H k m 96 (Ow D m ++ J') cC (InvC m) g' st2) st := by
  obtain ⟨⟨h18, h19, h16⟩, q, hh, hL, hH, hqh, hR⟩ := id hA.p
  refine At2H.walkFs hx hp hA wB (by walk_ret) ⟨fun st1 hl hfs1 => ?_, trivial⟩
  have hw := win hpre
  have h := hpre.old
  have t := hpre.tm
  have hz := h.sp
  have hwn := h.wNw
  unfold NoWrap at hwn
  have hn58 := h.n58
  have hal := h.al
  have hzs : 112 + stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  have hm := hl.1
  have hrs : rspOf st1.data = Fb m :=
    (hm.regs .rsp (.ptr 0 (0 : Nat)) (by decide +kernel)).trans (by rw [ev_frA hA rfl 0]; exact BitVec.add_zero _)
  have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 96 := by rw [hrs]; exact hFb
  have hb1 : (cB.envAt k g st.data).regions[1]? = some (g 5, 24) := by
    show (cB.regions g)[1]? = _
    rw [Cut.regions_get]
    rfl
  have hdi : reg st1.data .rdi = EqTableSerial.outOf m := (hm.regs .rdi (.ptr 1 (0 : Nat)) (by decide +kernel)).trans
    (by rw [eval_ptr hb1 0, BitVec.add_zero, Fixed.rdi hA.fixed]; rfl)
  have hdx : reg st1.data .rdx = Fb m + BitVec.ofNat 64 32 :=
    (hm.regs .rdx (.ptr 0 (32 : Nat)) (by decide +kernel)).trans (ev_frA hA rfl 32)
  have hcx : reg st1.data .rcx = Fb m + BitVec.ofNat 64 8 :=
    (hm.regs .rcx (.ptr 0 (8 : Nat)) (by decide +kernel)).trans (ev_frA hA rfl 8)
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 (2 ^ nOf m) :=
    (hm.regs .rsi (.bin .shl .W64 (.lit 1) (.var 18)) (by decide +kernel)).trans (by
      rw [ev_bin, ev_lit, ev_var, vars_envAt, h18, EqTableSerial.shlR _ _ (by unfold EqTableSerial.nOf at hn58; omega)]
      unfold EqTableSerial.nOf
      congr 1
      simp)
  have hp58 := EqTableSerial.pow_lt hn58
  have hn1 : ETW.nOf st1.data = 2 ^ nOf m := by
    unfold ETW.nOf; rw [hsi, BitVec.toNat_ofNat]; omega
  have hs : SameOutside m.dmem st1.data.dmem (WinE D m) :=
    leafSame hA hJ hw rfl rfl rfl (by decide +kernel) (At2H.leafFoot hA hm)
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
  have heq := leafKeep hA rfl hm (by decide +kernel)
  have hia : inTaskAddr st1.data = inTaskAddr m := by
    unfold inTaskAddr; rw [hfs1, hfs]
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb
  have hwg := h.wG
  unfold Apart at hwg
  have hreg : ∀ a, InRange base size a → st1.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha' => heq a fun hx' => by
    rw [inRange_iff (by omega), hFb] at hx'
    rw [inRange_iff hb] at ha'
    omega
  have hl1 : live st1.data.dmem = live st.data.dmem := live_congr fun i hi => hreg _ (by
    rw [inRange_iff hb, toNat_add_ofNat _ _ (by omega)]
    omega)
  -- the frame's words from 8 up and the blocks as at the cut
  have hfw1 : ∀ o, 8 ≤ o → o + 8 ≤ 96 →
      word st1.data.dmem (Fb m + BitVec.ofNat 64 o) = word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 =>
    word_congr fun i hi => heq _ fun h' => by
      have := (inRange_iff (by omega)).mp h'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
      omega
  have hbl1 : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ a, InRange x n a →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun x n hx a ha' => heq a fun h' => by
    have h'' := (inRange_iff hx.1).mp ha'
    obtain ⟨i, hi, rfl⟩ := addr_of_range h''.1 h''.2
    have := (inRange_iff (by omega)).mp h'
    have := winByte hpre (a := x + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [hx.2.1 i hi] at this
    cases this
  have hfm : ∀ o, o + 8 ≤ 104 → (m.dmem.get? (Fb m + BitVec.ofNat 64 o)).isSome := fun o ho =>
    winByte hpre (by rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
  have hfrM : ∀ o, o + 24 ≤ 104 → Mapped st1.data.dmem (Fb m + BitVec.ofNat 64 o) 24 := fun o ho i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk1 _ (winByte hpre (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  have hpw : 2 ^ nOf m = 2 ^ (nOf m - 10) * 1024 := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]
    congr 1
    omega
  have hhp : 0 < hn m := Nat.two_pow_pos _
  have hcw : stack + ETW.Kw D ≤ stack + cw D m := by unfold cw ETW.Kw; omega
  have hdo : ETW.outOf st1.data = EqTableSerial.outOf m := hdi
  -- `high`'s and `low`'s headers at the call
  have hH8 : word st1.data.dmem (Fb m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) = hh := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfw1 40 (by omega) (by omega)]
    have := hH.hd.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hH16 : (word st1.data.dmem (Fb m + BitVec.ofNat 64 32 + BitVec.ofNat 64 16)).toNat = hn m := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfw1 48 (by omega) (by omega)]
    have := hH.hd.2.2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this, BitVec.toNat_ofNat]
    have : hn m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hL8 : word st1.data.dmem (Fb m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) = q := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfw1 16 (by omega) (by omega)]
    have := hL.hd.2.1
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hL16 : (word st1.data.dmem (Fb m + BitVec.ofNat 64 8 + BitVec.ofNat 64 16)).toNat = 1024 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfw1 24 (by omega) (by omega)]
    have := hL.hd.2.2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [this]
    rfl
  have hhP : ETW.ptrV st1.data.dmem (ETW.hOf st1.data) = hh := by unfold ETW.ptrV ETW.hOf; rw [hdx, hH8]
  have hhL : ETW.lenV st1.data.dmem (ETW.hOf st1.data) = hn m := by unfold ETW.lenV ETW.hOf; rw [hdx, hH16]
  have hlP : ETW.ptrV st1.data.dmem (ETW.lOf st1.data) = q := by unfold ETW.ptrV ETW.lOf; rw [hcx, hL8]
  have hlL : ETW.lenV st1.data.dmem (ETW.lOf st1.data) = 1024 := by unfold ETW.lenV ETW.lOf; rw [hcx, hL16]
  have hoN := h.oNw
  have hoW := h.oW
  unfold NoWrap at hoN
  unfold Apart at hoW
  -- a block fresh at the entry: apart from the window, the frame and the output's header
  have hbW : ∀ (x : BitVec 64) (n : Nat), 0 < n → Alloc.Fresh m.dmem st.data.dmem x n →
      Apart x n (K D m) (Z D (nOf m) + 8) ∧ Apart x n (EqTableSerial.outOf m) 24 := fun x n hn hx =>
    ⟨(apartNone h.wMap hx.2.1 (by omega) hn).symm, (apartNone h.oMap hx.2.1 (by omega) hn).symm⟩
  refine (At2H.callOAt hA hJ hw hmc mcOk rfl (K := stack + ETW.Kw D) hcw hl
    (fun hk hf hdf hr hK0 hWm hWn hWg => ?_) (fun st2 hf hq => ?_)).mono fun st2 ⟨J', hJ', hJJ, hB⟩ =>
      ⟨J', _, hJ', jallCall hJa (leafNone hpre hA rfl rfl (by decide +kernel) hm) hJJ, hB⟩
  · -- `map_collect`'s precondition
    have hWW : (W (ETW.Kw D) st1.data).toNat = (rspOf m).toNat - 96 - (stack + ETW.Kw D) := by
      unfold W; rw [toNat_below (by omega), hr1]
    have hlo : (K D m).toNat ≤ (W (ETW.Kw D) st1.data).toNat := by rw [hWW]; unfold ETW.Kw; omega
    have hhi : (W (ETW.Kw D) st1.data).toNat + (stack + ETW.Kw D + 8) ≤ (K D m).toNat + (Z D (nOf m) + 8) := by
      rw [hWW]; omega
    have hIn : ∀ o, o + 24 ≤ 104 → 8 ≤ o → ETW.In D st1.data (Fb m + BitVec.ofNat 64 o) 24 := fun o ho ho8 =>
      ⟨hfrM o ho, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by unfold Apart; rw [hWW, toNat_add_ofNat _ _ (by omega)]; omega,
        by unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega,
        by rw [hdo]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
    have hInB : ∀ (x : BitVec 64) (n : Nat), 0 < n → Alloc.Fresh m.dmem st.data.dmem x n →
        ETW.In D st1.data x n :=
      fun x n hn hx => ⟨fun i hi => by rw [hbl1 x n hx _ (DispatchKit.inRange_self hx.1 hi)]; exact hx.2.2.1 i hi,
        hx.1, apart_in (hbW x n hn hx).1 hlo hhi, hx.2.2.2, hdo ▸ (hbW x n hn hx).2⟩
    refine ⟨⟨⟨hK0, hWm, hWn, hWg, hdf.trans h.df⟩, by rw [hr1]; omega, by rw [hn1]; exact Nat.two_pow_pos _,
      by rw [hn1]; omega, ?_, ?_, ?_, ?_,
      by rw [show ETW.hOf st1.data = _ from hdx]; exact hIn 32 (by omega) (by omega),
      by rw [show ETW.lOf st1.data = _ from hcx]; exact hIn 8 (by omega) (by omega),
      by rw [hhP, hhL]; exact hInB hh _ (by omega) hH.b.fr, by rw [hlP, hlL]; exact hInB q _ (by omega) hL.b.fr,
      by rw [hn1, hhL, hpw]; unfold hn at hhp ⊢; generalize 2 ^ (nOf m - 10) = A at hhp ⊢; omega,
      by rw [hlL]; omega, ⟨t.map.of_kept hk, t.nw, apart_in t.win hlo hhi, t.g,
        by rw [hdo]; exact t.o⟩, t.al, ?_, ?_, h.z32,
      by rw [hdo]; exact hpre.no,
      by rw [show ETW.outOf st1.data = _ from hdi, hia]; exact hpre.io, ?_⟩, ?_⟩
    · rw [hdo]; exact h.oMap.of_kept hk
    · rw [hdo]; exact h.oNw
    · rw [hdo]; exact apart_in h.oW hlo hhi
    · rw [hdo]; exact h.oG
    · have e := agreeW (o := 0) hpre hs t.map t.nw t.o t.win t.g (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
      rw [e]
      exact t.w0
    · rw [agreeW (o := 8) hpre hs t.map t.nw t.o t.win t.g (by omega)]
      exact t.w1
    · intro x hx
      rw [hia]
      simp only [ETW.ro, List.mem_cons, List.not_mem_nil, or_false] at hx
      have hblkT : ∀ (y : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem y n →
          ¬ InRange y n (inTaskAddr m) :=
        fun y n hy hi => by
          have h' := (inRange_iff hy.1).mp hi
          obtain ⟨i, hi', he⟩ := addr_of_range h'.1 h'.2
          have := hy.2.1 i hi'
          rw [← he, ha.inTask] at this
          cases this
      have hfrT : ∀ o, o + 24 ≤ 104 → ¬ InRange (Fb m + BitVec.ofNat 64 o) 24 (inTaskAddr m) := fun o ho hi =>
        ha.inTaskWin ((inRange_iff hwn).mpr (by
          have := (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mp hi
          rw [toNat_add_ofNat _ _ (by omega)] at this
          omega))
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [show ETW.hOf st1.data = _ from hdx]; exact hfrT 32 (by omega)
      · rw [show ETW.lOf st1.data = _ from hcx]; exact hfrT 8 (by omega)
      · rw [hhP, hhL]; exact hblkT _ _ hH.b.fr
      · rw [hlP, hlL]; exact hblkT _ _ hL.b.fr
      · exact hpre.ti
    · refine ambAt hpre ha hs (hfs1.trans hfs) (fun x y hxy => ?_) hlo hhi
      rw [hl1] at hxy
      by_cases hxq : x = q
      · rw [hxq, hL.b.lv] at hxy
        obtain rfl := (Option.some.inj hxy).symm
        refine .inr fun p hp => ?_
        rw [hxq] at hp
        have h' := (inRange_iff hL.b.fr.1).mp hp
        obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
        exact hL.b.fr.2.1 i hi
      · by_cases hxh : x = hh
        · rw [hxh, hH.b.lv] at hxy
          obtain rfl := (Option.some.inj hxy).symm
          refine .inr fun p hp => ?_
          rw [hxh] at hp
          have h' := (inRange_iff hH.b.fr.1).mp hp
          obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
          exact hH.b.fr.2.1 i hi
        · exact .inl (by rw [← hR x (by simp [hxq, hxh])]; exact hxy)
  · -- back from `map_collect`: the result
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hq
    rw [hdo, hn1] at p1 p2
    rw [hn1] at p5 p6 p7
    have hsz : 16 * 2 ^ nOf m = szOf m := rfl
    rw [hsz] at p5 p6
    have hze := z_eq D m
    have hWW : (W (ETW.Kw D) st1.data).toNat = (rspOf m).toNat - 96 - (stack + ETW.Kw D) := by
      unfold W; rw [toNat_below (by unfold ETW.Kw; omega), hr1]
    -- what the call keeps of the cut's state
    have hk2 : ∀ a, ¬ InRange (Fb m) 8 a → ¬ InRange (EqTableSerial.outOf m) 24 a →
        ¬ InRange (W (ETW.Kw D) st1.data) (stack + ETW.Kw D) a → ¬ InRange base size a →
        (st.data.dmem.get? a).isSome → st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 h3 h4 h5 =>
      (p8 a fun hx' => by
        rcases hx' with hx' | hx' | hx' | hx'
        · rw [hdo] at hx'; exact h2 hx'
        · rw [hn1, hsz] at hx'
          have h' := (inRange_iff p5.1).mp hx'
          obtain ⟨i, hi, he⟩ := addr_of_range h'.1 h'.2
          rw [← heq a h1, he, p5.2.1 i hi] at h5
          cases h5
        · exact h4 hx'
        · exact h3 hx').trans (heq a h1)
    have hWn : (W (ETW.Kw D) st1.data).toNat + (stack + ETW.Kw D) ≤ 2 ^ 64 := by rw [hWW]; omega
    have hfw : ∀ o, 8 ≤ o → o + 8 ≤ 56 →
        word st2.data.dmem (Fb m + BitVec.ofNat 64 o) = word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      word_congr fun i hi => by
        have ht : (Fb m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (Fb m).toNat + o + i := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
        refine hk2 _ (fun h' => ?_) (fun h' => ?_) (fun h' => ?_) (fun h' => ?_) ?_
        · have := (inRange_iff (by omega)).mp h'; omega
        · have := (inRange_iff hoN).mp h'; omega
        · have := (inRange_iff hWn).mp h'; rw [hWW] at this; omega
        · have := (inRange_iff hb).mp h'; omega
        · exact hA.kept _ (winByte hpre (by omega) (by omega))
    have hblk : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ a, InRange x n a →
        st2.data.dmem.get? a = st.data.dmem.get? a := fun x n hx a ha' => by
      have h' := (inRange_iff hx.1).mp ha'
      obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
      have h0 := hx.2.1 i hi
      have hw0 : ¬ ((K D m).toNat ≤ (x + BitVec.ofNat 64 i).toNat ∧
          (x + BitVec.ofNat 64 i).toNat < (K D m).toNat + (Z D (nOf m) + 8)) := fun ⟨h1, h2⟩ => by
        have := winByte hpre h1 h2
        rw [h0] at this
        cases this
      refine hk2 _ (fun h' => hw0 ?_) (fun h' => ?_) (fun h' => hw0 ?_)
        (fun h' => not_in_apart hx.1 base_nw hx.2.2.2 ha' h') (hx.2.2.1 i hi)
      · have := (inRange_iff (by omega)).mp h'; omega
      · have := mapped_at h.oMap h.oNw h'
        rw [h0] at this
        cases this
      · have := (inRange_iff hWn).mp h'; rw [hWW] at this; omega
    have hbw : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ o, o + 8 ≤ n →
        word st2.data.dmem (x + BitVec.ofNat 64 o) = word st.data.dmem (x + BitVec.ofNat 64 o) := fun x n hx o ho =>
      word_congr fun i hi => hblk x n hx _ (inRange_off hx.1 (by omega))
    have hbt : ∀ (x : BitVec 64) (N : Nat) (f : Nat → El), Alloc.Fresh m.dmem st.data.dmem x (16 * N) →
        TblAt st.data.dmem x f N → TblAt st2.data.dmem x f N := fun x N f hx ht j hj => by
      have e : x + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (16 * j + 8) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, hbw x _ hx _ (by omega), hbw x _ hx _ (by omega), ← e]
      exact ht j hj
    have hHd : ∀ o l (p : BitVec 64), 8 ≤ o → o + 24 ≤ 56 → Hd st.data.dmem (Fb m + BitVec.ofNat 64 o) p l →
        Hd st2.data.dmem (Fb m + BitVec.ofNat 64 o) p l := fun o l p h1 h2 ⟨e1, e2, e3⟩ => by
      refine ⟨by rw [hfw o h1 (by omega)]; exact e1, ?_, ?_⟩
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e2 ⊢
        rw [hfw (o + 8) (by omega) (by omega)]
        exact e2
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e3 ⊢
        rw [hfw (o + 16) (by omega) (by omega)]
        exact e3
    -- the blocks at the call
    have hm1 : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → Mapped st1.data.dmem x n :=
      fun x n hx i hi => by rw [hbl1 x n hx _ (DispatchKit.inRange_self hx.1 hi)]; exact hx.2.2.1 i hi
    have hszp : 0 < szOf m := by unfold szOf lenOf; have := Nat.two_pow_pos (nOf m); omega
    have hoq : Apart (ETW.blk st1.data st2.data) (szOf m) q 16384 :=
      (apartNone (hm1 q _ hL.b.fr) p5.2.1 (by omega) hszp).symm
    have hoh : Apart (ETW.blk st1.data st2.data) (szOf m) hh (16 * hn m) :=
      (apartNone (hm1 hh _ hH.b.fr) p5.2.1 (by omega) hszp).symm
    have hne : ∀ (y : BitVec 64) (n : Nat), 0 < n → Apart (ETW.blk st1.data st2.data) (szOf m) y n →
        y ≠ ETW.blk st1.data st2.data := fun y n hn ha' he => by
      unfold Apart at ha'
      rw [he] at ha'
      omega
    have hq0 := hne q _ (by omega) hoq
    have hh0 := hne hh _ (by omega) hoh
    have hb1' : (cC.envAt k g st.data).regions[1]? = some (g 5, 24) := by
      show (cC.regions g)[1]? = _
      rw [Cut.regions_get]
      rfl
    refine ⟨fun a ha' => p8 a fun hx' => ha' ?_, p9, ⟨⟨?_, ?_, h16⟩, q, hh, ETW.blk st1.data st2.data,
      ⟨⟨hL.b.ne, hL.b.al, ⟨hL.b.fr.1, hL.b.fr.2.1, fun i hi => by
        rw [hblk _ _ hL.b.fr _ (DispatchKit.inRange_self hL.b.fr.1 hi)]; exact hL.b.fr.2.2.1 i hi, hL.b.fr.2.2.2⟩,
        by rw [p6.keep q hq0, hl1]; exact hL.b.lv, hL.b.was⟩, hHd 8 _ _ (by omega) (by omega) hL.hd,
        hbt q 1024 _ hL.b.fr hL.t⟩,
      ⟨⟨hH.b.ne, hH.b.al, ⟨hH.b.fr.1, hH.b.fr.2.1, fun i hi => by
        rw [hblk _ _ hH.b.fr _ (DispatchKit.inRange_self hH.b.fr.1 hi)]; exact hH.b.fr.2.2.1 i hi, hH.b.fr.2.2.2⟩,
        by rw [p6.keep hh hh0, hl1]; exact hH.b.lv, hH.b.was⟩, hHd 32 _ _ (by omega) (by omega) hH.hd,
        hbt hh _ _ hH.b.fr hH.t⟩,
      ⟨⟨p3, p4, ⟨p5.1, fun i hi => none_of_kept hk1 (p5.2.1 i hi), p5.2.2.1, p5.2.2.2⟩, p6.new,
        by rw [← hR _ (by simp [hq0.symm, hh0.symm]), ← hl1]; exact p6.was⟩, ⟨p1, ?_, p2⟩, ?_⟩,
      hqh, hoq, hoh, fun x hx => ?_⟩⟩
    · rcases hx' with hx' | hx' | hx' | hx'
      · rw [hdo] at hx'
        have := (inRange_iff hoN).mp hx'
        refine .inl ⟨(1, 0, 24), List.mem_singleton_self _, g 5, 24, hb1', ?_, ?_⟩
        all_goals rw [Fixed.rdi hA.fixed]; dsimp only; unfold EqTableSerial.outOf reg at this; omega
      · rw [hn1, hsz] at hx'
        have h' := (inRange_iff p5.1).mp hx'
        obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
        exact .inr (.inr (.inr (.inl (p5.2.1 i hi))))
      · exact .inr (.inr (.inl hx'))
      · exact .inr (.inl hx')
    · auto_ghosts
      exact h18
    · auto_ghosts
      exact h19
    · unfold ETW.blk
      rw [hdo]
    · intro j hj
      have hj' : j < 2 ^ nOf m := hj
      have hbw1 : ∀ (x : BitVec 64) (n : Nat), Alloc.Fresh m.dmem st.data.dmem x n → ∀ o, o + 8 ≤ n →
          word st1.data.dmem (x + BitVec.ofNat 64 o) = word st.data.dmem (x + BitVec.ofNat 64 o) :=
        fun x n hx o ho => word_congr fun i hi => hbl1 x n hx _ (inRange_off hx.1 (by omega))
      have hel : ∀ (x : BitVec 64) (N : Nat) (f : Nat → El), Alloc.Fresh m.dmem st.data.dmem x (16 * N) →
          TblAt st.data.dmem x f N → ∀ i < N, ETW.elV st1.data.dmem x i = f i := fun x N f hx ht i hi => by
        unfold ETW.elV
        have e : x + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8 = x + BitVec.ofNat 64 (16 * i + 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [e, hbw1 x _ hx _ (by omega), hbw1 x _ hx _ (by omega), ← e, (ht i hi).1, (ht i hi).2]
      have hv : eqTab (rV m) (nOf m) j = ETW.val st1.data j := by
        rw [EqTab.eqTab_ge _ (by omega)]
        unfold ETW.val
        rw [hhP, hlP, hlL, hel hh _ _ hH.b.fr hH.t (j / 1024) (by
            unfold hn; rw [hpw] at hj'; generalize 2 ^ (nOf m - 10) = A at hj' ⊢; omega),
          hel q 1024 _ hL.b.fr hL.t (j % 1024) (by omega)]
        rfl
      rw [hv]
      exact p7 j hj
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [p6.keep x hx.2.2, hl1, hR x (by simp [hx.1, hx.2.1])]

end

end

end X86.Auto.ETab
