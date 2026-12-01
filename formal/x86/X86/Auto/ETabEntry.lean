module

public import X86.Auto.ETabInv
public meta import X86.Auto.ETabWalks
public meta import X86.Sym

/-!
# `multilinear::eq_table`: the entry

`entry0`: the entry cut over the window (`Ow`). Below 16 variables the tail jump to `eq_table_serial` (`tail`: the
state is the entry's, its contract gives `EqTab.Post`, by `eqTab_lt`); else `low = eq_table_serial(r[..10])`, back at
`cA` (`InvA`).
-/

namespace X86.Auto.ETab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
  X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt rP nOf rV lenOf szOf)
open X86.Pilot.EqTab (eqTab Z K Tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {k D : Nat} {m : MachineData}

/-- **The entry**: the frame (104 bytes from `Fb`), the output's header, over the window. -/
theorem entry0 (hpre : Pre D m) :
    At2H k m 96 (Ow D m ++ []) cE (fun _ _ => True) (entryG m 96 []) ⟨m, Host.addrOf k⟩ := by
  have hw := win hpre
  have h := hpre.old
  have hz := z_eq D m
  have hsp : stack + cw D m + 96 ≤ (rspOf m).toNat := hw.sp
  have hnw : (winBase m 96 (cw D m)).toNat + (stack + cw D m + 96 + 8) ≤ 2 ^ 64 := hw.nw
  have hg : (winBase m 96 (cw D m)).toNat + (stack + cw D m + 96 + 8) ≤ base.toNat ∨
    base.toNat + size ≤ (winBase m 96 (cw D m)).toNat := hw.g
  have ho : (EqTableSerial.outOf m).toNat + 24 ≤ (K D m).toNat ∨
    (K D m).toNat + (Z D (nOf m) + 8) ≤ (EqTableSerial.outOf m).toNat := h.oW
  have hoG : (EqTableSerial.outOf m).toNat + 24 ≤ base.toNat ∨
      base.toNat + size ≤ (EqTableSerial.outOf m).toNat :=
    h.oG
  rw [winB] at hnw hg
  have hb : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below (by omega)
  have hf : (rspOf m - BitVec.ofNat 64 96).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
  refine entryO (k := k) (m0 := m) (fsz := 96) (O := Ow D m ++ []) (rest := [(5, 24)]) (ret := cE.ret)
    (Env.wf_of ⟨⟨fun i hi => ?_, (by unfold NoWrap; omega : NoWrap (rspOf m - BitVec.ofNat 64 96) (96 + 8))⟩,
      ⟨h.oMap, h.oNw⟩, trivial⟩ ?_) (fun r b n hb' o ho' => ?_) (by rw [List.append_nil]; exact hw.onw)
  · have hi' : i < 96 + 8 := hi
    show (m.dmem.get? (rspOf m - BitVec.ofNat 64 96 + BitVec.ofNat 64 i)).isSome
    rw [addr_eq (b := K D m) (j := Z D (nOf m) - 96 + i) (by omega) (by omega)]
    exact h.wMap _ (by omega)
  · show List.Pairwise (fun e e' => Apart e.1 e.2 e'.1 e'.2) [(rspOf m - BitVec.ofNat 64 96, 96 + 8), (reg m .rdi, 24)]
    exact List.pairwise_pair.mpr (show Apart (rspOf m - BitVec.ofNat 64 96) (96 + 8) (reg m .rdi) 24 by
      unfold Apart; unfold EqTableSerial.outOf at ho; omega)
  · simp only [allocO, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at ho'
    have hb'' : [(rspOf m - BitVec.ofNat 64 96, 96 + 8), (reg m .rdi, 24)][r]? = some (b, n) := hb'
    rw [winB] at ho'
    unfold EqTableSerial.outOf at ho hoG
    unfold Apart
    rcases r with _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> rcases ho' with rfl | rfl <;>
      (try dsimp only) <;> omega

/-! ## Below 16 variables: the tail jump -/

/-- A state with the entry's bytes, its RSP, RDI, RSI, RDX, callee-saved registers and DF. -/
structure SameAs (m d : MachineData) : Prop where
  mem : ∀ a, d.dmem.get? a = m.dmem.get? a
  rsp : rspOf d = rspOf m
  rdi : reg d .rdi = reg m .rdi
  rsi : reg d .rsi = reg m .rsi
  rdx : reg d .rdx = reg m .rdx
  cs : ∀ r, calleeSaved r = true → reg d r = reg m r
  df : d.df = m.df

omit [XHostV] [AllocModel] in
theorem SameAs.mapped {d : MachineData} (h : SameAs m d) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) :
    Mapped d.dmem a n := fun i hi => by rw [h.mem]; exact hm i hi

omit [XHostV] [AllocModel] in
theorem SameAs.word {d : MachineData} (h : SameAs m d) (a : BitVec 64) : word d.dmem a = word m.dmem a :=
  word_congr fun _ _ => h.mem _

omit [XHostV] in
theorem SameAs.live {d : MachineData} (h : SameAs m d) : live d.dmem = live m.dmem := live_congr fun _ _ => h.mem _

omit [XHostV] [AllocModel] in
theorem SameAs.rV {d : MachineData} (h : SameAs m d) : rV d = rV m := by
  funext j
  unfold EqTableSerial.rV EqTableSerial.rP
  rw [h.rsi, h.word, h.word]

omit [XHostV] [AllocModel] in
/-- A range inside another, apart from a third. -/
theorem apart_in {x a b : BitVec 64} {l n N : Nat} (h : Apart x l b N) (h1 : b.toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ b.toNat + N) : Apart x l a n := by
  unfold Apart at h ⊢
  omega

/-- A stack `Stk fr` inside the window. -/
theorem stk_of {d : MachineData} (h : EqTab.Pre D m) {fr : Nat} (hfr : stack + fr ≤ Z D (nOf m))
    (hm : Mapped m.dmem (K D m) (Z D (nOf m) + 8) → Mapped d.dmem (K D m) (Z D (nOf m) + 8))
    (hr : rspOf d = rspOf m) (hdf : d.df = false) : Stk fr d := by
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have hk : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hW : (W fr d).toNat = (rspOf m).toNat - (stack + fr) := by unfold W; rw [hr]; exact toNat_below (by omega)
  have hg := h.wG
  unfold Apart at hg
  refine ⟨by rw [hr]; omega, mapped_sub (hm h.wMap) h.wNw (by omega) (by omega), by unfold NoWrap; omega,
    by unfold Apart; omega, hdf⟩

/-- `eq_table_serial`'s precondition at a state that is the entry's. -/
theorem etsPre {d : MachineData} (hpre : Pre D m) (hs : SameAs m d) : Auto.ETS.Pre d := by
  have h := hpre.old
  have t := hpre.tm
  have hz := h.sp
  have hw := h.wNw
  unfold NoWrap at hw
  have hzs : stack + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hk : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have hW : (W 96 d).toNat = (rspOf m).toNat - (stack + 96) := by
    unfold W; rw [hs.rsp]; exact toNat_below (by omega)
  have ho : EqTableSerial.outOf d = EqTableSerial.outOf m := hs.rdi
  have hr : rP d = rP m := hs.rsi
  have hn : nOf d = nOf m := by unfold nOf; rw [hs.rdx]
  refine ⟨stk_of h (fr := 96) (by omega) hs.mapped hs.rsp (hs.df.trans h.df), by rw [hn]; exact h.n58, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs.mapped t.map, t.nw, t.al, by rw [hs.word]; exact t.w0,
    by rw [hs.word]; exact t.w1, ?_, t.g, by rw [ho]; exact t.o⟩
  all_goals first | rw [ho] | skip
  all_goals first | rw [hr, hn] | skip
  · exact hs.mapped h.oMap
  · exact h.oNw
  · exact apart_in h.oW (by omega) (by omega)
  · exact h.oG
  · exact hs.mapped h.rMap
  · exact h.rNw
  · exact apart_in h.rW (by omega) (by omega)
  · exact h.rG
  · exact h.rO
  · exact apart_in t.win (by omega) (by omega)

/-- `PostS` from `eq_table_serial`'s, at a state that is the entry's, below 16 variables. -/
theorem etsPost {d d' : MachineData} (hpre : Pre D m) (hs : SameAs m d) (h16 : nOf m < 16)
    (hq : Auto.ETS.Post d d') : PostS D m d' := by
  have h := hpre.old
  have hz := h.sp
  have hzs : stack + 176 ≤ Z D (nOf m) := by unfold Z; omega
  have hk : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
  have ho : EqTableSerial.outOf d = EqTableSerial.outOf m := hs.rdi
  have hn : nOf d = nOf m := by unfold nOf; rw [hs.rdx]
  have hb : EqTableSerial.blk d d' = EqTableSerial.blk m d' := by unfold EqTableSerial.blk; rw [ho]
  have hl : lenOf d = lenOf m := by unfold lenOf; rw [hn]
  have hsz : szOf d = szOf m := by unfold szOf; rw [hl]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hq
  rw [ho, hl] at h1 h2
  rw [hb] at h3 h4 h7
  rw [hb, hsz] at h5 h6
  rw [hb, hsz, ho] at h8
  rw [hl, hn, hs.rV] at h7
  refine ⟨⟨h1, h2, h3, h4, ⟨h5.1, fun i hi => by rw [← hs.mem]; exact h5.2.1 i hi, h5.2.2⟩, h6.new,
    fun p hp _ => by rw [h6.keep p hp, hs.live], fun j hj => by rw [EqTab.eqTab_lt _ h16]; exact h7 j hj,
    fun a ha => ?_, ⟨fun r hr => (h9.1 r hr).trans (hs.cs r hr), fun p hp => h9.2.1 p (by rw [hs.mem]; exact hp),
      h9.2.2.trans hs.df⟩⟩,
    ⟨h6.new, fun p hp => by rw [h6.keep p hp, hs.live], by rw [← hs.live]; exact h6.was⟩⟩
  rw [h8 a fun hx => ha ?_, hs.mem]
  rcases hx with hx | hx | hx | hx
  · exact .inl hx
  · have h' := (inRange_iff h5.1).mp hx
    obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
    exact .inr (.inr (.inr (by rw [← hs.mem]; exact h5.2.1 i hi)))
  · exact .inr (.inr (.inl hx))
  · refine .inr (.inl ?_)
    have hw := h.wNw
    unfold NoWrap at hw
    have hW : (W 96 d).toNat = (rspOf m).toNat - (stack + 96) := by
      unfold W; rw [hs.rsp]; exact toNat_below (by omega)
    rw [inRange_iff (by omega)] at hx
    rw [inRange_iff (by omega)]
    omega

/-! ## The entry's walk -/

/-- The entry's environment. -/
abbrev EE (k : Nat) (m : MachineData) : Env := cE.envAt k (entryG m 96 []) m

omit [AllocModel] in
theorem rs0 : (EE k m).regions[0]? = some (rspOf m - BitVec.ofNat 64 96, 104) := by
  show (cE.regions _)[0]? = _
  rw [Cut.regions_get]
  rfl

omit [AllocModel] in
/-- A frame pointer at the entry's environment. -/
theorem ev_fr (o : Nat) : (Sym.ptr 0 (o : Nat)).eval (EE k m) = Fb m + BitVec.ofNat 64 o := eval_ptr rs0 o

/-- The tail jump's state is the entry's. -/
theorem tailSame {d : MachineData} (hpre : Pre D m) (hm : Match (EE k m) wE.S0 d) : SameAs m d := by
  have hE := entry0 (k := k) hpre
  have hfr := hE.fixed
  have hk := hm.sameOutside_within hE.wf (writesWithin_limOf wE.S0)
  have hreg : ∀ (r : Reg64), wE.S0.reg r = some (.var r.idx) → reg d r = reg m r := fun r hr =>
    (hm.regs r _ hr).trans (by rw [ev_var, vars_envAt]; exact hfr.regs r)
  refine ⟨fun a => hk a fun ⟨q, hq, _⟩ => ?_, ?_, ?_, hreg .rsi (by decide +kernel),
    hreg .rdx (by decide +kernel),
    fun r hr => ?_, hm.df⟩
  · have : limOf wE.S0 = [] := by decide +kernel
    rw [this] at hq
    cases hq
  · refine (hm.regs .rsp (.ptr 0 (96 : Nat)) (by decide +kernel)).trans ?_
    rw [ev_fr]
    exact below_add _ _
  · refine (hm.regs .rdi (.ptr 1 0) (by decide +kernel)).trans ?_
    show (EE k m).base 1 + BitVec.ofInt 64 0 = _
    have hb1 : (EE k m).regions[1]? = some (entryG m 96 [] 5, 24) := by
      show (cE.regions _)[1]? = _
      rw [Cut.regions_get]
      rfl
    rw [Env.base_eq hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hfr.regs .rdi
  · cases r <;> simp [calleeSaved] at hr <;> exact hreg _ (by decide +kernel)

/-- `eq_table_serial`'s label. -/
abbrev serL : Label := X86.Code.F.Multilinear_eq_table_serial_5b3c2f89.sym

/-- **The entry**: below 16 variables the return (the tail jump), else back from `eq_table_serial` (`InvA`). -/
theorem entry (hp : Placed code k) (hx : ExtFs) (hser : Spec (Labels.label serL) Auto.ETS.Pre Auto.ETS.Post)
    (hpre : Pre D m) :
    Eventually (stepX) (fun st => RetS D m st ∨
      ∃ J g, J1 m J ∧ JAll m J st.data.dmem ∧ At2H k m 96 (Ow D m ++ J) cA (InvA m) g st)
      ⟨m, Host.addrOf k⟩ := by
  have hE := entry0 (k := k) hpre
  refine At2H.walkFs hx hp hE wE (by walk_ret) ⟨fun st' ⟨hm, hc, hpc⟩ _ => ?_, fun st1 hl hfs1 => ?_, trivial⟩
  · have h16 : nOf m < 16 := by
      have h1 : _ = _ := hc.1
      simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
        Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
      unfold EqTableSerial.nOf reg
      rcases h1 with h | h
      · exact Nat.lt_of_lt_of_le h (by decide)
      · rw [h]
        decide
    have hs := tailSame (k := k) hpre hm
    obtain ⟨d, pc⟩ := st'
    simp only [Stop.Ok] at hpc
    subst hpc
    refine (hser d (etsPre hpre hs)).mono fun st ⟨h1, h2, h3⟩ => .inl ⟨?_, ?_, etsPost hpre hs h16 h3⟩
    · rw [h1]
      unfold X86.retOf
      rw [hs.rsp, loadInt_congr fun i _ => hs.mem _]
    · rw [h2, hs.rsp]
  · have h16 : 15 < nOf m := by
      have h1 : _ = _ := hl.2.1.1
      simp only [sev_or, sev_cmp, ev_var, ev_lit, vars_envAt, Fixed.rdx hE.fixed, cmp_ult, cmp_eq,
        Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at h1
      unfold EqTableSerial.nOf reg
      have h2 : (m.regs.get64 .rdx).toNat ≠ 15 := fun h => h1.2 (BitVec.eq_of_toNat_eq h)
      have h3 := h1.1
      simp only [BitVec.toNat_ofNat] at h3
      omega
    have hw := win hpre
    have h := hpre.old
    have t := hpre.tm
    have hz := h.sp
    have hwn := h.wNw
    unfold NoWrap at hwn
    have hzs : 112 + stack + D + 176 ≤ Z D (nOf m) := by unfold Z; omega
    have hK : (K D m).toNat = (rspOf m).toNat - Z D (nOf m) := toNat_below hz
    have hFb : (Fb m).toNat = (rspOf m).toNat - 96 := toNat_below (by omega)
    have hm := hl.1
    have hdi : reg st1.data .rdi = Fb m + BitVec.ofNat 64 8 :=
      (hm.regs .rdi (.ptr 0 (8 : Nat)) (by decide +kernel)).trans
      (ev_fr 8)
    have hsi : reg st1.data .rsi = reg m .rsi :=
      (hm.regs .rsi (.var 4) (by decide +kernel)).trans (by rw [ev_var, vars_envAt]; exact Fixed.rsi hE.fixed)
    have hdx : reg st1.data .rdx = BitVec.ofNat 64 10 := hm.regs .rdx (.lit 10) (by decide +kernel)
    have hn1 : nOf st1.data = 10 := by unfold EqTableSerial.nOf; rw [hdx]; rfl
    have hs := leafSame hE J1.nil hw rfl rfl rfl (by decide +kernel) (At2H.leafFoot hE hm)
    refine (At2H.callOAt hE J1.nil hw hser serOk rfl (K := stack + 96) (by unfold cw; omega) hl
      (fun hk hf hdf hr hK0 hWm hWn hWg => ?_) (fun st2 hf hq => ?_)).mono fun st2 ⟨J', hJ, hJJ, hA⟩ =>
        .inr ⟨J', _, hJ, jallCall (J := []) (d := m.dmem) (fun a h0 h _ => by rw [h0] at h; cases h)
          (leafNone hpre hE rfl rfl (by decide +kernel) hm) hJJ, hA⟩
    · -- `eq_table_serial(&r[..10])`'s precondition
      have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 96 := by rw [hr]; exact hFb
      have hW : (W 96 st1.data).toNat = (rspOf m).toNat - 96 - (stack + 96) := by
        unfold W; rw [toNat_below (by omega), hr1]
      have hO : (EqTableSerial.outOf st1.data).toNat = (rspOf m).toNat - 88 := by
        unfold EqTableSerial.outOf; rw [hdi, toNat_add_ofNat _ _ (by omega), hFb]; omega
      have hfm : Mapped m.dmem (Fb m + BitVec.ofNat 64 8) 24 := mapped_sub h.wMap h.wNw (by
        rw [toNat_add_ofNat _ _ (by omega)]; omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      have hrP : rP st1.data = rP m := hsi
      refine ⟨⟨hK0, hWm, hWn, hWg, hdf.trans h.df⟩, by rw [hn1]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        t.map.of_kept hk, t.nw, t.al, ?_, ?_, apart_in t.win (by omega) (by omega), t.g, ?_⟩
      · unfold EqTableSerial.outOf; rw [hdi]; exact hfm.of_kept hk
      · unfold NoWrap; omega
      · unfold Apart; omega
      · have := h.wG; unfold Apart at this ⊢; rw [hO]; omega
      · rw [hrP, hn1]; exact (mapped_sub h.rMap h.rNw (Nat.le_refl _) (by omega)).of_kept hk
      · rw [hrP, hn1]; have := h.rNw; unfold NoWrap at this ⊢; omega
      · rw [hrP, hn1]; have := h.rW; unfold Apart at this ⊢; omega
      · rw [hrP, hn1]; have := h.rG; unfold Apart at this ⊢; omega
      · rw [hrP, hn1]; have := h.rW; unfold Apart at this ⊢; omega
      · have e := agreeW (o := 0) hpre hs t.map t.nw t.o t.win t.g (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e
        rw [e]
        exact t.w0
      · rw [agreeW (o := 8) hpre hs t.map t.nw t.o t.win t.g (by omega)]
        exact t.w1
      · have := t.win; unfold Apart at this ⊢; omega
    · -- back from `eq_table_serial`: `low`'s header at frame offset 8, its block and table
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hq
      have hO : EqTableSerial.outOf st1.data = Fb m + BitVec.ofNat 64 8 := hdi
      have hln : lenOf st1.data = 1024 := by unfold lenOf; rw [hn1]
      have hsz : szOf st1.data = 16384 := by unfold szOf; rw [hln]
      have hk1 : Kept m.dmem st1.data.dmem := hE.kept.trans (hm.kept hE.wf)
      have hl1 : live st1.data.dmem = live m.dmem :=
        ETS.leafLive hE hm (by decide +kernel) (by simp [allocO])
      rw [hsz] at h5 h6
      rw [hO, hln] at h1 h2
      rw [hn1, hln] at h7
      have hFb8 : (Fb m + BitVec.ofNat 64 8).toNat = (Fb m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      refine ⟨fun a ha => h8 a fun hx => ha ?_, h9, ⟨?_, EqTableSerial.blk st1.data st2.data, ⟨⟨h3, h4,
        ⟨h5.1, fun i hi => none_of_kept hk1 (h5.2.1 i hi), h5.2.2.1, h5.2.2.2⟩, h6.new,
        by rw [← hl1]; exact h6.was⟩,
        ⟨h1, ?_, ?_⟩, ?_⟩,
        fun p hp => (h6.keep p (by simpa using hp)).trans (by rw [hl1])⟩⟩
      · rcases hx with hx | hx | hx | hx
        · rw [hO, inRange_iff (by omega), hFb8] at hx
          exact .inl ⟨(0, 8, 32), List.mem_singleton_self _, Fb m, 104, rs0, by dsimp only; omega,
            by dsimp only; omega⟩
        · rw [hsz] at hx
          have h' := (inRange_iff h5.1).mp hx
          obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
          exact .inr (.inr (.inr (.inl (h5.2.1 i hi))))
        · exact .inr (.inr (.inl hx))
        · exact .inr (.inl hx)
      · refine ⟨?_, ?_, h16⟩
        · auto_ghosts
          exact Fixed.rdx hE.fixed
        · auto_ghosts
          exact Fixed.rsi hE.fixed
      · unfold EqTableSerial.blk
        rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
      · exact h2
      · intro j hj
        rw [← EqTab.eqT_congr (r := rV st1.data) (fun i hi => agreeR hpre hs hsi (by omega)) j]
        exact h7 j hj

end

end

end X86.Auto.ETab
