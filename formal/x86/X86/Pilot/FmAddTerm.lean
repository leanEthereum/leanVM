module

public import X86.Pilot.FmAddGp

/-!
# `leaf::Formula::add`: the term arms to 105

`termTail`: back from `g_pow` at 80, `wG` multiplies `w` by `g_pow`'s value and calls `try_map`, reaching 105 with the
weight (`At105`). `entryTail`: an entry walk to `g_pow` (`kOk`), the call, then `termTail`. `termOk`: the five arms.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg X86.Pilot.ReduceMap X86.Pilot.XmulXAt
open X86.Pilot.LeafBalanceModel (Tm mulBase)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- The constant, kept by a run that wrote only the stack. -/
theorem kAt_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (W (nK m) m) (stack + nK m))) : kAt d (kP m) = kv0 m := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hkN := hpre.kN
  have hkW := hpre.kW
  unfold NoWrap at hkN
  unfold Apart at hkW
  have hw : ∀ o, o + 8 ≤ 16 → word d (kP m + BitVec.ofNat 64 o) = word m.dmem (kP m + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => by
      rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
  have h0 := hw 0 (by decide)
  simp only [add_ofNat_zero] at h0
  unfold kAt kv0 kAt
  rw [h0, hw 8 (by decide)]

/-- The environment over the frame alone. -/
noncomputable abbrev EF (d m : MachineData) (r : BitVec 64) : Env := Env.ofMachine d [(B m, 224)] (fun _ => 0) r

theorem termTail {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre m) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 80)) (hsp2 : rspOf st2.data = B m + BitVec.ofNat 64 16)
    (hcf2 : CallFrame m (B m) (ws m) st2.data)
    (hfr : SameOutside m.dmem st2.data.dmem (InRange (W (nK m) m) (stack + nK m)))
    {g : BitVec 64} (hax : st2.data.regs.get64 .rax = g) (h12 : st2.data.regs.get64 .r12 = loOf m)
    (h15 : st2.data.regs.get64 .r15 = hiOf m) (hbx : st2.data.regs.get64 .rbx = vOf m)
    (hkind : (word st2.data.dmem (B m + BitVec.ofNat 64 32)).toNat < 3)
    (hflag : word st2.data.dmem (B m + BitVec.ofNat 64 24) =
      if word st2.data.dmem (B m + BitVec.ofNat 64 32) = 1 then 1 else 0)
    {t : Tm} (ht : tmOf (word st2.data.dmem (B m + BitVec.ofNat 64 32)) (st2.data.regs.get64 .r14)
      (word st2.data.dmem (B m + BitVec.ofNat 64 40)) = t) (hn : lenM m + 1 ≤ 2 ^ 56) :
    Eventually stepX (At105 k m t (mulBase (wOf m) g)) st2 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hal := hpre.al
  have hbm := bMap hpre hcf2.kept
  have hbn := bNw hpre
  unfold NoWrap at hbn
  have hwf : (EF st2.data m (Host.addrOf (k + 105)).toBitVec).WF := by env_auto
  have hm : Match (EF st2.data m (Host.addrOf (k + 105)).toBitVec) SG st2.data := by
    have h0 : Match (EF st2.data m (Host.addrOf (k + 105)).toBitVec) (init [224] [(.rsp, .ptr 0 16)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlign ?_
    rw [Env.base_eq (b := B m) (n := 224) rfl]
    show (B m).toNat % 16 = 0
    omega
  ok_split wG_ok with htk hpr hkp h15' h24 h32 h40 hww hr
  walk_leaves hp wG hwf hpc2 hm [] as st3 hm3 hc3 hpc3
  · have hcf3 : CallFrame m (B m) (ws m) st3.data := by cf_walk hcf2 hm3 hwf hww
    have hfr3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m) 216) := by
      refine (frR hm3 hwf hww (r := 0) rfl rfl).mono fun p ⟨q, hq, h1, h2⟩ => ?_
      simp only [List.mem_singleton] at hq
      subst hq
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
    simp only [prodsAt, Bool.and_eq_true, beq_iff_eq] at hpr
    obtain ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩ := hpr
    have hW : ∀ o, o + 8 ≤ 224 → word st3.data.dmem (B m + BitVec.ofNat 64 o) =
        (loadSym wG.S0.mem 0 o 8).eval (EF st2.data m (Host.addrOf (k + 105)).toBitVec) :=
      fun o ho => hm3.word hwf (r := 0) (sz := 224) (by rw [hr]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 224 →
        (EF st2.data m (Host.addrOf (k + 105)).toBitVec).load 0 o 8 = word st2.data.dmem (B m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 0) rfl hbm ho
    have k24 : word st3.data.dmem (B m + BitVec.ofNat 64 24) = word st2.data.dmem (B m + BitVec.ofNat 64 24) := by
      rw [hW 24 (by decide), h24]; exact hL 24 (by decide)
    have k32 : word st3.data.dmem (B m + BitVec.ofNat 64 32) = word st2.data.dmem (B m + BitVec.ofNat 64 32) := by
      rw [hW 32 (by decide), h32]; exact hL 32 (by decide)
    have k40 : word st3.data.dmem (B m + BitVec.ofNat 64 40) = word st2.data.dmem (B m + BitVec.ofNat 64 40) := by
      rw [hW 40 (by decide), h40]; exact hL 40 (by decide)
    have r14 : st3.data.regs.get64 .r14 = st2.data.regs.get64 .r14 := reg_all hm3 hkp (q := .r14) (by simp)
    have r12 : st3.data.regs.get64 .r12 = st2.data.regs.get64 .r12 := reg_all hm3 hkp (q := .r12) (by simp)
    have rbx : st3.data.regs.get64 .rbx = st2.data.regs.get64 .rbx := reg_all hm3 hkp (q := .rbx) (by simp)
    refine callT hc.tm hpre (o := 128) (by decide) hm3 hpc3 hcf3 htk fun st4 hpc4 hsp4 hred hcf4 hfr4 hcs4 => ?_
    have hb64 : (B m + BitVec.ofNat 64 64).toNat = (B m).toNat + 64 := toNat_add_ofNat _ _ (by omega)
    have hbz : (zB m).toNat = (B m).toNat - 8 := toNat_below (by omega)
    have kk : ∀ o, 16 ≤ o → o + 8 ≤ 64 → word st4.data.dmem (B m + BitVec.ofNat 64 o) =
        word st3.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => hfr4.word fun i hi h => by
      rw [← add_ofNat_add] at h
      rcases h with h | h
      · rw [inRange_iff (by rw [hb64]; omega), hb64, toNat_add_ofNat _ _ (by omega)] at h; omega
      · rw [inRange_iff (by rw [hbz]; omega), hbz, toNat_add_ofNat _ _ (by omega)] at h; omega
    have e12 : (Sym.reg .r12).eval (EF st2.data m (Host.addrOf (k + 105)).toBitVec) = loOf m := h12
    have e15 : (Sym.reg .r15).eval (EF st2.data m (Host.addrOf (k + 105)).toBitVec) = hiOf m := h15
    have eax : (Sym.reg .rax).eval (EF st2.data m (Host.addrOf (k + 105)).toBitVec) = g := hax
    have hlo4 : word st4.data.dmem (B m + BitVec.ofNat 64 64) = mulF64 (loOf m) g := by
      have := hred 0 (by decide)
      rw [hW 128 (by decide), hW 136 (by decide), p0, p1, red_clS, e12, eax] at this
      exact this
    have hhi4 : word st4.data.dmem (B m + BitVec.ofNat 64 72) = mulF64 (hiOf m) g := by
      have := hred 1 (by decide)
      rw [hW 144 (by decide), hW 152 (by decide), p2, p3, red_clS, e15, eax] at this
      exact this
    have hwin : SameOutside m.dmem st4.data.dmem (InRange (W (nK m) m) (stack + nK m)) :=
      ((hfr.trans hfr3).trans hfr4).mono fun q h => by
        rcases h with (h | h) | h | h
        · exact h
        · exact frame_in hpre h
        · exact win_of hpre (by rw [hb64]; omega) (by rw [hb64]; omega) h
        · exact win_of hpre (by rw [hbz]; omega) (by rw [hbz]; omega) h
    have hmid := mid_keep hpre (hwin.mono fun q h => .inl h) hcf4.kept hn
    rw [kAt_keep hpre hwin] at hmid
    have w24 := (kk 24 (by decide) (by decide)).trans k24
    have w32 := (kk 32 (by decide) (by decide)).trans k32
    have w40 := (kk 40 (by decide) (by decide)).trans k40
    have r14' : reg st4.data .r14 = st2.data.regs.get64 .r14 := (hcs4 .r14 rfl).trans r14
    refine .done _ ⟨hpc4, hsp4, (hcs4 .r15 rfl).trans ((hm3.regs .r15 _ h15').trans (eval_ptr rfl 64)),
      (hcs4 .rbx rfl).trans (rbx.trans hbx), hcf4.words, hcf4.df, ?_, ?_, by rw [w32]; exact hkind,
      by rw [w24, w32]; exact hflag, by rw [w32, w40, r14']; exact ht, hmid⟩
    · rw [hlo4]; unfold mulBase wOf; rw [lo_pair', lo_pair']
    · rw [hhi4]; unfold mulBase wOf; rw [hi_pair', hi_pair']
  · have h : flagS.eval _ = false := hc3.1
    rw [flagS_eval] at h
    exact absurd h (by decide)

/-- **A term arm**: its entry walk to `g_pow` (`kOk`), the call, then `termTail`. -/
theorem entryTail {k : Nat} (hp : Placed code k) (hc : Calls) {m : MachineData} (hpre : Pre m) {S : SState}
    {st1 : MachineState} (hm : Match (EE m (Host.addrOf (k + 80)).toBitVec) S st1.data)
    (hpc : Stop.Ok (EE m (Host.addrOf (k + 80)).toBitVec) k st1 (.call gpowL 80)) {e i : Sym} {flag kind : Nat}
    (hk : kOk S e i flag kind = true) (hkind : kind < 3)
    (hfk : (BitVec.ofNat 64 flag : BitVec 64) = if (BitVec.ofNat 64 kind : BitVec 64) = 1 then 1 else 0) {t : Tm}
    (ht : tmOf (BitVec.ofNat 64 kind) (i.eval (EE m (Host.addrOf (k + 80)).toBitVec))
      (word st1.data.dmem (B m + BitVec.ofNat 64 40)) = t) (hn : lenM m + 1 ≤ 2 ^ 56) :
    Eventually stepX (At105 k m t (mulBase (wOf m) (gpw m (e.eval (EE m (Host.addrOf (k + 80)).toBitVec)).toNat)))
      st1 := by
  simp only [kOk, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hdi, h14⟩, h12⟩, h15⟩, -⟩, hbx⟩, hsp⟩, h24⟩, h32⟩, hpu⟩, hww⟩, hr⟩ :=
    hk
  have hwf := ee_wf hpre (r := (Host.addrOf (k + 80)).toBitVec)
  have hfr1 := fr_entry hpre hwf hm hww
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hW : ∀ o, o + 8 ≤ 224 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (EE m (Host.addrOf (k + 80)).toBitVec) :=
    fun o ho => hm.word hwf (r := 0) (sz := 224) (by rw [hr]; rfl) rfl ho
  refine callG hc.gp hpre hm hpc hdi hsp hpu hr hww fun st2 hpc2 hsp2 hax2 hcf2 hfg hcs2 => ?_
  have hgn : (B m - BitVec.ofNat 64 96).toNat = (B m).toNat - 96 := toNat_below (by omega)
  have kk : ∀ o, 8 ≤ o → o + 8 ≤ 224 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => hfg.word fun j hj h => by
    rw [← add_ofNat_add, inRange_iff (by omega), hgn, toNat_add_ofNat _ _ (by omega)] at h
    omega
  have w32 : word st2.data.dmem (B m + BitVec.ofNat 64 32) = BitVec.ofNat 64 kind := by
    rw [kk 32 (by decide) (by decide), hW 32 (by decide), h32]; rfl
  have w24 : word st2.data.dmem (B m + BitVec.ofNat 64 24) = BitVec.ofNat 64 flag := by
    rw [kk 24 (by decide) (by decide), hW 24 (by decide), h24]; rfl
  have hfr : SameOutside m.dmem st2.data.dmem (InRange (W (nK m) m) (stack + nK m)) :=
    (hfr1.trans hfg).mono fun q h => h.elim (frame_in hpre) fun h =>
      win_of hpre (by rw [hgn]; omega) (by rw [hgn]; omega) h
  refine termTail hp hc hpre hpc2 hsp2 hcf2 hfr hax2 ((hcs2 .r12 rfl).trans (hm.regs .r12 _ h12))
    ((hcs2 .r15 rfl).trans (hm.regs .r15 _ h15)) ((hcs2 .rbx rfl).trans (hm.regs .rbx _ hbx))
    (by rw [w32, BitVec.toNat_ofNat]; omega) (by rw [w24, w32]; exact hfk) ?_ hn
  rw [w32, kk 40 (by decide) (by decide), (hcs2 .r14 rfl).trans (hm.regs .r14 _ h14)]
  exact ht

end

end X86.Pilot.FmAdd
