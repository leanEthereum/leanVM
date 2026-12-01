module

public import X86.Pilot.ReadOwnAt
public import X86.Cfg.Sim3Grow

/-!
# `Mem::read` under `AtO`: the call to `at`

`stepA`: the entry's walk to `at`, then `AtO.callS`. The callee's effect is `at`'s `Ext` and `SavedOut` lifted by
`CallEffO.of_savedOut` (the old array erased from the entry); the cell is `cA`'s new region (a page's 21 bytes, apart
from the stack by `Store.page_apart`); `FA` from `at`'s `Post`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel]

theorem w328 {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = rspOf m - BitVec.ofNat 64 48) :
    W 328 d = W 376 m := by
  have h1 := hpre.stk.sp
  apply BitVec.eq_of_toNat_eq
  unfold W
  rw [toNat_below (by rw [hsp, toNat_below (by omega)]; omega), hsp, toNat_below (by omega), toNat_below h1]
  omega

/-- A byte of the stack range is no byte of `self`, the array, a page, the reads' block or the registry. -/
theorem notW_M {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < 144) :
    ¬InRange (W 376 m) (stack + 384) (MOf m + BitVec.ofNat 64 i) :=
  not_inRange_of_apart hpre.mW hpre.mN hpre.stk.wNw hi

theorem inFrame_W {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 48) 48 q) :
    InRange (W 376 m) (stack + 384) q :=
  inW hpre (by unfold InRange at h ⊢; omega)

/-- What the pushes keep: the pages, the header, `used`, the registry. -/
structure KeepA (m d : MachineData) : Prop where
  pg : PagesAt d.dmem (MOf m)
  w0 : word d.dmem (MOf m) = word m.dmem (MOf m)
  ptr : ptrAt d.dmem (MOf m) = ptrAt m.dmem (MOf m)
  len : lenAt d.dmem (MOf m) = lenAt m.dmem (MOf m)
  pp : ∀ j < lenAt m.dmem (MOf m), pptr d.dmem (MOf m) j = pptr m.dmem (MOf m) j
  live : ∀ q, live d.dmem q = live m.dmem q
  used : usedAt d.dmem (MOf m) = usedAt m.dmem (MOf m)
  cap : capAt d.dmem (MOf m) = capAt m.dmem (MOf m)
  arr : InArr d.dmem (MOf m) = InArr m.dmem (MOf m)

theorem outsideA {m : MachineData} (hpre : Pre m) :
    Outside m.dmem (MOf m) (InRange (rspOf m - BitVec.ofNat 64 48) 48) := by
  refine ⟨fun i hi h => notW_M hpre (by omega) (inFrame_W hpre h), fun i hi h => ?_, fun j hj i hi h => ?_⟩
  · have hc : capAt m.dmem (MOf m) ≠ 0 := by intro hc; unfold blkAt at hi; simp [hc] at hi
    rw [blk_eq hc] at hi
    exact not_inRange_of_apart (hpre.aW hc) (hpre.pg.vec.own hc).2.2.2.1 hpre.stk.wNw hi (inFrame_W hpre h)
  · exact not_inRange_of_apart (hpre.pW j hj) (hpre.pg.own j hj).2.2.2.1 hpre.stk.wNw hi (inFrame_W hpre h)

theorem keepA {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (InRange (rspOf m - BitVec.ofNat 64 48) 48)) : KeepA m d := by
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_eq hf fun i hi h =>
    not_inRange_of_apart hpre.stk.wG.symm base_nw hpre.stk.wNw hi (inFrame_W hpre h)
  obtain ⟨h1, h2, h3, h4, h5⟩ := hpre.pg.keep hf (outsideA hpre) hl hk
  have hu : usedAt d.dmem (MOf m) = usedAt m.dmem (MOf m) := by
    unfold usedAt
    rw [hf.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact notW_M hpre (by omega) (inFrame_W hpre h)]
  have hc : capAt d.dmem (MOf m) = capAt m.dmem (MOf m) := by unfold capAt; rw [h2]
  refine ⟨h1, h2, h3, h4, h5, hl, hu, hc, ?_⟩
  unfold InArr blkAt
  rw [hc, h3]

/-- A byte of `self` outside `at`'s ranges, or of the reads' block, is outside `at`'s frame. -/
theorem notFr {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = rspOf m - BitVec.ofNat 64 48)
    (hdi : reg d .rdi = MOf m) (hK : KeepA m d) {q : BitVec 64} (hX : ¬InArr m.dmem (MOf m) q)
    (hM : ¬InRange (MOf m) 24 q) (hM' : ¬InRange (MOf m + BitVec.ofNat 64 128) 8 q)
    (hG : ¬InRange base size q) (hW : ¬InRange (W 376 m) (stack + 384) q) : ¬ExecAt.Fr d q := by
  have hMd : ExecAt.MOf d = MOf m := hdi
  unfold ExecAt.Fr
  rw [hMd, hK.arr, w328 hpre hsp]
  rintro (h | h | h | h | h)
  · exact hM h
  · exact hM' h
  · exact hX h
  · exact hG h
  · exact hW (by unfold InRange at h ⊢; omega)


omit [AllocModel] in
/-- A byte at an offset of a range that does not wrap. -/
theorem off_in {b : BitVec 64} {o n : Nat} (h : b.toNat + o < 2 ^ 64) :
    InRange b n (b + BitVec.ofNat 64 o) ↔ o < n := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The reads' block misses the array. -/
theorem blk_notArr {m : MachineData} (hpre : Pre m) (hc : capAt m.dmem (RV m) ≠ 0) {i : Nat}
    (hi : i < capAt m.dmem (RV m) * 4) : ¬InArr m.dmem (MOf m) (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i) := by
  intro h
  unfold InArr blkAt at h
  split at h
  · unfold InRange at h
    omega
  · rename_i hcM
    exact not_inRange_of_apart (hpre.rA hc hcM) (hpre.rv.own hc).2.2.2.1 (hpre.pg.vec.own hcM).2.2.2.1 hi h

section
variable [XHostV] {k : Nat}

/-- **The entry through `at`**: at `cA` over the erased entry, the cell a region, the facts `FA`. -/
theorem stepA (hp : Placed code k) (hat : Spec (Labels.label atL) ExecAt.Pre ExecAt.Post) {m : MachineData}
    (hpre : Pre m) :
    Eventually stepX (fun st => ∃ g, AtO k (m0' m) 48 (allocO (m0' m) 48 328) cA (FA m) g st)
      ⟨m, Host.addrOf k⟩ := by
  have h0 := entry0 (k := k) hpre
  have hw := allocWin' hpre
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have mN := hpre.mN
  unfold NoWrap at mN
  refine AtO.walk hp h0 w0 (by walk_ret) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept h0.wf
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have hb0 : (c0.regions (entryG m 48 []))[0]? = some (rspOf m - BitVec.ofNat 64 48, 56) := by
    rw [c0_regions, e17]; rfl
  have hb1 : (c0.regions (entryG m 48 []))[1]? = some (MOf m, 144) := by rw [c0_regions, e5]; rfl
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (rspOf m - BitVec.ofNat 64 48) 48) :=
    (hm1.sameOutside_within h0.wf ww0).mono fun a ⟨q, hq, b, sz, hb, ha1, ha2⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      change (c0.regions (entryG m 48 []))[0]? = some (b, sz) at hb
      rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at ha1 ha2
      rw [inRange_iff (by rw [hF]; have := (rspOf m).isLt; omega)]
      omega
  have rsp1 : rspOf st1.data = rspOf m - BitVec.ofNat 64 48 := h0.rspCall hm1 fc0.1
  have rdi1 : reg st1.data .rdi = MOf m := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ fc0.2.1]
    exact (ptr_eval (c := c0.toCut) (r := 1) (j := 5) (n := 144) rfl).trans (e5 m)
  have rsi1 : reg st1.data .rsi = reg m .rsi := by
    show st1.data.regs.get64 .rsi = _
    rw [hm1.regs .rsi _ fc0.2.2]
    rfl
  have hK := keepA hpre hk1 hf1
  have hW := w328 hpre rsp1
  have hdf1 : st1.data.df = m.df := hm1.df
  have hM : ExecAt.MOf st1.data = MOf m := rdi1
  have hc : ExecAt.cOf st1.data = cOf m := by
    unfold ExecAt.cOf cOf
    rw [rsi1]
  have hr1 : (rspOf st1.data).toNat = (rspOf m).toNat - 48 := by rw [rsp1, hF]
  have hP : ExecAt.Pre st1.data := by
    refine ⟨⟨by rw [hr1]; omega, ?_, ?_, ?_, hdf1.trans hpre.stk.df⟩, by rw [hr1]; have := hpre.al; omega,
      by rw [hM]; exact hpre.mM.of_kept hk1, by rw [hM]; exact hpre.mN, by rw [hM]; exact hpre.mG,
      by rw [hM, hW]; exact hpre.mW.mono (Nat.le_refl _) (by omega), by rw [hM]; exact hK.pg,
      by rw [hM]; unfold UsedOk; rw [hK.used, hK.len]; exact hpre.used, fun hcA => ?_, fun j hj => ?_⟩
    · rw [hW]; exact (hpre.stk.wMap.mono (by omega)).of_kept hk1
    · rw [hW]; exact hpre.stk.wNw.mono (by omega)
    · rw [hW]; exact hpre.stk.wG.mono (by omega) (Nat.le_refl _)
    · rw [hM, hK.cap] at hcA ⊢
      rw [hK.ptr, hW]
      exact (hpre.aW hcA).mono (Nat.le_refl _) (by omega)
    · rw [hM, hK.len] at hj
      rw [hM, hK.pp j hj, hW]
      exact (hpre.pW j hj).mono (Nat.le_refl _) (by omega)
  refine (AtO.callS h0 hm1 hpc1 hat hP rfl ok0 fun st2 hq => ?_).mono fun st2 h => ⟨_, h⟩
  obtain ⟨hg, hu, huo, hlt, hax, hext, hso⟩ := hq
  rw [hM] at hg huo hso hu hlt hax
  rw [hc] at hu hlt hax
  rw [hK.used] at hu
  rw [hK.arr] at hso
  have hgm : Grown m.dmem st2.data.dmem (MOf m) := (Grown.of_keep hpre.pg hf1 (outsideA hpre) hK.live hk1).trans hg
  let E := c0.envAt k (entryG m 48 []) m
  have hE1 : E.regions[1]? = some (MOf m, 144) := hb1
  have hnX : ∀ q, X m q → ¬InRegs E.regions q := by
    rintro q hx ⟨r, b, n, hb, hin⟩
    change (c0.regions (entryG m 48 []))[r]? = some (b, n) at hb
    rw [c0_regions, e17, e5] at hb
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact notX_W hpre q (inW hpre hin) hx
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact notX_M hpre q hin hx
    | r + 2, hb => simp at hb
  have heX : ∀ q, InArr m.dmem (MOf m) q → (m0' m).dmem.get? q = none ∧ ¬InRegs E.regions q :=
    fun q h => ⟨eraseM_none (.inl h), hnX q (.inl h)⟩
  let g' := gC [] [(.rax, 18)] [] c0 cA w0.S0 E st2.data
  have hg17 : g' 17 = rspOf m - BitVec.ofNat 64 48 :=
    (gC_var (by decide) rfl inf0 (by decide)).trans (e17 m)
  have hg5 : g' 5 = MOf m := (gC_var (by decide) rfl inf0 (by decide)).trans (e5 m)
  have hg18 : g' 18 = cellAddr st2.data.dmem (MOf m) (cOf m) := gC_res.trans hax
  have hj0 : cOf m / 65536 < lenAt st2.data.dmem (MOf m) := hlt
  obtain ⟨-, -, oM, oN, oG, oA, -⟩ := hg.pages.own _ hj0
  have hoff : 24 * (cOf m % 65536) + 21 ≤ 1572864 := by omega
  have hpW : Apart (pptr st2.data.dmem (MOf m) (cOf m / 65536)) 1572864 (W 376 m) (stack + 384) :=
    Store.page_apart hpre.pg hgm hj0 (by omega) hpre.stk.wMap hpre.stk.wNw hpre.aW hpre.pW
  have hcW := apart_in hpW oN hoff (by decide)
  have hgW := hpre.stk.nat.1
  have hwN := hpre.stk.wNw
  unfold NoWrap at hwN
  refine ⟨CallEffO.of_savedOut (F := InArr m.dmem (MOf m)) (hext.same.mono fun q hq => ?_) hso heX,
    fun c hc => (by cases hc), fun r hr b n hb => ?_, fun q hq => (by cases hq), ?_⟩
  · rcases hq with hq | hq
    · unfold ExecAt.Fr at hq
      rw [hM, hK.arr] at hq
      rcases hq with h | h | h | h | h
      · exact .inl (inLim_sub (by simp) (inLim_of_inRange hE1 (hpre.mN.mono (by omega)) h))
      · exact .inl (inLim_sub (by simp) (inLim_part hE1 (by omega) h))
      · exact .inr (.inr (.inr (.inr (heX q h))))
      · exact .inr (.inl ⟨_, reg_memO _ _ _, h⟩)
      · exact .inr (.inl ((h0.win hw hm1 fc0.1 (K := stack + 328) (Nat.le_refl _)).2.2.2.2 q h))
    · exact .inr (.inr (.inr (.inl hq)))
  · -- the cell, `cA`'s new region
    change [(g' 17, 56), (g' 5, 144), (g' 18, 21)][r]? = some (b, n) at hb
    match r, hb with
    | 0, _ => omega
    | 1, _ => omega
    | 2, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hg18]
      refine ⟨oM.shift hoff, oN.shift hoff (by decide), fun r2 b2 n2 hne hb2 => ?_, fun o ho => ?_,
        fun h => (List.not_mem_nil h).elim⟩
      · change [(g' 17, 56), (g' 5, 144), (g' 18, 21)][r2]? = some (b2, n2) at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg17]
          exact apart_sub hcW (by rw [hF]; omega) (by rw [hF]; omega)
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg5]
          exact apart_in oA oN hoff (by decide)
        | 2, _ => exact absurd rfl hne
        | r2 + 3, hb2 => simp at hb2
      · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl
        · dsimp only
          rw [show winBase (m0' m) 48 328 = W 376 m from win_eq m]
          exact hcW.mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _)
        · exact apart_in oG oN hoff (by decide)
    | r + 3, hb => simp at hb
  · -- the facts back from `at`
    show FA m g' st2.data
    refine ⟨⟨hgm, hu, huo, hlt⟩, hg18, fun i hi => ?_, fun i hi => ?_, fun hcR => ?_, fun hcR => ?_⟩
    · have e : RV m + BitVec.ofNat 64 i = MOf m + BitVec.ofNat 64 (104 + i) := by
        unfold RV
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e]
      have hq0 : (MOf m + BitVec.ofNat 64 (104 + i)).toNat = (MOf m).toNat + (104 + i) := toNat_add_ofNat _ _ (by omega)
      have hnW := notW_M hpre (i := 104 + i) (by omega)
      have hnot : ¬ExecAt.Fr st1.data (MOf m + BitVec.ofNat 64 (104 + i)) := by
        refine notFr hpre rsp1 rdi1 hK (fun h => notX_M hpre _ ((off_in (by omega)).mpr (by omega)) (.inl h))
          (fun h => by rw [off_in (by omega)] at h; omega) (fun h => ?_)
          (not_inRange_of_apart hpre.mG hpre.mN base_nw (by omega)) hnW
        rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), hq0] at h
        omega
      rw [hext _ hnot (hk1 _ (hpre.mM _ (by omega)))]
      exact hf1 _ fun h => hnW (inFrame_W hpre h)
    · have hcR : capAt m.dmem (RV m) ≠ 0 := by intro h0'; unfold blkAt at hi; simp [h0'] at hi
      have hi' : i < capAt m.dmem (RV m) * 4 := by unfold blkAt at hi; simpa [hcR] using hi
      obtain ⟨-, -, bM, bN, bG, -⟩ := hpre.rv.own hcR
      have hnW := not_inRange_of_apart (hpre.rW hcR) bN hpre.stk.wNw hi'
      have hnot : ¬ExecAt.Fr st1.data (ptrAt m.dmem (RV m) + BitVec.ofNat 64 i) :=
        notFr hpre rsp1 rdi1 hK (blk_notArr hpre hcR hi')
          (fun h => not_inRange_of_apart (hpre.rM hcR) bN hpre.mN hi' (by unfold InRange at h ⊢; omega))
          (fun h => by
            have := not_inRange_of_apart (hpre.rM hcR) bN hpre.mN hi'
            refine this ?_
            have hb := bN
            unfold NoWrap at hb
            rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
            rw [inRange_iff (by omega)]
            omega)
          (not_inRange_of_apart bG bN base_nw hi') hnW
      rw [hext _ hnot (hk1 _ (bM _ hi'))]
      exact hf1 _ fun h => hnW (inFrame_W hpre h)
    · obtain ⟨-, hl, bM, bN, -, -⟩ := hpre.rv.own hcR
      exact hgm.live _ _ (Nat.mul_pos (Nat.pos_of_ne_zero hcR) (by decide)) hl bM fun i hi => blk_notArr hpre hcR hi
    · obtain ⟨-, -, bM, bN, -, -⟩ := hpre.rv.own hcR
      rw [hg18]
      exact (apart_in (Store.page_apart hpre.pg hgm hj0 (Nat.mul_pos (Nat.pos_of_ne_zero hcR) (by decide)) bM bN
        (fun hcM => (hpre.rA hcR hcM).symm) fun j hj => (hpre.rP hcR j hj).symm) oN hoff (by decide)).symm

end

end

end X86.Pilot.ReadOwn
