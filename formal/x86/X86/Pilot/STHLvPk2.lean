module

public import X86.Pilot.STHLvPk

/-!
# `push_packed` on the streams: the preconditions

`pre1`: `HPush.Pre 328` at a machine `m1` `Hints::push` is called in (`STPacked.KP`), from `NewCall0XPacked.Pre` at
`m`: the stack `push_packed`'s window gives, the hints kept (`keep1`), the entry `{1, p, 1}` at `eA m` a vector of
the fresh block `p` (`vecE`), the separation `sepL`. `packedPre`: `STPacked.Pre`, `Hints::push`'s precondition from
`pre1`.
-/

namespace X86.Pilot.STHLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt X86.Pilot.NewCall0XPacked

@[expose] public section

variable [AllocModel]

section
variable {hs : List Strm} {m m1 : MachineData} {p : BitVec 64}

/-- The entry at `m1`: `{1, p, 1}` at `eA m`. -/
theorem entW (hk : STPacked.KP m m1 p) :
    capAt m1.dmem (eA m) = 1 ∧ ptrAt m1.dmem (eA m) = p ∧ lenAt m1.dmem (eA m) = 1 := by
  have he := hk.ent
  unfold STPush.ewords STPush.eOf at he
  rw [hk.rcx] at he
  simp only [List.cons.injEq] at he
  obtain ⟨h1, h2, h3, -⟩ := he
  exact ⟨by unfold capAt; rw [show word m1.dmem (eA m) = BitVec.ofNat 64 1 from h1]; rfl, h2,
    by unfold lenAt; rw [show word m1.dmem (eA m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1 from h3]; rfl⟩

theorem blkE (hk : STPacked.KP m m1 p) : blkR m1.dmem (eA m) 16 = (p, 16) := by
  obtain ⟨c, pp, -⟩ := entW hk
  simp [blkR, blkAt, c, pp]

/-- The entry: a vector of the fresh block. -/
theorem vecE (h : Pre hs m) (hk : STPacked.KP m m1 p) : VecAt m1.dmem (eA m) 16 := by
  obtain ⟨c, pp, l⟩ := entW hk
  refine ⟨by rw [c, l]; exact Nat.le_refl _, by rw [c]; decide, fun _ => ?_⟩
  rw [c, pp, Nat.one_mul]
  exact ⟨hk.p0, hk.adds.1, hk.fresh.2.2.1, hk.fresh.1, hk.fresh.2.2.2,
    ((sr_fresh (x := (eA m, 24)) hk.fresh fun _ => mapE h) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)).symm⟩

/-- `Hints::push`'s window at `m1` is `push_packed`'s at `m`. -/
theorem eW (h : Pre hs m) (hk : STPacked.KP m m1 p) : MallocKit.W 328 m1 = MallocKit.W KW m := by
  have h0 := h.stk.sp
  have hKW := kw
  have hR : (R 64 m).toNat = (rspOf m).toNat - 64 := toNat_below (by omega)
  apply BitVec.eq_of_toNat_eq
  show (rspOf m1 - BitVec.ofNat 64 (stack + 328)).toNat = (rspOf m - BitVec.ofNat 64 (stack + KW)).toNat
  rw [hk.rsp, toNat_below (by omega), toNat_below (by omega), hR]
  omega

theorem stk1 (h : Pre hs m) (hk : STPacked.KP m m1 p) : Stk 328 m1 := by
  have h0 := h.stk.sp
  have hKW := kw
  have hR : (R 64 m).toNat = (rspOf m).toNat - 64 := toNat_below (by omega)
  have e := eW h hk
  refine ⟨by rw [hk.rsp, hR]; omega, ?_, ?_, ?_, hk.df⟩
  · rw [e]
    exact (mapWn h).1.of_kept hk.kept
  · rw [e]
    exact (mapWn h).2
  · rw [e]
    exact h.stk.wG.mono (by omega) (Nat.le_refl _)

/-- **The hints at `m1`**, their blocks `m`'s. -/
theorem keep1 (hsz : 0 < size) (h : Pre hs m) (hk : STPacked.KP m m1 p) :
    HintsAt m1.dmem (reg m .rdi) hs ∧ hBlksOf m1.dmem (reg m .rdi) hs = hBlksOf m.dmem (reg m .rdi) hs := by
  have gR := g_hR hsz h
  have g0 := gR _ List.mem_cons_self (show (24 : Nat) ≠ 0 by decide)
  refine hints_keep h.hints (sep_cons.mp h.sep).2 (kat_kb hk h.stk h.hMap.1 h.hMap.2 g0.2.2.2 g0.2.2.1)
    fun r hr h0 => ?_
  obtain ⟨g1, g2, g3, g4⟩ := gR r (List.mem_cons_of_mem _ hr) h0
  refine ⟨kat_kb hk h.stk g1 g2 g4 g3, hk.adds.2 _ fun he => ?_⟩
  have hm := g1 0 (Nat.pos_of_ne_zero h0)
  have hn := hk.fresh.2.1 0 (by decide)
  rw [BitVec.add_zero] at hm hn
  rw [he, hn] at hm
  exact absurd hm (by decide)

/-- **`HPush.Pre` where `push_packed` calls `Hints::push`.** -/
theorem pre1 (hsz : 0 < size) (h : Pre hs m) (hk : STPacked.KP m m1 p) : HPush.Pre 328 hs m1 := by
  have h0 := h.stk.sp
  have hKW := kw
  have hR : (R 64 m).toNat = (rspOf m).toNat - 64 := toNat_below (by omega)
  have hd : HPush.hOf m1 = reg m .rdi := hk.rdi
  have he : HPush.eOf m1 = eA m := hk.rcx
  have hn : HPush.nmOf m1 = reg m .rsi := hk.rsi
  have hl : HPush.nlOf m1 = (reg m .rdx).toNat := by unfold HPush.nlOf; rw [hk.rdx]
  obtain ⟨H1, HB⟩ := keep1 hsz h hk
  refine ⟨stk1 h hk, ?_, by rw [hd]; exact H1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk.rsp, hR]
    have := h.al
    omega
  · rw [hd, he, hn, hl, blkE hk, HB, eW h hk]
    exact sepL hsz h hk.fresh
  · rw [hd]
    exact ⟨h.hMap.1.of_kept hk.kept, h.hMap.2⟩
  · rw [he]
    exact ⟨(mapE h).1.of_kept hk.kept, (mapE h).2⟩
  · rw [hn, hl]
    exact ⟨h.nMap.1.of_kept hk.kept, h.nMap.2⟩
  · rw [he]
    exact vecE h hk
  · rw [hl]
    exact ⟨h.fit.1, by have := h.fit.2.1; omega, fun s hs' => by have := h.fit.2.2 s hs'; omega⟩

/-- The hints far from `push_packed`'s window. -/
theorem far (hsz : 0 < size) (h : Pre hs m) : HFar KW m := by
  have gR := g_hR hsz h
  have g0 := gR _ List.mem_cons_self (show (24 : Nat) ≠ 0 by decide)
  obtain ⟨hv, hlen, hent⟩ := h.hints
  refine ⟨h.hMap.1, h.hMap.2, g0.2.2.1, g0.2.2.2, hv, fun hc => ?_, fun i hi => ?_⟩
  · have := (gR _ (List.mem_cons_of_mem _ mem_blk0)
      (by rw [blk_eq hc]; exact Nat.mul_ne_zero hc (by decide))).2.2.1
    rw [blk_eq hc] at this
    exact this
  · have hi' : i < hs.length := by omega
    have es : STPush.svA m.dmem (reg m .rdi) i = hEnt m.dmem (reg m .rdi) i + BitVec.ofNat 64 24 := by
      unfold STPush.svA hEnt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [es]
    obtain ⟨-, -, sv, -, -⟩ := hent i hi'
    refine ⟨sv, fun hc => ?_⟩
    have := (gR _ (List.mem_cons_of_mem _ (mem_blkS hi'))
      (by rw [blk_eq hc]; exact Nat.mul_ne_zero hc (by decide))).2.2.1
    rw [blk_eq hc] at this
    exact this

/-- **`STPacked.Pre` from `NewCall0XPacked.Pre`.** -/
theorem packedPre (hsz : 0 < size) (h : Pre hs m) : STPacked.Pre m :=
  ⟨h.stk, h.al, h.sM, h.sN, h.sW, h.sG, far hsz h,
    fun _ _ hk => STHPush.pre_of hsz (Nat.le_refl _) (pre1 hsz h hk)⟩

end

end

end X86.Pilot.STHLv
