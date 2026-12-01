module

public import X86.Pilot.ReadOwnDefs
public import X86.Pilot.StoreDefs

/-!
# `Mem::read` under `AtO`: the entry through `at`

The entry over the erased machine (`entry0`), then `at`: one `AtO.callS` whose effect is `at`'s `Ext` and `SavedOut`
(`CallEffO.of_savedOut`, the old array a caller block), the cell a new region (`cell_fresh`), the facts `FA`.
-/

namespace X86.Pilot.ReadOwn

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Code.F.Read_e7b57311

@[expose] public section

variable [AllocModel]

/-! ## The caller's blocks -/

/-- No byte of a range apart from the caller's blocks is one of them. -/
theorem notX {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (ha : NoWrap a n)
    (hA : capAt m.dmem (MOf m) ≠ 0 → Apart (ptrAt m.dmem (MOf m)) (capAt m.dmem (MOf m) * 24) a n)
    (hR : capAt m.dmem (RV m) ≠ 0 → Apart (ptrAt m.dmem (RV m)) (capAt m.dmem (RV m) * 4) a n) :
    ∀ q, InRange a n q → ¬X m q := by
  intro q hq hx
  rcases hx with h | h
  · unfold InArr blkAt at h
    split at h
    · unfold InRange at h
      omega
    · rename_i hc
      exact not_in_apart (hpre.pg.vec.own hc).2.2.2.1 ha (hA hc) h hq
  · unfold InRd blkAt at h
    split at h
    · unfold InRange at h
      omega
    · rename_i hc
      exact not_in_apart (hpre.rv.own hc).2.2.2.1 ha (hR hc) h hq

theorem notX_W {m : MachineData} (hpre : Pre m) : ∀ q, InRange (W 376 m) (stack + 384) q → ¬X m q :=
  notX hpre hpre.stk.wNw hpre.aW hpre.rW

theorem notX_M {m : MachineData} (hpre : Pre m) : ∀ q, InRange (MOf m) 144 q → ¬X m q :=
  notX hpre hpre.mN hpre.pg.am hpre.rM

theorem notX_G {m : MachineData} (hpre : Pre m) : ∀ q, InRange base size q → ¬X m q :=
  notX hpre base_nw (fun hc => (hpre.pg.vec.own hc).2.2.2.2.1) fun hc => (hpre.rv.own hc).2.2.2.2.1

/-- A byte of the frame or the return address is in the stack range. -/
theorem inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 48) 56 q) :
    InRange (W 376 m) (stack + 384) q := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.nat.1
  have h3 := hpre.stk.wNw
  unfold NoWrap at h3
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
  rw [inRange_iff h3]
  omega

/-! ## The entry -/

omit [AllocModel] in
theorem c0_regions (g : Nat → BitVec 64) : c0.regions g = [(g 17, 56), (g 5, 144)] := rfl
omit [AllocModel] in
theorem e17 [Labels] (m : MachineData) : entryG m 48 [] 17 = rspOf m - BitVec.ofNat 64 48 := rfl
omit [AllocModel] in
theorem e5 [Labels] (m : MachineData) : entryG m 48 [] 5 = MOf m := rfl

section
variable [XHostV] {k : Nat}

omit [XHostV] in
/-- The window over the erased entry. -/
theorem allocWin' {m : MachineData} (hpre : Pre m) : AllocWin (m0' m) 48 328 :=
  (allocWin hpre).erase fun i hi => notX_W hpre _ (by
    rw [win_eq]
    have := (geo hpre).2.2
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega)

/-- **The entry** over the erased machine. -/
theorem entry0 {m : MachineData} (hpre : Pre m) :
    AtO k (m0' m) 48 (allocO (m0' m) 48 328) c0 (fun _ _ => True) (entryG m 48 []) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3⟩ := geo hpre
  have mN := hpre.mN
  have mW := hpre.mW
  have mG := hpre.mG
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at mN b0
  unfold Apart at mW mG wG
  have hF : (rspOf m - BitVec.ofNat 64 48).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  obtain ⟨fM, fN⟩ := part_ok (b := rspOf m - BitVec.ofNat 64 48) (n := 56) hpre.stk.wMap hpre.stk.wNw (Kept.refl _)
    (by omega) (by omega)
  have hwf : (c0.envAt k (entryG m 48 []) m).WF := by
    refine Env.wf_of ?_ ?_
    · show AllOf _ (c0.regions (entryG m 48 []))
      rw [c0_regions, e17, e5]
      exact ⟨⟨fM, fN⟩, ⟨hpre.mM, hpre.mN⟩, trivial⟩
    · show List.Pairwise _ (c0.regions (entryG m 48 []))
      rw [c0_regions, e17, e5]
      refine List.pairwise_cons.mpr ⟨fun e he => ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at he
      subst he
      dsimp only
      unfold Apart
      omega
  have hA2 : At2 k m 48 (allocO (m0' m) 48 328) c0 (fun _ _ => True) (entryG m 48 []) ⟨m, Host.addrOf k⟩ := by
    refine At2.entry2 hwf (fun w hw => by cases hw) (fun r b n hb o ho => ?_) (allocWin' hpre).onw trivial
    change (c0.regions (entryG m 48 []))[r]? = some (b, n) at hb
    rw [c0_regions, e17, e5] at hb
    simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
    have hw : winBase (m0' m) 48 328 = W 376 m := win_eq m
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rcases ho with rfl | rfl
      · dsimp only
        unfold Apart
        rw [hw, g1, hF]
        omega
      · dsimp only
        unfold Apart
        rw [hF]
        omega
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rcases ho with rfl | rfl
      · dsimp only
        unfold Apart
        rw [hw, g1]
        omega
      · exact hpre.mG
    | r + 2, hb => simp at hb
  refine AtO.erase hA2 (fun r b n hb a ha => ?_) (fun i hi => notX_W hpre _ (inW hpre ?_))
  · change (c0.regions (entryG m 48 []))[r]? = some (b, n) at hb
    rw [c0_regions, e17, e5] at hb
    match r, hb with
    | 0, hb =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact notX_W hpre a (inW hpre ha)
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact notX_M hpre a ha
    | r + 2, hb => simp at hb
  · rw [inRange_iff (by rw [hF]; omega), hF, toNat_add_ofNat _ _ (by omega)]
    omega

end

end

end X86.Pilot.ReadOwn
