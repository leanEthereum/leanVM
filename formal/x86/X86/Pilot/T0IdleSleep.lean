module

public import X86.Pilot.T0IdleSite

/-!
# An idle worker's sleep count

`idle_inc` (`lock incl sleeping`, directive 25: `inc` to `wait`) and `idle_dec` (`lock decl sleeping`, directive 33:
`dec` to `check`): `sleeping` stays the count of the workers between them (`IdleP.sleeping`), at most the number of
workers, below `2^32`.
-/

namespace X86.Pilot.T0Idle

open Std X86 X86.End X86.Conc X86.Conc.Rel X86.Conc.Pool X86.Conc.SitesW X86.Pilot.PoolEnd X86.Pilot.T0Rel
  X86.Pilot.T0Around

@[expose] public section

section
variable [Host]

/-- Fewer workers than `2^32`. -/
theorem wk_len {e : Env} {σ : CState} {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat}
    (hI : IdleP e σ ws wk pub qw) {d : WkD} (hdm : d ∈ ws) : wk.length < 2 ^ 32 := by
  obtain ⟨T, st, hT, -, -, h1, h2⟩ := hI.num
  cases st
  · rw [(h2 rfl).1] at hdm
    cases hdm
  · have := h1 rfl
    rw [hI.len] at this
    omega

/-- A store to `sleeping` changes only its bytes and keeps the domain. -/
theorem sleep_store {m : DataMem} {x : Int} {v : Nat} (hl : wordIs m 56 4 v) :
    (∀ p, (Mem.storeInt m (poolA 56) 4 x).get? p ≠ m.get? p → InRange (poolA 56) 4 p) ∧
      ∀ p, ((Mem.storeInt m (poolA 56) 4 x).get? p).isSome = (m.get? p).isSome :=
  ⟨fun p h ↦ storeInt_ne (by decide) (by rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?]; exact h),
    dom_store hl⟩

/-- A store to `sleeping` keeps a worker's local state. -/
theorem sleep_loc {e : Env} {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState}
    {g : Ghost}
    [AllocModel] (hR : Rel0 e fs N V s (σ, g)) {ws : List WkD} (hO : EntryOwn e σ g ws) {x : Int} {j : Nat}
    {t t1 : Thread} {s1 : MachineState} (hs1 : s1.data.dmem = Mem.storeInt σ.mem (poolA 56) 4 x) :
    locOf (σ.after j t s1) (moveG g j (fun _ ↦ False) .shared) j t1 = locOf σ g j t1 := by
  refine locOf_congr _ (fun p hp ↦ Classical.byContradiction fun hne ↦ ?_) (fun p ↦ by simp [moveG])
  have hb := poolB_of (storeInt_ne (by decide) (show (Mem.storeInt σ.mem (poolA 56) 4 x)[p]? ≠ σ.mem[p]? by
    rw [← hs1]; exact hne)) (by decide)
  rw [pool_shared hR hO p hb] at hp
  cases hp

omit [Host] in
theorem moveG_dirty {g : Ghost} {j : Nat} (h : ∀ i, g.dirty i = false) (i : Nat) :
    (moveG g j (fun _ ↦ False) .shared).dirty i = false := by
  simp only [moveG]
  split
  · rfl
  · exact h i

end

section
variable [Host] [AllocModel]

/-- **`lock incl sleeping`** (directive 25): `inc` to `wait`. -/
theorem idle_inc {O : Oracle} {e : Env} (he : EnvOk e O) (hstk : 80 ≤ e.stk) (hi : SegImg) (hf : WDepthFun e)
    {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost}
        (hR : Rel0 e fs N V s (σ, g))
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD}
    {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) (hph : w.ph = .inc) {r : Run}
    (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨hpc, hB⟩ := hg
  obtain ⟨hcur, -, -, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  subst hc
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 25)) := .inr (.inl ⟨25, by decide, rfl⟩)
  have hpc' : t.pc = Host.addrOf (c.kw + 25) := hpc
  have hx := he.noExt _ hpool
  have hsl : (wk.set k ⟨.wait, w.cur⟩).countP (fun w ↦ w.ph.sleep) = wk.countP (fun w ↦ w.ph.sleep) + 1 :=
    countP_set_on hw (by rw [hph]; rfl) rfl
  have hsle : (wk.set k ⟨.wait, w.cur⟩).countP (fun w ↦ w.ph.sleep) ≤ wk.length := by
    have := List.countP_le_length (p := fun w : Wk ↦ w.ph.sleep) (l := wk.set k ⟨.wait, w.cur⟩)
    rw [List.length_set] at this
    exact this
  have hlen := wk_len hI hdm
  refine ⟨w_sleepInc he.pw hx ht hpc' (fun q hq ↦ pool_shared hR hO q (poolB_of hq (by decide))) hI.sleeping
    fun fl _ ↦ ?_, fun t1 ht1 _ hx' ↦ by rw [ht] at ht1; cases ht1; exact absurd (hpc' ▸ hx') hx⟩
  obtain ⟨hm1, hm2⟩ := sleep_store (x := (BitVec.ofInt 32 ((wk.countP fun w ↦ w.ph.sleep : Nat) : Int) + 1).toInt)
    hI.sleeping
  refine idle_after hf hR hI hO hRu hd hw (w' := ⟨.wait, w.cur⟩) (q' := 32) ht ?_ ?_ ?_ ?_ ?_ hcur rfl
    (fun b hb ↦ by cases hb) (by rw [hus, hph]; rfl) c rfl ?_ ?_ (by rw [hph]; simp [phRank]) M
  · exact fun p h ↦ .inr (hm1 p h)
  · exact hm2
  · exact fun p ↦ by simp [moveG]
  · exact moveG_dirty hO.2.2
  · show Mem.loadInt _ _ 4 = _
    rw [loadInt_store32, hsl, BitVec.toNat_add, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl]
    congr 2
    omega
  · rw [sleep_loc hR hO rfl]
    exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨26, by decide, rfl, rfl⟩)))), hB.rsp⟩
  · rw [sleep_loc hR hO rfl]
    exact seg_wInc hstk he.pw d pub w _ ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨26, by decide, rfl, rfl⟩)))),
      hB.rsp⟩ rfl ⟨hB.rsp, hB.fs, hB.df, hB.inTask, hB.r15, hB.rbx⟩ (wk_map hI hO hstk hdm _) (wk_nw hI hstk hdm)
      (wk_noIT he hI hstk hdm) hi

/-- **`lock decl sleeping`** (directive 33): `dec` to `check`. -/
theorem idle_dec {O : Oracle} {e : Env} (he : EnvOk e O) (hstk : 80 ≤ e.stk) (hf : WDepthFun e)
    {fs : BitVec 64} {N : DataMem} {V : BitVec 64 → Prop} {s : MachineState} {σ : CState} {g : Ghost}
        (hR : Rel0 e fs N V s (σ, g))
    {ws : List WkD} {wk : List Wk} {pub : Nat} {qw : Nat → Nat} {f : Nat → Option Run}
    (hI : IdleP e σ ws wk pub qw) (hO : EntryOwn e σ g ws) (hRu : Runs e σ ws wk pub qw f) {k : Nat} {d : WkD}
    {w : Wk} (hd : ws[k]? = some d) (hw : wk[k]? = some w) (hph : w.ph = .dec) {r : Run}
    (hir : IRun e σ pub (qw k) d w r) (hat : r.at) (M : Nat → Run → Prop) :
    dexec3 O σ g d.tid (Goal0 e fs N V s (measOf σ ws wk) f M) := by
  have hdm : d ∈ ws := List.mem_of_getElem? hd
  obtain ⟨t, c, ht, hc, hg⟩ := site_of hI hO hdm hir hat
  rw [hph] at hg
  obtain ⟨hpc, hB⟩ := hg
  obtain ⟨hcur, -, -, u, hu, hus, -⟩ := hI.wks k d w hd hw
  rw [ht] at hu
  cases hu
  subst hc
  have hpool : poolPc c.toEnv (Host.addrOf (c.kw + 33)) := .inr (.inl ⟨33, by decide, rfl⟩)
  have hpc' : t.pc = Host.addrOf (c.kw + 33) := hpc
  have hx := he.noExt _ hpool
  have hsl : (wk.set k ⟨.check, w.cur⟩).countP (fun w ↦ w.ph.sleep) + 1 = wk.countP (fun w ↦ w.ph.sleep) :=
    countP_set_off hw (by rw [hph]; rfl) rfl
  have hsle : wk.countP (fun w ↦ w.ph.sleep) ≤ wk.length := List.countP_le_length
  have hlen := wk_len hI hdm
  refine ⟨w_sleepDec he.pw hx ht hpc' (fun q hq ↦ pool_shared hR hO q (poolB_of hq (by decide))) hI.sleeping
    fun fl _ ↦ ?_, fun t1 ht1 _ hx' ↦ by rw [ht] at ht1; cases ht1; exact absurd (hpc' ▸ hx') hx⟩
  obtain ⟨hm1, hm2⟩ := sleep_store (x := (BitVec.ofInt 32 ((wk.countP fun w ↦ w.ph.sleep : Nat) : Int) - 1).toInt)
    hI.sleeping
  refine idle_after hf hR hI hO hRu hd hw (w' := ⟨.check, w.cur⟩) (q' := 35) ht ?_ ?_ ?_ ?_ ?_ hcur rfl
    (fun b hb ↦ by cases hb) (by rw [hus, hph]; rfl) c rfl ?_ ?_ (by rw [hph]; simp [phRank]) M
  · exact fun p h ↦ .inr (hm1 p h)
  · exact hm2
  · exact fun p ↦ by simp [moveG]
  · exact moveG_dirty hO.2.2
  · show Mem.loadInt _ _ 4 = _
    rw [loadInt_store32, BitVec.toNat_sub, BitVec.ofInt_natCast, BitVec.toNat_ofNat,
      show (1 : BitVec 32).toNat = 1 from rfl]
    congr 2
    omega
  · rw [sleep_loc hR hO rfl]
    exact ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨34, by decide, rfl, rfl⟩)))), hB.rsp⟩
  · rw [sleep_loc hR hO rfl]
    exact seg_wDec hstk he.pw d pub w _ ⟨hB.fs, 72, .inr (.inr (.inr (.inr (.inl ⟨34, by decide, rfl, rfl⟩)))),
      hB.rsp⟩ rfl ⟨hB.rsp, hB.fs, hB.df, hB.inTask, hB.r15, hB.rbx⟩

end

end

end X86.Pilot.T0Idle
