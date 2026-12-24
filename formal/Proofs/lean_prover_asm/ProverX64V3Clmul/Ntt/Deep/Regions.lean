module

public import ProverX64V3Clmul.Ntt.Deep.Cut
public import ProverX64V3Clmul.Ntt.Deep.Run

/-!
# `DeepPass::in_place`'s closure: the cuts' regions, from the prologue on

The regions of a cut are the first of the job's (`rsJ`) once their base ghosts are set (`GhN m`: the first `m`
of `ghK`, in `rsH`'s order, hold `ghV`'s addresses; `regions_gh`, `regions_eq`). Every byte of such a region is
the frame's, `memset`'s GOT slot's, worker `0`'s cell's or the job's regions' (`Cls`, `Ok.rsJ_cls`), so a new
region is fresh (`Ok.fresh`): mapped, not wrapping, apart from the frame and the cell (the regions that are
written), the claim's own bytes. `aliases_gen`: `aliasesH`'s aliases of the regions set, where `E` holds.

Also the frame's ranges in the walks' coordinates (`lim_bounds`, `Ok.lim_frame`), the outer memory of a stack
byte below the frame (`Ok.stack_out`) and of the runtime's memory (`Ok.own_out`), a callee's stack below the
frame (`Ok.callee_stk`), and the addresses of `SCRATCH`'s labels (`Ok.cell_eq`, `tlsLbl_eq`).
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverX64V3Clmul.Ntt.HandOver (Acc inRange_base inRange_add' inRange_one load_usize add_ofNat_zero
  ofNat_toNat')

@[expose] public section

/-- The base ghosts of the regions from the head on, in `rsH`'s order. -/
def ghK : List Nat := [17, 5, 18, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34]

namespace DCtx

variable (x : DCtx)

section
variable [Kraken.Labels]

/-- Their values: the bases of the job's regions (`rsJ`'s). -/
def ghV : List (BitVec 64) :=
  [x.fb, x.env, gotAddr "memset", x.e, x.clp, x.view, x.cl, x.cell0, x.a0, x.a1 + 80#64, x.a2, x.a4, x.a5,
    x.a6, x.a7, x.a8, x.a9]

/-- **The first `m` regions' base ghosts set.** -/
def GhN (m : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ r < m, ∀ j v, ghK[r]? = some j → x.ghV[r]? = some v → g j = v

/-- What a byte of `rsJ`'s region `r` is: the frame's, `memset`'s GOT slot's, worker `0`'s cell's, or else the job's
regions'. -/
def Cls (r : Nat) (p : BitVec 64) : Prop :=
  (r = 0 ∧ InRange x.fb 216 p) ∨ (r = 2 ∧ InRange (gotAddr "memset") 8 p) ∨
    (r = 7 ∧ InRange x.cell0 scratchCellBytes p) ∨ (r ≠ 0 ∧ r ≠ 2 ∧ r ≠ 7 ∧ InRegions x.rs p)

end

end DCtx

end

public section

theorem lt_of_regions {c : Cut2} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (c.regions g)[r]? = some (b, n)) : r < c.rs.length := by
  rw [Cut.regions_get] at h
  by_contra hn
  rw [List.getElem?_eq_none (by omega)] at h
  cases h

/-- `a - 208 + 48 = a - 160`. -/
theorem fb48 (a : BitVec 64) : a - 208#64 + BitVec.ofInt 64 48 = a - BitVec.ofNat 64 160 := by
  rw [eq_sub_iff_add_eq, add_assoc, show BitVec.ofInt 64 48 + BitVec.ofNat 64 160 = 208#64 from rfl,
    sub_add_cancel]

/-- `SCRATCH`'s `tls_index`, as the code names it. -/
theorem tlsLbl_eq [Kraken.Labels] :
    (Kraken.label! (scratchLbl ++ "@TLSLD")).toBitVec = addrOf scratchTlsIndexLabel := by
  rw [show scratchLbl ++ "@TLSLD" = scratchTlsIndexLabel by decide]
  rfl

/-- **The frame's bytes in a cut's coordinates**: a range of region `0`, the frame. -/
theorem lim_bounds [Host] {k : Nat} {c : Cut2} (h0 : c.rs[0]? = some (17, 216)) {g : Nat → BitVec 64}
    {d : MachineData} {lo hi : Nat} {a : BitVec 64} (h : InLim (c.envAt k g d) [(0, lo, hi)] a) :
    (g 17).toNat + lo ≤ a.toNat ∧ a.toNat < (g 17).toNat + hi := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  have hb' : (c.regions g)[0]? = some (b, sz) := hb
  rw [Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  exact ⟨h1, h2⟩

namespace DCtx

variable {x : DCtx}

section
variable [Kraken.Labels]

theorem GhN.mono {m m' : Nat} {g : Nat → BitVec 64} (h : x.GhN m g) (hle : m' ≤ m) : x.GhN m' g :=
  fun r hr ↦ h r (by omega)

/-- One more base ghost set. -/
theorem GhN.succ {m : Nat} {g : Nat → BitVec 64} (h : x.GhN m g) {j : Nat} {v : BitVec 64} (he : g j = v)
    (hj : ghK[m]? = some j) (hv : x.ghV[m]? = some v) : x.GhN (m + 1) g := by
  intro r hr j' v' hj' hv'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
  · exact h r hr j' v' hj' hv'
  · rw [hj] at hj'
    rw [hv] at hv'
    cases hj'
    cases hv'
    exact he

theorem GhN.zero {g : Nat → BitVec 64} : x.GhN 0 g := fun r hr ↦ absurd hr (Nat.not_lt_zero r)

/-- **An edge that sets none of the first `m` base ghosts keeps them.** -/
theorem GhN.gOf {m : Nat} {g : Nat → BitVec 64} (h : x.GhN m g) {σ : List (Nat × Sym)}
    (hσ : (ghK.take m).all (fun j ↦ σ.lookup j == none) = true) {env : Env} (henv : env.vars = g) :
    x.GhN m (Cfg.gOf σ env) := by
  intro r hr j v hj hv
  have hmem : j ∈ ghK.take m := List.mem_iff_getElem?.mpr ⟨r, by rw [List.getElem?_take_of_lt hr]; exact hj⟩
  rw [gOf_none (by simpa using List.all_eq_true.mp hσ j hmem), henv]
  exact h r hr j v hj hv

/-- **All the base ghosts set**, and the cell's `Vec`: `Gh`. -/
theorem GhN.gh {g : Nat → BitVec 64} (h : x.GhN 17 g) (h41 : g 41 = x.cell0 + 8#64) : x.Gh g :=
  ⟨h 0 (by decide) _ _ rfl rfl, h 1 (by decide) _ _ rfl rfl, h 2 (by decide) _ _ rfl rfl,
    h 3 (by decide) _ _ rfl rfl, h 4 (by decide) _ _ rfl rfl, h 5 (by decide) _ _ rfl rfl,
    h 6 (by decide) _ _ rfl rfl, h 7 (by decide) _ _ rfl rfl, h41, h 8 (by decide) _ _ rfl rfl,
    h 9 (by decide) _ _ rfl rfl, h 10 (by decide) _ _ rfl rfl, h 11 (by decide) _ _ rfl rfl,
    h 12 (by decide) _ _ rfl rfl, h 13 (by decide) _ _ rfl rfl, h 14 (by decide) _ _ rfl rfl,
    h 15 (by decide) _ _ rfl rfl, h 16 (by decide) _ _ rfl rfl⟩

/-- **The regions of a cut whose base ghosts are set** are the job's. -/
theorem regions_gh {c : Cut2} {m : Nat} (hc : c.rs = rsH.take m) {g : Nat → BitVec 64} (hg : x.GhN m g)
    {r : Nat} {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) : x.rsJ[r]? = some (b, n) := by
  rw [Cut.regions_get, hc] at h
  by_cases hrm : r < m
  · rw [List.getElem?_take_of_lt hrm] at h
    have hq := hg r hrm
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
    all_goals simp only [rsH, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.getElem?_nil, Option.map_some, Option.map_none, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at h
    all_goals obtain ⟨rfl, rfl⟩ := h
    all_goals (rw [hq _ _ rfl rfl]; rfl)
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega)] at h
    cases h

/-- The regions of a cut whose base ghosts are set, as an equation. -/
theorem regions_eq {c : Cut2} {m : Nat} (hc : c.rs = rsH.take m) (hm : m ≤ 17) {g : Nat → BitVec 64}
    (hg : x.GhN m g) {r : Nat} (hr : r < m) : (c.regions g)[r]? = x.rsJ[r]? := by
  have hr17 : r < rsH.length := by rw [show rsH.length = 17 from rfl]; omega
  obtain ⟨⟨b, n⟩, hq⟩ : ∃ q : BitVec 64 × Nat, (c.regions g)[r]? = some q := by
    rw [Cut.regions_get, hc, List.getElem?_take_of_lt hr, List.getElem?_eq_getElem hr17]
    exact ⟨_, rfl⟩
  rw [hq, regions_gh hc hg hq]

/-- **The aliases of the regions set**, `aliasesH`'s of the first `m` regions, where `E` holds. -/
theorem aliases_gen [Host] {k : Nat} {c : Cut2} {m : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hr : ∀ r < m, (c.envAt k g d).regions[r]? = x.rsJ[r]?) (hg : x.GhN m g)
    (h41 : 8 ≤ m → g 41 = x.cell0 + 8#64) (hE : x.toDArgs.E d.dmem) : ∀ q ∈ aliasesH, q.2.1 < m →
      q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hb : ∀ r, r < m → ∀ b n, x.rsJ[r]? = some (b, n) → (c.envAt k g d).base r = b :=
    fun r hr' b n h ↦ Env.base_eq (env := c.envAt k g d) (n := n) (by rw [hr r hr', h])
  obtain ⟨⟨he, he0, he8, hc', -, -, -⟩, ⟨hcl, -⟩, -⟩ := hE
  have z : ∀ v : BitVec 64, v + BitVec.ofInt 64 0 = v := fun v ↦ BitVec.add_zero v
  have L : ∀ r o, r < m → ∀ b n v, x.rsJ[r]? = some (b, n) → UsizeAt d.dmem (b + BitVec.ofNat 64 o) v →
      (Sym.load r o 8).eval (c.envAt k g d) = BitVec.ofNat 64 v := fun r o hr' b n _ hb' hu ↦
    load_usize (by rw [hb r hr' b n hb']; exact hu)
  have C : ∀ o v, (o, v) ∈ [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat), (24, x.ntt.toNat),
      (32, x.a4.toNat), (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
      (72, x.a9.toNat)] → 6 < m → (Sym.load 6 o 8).eval (c.envAt k g d) = BitVec.ofNat 64 v :=
    fun o v hm h6 ↦ L 6 o h6 _ _ v rfl (hcl (o, v) hm)
  intro q hq hm
  simp only [aliasesH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at hm
  · show g 20 = _; rw [hb 3 hm _ _ rfl, z]; exact hg 3 hm _ _ rfl rfl
  · show g 21 = _; rw [hb 4 hm _ _ rfl, z]; exact hg 4 hm _ _ rfl rfl
  · show g 22 = _; rw [hb 5 hm _ _ rfl, z]; exact hg 5 hm _ _ rfl rfl
  · show g 23 = _; rw [hb 6 hm _ _ rfl, z]; exact hg 6 hm _ _ rfl rfl
  · show g 24 = _; rw [hb 7 hm _ _ rfl, z]; exact hg 7 hm _ _ rfl rfl
  · show g 41 = _; rw [hb 7 hm _ _ rfl, h41 (by omega)]; rfl
  · show g 25 = _; rw [hb 8 hm _ _ rfl, z]; exact hg 8 hm _ _ rfl rfl
  · show g 26 = _; rw [hb 9 hm _ _ rfl, z]; exact hg 9 hm _ _ rfl rfl
  · show g 27 = _; rw [hb 10 hm _ _ rfl, z]; exact hg 10 hm _ _ rfl rfl
  · show g 29 = _; rw [hb 11 hm _ _ rfl, z]; exact hg 11 hm _ _ rfl rfl
  · show g 30 = _; rw [hb 12 hm _ _ rfl, z]; exact hg 12 hm _ _ rfl rfl
  · show g 31 = _; rw [hb 13 hm _ _ rfl, z]; exact hg 13 hm _ _ rfl rfl
  · show g 32 = _; rw [hb 14 hm _ _ rfl, z]; exact hg 14 hm _ _ rfl rfl
  · show g 33 = _; rw [hb 15 hm _ _ rfl, z]; exact hg 15 hm _ _ rfl rfl
  · show g 34 = _; rw [hb 16 hm _ _ rfl, z]; exact hg 16 hm _ _ rfl rfl
  · rw [L 1 0 (by omega) _ _ _ rfl (by rw [add_ofNat_zero]; exact he), ofNat_toNat', hb 3 hm _ _ rfl, z]
  · rw [L 3 0 (by omega) _ _ _ rfl (by rw [add_ofNat_zero]; exact he0), ofNat_toNat', hb 4 hm _ _ rfl, z]
  · rw [L 3 8 (by omega) _ _ _ rfl he8, ofNat_toNat', hb 5 hm _ _ rfl, z]
  · rw [L 4 0 (by omega) _ _ _ rfl (by rw [add_ofNat_zero]; exact hc'), ofNat_toNat', hb 6 hm _ _ rfl, z]
  · rw [C 0 x.a0.toNat (by simp) (by omega), ofNat_toNat', hb 8 hm _ _ rfl, z]
  · rw [C 8 x.a1.toNat (by simp) (by omega), ofNat_toNat', hb 9 hm _ _ rfl, BitVec.add_assoc,
      show 80#64 + BitVec.ofInt 64 (-80) = 0#64 from rfl, BitVec.add_zero]
  · rw [C 16 x.a2.toNat (by simp) (by omega), ofNat_toNat', hb 10 hm _ _ rfl, z]
  · rw [C 32 x.a4.toNat (by simp) (by omega), ofNat_toNat', hb 11 hm _ _ rfl, z]
  · rw [C 40 x.a5.toNat (by simp) (by omega), ofNat_toNat', hb 12 hm _ _ rfl, z]
  · rw [C 48 x.a6.toNat (by simp) (by omega), ofNat_toNat', hb 13 hm _ _ rfl, z]
  · rw [C 56 x.a7.toNat (by simp) (by omega), ofNat_toNat', hb 14 hm _ _ rfl, z]
  · rw [C 64 x.a8.toNat (by simp) (by omega), ofNat_toNat', hb 15 hm _ _ rfl, z]
  · rw [C 72 x.a9.toNat (by simp) (by omega), ofNat_toNat', hb 16 hm _ _ rfl, z]

end

section
variable [Host] (hx : x.Ok)
include hx

/-- **A byte of a region of `rsJ`**: the regions' sizes, their bytes' kinds. -/
theorem Ok.rsJ_cls {r : Nat} {b : BitVec 64} {n : Nat} (h : x.rsJ[r]? = some (b, n)) :
    0 < n ∧ NoWrap b n ∧ ∀ i < n, x.Cls r (b + BitVec.ofNat 64 i) := by
  have R : ∀ {a : BitVec 64} {k n' : Nat}, (a, k) ∈ x.rs → 0 < n' → n' ≤ k → r ≠ 0 → r ≠ 2 → r ≠ 7 →
      0 < n' ∧ NoWrap a n' ∧ ∀ i < n', x.Cls r (a + BitVec.ofNat 64 i) := fun hm hn hk h0 h2 h7 ↦
    ⟨hn, (Nat.add_le_add_left hk _).trans (hx.nw _ (List.mem_append_left _ hm)),
      fun i hi ↦ .inr (.inr (.inr ⟨h0, h2, h7, _, hm, inRange_add' (Nat.lt_of_lt_of_le hi hk)⟩))⟩
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals simp only [rsJ, List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
    Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · refine ⟨by decide, ?_, fun i hi ↦ .inl ⟨rfl, inRange_add' hi⟩⟩
    have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
    unfold NoWrap
    omega
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact ⟨by decide, (hx.got.1 _ memset_mem).2.1, fun i hi ↦ .inr (.inl ⟨rfl, inRange_add' hi⟩)⟩
  · exact R (k := 16) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 24) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 80) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact ⟨by decide, hx.cell_nw, fun i hi ↦ .inr (.inr (.inl ⟨rfl, inRange_add' hi⟩))⟩
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 1) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) le_rfl (by decide) (by decide) (by decide)
  · exact R (k := 8) (by simp [DArgs.rs]) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem Ok.fc {p : BitVec 64} (h1 : InRange x.fb 216 p) (h2 : InRange x.cell0 scratchCellBytes p) : False :=
  (hx.offRt p (.inr (hx.frame_stack h1))).2.2 0 hx.T_pos (.inl h2)

theorem Ok.fg {p : BitVec 64} (h1 : InRange x.fb 216 p) (h2 : InRange (gotAddr "memset") 8 p) : False := by
  obtain ⟨e, hl⟩ := inRange_base h2
  exact hx.stack_got (hx.frame_stack h1) memset_mem hl e

theorem Ok.frs {p : BitVec 64} (h1 : InRange x.fb 216 p) (h2 : InRegions x.rs p) : False :=
  hx.rs_stack h2 (hx.frame_stack h1)

theorem Ok.cg {p : BitVec 64} (h1 : InRange x.cell0 scratchCellBytes p) (h2 : InRange (gotAddr "memset") 8 p) :
    False := by
  obtain ⟨e, hl⟩ := inRange_base h2
  exact ((hx.tls 0 hx.T_pos).2.2.2 p h1).2.1 "memset" memset_mem _ hl (by rw [e]; exact inRange_one.mpr rfl)

theorem Ok.cr {p : BitVec 64} (h1 : InRange x.cell0 scratchCellBytes p) (h2 : InRegions x.rs p) : False :=
  (hx.offRt p (.inl (.inl (let ⟨r, hr, hin⟩ := h2; ⟨r, List.mem_append_left _ hr, hin⟩)))).2.2 0 hx.T_pos
    (.inl h1)

omit hx in
theorem cls_own {r : Nat} {p : BitVec 64} (h : x.Cls r p) : x.Own p := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

theorem Ok.cls_mapped {r : Nat} {p : BitVec 64} (h : x.Cls r p) : (x.m0.dmem.get? p).isSome := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, -, -, h⟩
  · exact (hx.stack_safe (hx.frame_stack h)).2.2.1
  · obtain ⟨e, hl⟩ := inRange_base h
    rw [← e]
    exact (hx.got.1 _ memset_mem).1.1 _ hl
  · exact (hx.cell_safe hx.T_pos h).2.2.1
  · exact (hx.jb_safe (let ⟨r, hr, hin⟩ := h; ⟨r, List.mem_append_left _ hr, hin⟩)).2.2.1

theorem Ok.cls_apart {r r2 : Nat} {p : BitVec 64} (h1 : x.Cls r p) (h2 : x.Cls r2 p) (hne : r ≠ r2)
    (h07 : r = 0 ∨ r = 7 ∨ r2 = 0 ∨ r2 = 7) : False := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨a0, a2, a7, h1⟩ <;>
    rcases h2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨b0, b2, b7, h2⟩
  · exact hne rfl
  · exact hx.fg h1 h2
  · exact hx.fc h1 h2
  · exact hx.frs h1 h2
  · exact hx.fg h2 h1
  · exact hne rfl
  · exact hx.cg h2 h1
  · omega
  · exact hx.fc h2 h1
  · exact hx.cg h1 h2
  · exact hne rfl
  · exact hx.cr h1 h2
  · exact hx.frs h2 h1
  · omega
  · exact hx.cr h2 h1
  · omega

/-- **The new regions of a cut whose regions are the job's** (`rsJ`'s) are fresh: written only the frame and
the cell, no region born. -/
theorem Ok.freshJ {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {p : Nat} (hk : Kept x.m0.dmem d.dmem)
    (hB : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → x.rsJ[r]? = some (b, n))
    (hro : (List.range B.rs.length).all (fun r ↦ B.ro.contains r || r == 0 || r == 7) = true)
    (hborn : B.born = []) : Fresh2 x.m0 d x.Out B g' p := by
  have ro07 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → r ∉ B.ro → r = 0 ∨ r = 7 := fun r b n h hn ↦ by
    have := List.all_eq_true.mp hro r (List.mem_range.mpr (lt_of_regions h))
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (h1 | h1) | h1
    · exact absurd h1 hn
    · exact .inl h1
    · exact .inr h1
  intro r _ b n hb
  obtain ⟨hn, hnw, hc⟩ := hx.rsJ_cls (hB r b n hb)
  refine ⟨fun i hi ↦ hk _ (hx.cls_mapped (hc i hi)), hnw, fun r2 b2 n2 hne hb2 hro' ↦ ?_,
    fun _ i hi ho ↦ ho (cls_own (hc i hi)), fun h ↦ by rw [hborn] at h; cases h⟩
  obtain ⟨hn2, -, hc2⟩ := hx.rsJ_cls (hB r2 b2 n2 hb2)
  have h07 : r = 0 ∨ r = 7 ∨ r2 = 0 ∨ r2 = 7 := by
    rcases hro' with h | h
    · rcases ro07 r b n hb h with h | h <;> omega
    · rcases ro07 r2 b2 n2 hb2 h with h | h <;> omega
  exact apart_of_ne hn hn2 fun i hi j hj e ↦
    hx.cls_apart (hc i hi) (by rw [e]; exact hc2 j hj) (fun h ↦ hne h.symm) h07

/-- **The frame's bytes in a cut's coordinates**, ranges of region `0`. -/
theorem Ok.lim_frame {k : Nat} {c : Cut2} (h0 : c.rs[0]? = some (17, 216)) {g : Nat → BitVec 64}
    (hg : g 17 = x.fb) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 216) {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) :
    InRange x.fb 216 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hl q hq
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [hq0, Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  rw [hg] at h1 h2
  have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- **The frame's bytes below the return address in a cut's coordinates**, ranges of region `0` up to `208`: the
claim's stack. -/
theorem Ok.lim_scratch {k : Nat} {c : Cut2} (h0 : c.rs[0]? = some (17, 216)) {g : Nat → BitVec 64}
    (hg : g 17 = x.fb) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 208) {a : BitVec 64} (h : InLim (c.envAt k g d) lim a) :
    scratch x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := hl q hq
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rw [hq0, Cut.regions_get, h0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, -⟩ := hb'
  rw [hg] at h1 h2
  have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr
  rw [hx.scratch_iff]
  omega

/-- **A byte of the claim's stack off the frame** is outer memory. -/
theorem Ok.stack_out {p : BitVec 64} (hs : scratchRet x.m0 x.S p) (hf : ¬ InRange x.fb 216 p) : x.Out p := by
  rintro (h | h | h | h)
  · exact hf h
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.stack_got hs memset_mem hl e
  · exact (hx.offRt p (.inr hs)).2.2 0 hx.T_pos (.inl h)
  · exact hx.rs_stack h hs

/-- **The runtime's memory along the claim** is outer memory. -/
theorem Ok.own_out {L : Nat → BitVec 64 × Nat} {G : BitVec 64 → Prop} {σ : RtState} {m E : DataMem}
    (acc : Acc x.rt x.Stk x.σ0 x.T x.lines L x.m0 x.j x.Jx x.H G σ m E) {p : BitVec 64} (ho : σ.own p) :
    x.Out p := by
  rintro (h | h | h | h)
  · exact acc.safe_not_own (hx.stack_safe (hx.frame_stack h)) ho
  · obtain ⟨e, hl⟩ := inRange_base h
    exact (acc.rtAt.2.2.1 _ memset_mem).2.2 _ hl (by rw [e]; exact ho)
  · exact acc.safe_not_own (hx.cell_safe hx.T_pos h) ho
  · exact acc.safe_not_own (hx.jb_safe (let ⟨r, hr, hin⟩ := h; ⟨r, List.mem_append_left _ hr, hin⟩)) ho

/-- **A callee's stack** from RSP `n` bytes below the entry's: inside the claim's, below RSP. -/
theorem Ok.callee_stk {d : MachineData} {n Sc : Nat} (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 n)
    (hn : Sc + n ≤ x.S) {p : BitVec 64} (hp : scratch d Sc p) :
    scratch x.m0 x.S p ∧ (rspOf x.m0).toNat - n - Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - n := by
  have hS := hx.S_le
  have hr := hx.rsp_lt
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - n := by
    rw [hrsp, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf x.m0).toNat - n - Sc := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e1]
  unfold scratch at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2] at hp
  exact ⟨hx.scratch_iff.mpr ⟨by omega, by omega⟩, hp.1, by omega⟩

/-- `SCRATCH`'s cell: the dispatcher's block of thread-local storage plus `@DTPOFF`. -/
theorem Ok.cell_eq : x.tbs 0 + (Kraken.label! (scratchLbl ++ "@DTPOFF")).toBitVec = x.cell0 := by
  rw [show scratchLbl ++ "@DTPOFF" = scratchDtpoffLabel by decide]
  show x.tbs 0 + addrOf scratchDtpoffLabel = x.tbs 0 + BitVec.ofNat 64 x.off
  rw [show BitVec.ofNat 64 x.off = addrOf scratchDtpoffLabel from hx.dtp]

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
