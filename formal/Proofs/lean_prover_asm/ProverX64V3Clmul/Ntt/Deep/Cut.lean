module

public import ProverX64V3Clmul.Ntt.Deep.Frame
public import ProverX64V3Clmul.Ntt.HandOver.Env

/-!
# `DeepPass::in_place`'s closure: the cuts' regions and aliases

`Gh x g`: the ghosts of the regions from the head on, the job's addresses (`DArgs`). An edge whose `σ` sets none
of them keeps them (`Gh.gOf`). At a cut whose first `17` regions are `rsH`'s, those regions are the job's
(`regions_rsH`), their bytes are the claim's own (`rsH_own`) and the walks' `aliasesH` hold where the job's
regions hold their entry words (`aliasesH_ok`); along the cuts they do (`At2.rs_same`): the cuts' frame keeps the
claim's own bytes outside the frame and the cell.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' load_usize add_ofNat_zero ofNat_toNat')

@[expose] public section

namespace DCtx

variable (x : DCtx)

/-- **The regions' ghosts from the head on**, the job's addresses. -/
def Gh [Kraken.Labels] (g : Nat → BitVec 64) : Prop :=
  g 17 = x.fb ∧ g 5 = x.env ∧ g 18 = gotAddr "memset" ∧ g 20 = x.e ∧ g 21 = x.clp ∧ g 22 = x.view ∧
    g 23 = x.cl ∧ g 24 = x.cell0 ∧ g 41 = x.cell0 + 8#64 ∧ g 25 = x.a0 ∧ g 26 = x.a1 + 80#64 ∧ g 27 = x.a2 ∧
    g 29 = x.a4 ∧ g 30 = x.a5 ∧ g 31 = x.a6 ∧ g 32 = x.a7 ∧ g 33 = x.a8 ∧ g 34 = x.a9

/-- The ghosts `Gh` reads. -/
def ghKeys : List Nat := [17, 5, 18, 20, 21, 22, 23, 24, 41, 25, 26, 27, 29, 30, 31, 32, 33, 34]

/-- The job's regions as `rsH` places them. -/
def rsJ [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(x.fb, 216), (x.env, 8), (gotAddr "memset", 8), (x.e, 16), (x.clp, 8), (x.view, 24), (x.cl, 80),
    (x.cell0, 40), (x.a0, 8), (x.a1 + 80#64, 1), (x.a2, 8), (x.a4, 8), (x.a5, 8), (x.a6, 8), (x.a7, 8),
    (x.a8, 8), (x.a9, 1)]

end DCtx

end

public section

namespace DCtx

variable {x : DCtx}

theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- **An edge that sets none of `Gh`'s ghosts keeps them.** -/
theorem Gh.gOf [Kraken.Labels] {g : Nat → BitVec 64} (h : x.Gh g) {σ : List (Nat × Sym)}
    (hσ : ghKeys.all (fun i ↦ σ.lookup i == none) = true) {env : Env} (henv : env.vars = g) :
    x.Gh (Cfg.gOf σ env) := by
  have e : ∀ i ∈ ghKeys, Cfg.gOf σ env i = g i := fun i hi ↦ by
    rw [gOf_none (by simpa using List.all_eq_true.mp hσ i hi), henv]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [e _ (by decide)]; assumption)

/-- **The regions of a cut from the head on** are the job's. -/
theorem regions_rsH [Kraken.Labels] {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (h : x.Gh g)
    {r : Nat} (hr : r < 17) : (c.regions g)[r]? = x.rsJ[r]? := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc]
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r
  all_goals first
    | omega
    | simp [rsH, rs0, rsJ, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h12, h13, h14, h15, h16, h17, h18]

section
variable [Host] {k : Nat}

/-- A byte of the frame's first `208` or the cell's `40` bytes at a cut from the head on. -/
theorem inLim_dirty {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (h : x.Gh g) {d : MachineData}
    {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, (q.1 = 0 ∧ q.2.2 ≤ 216) ∨ (q.1 = 7 ∧ q.2.2 ≤ 40)) {a : BitVec 64}
    (ha : InLim (c.envAt k g d) l a) :
    (x.fb.toNat ≤ a.toNat ∧ a.toNat < x.fb.toNat + 216) ∨ (x.cell0.toNat ≤ a.toNat ∧ a.toNat < x.cell0.toNat + 40) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rcases hl q hq with ⟨e, hlt⟩ | ⟨e, hlt⟩
  · rw [e, regions_rsH hc h (by decide)] at hb'
    simp only [rsJ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    exact .inl ⟨by omega, by omega⟩
  · rw [e, regions_rsH hc h (by decide)] at hb'
    simp only [rsJ, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, -⟩ := hb'
    exact .inr ⟨by omega, by omega⟩

variable (hx : x.Ok)
include hx

theorem Ok.cell_nw : x.cell0.toNat + 40 ≤ 2 ^ 64 := (hx.tls 0 hx.T_pos).1.2.2.2.2.2.2.2.2.2

/-- **The job's regions keep their bytes along the cuts**, whose dirty ranges are the frame's and the cell's. -/
theorem At2.rs_same {c : Cut2} (hc : c.rs.take 17 = rsH)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ 216) ∨ (q.1 = 7 ∧ q.2.2 ≤ 40)) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c P g st) (h : x.Gh g)
    {p : BitVec 64} (hp : InRegions x.rs p) : st.data.dmem.get? p = x.m0.dmem.get? p := by
  have hjb : x.Jb p := .inl (let ⟨r, hr, hin⟩ := hp; ⟨r, List.mem_append_left _ hr, hin⟩)
  refine hA.frame p fun hw ↦ ?_
  rcases hw with hw | hw | hw | hw
  · have hf := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sr; have := hx.cell_nw
    rcases inLim_dirty hc h hd hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hx.rs_stack hp (hx.frame_stack (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; exact ⟨h1, h2⟩))
    · exact (hx.offRt p (.inl hjb)).2.2 0 hx.T_pos (.inl (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by exact hx.cell_nw)]
        unfold scratchCellBytes; exact ⟨h1, h2⟩))
  · exact hw
  · exact hw (.inr (.inr (.inr hp)))
  · exact ProverX64V3Clmul.Ntt.HandOver.some_none (hx.jb_safe
      (let ⟨r, hr, hin⟩ := hp; ⟨r, List.mem_append_left _ hr, hin⟩)).2.2.1 hw

omit hx [Host] in
/-- A region's base, as an alias at offset `0` states it. -/
theorem base_at {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) :
    b = env.base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

omit hx in
/-- **The aliases of the head's regions** at a cut from the head on, where the job's regions hold their words. -/
theorem aliasesH_ok {c : Cut2} (hc : c.rs.take 17 = rsH) {g : Nat → BitVec 64} (h : x.Gh g) {d : MachineData}
    (hE : x.toDArgs.E d.dmem) : ∀ q ∈ aliasesH,
      q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hr : ∀ r, r < 17 → (c.envAt k g d).regions[r]? = x.rsJ[r]? := fun r hr' ↦ regions_rsH hc h hr'
  have hb : ∀ r (hr' : r < 17), (c.envAt k g d).base r = (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr' ↦
    Env.base_eq (n := (x.rsJ[r]'(by simp [rsJ]; omega)).2) (by rw [hr r hr', List.getElem?_eq_getElem])
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  obtain ⟨⟨he, he0, he8, hc', hv0, hv8, hv16⟩, ⟨hcl, ha0, ha1, ha2, ha4, ha5, ha6, ha7, ha8, ha9, hsv⟩, -⟩ := hE
  have z : ∀ v : BitVec 64, v + BitVec.ofInt 64 0 = v := fun v ↦ BitVec.add_zero v
  have L : ∀ r o (hr' : r < 17) (n : Nat), UsizeAt d.dmem ((x.rsJ[r]'(by simp [rsJ]; omega)).1 + BitVec.ofNat 64 o) n →
      (Sym.load r o 8).eval (c.envAt k g d) = BitVec.ofNat 64 n := fun r o hr' _ hu ↦
    load_usize (by rw [hb r hr']; exact hu)
  have C : ∀ o v, (o, v) ∈ [(0, x.a0.toNat), (8, x.a1.toNat), (16, x.a2.toNat), (24, x.ntt.toNat),
      (32, x.a4.toNat), (40, x.a5.toNat), (48, x.a6.toNat), (56, x.a7.toNat), (64, x.a8.toNat),
      (72, x.a9.toNat)] → (Sym.load 6 o 8).eval (c.envAt k g d) = BitVec.ofNat 64 v := fun o v hm ↦
    L 6 o (by decide) _ (hcl (o, v) hm)
  intro q hq
  simp only [aliasesH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show g 20 = _; rw [hb 3 (by decide), z, h4]; rfl
  · show g 21 = _; rw [hb 4 (by decide), z, h5]; rfl
  · show g 22 = _; rw [hb 5 (by decide), z, h6]; rfl
  · show g 23 = _; rw [hb 6 (by decide), z, h7]; rfl
  · show g 24 = _; rw [hb 7 (by decide), z, h8]; rfl
  · show g 41 = _; rw [hb 7 (by decide), h9]; rfl
  · show g 25 = _; rw [hb 8 (by decide), z, h10]; rfl
  · show g 26 = _; rw [hb 9 (by decide), z, h11]; rfl
  · show g 27 = _; rw [hb 10 (by decide), z, h12]; rfl
  · show g 29 = _; rw [hb 11 (by decide), z, h13]; rfl
  · show g 30 = _; rw [hb 12 (by decide), z, h14]; rfl
  · show g 31 = _; rw [hb 13 (by decide), z, h15]; rfl
  · show g 32 = _; rw [hb 14 (by decide), z, h16]; rfl
  · show g 33 = _; rw [hb 15 (by decide), z, h17]; rfl
  · show g 34 = _; rw [hb 16 (by decide), z, h18]; rfl
  · rw [L 1 0 (by decide) _ (by rw [add_ofNat_zero]; exact he), ofNat_toNat', hb 3 (by decide), z]; rfl
  · rw [L 3 0 (by decide) _ (by rw [add_ofNat_zero]; exact he0), ofNat_toNat', hb 4 (by decide), z]; rfl
  · rw [L 3 8 (by decide) _ he8, ofNat_toNat', hb 5 (by decide), z]; rfl
  · rw [L 4 0 (by decide) _ (by rw [add_ofNat_zero]; exact hc'), ofNat_toNat', hb 6 (by decide), z]; rfl
  · rw [C 0 x.a0.toNat (by simp), ofNat_toNat', hb 8 (by decide), z]; rfl
  · rw [C 8 x.a1.toNat (by simp), ofNat_toNat', hb 9 (by decide)]
    show x.a1 = x.a1 + 80#64 + BitVec.ofInt 64 (-80)
    rw [BitVec.add_assoc, show 80#64 + BitVec.ofInt 64 (-80) = 0#64 from rfl, BitVec.add_zero]
  · rw [C 16 x.a2.toNat (by simp), ofNat_toNat', hb 10 (by decide), z]; rfl
  · rw [C 32 x.a4.toNat (by simp), ofNat_toNat', hb 11 (by decide), z]; rfl
  · rw [C 40 x.a5.toNat (by simp), ofNat_toNat', hb 12 (by decide), z]; rfl
  · rw [C 48 x.a6.toNat (by simp), ofNat_toNat', hb 13 (by decide), z]; rfl
  · rw [C 56 x.a7.toNat (by simp), ofNat_toNat', hb 14 (by decide), z]; rfl
  · rw [C 64 x.a8.toNat (by simp), ofNat_toNat', hb 15 (by decide), z]; rfl
  · rw [C 72 x.a9.toNat (by simp), ofNat_toNat', hb 16 (by decide), z]; rfl

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
