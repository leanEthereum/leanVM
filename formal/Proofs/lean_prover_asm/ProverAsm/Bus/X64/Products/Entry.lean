module

public import ProverAsm.Bus.X64.Products.Facts
public import ProverAsm.Bus.X64.Products.E.Cuts
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Bus.X64.Coarsen.Exit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: the entry

The entry cut from `ProductsPre` (`entry_at`), and its walk through the prologue to the realignment
(`entry_step`): the local area, new at the edge, its base the realigned RSP.
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.ProductsInto (and_neg64 bsub)
open ProverAsm.Bus.X64.Coarsen (load_usize)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jumpTargets cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tlsIndex dtpoff : BitVec 64}
  {sc : Scratches} {a : ProductsArgs} {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop}

/-- The entry's label regions: the GOT slots, then the constants. -/
abbrev elabs : List (Label × Nat) := gotLabs gots ++ consts

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 elabs

theorem g0_4 : g0 m0 4 = reg m0 .rsi := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rsi

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The entry's regions: the frame, the `Leaves`, the label regions at their labels. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 :: elabs.map fun q => (addrOf q.1, q.2) := by
  show (entry.rs).map (fun p => (g0 m0 p.1, p.2)) = _
  have hrs : entry.rs = (17, 56) :: (4, 288) :: elabs.mapIdx fun j q => (18 + j, q.2) := rfl
  rw [hrs, List.map_cons, List.map_cons, g0_17, g0_4]
  congr 2

theorem g0_got {j : Nat} (hj : j < 6) : g0 m0 (18 + j) = gotAddr (gots.getD j "") := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [gotLabs, gots]; omega⟩]
  interval_cases j <;> rfl

omit [Host] in
/-- The entry's label region `6 + j` is constant `j`. -/
theorem elabs_const {j : Nat} (hj : j < consts.length) :
    elabs[6 + j]'(by simp [gotLabs, gots]; omega) = consts[j] := by
  simp only [elabs, List.getElem_append_right (show (gotLabs gots).length ≤ 6 + j by simp [gotLabs, gots])]
  congr 1
  simp [gotLabs, gots]

/-- The base of the entry's region `8 + j`: constant `j`'s label. -/
theorem entry_const_base {d : MachineData} {j : Nat} (hj : j < consts.length) :
    (entry.envAt k (g0 m0) d).base (8 + j) = addrOf consts[j].1 := by
  show (((entry.envAt k (g0 m0) d).regions[8 + j]?).map (·.1)).getD 0 = _
  rw [entry_regions, show 8 + j = (6 + j) + 2 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
    List.getElem?_map, List.getElem?_eq_getElem (by simp [gotLabs, gots]; omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [elabs_const hj]

theorem g0_const {j : Nat} (hj : j < consts.length) : g0 m0 (24 + j) = addrOf consts[j].1 := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [gotLabs, gots]; omega⟩]
  simp only [show 24 + j - 18 = 6 + j by omega]
  rw [elabs_const hj]
  rfl

/-- **The entry's environment is well formed**: each region does not wrap and is data memory; the
frame and the `Leaves`, the only writable ones, are apart from every other. -/
theorem entry_wf (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  obtain ⟨hg, -⟩ := got_facts hpre
  obtain ⟨⟨hlnw, hlap⟩, -, -⟩ := leaves_region hpre
  unfold Apart at hlap
  unfold NoWrap at hlnw
  rw [rsp_sub_toNat hs le_rfl] at hlap
  have hc := consts_ok hpre
  /- each label region: not wrapping, data memory, apart from the frame and the `Leaves` -/
  have tail : ∀ x ∈ elabs.map fun q => (addrOf q.1, q.2), NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 ∧
      Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 48) 56 ∧ Apart x.1 x.2 (reg m0 .rsi) 288 := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
      obtain ⟨-, hnw, hap, -⟩ := hg.1 l hl
      refine ⟨hnw, hg.mapped hl, ?_, (hg.1 l hl).2.2.2 (leavesR m0) (by simp)⟩
      unfold Apart at hap ⊢
      unfold NoWrap at hnw
      rw [rsp_sub_toNat hs le_rfl] at hap
      simp only [gotAddr, addrOf] at *
      rw [h48]
      omega
    · obtain ⟨hnw, hm, hst, hlv, -, -⟩ := hc q hq
      refine ⟨hnw, hm, ?_, hlv⟩
      unfold Apart at hst ⊢
      unfold NoWrap at hnw
      rw [rsp_sub_toNat hs le_rfl] at hst
      dsimp only
      rw [h48]
      omega
  have hfnw : (rspOf m0 - BitVec.ofNat 64 48).toNat + 56 ≤ 2 ^ 64 := by rw [h48]; omega
  have hfl : (rspOf m0 - BitVec.ofNat 64 48).toNat + 56 ≤ (reg m0 .rsi).toNat ∨
      (reg m0 .rsi).toNat + 288 ≤ (rspOf m0 - BitVec.ofNat 64 48).toNat := by rw [h48]; omega
  have hall : ∀ x ∈ (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 :: elabs.map fun q => (addrOf q.1, q.2),
      x.1.toNat + x.2 ≤ 2 ^ 64 ∧ Mapped m0.dmem x.1 x.2 := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨hfnw, stack_mapped hs (by rw [h48]; omega) (by rw [h48]; omega)⟩
    · exact ⟨hlnw, leaves_mapped hpre⟩
    · exact ⟨(tail x hx).1, (tail x hx).2.1⟩
  have hro : (entry.envAt k (g0 m0) m0).roRegions = (List.range 20).map (2 + ·) := by
    show gotRo 1 6 ++ constRo 8 = _
    decide
  refine ⟨fun r b n h => ?_, fun r b n h => ?_, fun r r' b b' n n' hr hne h h' => ?_⟩
  · rw [entry_regions] at h
    exact (hall _ (List.mem_of_getElem? h)).1
  · rw [entry_regions] at h
    exact (hall _ (List.mem_of_getElem? h)).2
  · rw [entry_regions] at h h'
    match r, r', h, h' with
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 0, 1, h, h' =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact hfl
    | 1, 0, h, h' =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h h'
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨rfl, rfl⟩ := h'
      exact hfl.symm
    | 0, r' + 2, h, h' =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h h'
      obtain ⟨rfl, rfl⟩ := h
      have := (tail _ (List.mem_of_getElem? h')).2.2.1
      unfold Apart at this
      exact this.symm
    | 1, r' + 2, h, h' =>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at h h'
      obtain ⟨rfl, rfl⟩ := h
      have := (tail _ (List.mem_of_getElem? h')).2.2.2
      unfold Apart at this
      exact this.symm
    | r + 2, _, h, _ =>
      exfalso
      simp only [List.getElem?_cons_succ] at h
      have hl : r < 20 := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simpa [gotLabs, gots, consts_length] using this
      exact hr (by rw [hro]; exact List.mem_map.mpr ⟨r, List.mem_range.mpr hl, by omega⟩)

/-- **At the entry.** -/
theorem entry_at (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out σ0 S m0 T sc a) H entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  have hcb : ∀ j (h : j < consts.length), (entry.envAt k (g0 m0) m0).base (8 + j) = addrOf consts[j].1 :=
    fun j hj => entry_const_base hj
  refine At2.entry2b (entry_wf hpre hS) (fun w hw i hi => ?_)
    (fun r b n hr i hi => ?_) (constAl_ok hcb fun c hc => (consts_ok hpre c hc).align) (pre_df hpre)
  · rcases List.mem_append.mp hw with hw | hw
    · simp only [gotWords, List.mem_mapIdx] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      have hj' : j < elabs.length := by simp [gotLabs]; omega
      have hb : (entry.envAt k (g0 m0) m0).base (1 + [(4, 288)].length + j) = _ := entry_label_base (fsz := 48) (rest := [(4, 288)]) (labs := elabs)
        (lw := gotWords 1 gots ++ constW 8) (ret := 0) (ro := gotRo 1 6 ++ constRo 8) (bd := constAl 8)
        (m0 := m0) (k := k) hj'
      show m0.dmem.get? ((entry.envAt k (g0 m0) m0).base (1 + [(4, 288)].length + j) +
        BitVec.ofNat 64 (0 + i)) = _
      rw [hb]
      simp only [Nat.zero_add, elabs, gotLabs]
      simp only [List.getElem_append_left (show j < (List.map (fun l => (gotLabel l, 8)) gots).length by
        simpa using hj), List.getElem_map]
      exact (got_facts hpre).1.byte (List.getElem_mem hj) (by simpa using hi)
    · exact constW_ok hcb (fun t ht => ((hpre.2.2.2.2.2.2.2.2.2.1.1 t ht).1)) w hw i hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    have hx := List.mem_of_getElem? hr'
    simp only [List.mem_cons, List.mem_map, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨q, hq, rfl, rfl⟩
    · exact (frame_ok hpre hS (by rw [toNat_add_ofNat _ _ (by rw [h48]; have := hs.2.1; omega), h48]; omega)
        (by rw [toNat_add_ofNat _ _ (by rw [h48]; have := hs.2.1; omega), h48]; omega)).2
    · exact leaves_not_out hpre hS hi
    · rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq
        exact got_not_out hpre hS hl hi
      · exact const_not_out hpre hS hq hi

/-- The realigned RSP is a local area's base. -/
theorem locOk_realign (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S) :
    LocOk m0 (((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3072) := by
  have hs := pre_stack hpre
  have := hs.1
  have h48 := rsp_sub_toNat hs (n := 48) (by omega)
  have ha := and_neg64 (rspOf m0 - BitVec.ofNat 64 48)
  rw [h48] at ha
  unfold LocOk
  rw [toNat_sub_ofNat (by rw [ha]; omega), ha]
  omega

/-- The realigned RSP. -/
def rspF : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551552)) (.lit 3072)

/-- The edge to `f`: the local area's base and the return slot's; the constants' ghosts (400 on);
the `ones`' lengths, the values' length and the `ones`' addresses, loaded from the `Leaves`
(420 to 426). -/
def σF : List (Nat × Sym) :=
  [(24, rspF), (25, .bin .sub .W64 rspF (.lit 8))] ++
    (List.range 14).map (fun j => (400 + j, .var (24 + j))) ++
    [(420, E.onesLen 0), (421, E.onesLen 1), (422, E.onesLen 2), (423, E.valsLen),
      (424, E.onesPtr 0), (425, E.onesPtr 1), (426, E.onesPtr 2)]

omit [Host] in
theorem f_ro : f.ro = [1, 2, 3, 4, 5, 6, 7] ++ (List.range 14).map (10 + ·) := by
  show roRs ++ constRo 10 = _
  unfold constRo
  rw [consts_length]
  rfl

omit [Host] in
theorem f_rs_length : f.toCut.rs.length = 24 := by
  show (baseRs ++ constRs).length = 24
  simp [constRs, consts_length, baseRs]

/-- **From the entry to the realignment.** -/
theorem entry_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) f (PF rt σ0 m0 a) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (H := Hp S σ0 T pool wp sc a m0) hpre (by omega)
  have hs := pre_stack hpre
  have hS0 := hs.1
  have hS1 := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let env := entry.envAt k (g0 m0) m0
  have hl : rspF.eval env = ((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551552) -
      BitVec.ofNat 64 3072 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551552)) (BitVec.ofNat 64 3072) = _
    rw [bsub, show env.base 0 = rspOf m0 - BitVec.ofNat 64 48 by
      show ((env.regions[0]?).map (·.1)).getD 0 = _; rw [entry_regions]; rfl]
    simp [BinOp.apply, low, ext]
  have hlok := locOk_realign hpre hS
  rw [← hl] at hlok
  obtain ⟨l, hl_def⟩ : ∃ l, rspF.eval env = l := ⟨_, rfl⟩
  rw [hl_def] at hlok
  have g24 : gOf σF env 24 = l := hl_def
  have g25 : gOf σF env 25 = l - BitVec.ofNat 64 8 := by
    show BinOp.apply .sub .W64 (rspF.eval env) (BitVec.ofNat 64 8) = _; rw [bsub, hl_def]
  have glow : ∀ j < 24, gOf σF env j = g0 m0 j := fun j hj => by
    interval_cases j <;> rfl
  have gconst : ∀ j (h : j < consts.length), gOf σF env (400 + j) = addrOf consts[j].1 := fun j hj => by
    have hsv : sv σF (400 + j) = .var (24 + j) := by
      rw [consts_length] at hj
      interval_cases j <;> rfl
    show (sv σF (400 + j)).eval env = _
    rw [hsv]
    exact g0_const hj
  obtain ⟨hl64, hl1, hl2⟩ := hlok
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  let Lb : List (BitVec 64 × Nat) := (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 ::
    (gots.map fun l => (gotAddr l, 8)) ++ [(l, 3072), (l - BitVec.ofNat 64 8, 8)]
  let Lc : List (BitVec 64 × Nat) := consts.map fun c => (addrOf c.1, c.2)
  have hLb : Lb.length = 10 := rfl
  have hbr : baseRs.map (fun p => (gOf σF env p.1, p.2)) = Lb := by
      show [(gOf σF env 17, 56), (gOf σF env 4, 288), (gOf σF env (18 + 0), 8), (gOf σF env (18 + 1), 8),
        (gOf σF env (18 + 2), 8), (gOf σF env (18 + 3), 8), (gOf σF env (18 + 4), 8),
        (gOf σF env (18 + 5), 8), (gOf σF env 24, 3072), (gOf σF env 25, 8)] = _
      rw [glow 17 (by omega), glow 4 (by omega), g0_4, glow _ (by omega), glow _ (by omega),
        glow _ (by omega), glow _ (by omega), glow _ (by omega), glow _ (by omega), g0_17,
        g0_got (by decide), g0_got (by decide), g0_got (by decide), g0_got (by decide), g0_got (by decide),
        g0_got (by decide), g24, g25]
      rfl
  have hcr : constRs.map (fun p => (gOf σF env p.1, p.2)) = Lc := by
    apply List.ext_getElem (by simp [constRs, Lc]) fun i h1 h2 => ?_
    have hi : i < consts.length := by simpa [constRs] using h1
    simp only [Lc, List.getElem_map, constRs, List.getElem_mapIdx]
    rw [gconst i hi]
  have hreg : f.regions (gOf σF env) = Lb ++ Lc := by
    show (baseRs ++ constRs).map (fun p => (gOf σF env p.1, p.2)) = _
    rw [List.map_append, hbr, hcr]
  have hLc : ∀ r b n, (Lb ++ Lc)[10 + r]? = some (b, n) → ∃ c ∈ consts, (b, n) = (addrOf c.1, c.2) := by
    intro r b n h
    rw [List.getElem?_append_right (by omega), show 10 + r - Lb.length = r by omega] at h
    obtain ⟨c, hc, e⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact ⟨c, hc, e.symm⟩
  /- each region of `f`: the frame, the `Leaves`, a GOT slot, the local area, the return slot or a
  constant -/
  have other : ∀ r2 b2 n2, (f.regions (gOf σF env))[r2]? = some (b2, n2) →
      (r2 = 0 ∧ (b2, n2) = (rspOf m0 - BitVec.ofNat 64 48, 56)) ∨ (r2 = 1 ∧ (b2, n2) = leavesR m0) ∨
        (2 ≤ r2 ∧ r2 ≤ 7 ∧ ∃ l' ∈ gots, (b2, n2) = (gotAddr l', 8)) ∨
        (r2 = 8 ∧ (b2, n2) = (l, 3072)) ∨ (r2 = 9 ∧ (b2, n2) = (l - BitVec.ofNat 64 8, 8)) ∨
        (10 ≤ r2 ∧ ∃ c ∈ consts, (b2, n2) = (addrOf c.1, c.2)) := by
    intro r2 b2 n2 hb2
    rw [hreg] at hb2
    by_cases h10 : r2 < 10
    · rw [List.getElem?_append_left (by omega)] at hb2
      match r2, hb2 with
      | 0, hb2 => exact .inl ⟨rfl, (Option.some.inj hb2).symm⟩
      | 1, hb2 => exact .inr (.inl ⟨rfl, (Option.some.inj hb2).symm⟩)
      | 2, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 3, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 4, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 5, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 6, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 7, hb2 => exact .inr (.inr (.inl ⟨by omega, by omega, _, by simp [gots], (Option.some.inj hb2).symm⟩))
      | 8, hb2 => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj hb2).symm⟩)))
      | 9, hb2 => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj hb2).symm⟩))))
    · obtain ⟨c, hc, e⟩ := hLc (r2 - 10) b2 n2 (by rw [show 10 + (r2 - 10) = r2 by omega]; exact hb2)
      exact .inr (.inr (.inr (.inr (.inr ⟨by omega, c, hc, e⟩))))
  /- a constant is apart from a range of the stack, the frame's included -/
  have cstack : ∀ c ∈ consts, ∀ (b : BitVec 64) (n : Nat), (rspOf m0).toNat - S ≤ b.toNat →
      b.toNat + n ≤ (rspOf m0).toNat + 8 → Apart b n (addrOf c.1) c.2 := by
    intro c hc b n h1 h2
    obtain ⟨-, -, hst, -, -, -, -⟩ := consts_ok hpre c hc
    unfold Apart at hst ⊢
    rw [rsp_sub_toNat hs le_rfl] at hst
    omega
  /- the runtime and the `Leaves`: the leaf writes only the frame -/
  have hso := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hfr : ∀ x, InLim env [(0, 0, 48)] x → scratchRet m0 S x := fun x ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    rw [List.mem_singleton] at hq
    subst hq
    rw [show (entry.envAt k (g0 m0) m0).regions = _ from entry_regions] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [h48] at h1 h2
    exact (scratchRet_iff hs).mpr ⟨by omega, by omega⟩
  have hrtF : RtAt rt σ0 m0 σ0 st'.data := rtAt_stack hpre (rtAt_entry hpre) hso hk hfr
  have hlv : LeavesIn a m0 st'.data.dmem := LeavesIn.stack hpre (fun t => (hpre.2.2.2.2.2.1 t).1) hso hfr
  have hps : PsPre σ0 (reg m0 .rdx) a.ps st'.data.dmem := psPre_stack hpre hpre.2.2.2.2.2.2.2.2.1 hk hso hfr
  /- the `Leaves`' ghosts, loaded at the entry -/
  have hr1 : env.regions[1]? = some (reg m0 .rsi, 288) := by
    show (entry.envAt k (g0 m0) m0).regions[1]? = _
    rw [entry_regions]
    rfl
  have hones : OnesG a (gOf σF env) := by
    refine ⟨fun t => ?_, ?_⟩
    · obtain ⟨hlen, hptr, -⟩ := leaves_words hpre t
      have el : gOf σF env (420 + t.val) = env.load 1 (88 + 96 * t.val) 8 := by fin_cases t <;> rfl
      have ep : gOf σF env (424 + t.val) = env.load 1 (80 + 96 * t.val) 8 := by fin_cases t <;> rfl
      rw [el, ep, load_usize hr1 hlen, load_usize hr1 hptr, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlen.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨rfl, rfl⟩
    · have hv := (leaves_words hpre 0).2.2
      show (env.load 1 16 8).toNat = _
      rw [load_usize hr1 hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv.1]
  have hfro : ∀ r2, r2 < 24 → r2 ∉ f.ro → r2 = 0 ∨ r2 = 8 ∨ r2 = 9 := by
    intro r2 h hr2
    by_contra hc
    apply hr2
    rw [f_ro]
    rcases (by omega : r2 ≤ 7 ∨ 10 ≤ r2) with h7 | h10
    · exact List.mem_append_left _ (by simp; omega)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨r2 - 10, List.mem_range.mpr (by omega), by omega⟩)
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 8) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ ?_ ?_ ?_ ⟨⟨(hm.df).trans (pre_df hpre), g24 ▸ ⟨hl64, hl1, hl2⟩,
      by rw [g24, g25]⟩, hrtF, hones, hlv, hps⟩⟩
  · -- the local area and the return slot are new; the constants new at the edge
    intro r hr b n hb
    have fresh : ∀ (b : BitVec 64) (n : Nat), (rspOf m0).toNat - S ≤ b.toNat →
        b.toNat + n ≤ (rspOf m0).toNat - 48 → (∀ r2 b2 n2, r2 ≠ r →
          (f.regions (gOf σF env))[r2]? = some (b2, n2) → r2 = 8 ∨ r2 = 9 → Apart b n b2 n2) →
        r = 8 ∨ r = 9 →
        Mapped st'.data.dmem b n ∧ NoWrap b n ∧
          (∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) →
            (r ∉ f.ro ∨ r2 ∉ f.ro) → Apart b n b2 n2) ∧
          (r ∉ f.born → ∀ i < n, ¬Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i)) ∧
          (r ∈ f.born → ∀ i < n, Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) ∨
            m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
      intro b n h1 h2 hloc h89
      obtain ⟨f1, f2, f3, f6, f4, f5⟩ := stack_fresh hpre (by omega) hk (b := b) (n := n) h1 h2
      refine ⟨f1, f2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd ?_ h, fun _ i hi => .inl (f5 i hi)⟩
      · rcases other r2 b2 n2 hb2 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, l', hl', e⟩ | ⟨e1, -⟩ | ⟨e1, -⟩ | ⟨-, c, hc, e⟩
        · cases e; exact f3
        · cases e; exact f6
        · cases e; exact f4 l' hl'
        · exact hloc r2 b2 n2 hne hb2 (.inl e1)
        · exact hloc r2 b2 n2 hne hb2 (.inr e1)
        · cases e; exact cstack c hc b n h1 (by omega)
      · simp only [f, List.mem_cons, List.not_mem_nil, or_false]
        exact h89
    have hb' := hb
    rw [hreg] at hb
    by_cases h10 : r < 10
    · rw [List.getElem?_append_left (by omega)] at hb
      match r, hb with
      | 8, hb =>
        cases hb
        refine fresh l 3072 (by omega) (by omega) (fun r2 b2 n2 hne hb2 h78 => ?_) (.inl rfl)
        rcases h78 with rfl | rfl
        · exact absurd rfl hne
        · have e : (b2, n2) = (l - BitVec.ofNat 64 8, 8) := by
            rw [hreg, List.getElem?_append_left (by omega)] at hb2; exact (Option.some.inj hb2).symm
          cases e; unfold Apart; rw [l8]; omega
      | 9, hb =>
        cases hb
        refine fresh (l - BitVec.ofNat 64 8) 8 (by rw [l8]; omega) (by rw [l8]; omega)
          (fun r2 b2 n2 hne hb2 h78 => ?_) (.inr rfl)
        rcases h78 with rfl | rfl
        · have e : (b2, n2) = (l, 3072) := by
            rw [hreg, List.getElem?_append_left (by omega)] at hb2; exact (Option.some.inj hb2).symm
          cases e; unfold Apart; rw [l8]; omega
        · exact absurd rfl hne
    · -- a constant
      obtain ⟨c, hc, e⟩ := hLc (r - 10) b n (by rw [show 10 + (r - 10) = r by omega]; exact hb)
      cases e
      obtain ⟨hnw, hmap, -, -, -, -, -⟩ := consts_ok hpre c hc
      have hrf : r ∈ f.ro := by
        have := regions_lt (B := f.toCut) hb'
        have := f_rs_length
        rw [f_ro]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨r - 10, List.mem_range.mpr (by omega), by omega⟩)
      refine ⟨fun i hi => hk _ (hmap i hi), hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi => const_not_out hpre (by omega) hc hi,
        fun h => absurd h (by simp [f]; omega)⟩
      have hr2 := hfro r2 (by have := regions_lt (B := f.toCut) hb2; have := f_rs_length; omega)
        (hro.resolve_left (not_not.mpr hrf))
      rcases other r2 b2 n2 hb2 with ⟨-, e⟩ | ⟨h1, -⟩ | ⟨h2, h7, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h10', -⟩
      · cases e
        have := cstack c hc _ 56 (by rw [h48]; omega) (by rw [h48]; omega)
        unfold Apart at this ⊢; omega
      · omega
      · omega
      · cases e
        have := cstack c hc l 3072 (by omega) (by omega)
        unfold Apart at this ⊢; omega
      · cases e
        have := cstack c hc (l - BitVec.ofNat 64 8) 8 (by rw [l8]; omega) (by rw [l8]; omega)
        unfold Apart at this ⊢; omega
      · omega
  · -- the return slot is 8 below the local area
    intro q hq
    simp only [f, List.mem_singleton] at hq
    subst hq
    show gOf σF env 24 + BitVec.ofInt 64 (-8) = gOf σF env 25 + BitVec.ofInt 64 0
    rw [g24, g25, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- alignment: the local area's and the constants'
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have b8 : (f.envAt k (gOf σF env) st'.data).base 8 = l := g24
      simp only [alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hal : ∀ n, n ≤ 6 → l.toNat % 2 ^ n = 0 →
          ((Sym.bin .and .W64 (.ptr 8 0) (.lit (2 ^ n - 1))).eval (f.envAt k (gOf σF env) st'.data)).toNat < 1 :=
        fun n hn hbn => by
          show (BinOp.apply .and .W64 ((f.envAt k (gOf σF env) st'.data).base 8 + BitVec.ofInt 64 0)
            (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
          rw [b8]
          exact and_mask_lt hn hbn
      rcases hq with rfl | rfl | rfl
      · exact hal 6 le_rfl hl64
      · exact hal 5 (by omega) (by omega)
      · exact hal 4 (by omega) (by omega)
    · refine constAl_ok (fun j hj => ?_) (fun c hc => (consts_ok hpre c hc).align) q hq
      show (((f.regions (gOf σF env))[10 + j]?).map (·.1)).getD 0 = _
      rw [hreg, List.getElem?_append_right (by omega), show 10 + j - Lb.length = j by omega,
        List.getElem?_map, List.getElem?_eq_getElem hj]
      rfl
  · -- the frame's writes
    intro x h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
    · exact .inr h

end

end

end ProverAsm.Bus.X64.Products
