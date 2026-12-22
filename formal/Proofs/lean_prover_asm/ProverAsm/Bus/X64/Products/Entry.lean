module

public import ProverAsm.Bus.X64.Products.Facts
public import ProverAsm.Bus.X64.ProductsInto.Facts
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
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jumpTargets cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 (gotLabs gots)

theorem g0_4 : g0 m0 4 = reg m0 .rsi := by
  rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 48 .rsi

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_got {j : Nat} (hj : j < 6) : g0 m0 (18 + j) = gotAddr (gots.getD j "") := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [gotLabs, gots]; omega⟩]
  interval_cases j <;> rfl

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 :: gots.map fun l => (gotAddr l, 8) := by
  show [(g0 m0 17, 56), (g0 m0 4, 288), (g0 m0 (18 + 0), 8), (g0 m0 (18 + 1), 8), (g0 m0 (18 + 2), 8),
    (g0 m0 (18 + 3), 8), (g0 m0 (18 + 4), 8), (g0 m0 (18 + 5), 8)] = _
  rw [g0_17, g0_4, g0_got (by decide), g0_got (by decide), g0_got (by decide), g0_got (by decide),
    g0_got (by decide), g0_got (by decide)]
  rfl

/-- Each region of the entry: not wrapping, data memory; pairwise apart. -/
theorem entry_facts (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) :
    let rs := (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 :: gots.map fun l => (gotAddr l, 8)
    (∀ x ∈ rs, NoWrap x.1 x.2 ∧ Mapped m0.dmem x.1 x.2) ∧
      rs.Pairwise fun x y => Apart x.1 x.2 y.1 y.2 := by
  intro rs
  simp only [rs, leavesR]
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  obtain ⟨hg, -⟩ := got_facts hpre
  obtain ⟨⟨hlnw, hlap⟩, -, -⟩ := leaves_region hpre
  unfold Apart at hlap
  unfold NoWrap at hlnw
  rw [rsp_sub_toNat hs le_rfl] at hlap
  have hgl : ∀ l ∈ gots, Apart (gotAddr l) 8 (reg m0 .rsi) 288 := fun l hl =>
    (hg.1 l hl).2.2.2 (leavesR m0) (by simp)
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨l, hl, rfl⟩
    · exact ⟨by unfold NoWrap; rw [h48]; omega, stack_mapped hs (by rw [h48]; omega) (by rw [h48]; omega)⟩
    · exact ⟨by unfold NoWrap; omega, leaves_mapped hpre⟩
    · exact ⟨(hg.1 l hl).2.1, hg.mapped hl⟩
  · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_,
      List.pairwise_map.mpr (hg.2.imp id)⟩⟩
    · simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨l, hl, rfl⟩
      · dsimp only; unfold Apart; rw [h48]; omega
      · dsimp only
        obtain ⟨-, hnw, hap, -⟩ := hg.1 l hl
        unfold Apart at hap ⊢
        rw [rsp_sub_toNat hs le_rfl] at hap
        rw [h48]
        omega
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
      have := hgl l hl
      dsimp only
      unfold Apart at this ⊢
      omega

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨h1, h2⟩ := entry_facts hpre hS
  rw [← entry_regions (k := k) (d := m0)] at h1 h2
  exact wfro_of (fun x hx => (h1 x hx).1) (fun x hx => (h1 x hx).2) h2

/-- **At the entry.** -/
theorem entry_at (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) :
    At2 k m0 48 (Out σ0 S m0) (Hp σ0 m0) entry (fun _ d => d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  exact At2.entry2 (entry_wf hpre hS)
    (entryGot_words (rest := [(4, 288)]) (syms := gots) (ret := 0)
      (fun _ hl _ hi => (got_facts hpre).1.byte hl hi))
    (fun r b n hr i hi => by
      have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
      rw [entry_regions] at hr'
      have hx := List.mem_of_getElem? hr'
      simp only [List.mem_cons, List.mem_map, Prod.mk.injEq] at hx
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
      · exact (frame_ok hpre hS (by rw [toNat_add_ofNat _ _ (by rw [h48]; have := hs.2.1; omega), h48]; omega)
          (by rw [toNat_add_ofNat _ _ (by rw [h48]; have := hs.2.1; omega), h48]; omega)).2
      · exact leaves_not_out hpre hS hi
      · exact got_not_out hpre hS hl hi)
    (pre_df hpre)

/-- The realigned RSP is a local area's base. -/
theorem locOk_realign (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) :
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

/-- The edge to `f`: the local area's base and the return slot's. -/
def σF : List (Nat × Sym) := [(24, rspF), (25, .bin .sub .W64 rspF (.lit 8))]

/-- **From the entry to the realignment.** -/
theorem entry_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    (hS : 3200 ≤ S) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 48 (Out σ0 S m0) (Hp σ0 m0) f (fun g d => Base m0 g d) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (by omega)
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
  obtain ⟨hl64, hl1, hl2⟩ := hlok
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have l8 : (l - BitVec.ofNat 64 8).toNat = l.toNat - 8 := toNat_sub_ofNat (by omega)
  have hreg : (f.regions (gOf σF env)) =
      (rspOf m0 - BitVec.ofNat 64 48, 56) :: leavesR m0 :: (gots.map fun l => (gotAddr l, 8)) ++
        [(l, 3072), (l - BitVec.ofNat 64 8, 8)] := by
    show [(gOf σF env 17, 56), (gOf σF env 4, 288), (gOf σF env (18 + 0), 8), (gOf σF env (18 + 1), 8),
      (gOf σF env (18 + 2), 8), (gOf σF env (18 + 3), 8), (gOf σF env (18 + 4), 8),
      (gOf σF env (18 + 5), 8), (gOf σF env 24, 3072), (gOf σF env 25, 8)] = _
    rw [glow 17 (by omega), glow 4 (by omega), g0_4, glow _ (by omega), glow _ (by omega), glow _ (by omega),
      glow _ (by omega), glow _ (by omega), glow _ (by omega), g0_17, g0_got (by decide),
      g0_got (by decide), g0_got (by decide), g0_got (by decide), g0_got (by decide),
      g0_got (by decide), g24, g25]
    rfl
  /- each region of `f`: the frame, a GOT slot, the local area or the return slot -/
  have other : ∀ r2 b2 n2, (f.regions (gOf σF env))[r2]? = some (b2, n2) →
      (b2, n2) = (rspOf m0 - BitVec.ofNat 64 48, 56) ∨ (b2, n2) = leavesR m0 ∨
        (∃ l' ∈ gots, (b2, n2) = (gotAddr l', 8)) ∨
        (r2 = 8 ∧ (b2, n2) = (l, 3072)) ∨ (r2 = 9 ∧ (b2, n2) = (l - BitVec.ofNat 64 8, 8)) := by
    intro r2 b2 n2 hb2
    rw [hreg] at hb2
    match r2, hb2 with
    | 0, hb2 => exact .inl (Option.some.inj hb2).symm
    | 1, hb2 => exact .inr (.inl (Option.some.inj hb2).symm)
    | 2, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 3, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 4, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 5, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 6, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 7, hb2 => exact .inr (.inr (.inl ⟨_, by simp [gots], (Option.some.inj hb2).symm⟩))
    | 8, hb2 => exact .inr (.inr (.inr (.inl ⟨rfl, (Option.some.inj hb2).symm⟩)))
    | 9, hb2 => exact .inr (.inr (.inr (.inr ⟨rfl, (Option.some.inj hb2).symm⟩)))
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 8) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ ?_ ?_ ?_ ⟨(hm.df).trans (pre_df hpre), g24 ▸ ⟨hl64, hl1, hl2⟩,
      by rw [g24, g25]⟩⟩
  · -- the local area and the return slot are new
    intro r hr b n hb
    have fresh : ∀ (b : BitVec 64) (n : Nat), (rspOf m0).toNat - S ≤ b.toNat →
        b.toNat + n ≤ (rspOf m0).toNat - 48 → (∀ r2 b2 n2, r2 ≠ r →
          (f.regions (gOf σF env))[r2]? = some (b2, n2) → r2 = 8 ∨ r2 = 9 → Apart b n b2 n2) →
        Mapped st'.data.dmem b n ∧ NoWrap b n ∧
          (∀ r2 b2 n2, r2 ≠ r → (f.regions (gOf σF env))[r2]? = some (b2, n2) →
            (r ∉ f.ro ∨ r2 ∉ f.ro) → Apart b n b2 n2) ∧
          (r ∉ f.born → ∀ i < n, ¬Out σ0 S m0 (b + BitVec.ofNat 64 i)) ∧
          (r ∈ f.born → ∀ i < n, Out σ0 S m0 (b + BitVec.ofNat 64 i) ∨
            m0.dmem.get? (b + BitVec.ofNat 64 i) = none) := by
      intro b n h1 h2 hloc
      obtain ⟨f1, f2, f3, f6, f4, f5⟩ := stack_fresh hpre (by omega) hk (b := b) (n := n) h1 h2
      refine ⟨f1, f2, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd ?_ h, fun _ i hi => .inl (f5 i hi)⟩
      · rcases other r2 b2 n2 hb2 with e | e | ⟨l', hl', e⟩ | ⟨e1, -⟩ | ⟨e1, -⟩
        · cases e; exact f3
        · cases e; exact f6
        · cases e; exact f4 l' hl'
        · exact hloc r2 b2 n2 hne hb2 (.inl e1)
        · exact hloc r2 b2 n2 hne hb2 (.inr e1)
      · have : r = 8 ∨ r = 9 := by
          have := regions_lt (B := f.toCut) hb
          have : f.rs.length = 10 := rfl
          omega
        simp only [f, List.mem_cons, List.not_mem_nil, or_false]
        exact this
    rw [hreg] at hb
    match r, hb with
    | 8, hb =>
      cases hb
      refine fresh l 3072 (by omega) (by omega) fun r2 b2 n2 hne hb2 h78 => ?_
      rcases h78 with rfl | rfl
      · exact absurd rfl hne
      · have e : (b2, n2) = (l - BitVec.ofNat 64 8, 8) := by
          rw [hreg] at hb2; exact (Option.some.inj hb2).symm
        cases e; unfold Apart; rw [l8]; omega
    | 9, hb =>
      cases hb
      refine fresh (l - BitVec.ofNat 64 8) 8 (by rw [l8]; omega) (by rw [l8]; omega)
        fun r2 b2 n2 hne hb2 h78 => ?_
      rcases h78 with rfl | rfl
      · have e : (b2, n2) = (l, 3072) := by
          rw [hreg] at hb2; exact (Option.some.inj hb2).symm
        cases e; unfold Apart; rw [l8]; omega
      · exact absurd rfl hne
  · -- the return slot is 8 below the local area
    intro q hq
    simp only [f, List.mem_singleton] at hq
    subst hq
    show gOf σF env 24 + BitVec.ofInt 64 (-8) = gOf σF env 25 + BitVec.ofInt 64 0
    rw [g24, g25, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · -- alignment
    have b8 : (f.envAt k (gOf σF env) st'.data).base 8 = l := g24
    intro q hq
    simp only [f, alignB, alignFact, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hal : ∀ n, n ≤ 6 → l.toNat % 2 ^ n = 0 →
        ((Sym.bin .and .W64 (.ptr 8 0) (.lit (2 ^ n - 1))).eval (f.envAt k (gOf σF env) st'.data)).toNat < 1 :=
      fun n hn hbn => by
        show (BinOp.apply .and .W64 ((f.envAt k (gOf σF env) st'.data).base 8 + BitVec.ofInt 64 0)
          (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1
        rw [b8]
        simp only [BinOp.apply, low, ext, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.setWidth_eq]
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
          have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
          Nat.and_two_pow_sub_one_eq_mod]
        omega
    rcases hq with rfl | rfl | rfl
    · exact hal 6 le_rfl hl64
    · exact hal 5 (by omega) (by omega)
    · exact hal 4 (by omega) (by omega)
  · -- the frame's writes
    intro x h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)
    · exact .inr h

end

end

end ProverAsm.Bus.X64.Products
