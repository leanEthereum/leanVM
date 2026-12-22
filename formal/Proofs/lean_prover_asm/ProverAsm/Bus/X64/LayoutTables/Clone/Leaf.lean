module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Start
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: a leaf's block

After `malloc(544)` a null block ends at `handle_alloc_error`, a stop entry; a block is the leaf,
region 5 of `lb`, next to the source's region 4 (`lm_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal
open ProverAsm.Bus.X64.LayoutTables.Col (zero_test apart_of_new)

set_option Elab.async false

@[expose] public section

/-- At `lb`: the height `0`, the leaf of 544 bytes at ghost 20, the new live block. -/
def Pb [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ h = 0 ∧ g 20 ≠ 0 ∧ (g 20).toNat % 16 = 0 ∧ ∃ σ1, RtOk rt σ0 m0 σ1 d ∧
    σ1.live = (g 20, 544) :: σ0.live ∧ NewBlk σ0 m0 σ1 d (g 20) 544

/-- A leaf's block is 544 bytes. -/
theorem size_leaf {d : DataMem} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {keys : List (Buf × List Nat × E)} {edges : List Node} (hn : NodeAt d 0 par (.mk a keys edges)) :
    edges = [] := by
  rw [NodeAt.eq_def] at hn
  exact hn.2.2.2.2.1 rfl

sym_walk wLm := run code jt cuts lm.i lm.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **After `malloc(544)`**: a null block ends at `handle_alloc_error`; a block is the leaf. -/
theorem lm_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lm (Pm rt σ0 m0 h) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lb (Pb rt σ0 m0 h) g' st') st := by
  obtain ⟨hdf, hh0, σ1, hrt, hcase⟩ := hA.p
  obtain ⟨-, -, -, hrsi, -, hn, -⟩ := pre_parts hpre
  have hC := ctx hpre hS
  have hstd : Std0 lm = true := by decide +kernel
  have hstdc : StdCut 192 5 [1] [] σ0 S m0 lm g := std_cut hpre hS hA hstd fun x sz h => by
    rw [show lm.rs[4]? = none from rfl] at h; cases h
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 20 ≠ 0 := fun h => by
      have := (zero_test 20 hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h16⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    subst hh0
    obtain ⟨a, keys, edges⟩ := n
    have hle := size_leaf hn
    subst hle
    have hblk : (a, 544) ∈ (Node.mk a keys []).blocks := by
      rw [blocks_mk]; exact List.mem_cons_self
    have h4 : g 4 = a := (hA.fixed.regs .rsi).trans hrsi
    obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := pre_parts hpre
    have hsrc : ∀ i < 544, (m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧
        ¬σ0.own (a + BitVec.ofNat 64 i) := fun i hi =>
      ⟨src_mapped hpre hblk i hi, (src_mine hpre hS hblk hi).2.1⟩
    refine .done _ (.inr ⟨_, hA.next (B := lb) hm hpc (σ := []) (p := 4) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, rfl, h0, h16, σ1, hrt.frame (R := fun _ => False)
        (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ _ _ _ h => h), hl, hnb'⟩⟩)
    have hr4 : ∀ x, (lb.regions x)[4]? = some (x 4, 544) := fun _ => rfl
    have hr5 : ∀ x, (lb.regions x)[5]? = some (x 20, 544) := fun _ => rfl
    have hg4 : gOf [] (lm.envAt k g st.data) 4 = a := h4
    have hg20 : gOf [] (lm.envAt k g st.data) 20 = g 20 := rfl
    have hsl : Apart a 544 (g 20) 544 := by
      have := apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) (by decide) hsrc
      unfold Apart at this ⊢; omega
    have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans hk
    have hlo4 : ∀ r2 b2 n2, r2 < 4 → (lb.regions (gOf [] (lm.envAt k g st.data)))[r2]? = some (b2, n2) →
        (lm.envAt k g st.data).regions[r2]? = some (b2, n2) := fun r2 b2 n2 h2 hb2 => by
      rw [← region_same (c := lm) (c' := lb) (d' := st'.data) hstd (by decide +kernel) h2]
      exact hb2
    -- the source (region 4) is apart from the frame and the result
    have hsrc_ap : ∀ r2 b2 n2, r2 < 2 → (lm.envAt k g st.data).regions[r2]? = some (b2, n2) →
        Apart a 544 b2 n2 := fun r2 b2 n2 h2 hb2 => by
      rcases hstdc.cases (by omega) hb2 with ⟨-, rfl, rfl⟩ | ⟨h0', -, -, -⟩
      · exact apart_frame hC (hall _ (List.mem_cons_of_mem _ hblk)).1.2
      · obtain rfl : r2 = 1 := by omega
        rw [region_get hstd (by decide)] at hb2
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        rw [(base0 hA hstd).2.1]
        have := (List.pairwise_cons.mp hpw).1 _ hblk
        unfold Apart at this ⊢
        dsimp only at this
        omega
    intro r hr b sz hb
    have hlt : r < 6 := by
      have := regions_lt (B := lb.toCut) hb
      have : lb.rs.length = 6 := rfl
      omega
    obtain rfl | rfl : r = 4 ∨ r = 5 := by omega
    · rw [hr4, hg4] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine ⟨fun i hi => hk' _ (src_mapped hpre hblk i hi),
        (hall _ (List.mem_cons_of_mem _ hblk)).1.1, fun r2 b2 n2 hne hb2 hro => ?_,
        fun _ i hi => (src_mine hpre hS hblk hi).not_out hC, fun hb => absurd hb (by decide)⟩
      have hr2 : r2 < 6 := by
        have := regions_lt (B := lb.toCut) hb2
        have : lb.rs.length = 6 := rfl
        omega
      have hro2 : r2 ∉ lb.ro := hro.resolve_left (by decide)
      rcases (by omega : r2 < 2 ∨ r2 = 2 ∨ r2 = 3 ∨ r2 = 5) with h2 | rfl | rfl | rfl
      · exact hsrc_ap r2 b2 n2 h2 (hlo4 r2 b2 n2 (by omega) hb2)
      · exact absurd (by decide) hro2
      · exact absurd (by decide) hro2
      · rw [hr5, hg20] at hb2
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
        exact hsl
    · rw [hr5, hg20] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine ⟨hnb'.1, hnb'.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun hb => absurd (by decide) hb,
        fun _ i hi => ?_⟩
      · have hr2 : r2 < 6 := by
          have := regions_lt (B := lb.toCut) hb2
          have : lb.rs.length = 6 := rfl
          omega
        rcases (by omega : r2 < 4 ∨ r2 = 4) with h2 | rfl
        · obtain ⟨hn2, he2⟩ := hstdc.ok hC (by omega) (hlo4 r2 b2 n2 h2 hb2)
          exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
        · rw [hr4, hg4] at hb2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2)
          unfold Apart at hsl ⊢; omega
      · rcases (hnb'.2.2 i hi).1 with h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
