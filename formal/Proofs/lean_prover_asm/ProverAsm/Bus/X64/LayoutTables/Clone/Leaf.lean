module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Start
public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafKit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: a leaf's block

After `malloc(544)` a null block ends at `handle_alloc_error`, a stop entry; a block is the leaf,
region 5 of `lb`, next to the source's region 4 (`lm_step`). The leaf starts empty: a source
without keys returns it (`lb_step`), else the loop starts at key `0`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal
open ProverAsm.Bus.X64.LayoutTables.Term (blk_ok)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_word)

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
sym_walk wLb := run code jt cuts lb.i lb.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **After `malloc(544)`**: a null block ends at `handle_alloc_error`; a block is the leaf. -/
theorem lm_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lm (Pm rt σ0 m0 h) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lb (Pb rt σ0 m0 h) g' st' (rtRel σ0.own)) st := by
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
      have := (zero_test (.var 20) hc.1).mpr h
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
      ⟨(df_leaf hm).trans hdf, rfl, h0, h16, σ1, hrt.frame0 (R := fun _ => False)
        (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ _ _ h => h), hl, hnb'⟩⟩)
    have hr4 : ∀ x, (lb.regions x)[4]? = some (x 4, 544) := fun _ => rfl
    have hr5 : ∀ x, (lb.regions x)[5]? = some (x 20, 544) := fun _ => rfl
    have hg4 : gOf [] (lm.envAt k g st.data) 4 = a := h4
    have hg20 : gOf [] (lm.envAt k g st.data) 20 = g 20 := rfl
    have hsl : Apart a 544 (g 20) 544 := by
      have := apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) (by decide) hsrc
      unfold Apart at this ⊢; omega
    have hk' : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans hk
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
      refine ⟨fun i hi => hk'.getRt (hsrc i hi).2 (hsrc i hi).1,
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

/-- **The empty leaf**: a source without keys returns it; else the loop at key `0`. -/
theorem lb_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) lb (Pb rt σ0 m0 h) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (ll 0) (Pl rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, hh0, h20, -, σ1, hrt, hl, hnb⟩ := hA.p
  have hC := ctx hpre hS
  have hstd : Std0 lb = true := by decide +kernel
  obtain ⟨-, -, -, hrsi, -, hn, -⟩ := pre_parts hpre
  subst hh0
  obtain ⟨a, keys, edges⟩ := n
  have hle := size_leaf hn
  subst hle
  have hblk : (a, 544) ∈ (Node.mk a keys []).blocks := by
    rw [blocks_mk]; exact List.mem_cons_self
  have hstdc : StdCut 192 5 [1] [] σ0 S m0 lb g := std_cut hpre hS hA hstd fun x sz h => by
    rw [show lb.rs[4]? = some (4, 544) from rfl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, hblk, by decide⟩
  obtain ⟨h17, h5, -⟩ := base0 hA hstd
  -- the source's length
  have hsrc := src_at hpre hS hA hstd
  rw [NodeAt.eq_def] at hsrc
  obtain ⟨hk11, hlen, -⟩ := hsrc
  have hload : (lb.envAt k g st.data).load 4 538 2 = BitVec.ofNat 64 keys.length :=
    ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide)
        (by rw [Env.base_eq (src_region hA hpre rfl)]; exact hlen) (by omega)
  have hb1 : (lb.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hstd (by decide), ← h5]; rfl
  have hb5 : (lb.envAt k g st.data).regions[5]? = some (g 20, 544) := rfl
  have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, (lb.envAt k g st.data).regions[r]? = some (b, sz) →
      sz < 2 ^ 64 ∧ GotApart b sz ∧ ∀ i < sz, ¬σ1.own (b + BitVec.ofNat 64 i) := fun r hr b sz hb => by
    have hr6 : r < 6 := by
      have := regions_lt (B := lb.toCut) (g' := g) hb
      have : lb.rs.length = 6 := rfl
      omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact blk_ok hrt (by norm_num) (by rw [hl]; simp) hnb
  -- the empty leaf after a leaf's walk that wrote its parent and length
  have hinit : ∀ {Sy : SState} {st' : MachineState}, Match (lb.envAt k g st.data) Sy st'.data →
      ∀ {lim : List (Nat × Nat × Nat)}, writesWithin Sy lim = true → WriteOk 5 [1] lb lim = true →
      (∀ t < 8, findWrite 5 (0 + t) Sy.mem = some (.lit 0, t)) →
      (∀ t < 2, findWrite 5 (538 + t) Sy.mem = some (.lit 0, t)) →
      Built rt σ0 m0 σ1 st'.data 0 (.mk (g 20) [] []) [] := by
    intro Sy st' hm lim hw hwl hw0 hw538
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hrt' := rtOk_leaf hC hA hstdc hm hw hwl hrt hblk5
    have hp0 := usize_wrote (o := 0) hm hb5 (by decide) hw0
    have hl0 := word16_wrote (o := 538) hm hb5 (by decide) (by decide) hw538
    rw [show off (g 20) 0 = g 20 from BitVec.add_zero _] at hp0
    change UsizeAt _ _ 0 at hp0
    refine ⟨hrt', nodeAt_start ⟨fun _ => rfl, fun h => absurd h (by decide)⟩ hp0 hl0
      (fun c hc => by cases hc), [(g 20, 544)], by rw [blocks_mk]; simp [Node.size],
      by rw [hl]; exact List.Perm.refl _, fun b hb => ?_⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hnb.kept hk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLb ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no key: the empty leaf returned
    have h0 : keys.length = 0 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval] at this
      rw [hload, cmp_eq16_zero (by omega)] at this
      simpa using this
    have hk0 : keys = [] := List.length_eq_zero_iff.mp h0
    subst hk0
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc
      (lim := [(0, 0, 192), (1, 0, 24), (5, 0, 8), (5, 538, 540)]) (by decide +kernel)
    have hB := hinit hm (lim := [(0, 0, 192), (1, 0, 24), (5, 0, 8), (5, 538, 540)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have r0 := usize_wrote (o := 0) (v := .ptr 5 0) hm hb1 (by decide) (by decide +kernel)
    have r8 := usize_wrote (o := 8) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    have r16 := usize_wrote (o := 16) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
    have hp5 : (Sym.ptr 5 0).eval (lb.envAt k g st.data) = g 20 := by
      show (lb.envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb5]; exact BitVec.add_zero _
    rw [hp5, show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at r0
    change UsizeAt _ _ 0 at r8 r16
    exact .done _ (.inl (exit_post hpre hS hA hstd (lim := [(0, 0, 192), (1, 0, 24), (5, 0, 8),
      (5, 538, 540)]) (by decide +kernel) e1 e2 e3 e4 hB r0 r8 (by simpa [count_mk] using r16)
      (entries_copy rfl rfl) ((df_leaf hm).trans hdf)))
  · -- a key: the loop at key `0`
    have hpos : 0 < keys.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval] at this
      rw [hload, cmp_eq16_zero (by omega)] at this
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at this; exact absurd this (by decide)
    have hB := hinit hm (lim := [(0, 0, 192), (5, 0, 8), (5, 538, 540)])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    refine .done _ (.inr ⟨_, hA.next (B := ll 0) hm hpc (σ := []) (p := 6)
      (lim := [(0, 0, 192), (5, 0, 8), (5, 538, 540)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, rfl, hpos, σ1, [], hB, rfl⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
