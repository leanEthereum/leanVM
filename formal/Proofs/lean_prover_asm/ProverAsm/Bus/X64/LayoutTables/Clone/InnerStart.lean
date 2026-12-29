module

public import ProverAsm.Bus.X64.LayoutTables.Clone.Inner
public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafLoop

/-!
# `clone_subtree`: an internal node over its first child

At `ib` the node (region 6) gets its parent `0`, its length `0` and its first edge, the first
child's clone (region 5) its parent link (`ib_step`): the node over the clone (`start_inner`). A source
without keys returns it; else the internal loop starts at key `0` (`Pil`, the node `innerK`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (usize_wrote load_word)
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- The internal loop's node: the node at ghost 29 (its key buffer ghost 32) at height `h`, holding the
source's first `i` keys and the clones of its first `i + 1` children; the children's height (26, 28),
the height (31), the count so far (30). -/
abbrev innerK (h : Nat) (n : Node) (i : Nat) : Copy :=
  ⟨29, 32, h, fun g t => 0 < h ∧ (g 26).toNat = h - 1 ∧ (g 28).toNat = h - 1 ∧ (g 31).toNat = h ∧
    ∃ ks cs, t = .mk (g 29) ks cs ∧ ks.map (·.2) = ((keysOf n).take i).map (·.2) ∧
      cs.map Node.entries = ((edgesOf n).take (i + 1)).map Node.entries ∧ (g 30).toNat = count t⟩

/-- At `il i`: key `i` of the source, the node so far. -/
def Pil [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ i < (keysOf n).length ∧ ∃ σ t, (innerK h n i).C g t ∧ t.addr = g 29 ∧
    Built rt σ0 m0 σ d h t []

/-- The node's start a leaf writes: the node (region 6) its parent `0`, its length `0`, its first
edge the clone (region 5); the clone its parent the node, at index `0`. -/
def StartOk (Sy : SState) : Bool :=
  ((List.range 8).all fun t => findWrite 6 (0 + t) Sy.mem == some (.lit 0, t) &&
    findWrite 6 (544 + t) Sy.mem == some (.ptr 5 0, t) && findWrite 5 (0 + t) Sy.mem == some (.ptr 6 0, t)) &&
  (List.range 2).all fun t => findWrite 6 (538 + t) Sy.mem == some (.lit 0, t) &&
    findWrite 5 (536 + t) Sy.mem == some (.lit 0, t)

/-- A start's ranges: on the frame, the result, the node (region 6), the clone's parent link. -/
def LimStart (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 192)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (q.1 == 6 && decide (q.2.2 ≤ 640)) || q == (5, 0, 8) || q == (5, 536, 538)

theorem startOk_at {Sy : SState} (h : StartOk Sy = true) :
    (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.lit 0, t)) ∧
    (∀ t < 8, findWrite 6 (544 + t) Sy.mem = some (.ptr 5 0, t)) ∧
    (∀ t < 8, findWrite 5 (0 + t) Sy.mem = some (.ptr 6 0, t)) ∧
    (∀ t < 2, findWrite 6 (538 + t) Sy.mem = some (.lit 0, t)) ∧
    ∀ t < 2, findWrite 5 (536 + t) Sy.mem = some (.lit 0, t) := by
  simp only [StartOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact ⟨fun t ht => (h.1 t ht).1.1, fun t ht => (h.1 t ht).1.2, fun t ht => (h.1 t ht).2,
    fun t ht => (h.2 t ht).1, fun t ht => (h.2 t ht).2⟩

sym_walk wIb := run code jt cuts ib.i ib.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The node over its first child's clone**, after a leaf of `ib` that writes the start. -/
theorem start_inner (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) (hh : 0 < h)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ib (Pib rt σ0 m0 h n) g st (rtRel σ0.own))
    {σ : RtState} {c : Node} (h25 : g 25 = c.addr) (hB : Built rt σ0 m0 σ st.data (h - 1) c [(g 29, 640)])
    {Sy : SState} {st' : MachineState} (hm : Match (ib.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : LimStart lim = true)
    (wk : WriteOk 5 [1] ib lim = true) (hst : StartOk Sy = true) :
    Built rt σ0 m0 σ st'.data h (.mk (g 29) [] [c]) [] := by
  have hC := ctx hpre hS
  have hstd : Std0 ib = true := by decide +kernel
  have h4 : ib.rs[4]? = some (4, Node.size (edgesOf n)) := by
    rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
  have hstdc := src_std hpre hS hA hstd h4
  obtain ⟨w0, w544, wc0, w538, wc536⟩ := startOk_at hst
  have hb5 : (ib.envAt k g st.data).regions[5]? = some (g 25, 544) := rfl
  have hb6 : (ib.envAt k g st.data).regions[6]? = some (g 29, 640) := rfl
  have hok := built_ok hB
  obtain ⟨hlive6, hnb6⟩ := built_live hB (List.mem_cons_self (a := (g 29, 640)))
  obtain ⟨hlive5, hnb5⟩ := built_live hB (List.mem_append_right _ (node_block c))
  have hsz := size_le (edgesOf c)
  have hnwc := hnb5.2.1
  have hap6 : ∀ b ∈ c.blocks, Apart (g 29) 640 b.1 b.2 := fun b hb =>
    (List.pairwise_cons.mp hok.1).1 b hb
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ st'.data := rtOk_leaf hC hA hstdc hm hw wk hB.1 fun r hr b sz hb => by
    have : r < 7 := by have := regions_lt (B := ib.toCut) (g' := g) hb; have : ib.rs.length = 7 := rfl; omega
    rcases (by omega : r = 5 ∨ r = 6) with rfl | rfl
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨-, hga, hno⟩ := Term.blk_ok hB.1 (by omega) hlive5 hnb5
      rw [h25]
      exact ⟨by decide, fun l hl t ht hin => hga l hl t ht (inRange_sub (o := 0) (by simpa using hin)
        (by omega) (by omega)), fun i hi => hno i (by omega)⟩
    · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact Term.blk_ok hB.1 (by norm_num) hlive6 hnb6
  -- the leaf's writes: the entry's memory, the node's block, the clone's parent link
  have hcases : ∀ q, InLim (ib.envAt k g st.data) lim q →
      ((m0.dmem.get? q).isSome ∧ ¬σ0.own q) ∨ InRange (g 29) 640 q ∨
        InW c.addr [(0, 8), (536, 2)] q := fun q ⟨w, hw', b, sz, hb, h1, h2⟩ => by
    have hq := List.all_eq_true.mp hl w hw'
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
    rcases hq with (((⟨h0, hs⟩ | ⟨h1', hs⟩) | ⟨h6, hs⟩) | h5a) | h5b
    · exact .inl (lim_not_built hpre hS hA hstd (lim := [w]) (by simp [LimFR, h0, hs])
        ⟨w, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · exact .inl (lim_not_built hpre hS hA hstd (lim := [w]) (by simp [LimFR, h1', hs])
        ⟨w, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
    · rw [h6, hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := hnb6.2.1; unfold NoWrap at this
      dsimp only at h1 h2 this
      exact .inr (.inl ((inRange_iff this).mpr ⟨by omega, by omega⟩))
    · subst h5a
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnwc
      rw [h25] at h1 h2
      dsimp only at h1 h2 hnwc
      refine .inr (.inr ⟨(0, 8), by simp, (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩) <;>
        simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
    · subst h5b
      rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnwc
      rw [h25] at h1 h2
      dsimp only at h1 h2 hnwc
      refine .inr (.inr ⟨(536, 2), by simp, (inRange_iff ?_).mpr ⟨?_, ?_⟩⟩) <;>
        simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have hso := hm.sameOutside_within hA.wf hw
  -- the clone, its parent link written
  have hp0 := usize_wrote (o := 0) hm hb5 (by decide) wc0
  have hj0 := word16_wrote (o := 536) hm hb5 (by decide) (by decide) wc536
  have hp6 : (Sym.ptr 6 0).eval (ib.envAt k g st.data) = g 29 := by
    show (ib.envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb6]; exact BitVec.add_zero _
  have hp5 : (Sym.ptr 5 0).eval (ib.envAt k g st.data) = g 25 := by
    show (ib.envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb5]; exact BitVec.add_zero _
  rw [hp6, h25, show off c.addr 0 = c.addr from BitVec.add_zero _] at hp0
  rw [h25] at hj0
  have hcn : NodeAt st'.data.dmem (h - 1) (some (g 29, 0)) c :=
    nodeAt_relink hB.2.1 ⟨(List.pairwise_append.mp hok.1).2.1, fun b hb => hok.2 b
      (List.mem_append_right _ hb)⟩ hp0 hj0 (hso.mono fun q hq => by
        rcases hcases q hq with ⟨hm0, ho⟩ | hr | hw'
        · exact .inl fun hin => not_built hB hm0 ho (inRegions_right hin)
        · exact .inl fun ⟨b, hb, hr'⟩ => not_apart_of hr hr' hnb6.2.1 (hok.2 b (List.mem_append_right _ hb))
            (hap6 b hb)
        · exact .inr hw')
  -- the node
  have hn0 := usize_wrote (o := 0) hm hb6 (by decide) w0
  have hl0 := word16_wrote (o := 538) hm hb6 (by decide) (by decide) w538
  have he0 := usize_wrote (o := 544) hm hb6 (by decide) w544
  rw [show off (g 29) 0 = g 29 from BitVec.add_zero _] at hn0
  rw [hp5, h25] at he0
  refine ⟨hrt', nodeAt_start ⟨fun h0 => absurd h0 (by omega), fun _ => rfl⟩ hn0 hl0
    fun c' hc' => by simp only [List.mem_singleton] at hc'; subst hc'; exact ⟨he0, hcn⟩, ?_⟩
  obtain ⟨-, -, bs, hperm, hl', hnew⟩ := hB
  refine ⟨bs, ?_, hl', fun b hb => (hnew b hb).kept hk⟩
  rw [List.nil_append, blocks_mk]
  simpa [Node.size] using hperm


/-- The ghosts at `il 0`: the count so far (30) the first clone's, the height (31) the children's
plus one. -/
def σib : List (Nat × Sym) := [(30, .var 27), (31, .bin .add .W64 (.var 26) (.lit 1))]

/-- `incq` of the children's height, not overflowing. -/
theorem add1_toNat {x : BitVec 64} (hx : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.lit 0)).eval
      (ib.envAt k g st.data) = false) (h26 : (g 26).toNat = x.toNat) (hg : g 26 = x) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  have hne : BinOp.apply .add .W64 x (BitVec.ofNat 64 1) ≠ BitVec.ofNat 64 0 := fun he => by
    have : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.lit 0)).eval
        (ib.envAt k g st.data) = true := by
      simp only [SBool.eval, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_eq]
      show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1) == BitVec.ofNat 64 0) = true
      rw [hg, he]; rfl
    rw [hx] at this; cases this
  rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq] at hne ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := x.isLt
  by_cases hx' : x.toNat + 1 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.mod_eq_of_lt hx']
  · exfalso; apply hne
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- **The node started**: a source without keys returns the node over its first child's clone; else
the internal loop at key `0`. -/
theorem ib_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ib (Pib rt σ0 m0 h n) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 h n m0 st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) (il 0) (Pil rt σ0 m0 h n 0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨h29, hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB⟩ := hA.p
  have hstd : Std0 ib = true := by decide +kernel
  have h4 : ib.rs[4]? = some (4, Node.size (edgesOf n)) := by
    rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
  have hsrc := src_at hpre hS hA hstd
  obtain ⟨hl11, hlen⟩ := nodeAt_len hsrc
  obtain ⟨hel, -⟩ := nodeAt_child hsrc hh
  have hload : (ib.envAt k g st.data).load 4 538 2 = BitVec.ofNat 64 (keysOf n).length :=
    ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) (by rw [Env.base_eq (src_region hA hpre h4)]; exact hlen)
        (by omega)
  have hb1 : (ib.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hstd (by decide), ← (base0 hA hstd).2.1]; rfl
  have hb5 : (ib.envAt k g st.data).regions[5]? = some (g 25, 544) := rfl
  have hb6 : (ib.envAt k g st.data).regions[6]? = some (g 29, 640) := rfl
  have hc0 : count c = count e0 := by unfold count; rw [hent]
  have hp6 : (Sym.ptr 6 0).eval (ib.envAt k g st.data) = g 29 := by
    show (ib.envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb6]; exact BitVec.add_zero _
  have hc26 : (g 26).toNat = h - 1 := h26
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wIb ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · -- no key: the node over the first child's clone, returned
    have hk0 : (keysOf n).length = 0 := by
      have : (SBool.cmp .eq .W16 (.load 4 538 2) (.lit 0)).eval (ib.envAt k g st.data) = true := hc.1
      simp only [SBool.eval, Sym.eval] at this
      rw [hload, cmp_eq16_zero (by omega)] at this
      simpa using this
    have h31 := add1_toNat (k := k) (st := st) hc.2.1 rfl rfl
    have hB' := start_inner hpre hS hh hA h25 hB hm (lim := [(0, 0, 192), (1, 0, 24), (5, 0, 8),
      (5, 536, 538), (6, 0, 8), (6, 538, 540), (6, 544, 552)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(0, 0, 192), (1, 0, 24), (5, 0, 8),
      (5, 536, 538), (6, 0, 8), (6, 538, 540), (6, 544, 552)]) (by decide +kernel)
    have r0 := usize_wrote (o := 0) (v := .ptr 6 0) hm hb1 (by decide) (by decide +kernel)
    have r8 := usize_wrote (o := 8) (v := .bin .add .W64 (.var 26) (.lit 1)) hm hb1 (by decide)
      (by decide +kernel)
    have r16 := usize_wrote (o := 16) (v := .var 27) hm hb1 (by decide) (by decide +kernel)
    rw [hp6, show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _] at r0
    change UsizeAt _ _ (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat at r8
    change UsizeAt _ _ (g 27).toNat at r16
    rw [h31, hc26, show h - 1 + 1 = h by omega] at r8
    rw [h27] at r16
    obtain ⟨a, keys, es⟩ := n
    simp only [keysOf, List.length_eq_zero_iff] at hk0
    subst hk0
    simp only [edgesOf, keysOf, List.length_nil, Nat.zero_add] at hel he0
    obtain ⟨e, rfl⟩ := List.length_eq_one_iff.mp hel
    simp only [List.getElem?_cons_zero, Option.some.injEq] at he0
    subst he0
    exact .done _ (.inl (exit_post hpre hS hA hstd (by decide +kernel) e1 e2 e3 e4 hB' r0 r8
      (by rw [count_mk]; simpa using r16)
      (entries_copy rfl (by simp [hent])) ((df_leaf hm).trans hdf)))
  · -- keys: the internal loop at key `0`
    have hk0 : 0 < (keysOf n).length := by
      have : (SBool.cmp .eq .W16 (.load 4 538 2) (.lit 0)).eval (ib.envAt k g st.data) = false := hc.1
      simp only [SBool.eval, Sym.eval] at this
      rw [hload, cmp_eq16_zero (by omega)] at this
      exact Nat.pos_of_ne_zero fun h0 => by rw [h0] at this; exact absurd this (by decide)
    have h31 := add1_toNat (k := k) (st := st) hc.2.1 rfl rfl
    have hB' := start_inner hpre hS hh hA h25 hB hm (lim := [(0, 0, 192), (5, 0, 8), (5, 536, 538),
      (6, 0, 8), (6, 538, 540), (6, 544, 552)]) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    obtain ⟨-, hnb5⟩ := built_live hB (List.mem_append_right _ (node_block c))
    have hsz := size_le (edgesOf c)
    refine .done _ (.inr ⟨_, hA.next (B := il 0) hm hpc (σ := σib) (p := 6)
      (lim := [(0, 0, 192), (5, 0, 8), (5, 536, 538), (6, 0, 8), (6, 538, 540), (6, 544, 552)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a ha => ?_) ⟨(df_leaf hm).trans hdf, hk0, σ, .mk (g 29) [] [c], ⟨hh, h26, h28, ?_, [], [c],
        rfl, by simp, ?_, ?_⟩, rfl, hB'⟩⟩)
    · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | ha
      · by_cases h5 : q.1 = 5
        · rw [h5, hb5, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have hq' : q.2.2 ≤ 544 := by
            have := List.all_eq_true.mp (by decide +kernel : (ib.dirty ++ [(0, 0, 192), (5, 0, 8),
              (5, 536, 538), (6, 0, 8), (6, 538, 540), (6, 544, 552)]).all
                (fun q => q.1 != 5 || decide (q.2.2 ≤ 544)) = true) q hq
            simpa [h5] using this
          have hnw : NoWrap c.addr (Node.size (edgesOf c)) := hnb5.2.1
          unfold NoWrap at hnw
          rw [h25] at h1 h2
          exact .inr (new_byte hnb5 ((inRange_iff (a := a) hnw).mpr ⟨by omega, by omega⟩))
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl)
            (l := (ib.dirty ++ [(0, 0, 192), (5, 0, 8), (5, 536, 538), (6, 0, 8), (6, 538, 540),
              (6, 544, 552)]).filter (·.1 != 5)) (by decide +kernel)
            ⟨q, List.mem_filter.mpr ⟨hq, by simpa using h5⟩, b, sz, hb, h1, h2⟩)
      · exact .inr ha
    · show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = h
      rw [h31, hc26]; omega
    · have hj : 0 < (edgesOf n).length := by omega
      rw [List.take_one, List.head?_eq_getElem?, he0]
      simp [hent]
    · show (g 27).toNat = count (.mk (g 29) [] [c])
      rw [h27, count_mk]
      simp [hc0]

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
