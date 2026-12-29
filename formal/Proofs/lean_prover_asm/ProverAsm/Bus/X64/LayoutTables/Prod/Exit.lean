module

public import ProverAsm.Bus.X64.LayoutTables.Prod.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Prod.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd

/-!
# `prod` meets its contract

After `malloc(544)` a null block ends at `handle_alloc_error` (`post2_step`). The leaf gets the one key
(its buffer, length and capacity `2`) and the value, and the `Form` at RDI its root, height `0` and length
`1` (`blk2_step`): a one-key leaf whose entries are `prod`'s term. The cuts in order, with the loop
(`loop`), give `prod_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Prod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutProd ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

sym_walk wPost2 := run code (jumpTable code) cuts post2.i post2.S

sym_walk wBlk2 := run code (jumpTable code) cuts blk2.i blk2.S

/-- Where a run of `prod` ends: the return with `ProdPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ProdPost rt S σ0 m0 st.data) ∨ AtStop st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-! ## After `malloc(544)` -/

/-- **After `malloc(544)`**: a null block ends at `handle_alloc_error`; a block is the leaf. -/
theorem post2_step (hp : Placed code k) (hpre0 : ProdPre rt S σ0 m0) (hS : 144 ≤ S)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) blk2 (PB2 rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, hn0, h8, hkey, hval, σ2, hrt, hnb1, hcase⟩ := hA.p
  have hstd0 : Std0 144 post2 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 22 ≠ 0 := fun h => by
      have := (zero_test (.var 22) hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8'⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    have hb5 : (blk2.regions (gOf [] (post2.envAt k g st.data)))[5]? = some (g 21, 16) := rfl
    refine .done _ (.inr ⟨_, hA.next (B := blk2) hm hpc (σ := []) (p := 6) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8]) (by decide) (frame0 (by decide +kernel) (base17 hA)))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hn0, h8, h8', hkey, hval, σ2, hrt.frame (R := fun _ => False)
        (fun a _ => hsame a) hk (holeKept_of_match hm hA.wf rfl) (fun _ h => h.elim) (fun _ _ _ _ h => h),
        hnb1.kept hk, hnb', hl⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 22) (n := 544) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 6 := by
        have := regions_lt (B := blk2.toCut) hb2
        have : blk2.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r2 5 with h5 | h5
      · have hb2' : (post2.envAt k g st.data).regions[r2]? = some (b2, n2) := by
          rw [← region_same (c := post2) (c' := blk2) (d' := st'.data) hstd0 (by decide +kernel) h5]
          exact hb2
        obtain ⟨hn2, he2⟩ := reg0_ok hC hstd h5 hb2'
        exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
      · obtain rfl : r2 = 5 := by omega
        rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb2
        have hd := hrt.1.2.1.2.1
        unfold LiveDisjoint at hd
        rw [hl, List.pairwise_cons] at hd
        exact hd.1 _ (List.mem_cons_self ..)
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The leaf and the return -/

omit [Host] in
/-- A word at `o + j` from `a`, as `j` from `a + o`. -/
theorem leaf_word {d : DataMem} {a : BitVec 64} {o j v : Nat} (h : UsizeAt d (a + BitVec.ofNat 64 (o + j)) v) :
    UsizeAt d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 j) v := by
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The leaf and the `Form` stored, and the return.** -/
theorem blk2_step (hp : Placed code k) (hpre0 : ProdPre rt S σ0 m0) (hS : 144 ≤ S)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) blk2 (PB2 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, hn0, h21, h22, hkey, hval, σ2, hrt, hnb1, hnb2, hl⟩ := hA.p
  have hstd0 : Std0 144 blk2 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  obtain ⟨-, h5, -⟩ := base0 hA hstd0
  have hb1 : (blk2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hstd0 (by decide), ← h5]; rfl
  have hb5 : (blk2.envAt k g st.data).regions[5]? = some (g 21, 16) := rfl
  have hb6 : (blk2.envAt k g st.data).regions[6]? = some (g 22, 544) := rfl
  have hblk : ∀ r, 5 ≤ r → ∀ b n, (blk2.envAt k g st.data).regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ2.own (b + BitVec.ofNat 64 i) := fun r hr b n hb => by
    have hr7 : r < 7 := by
      have := regions_lt (B := blk2.toCut) (g' := g) hb
      have : blk2.rs.length = 7 := rfl
      omega
    rcases (show r = 5 ∨ r = 6 by omega) with rfl | rfl
    · rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact blk_ok hrt (by norm_num) (by rw [hl]; simp) hnb1
    · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact blk_ok hrt (by norm_num) (by rw [hl]; simp) hnb2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := [(1, 0, 24), (6, 0, 544)]) (by decide +kernel)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtOk rt σ0 m0 σ2 st'.data :=
    rtOk_leaf hC hA hstd hm (lim := [(1, 0, 24), (6, 0, 544)]) (by decide +kernel) (by decide +kernel)
      hrt hblk
  -- the result's words
  have r0 := usize_leaf (off := 0) (v := .ptr 6 0) hm hb1 (by decide) (by decide +kernel)
  have r8 := usize_leaf (off := 8) (v := .lit 0) hm hb1 (by decide) (by decide +kernel)
  have r16 := usize_leaf (off := 16) (v := .lit 1) hm hb1 (by decide) (by decide +kernel)
  -- the leaf's words
  have l0 := usize_leaf (off := 0) (v := .lit 0) hm hb6 (by decide) (by decide +kernel)
  have l8 := usize_leaf (off := 8) (v := .lit 2) hm hb6 (by decide) (by decide +kernel)
  have l16 := usize_leaf (off := 16) (v := .ptr 5 0) hm hb6 (by decide) (by decide +kernel)
  have l24 := usize_leaf (off := 24) (v := .lit 2) hm hb6 (by decide) (by decide +kernel)
  have l272 := usize_leaf (off := 272) (v := .var 23) hm hb6 (by decide) (by decide +kernel)
  have l280 := usize_leaf (off := 280) (v := .var 24) hm hb6 (by decide) (by decide +kernel)
  have l288 := usize_leaf (off := 288) (v := .var 25) hm hb6 (by decide) (by decide +kernel)
  have l538 := bytes_at (off := 538) (w := 2) (v := .lit 1) hm hb6 (by decide) (by decide +kernel)
  -- the key's buffer: `min(a, b)` and `max(a, b)`, kept
  have kb0 := known_byte hA hm (w := ⟨5, 0, 8, .var 30⟩) (by decide) hb5 (by decide) (by decide +kernel)
  have kb8 := known_byte hA hm (w := ⟨5, 8, 8, .var 31⟩) (by decide) hb5 (by decide) (by decide +kernel)
  have hk0 : UsizeAt st'.data.dmem (g 21 + BitVec.ofNat 64 (8 * 0))
      (min (reg m0 .rsi).toNat (reg m0 .rdx).toNat) := by
    rw [← hkey.1]
    exact usizeAt_of_bytes fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kb0 i hi
  have hk8 : UsizeAt st'.data.dmem (g 21 + BitVec.ofNat 64 (8 * 1))
      (max (reg m0 .rsi).toNat (reg m0 .rdx).toNat) := by
    rw [← hkey.2]
    exact usizeAt_of_bytes fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kb8 i hi
  have e0 : BitVec.ofInt 64 0 = 0#64 := rfl
  have hp6 : (Sym.ptr 6 0).eval (blk2.envAt k g st.data) = g 22 := by
    show (blk2.envAt k g st.data).base 6 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb6, e0, BitVec.add_zero]
  have hp5 : (Sym.ptr 5 0).eval (blk2.envAt k g st.data) = g 21 := by
    show (blk2.envAt k g st.data).base 5 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb5, e0, BitVec.add_zero]
  rw [hp6, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at r0
  rw [hp5] at l16
  change UsizeAt _ _ 0 at r8 l0
  change UsizeAt _ _ 1 at r16
  change UsizeAt _ _ 2 at l8 l24
  change UsizeAt _ _ (g 23).toNat at l272
  change UsizeAt _ _ (g 24).toNat at l280
  change UsizeAt _ _ (g 25).toNat at l288
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  have hnw6 := hnb2.2.1
  unfold NoWrap at hnw6
  -- the leaf
  let n : Node := .mk (g 22)
    [(⟨2, g 21⟩, [min (reg m0 .rsi).toNat (reg m0 .rdx).toNat, max (reg m0 .rsi).toNat (reg m0 .rdx).toNat],
      gpowRs (expo m0))] []
  have hnode : NodeAt st'.data.dmem 0 none n := by
    unfold NodeAt
    refine ⟨by simp, ⟨fun t ht => ?_, ?_⟩, l0, fun i hi => ?_, fun _ => rfl,
      fun h => absurd h (by decide)⟩
    · show (st'.data.dmem.get? (g 22 + BitVec.ofNat 64 538 + BitVec.ofNat 64 t)).isSome = true
      rw [l538 t ht]; rfl
    · unfold wordOf
      rw [show List.range 2 = [0, 1] from rfl]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have b0 := l538 0 (by decide)
      have b1 := l538 1 (by decide)
      rw [show off (g 22) 538 + BitVec.ofNat 64 0 = g 22 + BitVec.ofNat 64 538 + BitVec.ofNat 64 0 from rfl,
        show off (g 22) 538 + BitVec.ofNat 64 1 = g 22 + BitVec.ofNat 64 538 + BitVec.ofNat 64 1 from rfl,
        b0, b1]
      simp [Sym.eval, byteOf]
    · match i, hi with
      | 0, _ =>
        refine ⟨⟨⟨l8, leaf_word l16, leaf_word l24, le_refl _, by simp, hn0, h21⟩, fun j hj => ?_⟩, ?_⟩
        · match j, hj with
          | 0, _ => exact hk0
          | 1, _ => exact hk8
        · rw [← hval]
          refine esAt_of_limbs (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
          match j with
          | ⟨0, _⟩ => exact leaf_word (j := 0) l272
          | ⟨1, _⟩ => exact leaf_word (j := 8) l280
          | ⟨2, _⟩ => exact leaf_word (j := 16) l288
  -- the return
  refine .done _ (.inl ⟨e1, e2, σ2, n, ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1,
    exit_frame_res hT hC hA hstd0 (by decide +kernel) e4, fun a h => ?_, hrt'.1.2.2, hrt'.threads⟩,
    ⟨0, r0, r8, r16, hnode, ?_⟩, ⟨?_, ?_, ?_⟩, notOwned_res hT hrt', r8,
    (df_leaf hm).trans hdf, hrt'.hole⟩)
  · rcases hrt'.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [leaf_entries]; rfl
  · rw [leaf_blocks _ _ (by decide)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨handed_of hC hnb2 hk, handed_of hC hnb1 hk⟩
  · rw [leaf_blocks _ _ (by decide)]
    have hd := hrt'.1.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hl, List.pairwise_cons] at hd
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hd.1 _ (List.mem_cons_self ..)
  · rw [leaf_blocks _ _ (by decide), hl]; rfl

/-- **`verifier::layout::prod` meets its contract**, with `malloc`'s, `<E as Mul>::mul`'s and
`E::square`'s contracts for `Sr` bytes of stack and `Sr + 144` bytes for `prod`; the exponent any `u64`. -/
theorem prod_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hmul : EMulSpec Sr)
    (hsq : ESquareSpec Sr) (hSr : Sr + 144 ≤ S) : ProdSpec rt S := by
  intro σ0 m0 hpre
  have hS : 144 ≤ S := by omega
  have hl : Kraken.label! prodLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  have post2_on : ∀ st, (∃ g, At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g st (rtRel σ0.own)) →
      Eventually (step1 Host.exe) (Done rt S σ0 m0) st := fun st ⟨g, hA⟩ => by
    refine Eventually.bind (post2_step hp hpre hS hA) fun st h => ?_
    obtain h | ⟨g, hA⟩ := h
    · exact .done _ (.inr h)
    exact blk2_step hp hpre hS hA
  refine Eventually.bind (blk1_step hp hmal hSr hpre hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact post2_on st h
  exact Eventually.bind (loop hp hmal hmul hsq hSr hpre (ctr g) g st hA rfl) post2_on

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Prod.prod_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prod_spec

end ProverAsm.Bus.X64.LayoutTables.Prod
