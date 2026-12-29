module

public import ProverAsm.Bus.X64.LayoutTables.Col.Alloc
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Col.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutCol

/-!
# `col` meets its contract

The leaf gets the one key (its buffer, length and capacity `1`) and the value, and the `Form` at RDI
its root, height `0` and length `1` (`blk2_step`): a one-key leaf whose entries are `col`'s term. The
cuts in order give `col_spec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Col

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutCol ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

sym_walk wBlk2 := run code (jumpTable code) cuts blk2.i blk2.S

/-- Where a run of `col` ends: the return with `ColPost`, or a stop entry. -/
def Done [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ ColPost rt S σ0 m0 st.data) ∨ AtStop st

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **The leaf and the `Form` stored, and the return.** -/
theorem blk2_step (hp : Placed code k) (hpre0 : ColPre rt S σ0 m0) (hS : 64 ≤ S)
    (hA : At2 k m0 64 (Out 64 [] σ0 S m0) (Hp σ0 m0) blk2 (PB2 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 m0) st := by
  have hT := hpre0.term
  have hC : Ctx 64 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, hn0, h21, h22, hval, σ2, hrt, hnb1, hnb2, hl⟩ := hA.p
  have hstd0 : Std0 64 blk2 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  obtain ⟨-, h5, -⟩ := base0 hA hstd0
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hb1 : (blk2.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
    rw [region_get hstd0 (by decide), ← h5]; rfl
  have hb5 : (blk2.envAt k g st.data).regions[5]? = some (g 21, 8) := rfl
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
  have l8 := usize_leaf (off := 8) (v := .lit 1) hm hb6 (by decide) (by decide +kernel)
  have l16 := usize_leaf (off := 16) (v := .ptr 5 0) hm hb6 (by decide) (by decide +kernel)
  have l24 := usize_leaf (off := 24) (v := .lit 1) hm hb6 (by decide) (by decide +kernel)
  have l272 := usize_leaf (off := 272) (v := .var 23) hm hb6 (by decide) (by decide +kernel)
  have l280 := usize_leaf (off := 280) (v := .var 24) hm hb6 (by decide) (by decide +kernel)
  have l288 := usize_leaf (off := 288) (v := .var 25) hm hb6 (by decide) (by decide +kernel)
  have l538 := bytes_at (off := 538) (w := 2) (v := .lit 1) hm hb6 (by decide) (by decide +kernel)
  -- the key's buffer: the index, kept
  have kb := known_byte hA hm (w := ⟨5, 0, 8, .var 4⟩) (by decide) hb5 (by decide) (by decide +kernel)
  have hkey : UsizeAt st'.data.dmem (g 21 + BitVec.ofNat 64 0) (reg m0 .rsi).toNat := by
    rw [← h4]
    refine usizeAt_of_bytes fun i hi => ?_
    have := kb i hi
    dsimp only at this
    rw [Nat.zero_add] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]
    exact this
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
  change UsizeAt _ _ 1 at r16 l8 l24
  change UsizeAt _ _ (g 23).toNat at l272
  change UsizeAt _ _ (g 24).toNat at l280
  change UsizeAt _ _ (g 25).toNat at l288
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at l0
  have hnw6 := hnb2.2.1
  unfold NoWrap at hnw6
  -- the leaf
  let n : Node := .mk (g 22) [(⟨1, g 21⟩, [(reg m0 .rsi).toNat], gpowRs (reg m0 .rdx).toNat)] []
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
        refine ⟨⟨⟨l8, ?_, ?_, le_refl _, by simp, hn0, h21⟩, fun j hj => ?_⟩, ?_⟩
        · show UsizeAt _ (g 22 + BitVec.ofNat 64 8 + BitVec.ofNat 64 8) _
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l16
        · show UsizeAt _ (g 22 + BitVec.ofNat 64 8 + BitVec.ofNat 64 16) _
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l24
        · match j, hj with
          | 0, _ => exact hkey
        · rw [← hval]
          refine esAt_of_limbs (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
          match j with
          | ⟨0, _⟩ => show UsizeAt _ (g 22 + BitVec.ofNat 64 272 + BitVec.ofNat 64 0) (g 23).toNat
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l272
          | ⟨1, _⟩ => show UsizeAt _ (g 22 + BitVec.ofNat 64 272 + BitVec.ofNat 64 8) (g 24).toNat
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l280
          | ⟨2, _⟩ => show UsizeAt _ (g 22 + BitVec.ofNat 64 272 + BitVec.ofNat 64 16) (g 25).toNat
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact l288
  -- the return
  refine .done _ (.inl ⟨e1, e2, σ2, n, ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1,
    exit_frame_res hT hC hA hstd0 (by decide +kernel) e4, fun a h => ?_, hrt'.1.2.2, hrt'.threads⟩,
    ⟨0, r0, r8, r16, hnode, ?_⟩, r8, ⟨?_, ?_, ?_⟩, notOwned_res hT hrt',
    (df_leaf hm).trans hdf, hrt'.hole⟩)
  · rcases hrt'.2 a h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [leaf_entries]; rfl
  · rw [leaf_blocks _ _ one_ne_zero]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨handed_of hC hnb2 hk, handed_of hC hnb1 hk⟩
  · rw [leaf_blocks _ _ one_ne_zero]
    have hd := hrt'.1.2.1.2.1
    unfold LiveDisjoint at hd
    rw [hl, List.pairwise_cons] at hd
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_singleton] at hb
    subst hb
    exact hd.1 _ (List.mem_cons_self ..)
  · rw [leaf_blocks _ _ one_ne_zero, hl]; rfl

/-- **`verifier::layout::col` meets its contract**, with `malloc`'s and `<E as Mul>::mul`'s
contracts for `Sr` bytes of stack and `Sr + 64` bytes for `col`. -/
theorem col_spec (hp : Placed code k) (hmal : MallocSpec rt Sr) (hmul : EMulSpec Sr)
    (hSr : Sr + 64 ≤ S) : ColSpec rt S := by
  intro σ0 m0 hpre
  have hS : 64 ≤ S := by omega
  have hl : Kraken.label! colLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hmal hSr hpre) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post1_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (blk1_step hp hmul hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (pow_step hp hmal hSr hpre hA) fun st ⟨g, hA⟩ => ?_
  refine Eventually.bind (post2_step hp hpre hS hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inr h)
  exact blk2_step hp hpre hS hA

end

end

/-- info: 'ProverAsm.Bus.X64.LayoutTables.Col.col_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms col_spec

end ProverAsm.Bus.X64.LayoutTables.Col
