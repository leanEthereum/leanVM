module

public import ProverAsm.Commit.X64.Absorb.A8
public import ProverAsm.Commit.X64.Absorb.C13

/-!
# `MerkleBuilder::absorb`: from the claim to the swap of the block's flag

From `cO` to `c13` (`cO_step`), and from `c13` to `cX` (`c13_step`): the flags' count the blocks', the
block's index `first >> log2 n` below it, else a panic. At `cX` the block's flag is region 3, born: a byte
of the builder's flags' buffer or of the one `OnceLock::initialize` allocated (`OnceAt`), outer memory or
not data memory at the entry.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf load_usize)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- At `cX`: the claim's facts, the block's index `first >> log2 n` (ghost 27) below the blocks' count, the
`OnceLock`'s pointer (ghost 26) and count (the blocks'), CL `1` (ghost 28). -/
def PX [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  PO rt S σ0 m0 X Y st fp done first xs g d ∧ (g 27).toNat = first >>> (g 25).toNat ∧
    (g 27).toNat < (g 24).toNat ∧ UsizeAt d.dmem (off (reg m0 .rdi) 288) (g 26).toNat ∧
    UsizeAt d.dmem (off (reg m0 .rdi) 296) (g 24).toNat ∧ low .W8 (g 28) = low .W8 (BitVec.ofNat 64 1)

/-- The low byte of a byte merged in. -/
theorem low8_merge (v y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := by
  show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
  generalize BitVec.setWidth 8 y = z
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := z) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [show i < 64 by omega]
  exact h

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- A leaf that writes only the frame keeps memory off the stack. -/
theorem same_leaf (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) {X : BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s s' : MachineState} {Sy : SState}
    (hA : AtF k m0 fsz σ0 S X c P g s) (hrs : c.rs[0]? = some (17, fsz + 8))
    (hm : Match (c.envAt k g s.data) Sy s'.data) (hw : writesWithin Sy limF = true) :
    SameOutside s.data.dmem s'.data.dmem (scratchRet m0 S) :=
  (hm.sameOutside_within hA.wf hw).mono fun _ hl =>
    scratchRet_of_scratch (inLim_scratch hrt hS hA hrs (l := limF) (by decide) hl)

/-- The builder's `OnceLock` is off the stack. -/
theorem once_off (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) :
    ∀ i < 24, ¬scratchRet m0 S (off (reg m0 .rdi) 288 + BitVec.ofNat 64 i) := fun i hi => by
  simp only [off]; rw [addr_add]; exact (p_mine h (show 288 + i < 328 by omega)).2.2.1

/-- **From `cO` to `c13`**; under any step relation that takes the steps within `absorb`'s accesses. -/
theorem cO_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cO
      (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually tr (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13
        (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  have hrt := apre_rt h
  obtain ⟨hdf, hsh, hbl, hon, hkx⟩ := hA.p
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) wO ⟨trivial, trivial⟩ ?_
  refine ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact .done _ ⟨_, hA.nextF (B := c13) hm hpc (k0 := 18) (σ := []) (p := 3) (lim := limF) eO13_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eO13_cov h)) .inr)
    ⟨(df_leaf hm).trans hdf, hsh, hbl,
      hon.of_same hrt (same_leaf hrt hS hA rfl hm eO13_ww) (hm.kept_ro hA.wf) (once_off h) rfl,
      fun a ha hm0 => (same_leaf hrt hS hA rfl hm eO13_ww a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩⟩

/-- **From `cO` to `c13`** (`cO_stepR`). -/
theorem cO_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cO
      (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0) :
    Eventually (step1 Host.exe) (fun s =>
      ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13
        (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  cO_stepR lift_step1 hp h hS hA

/-- **From `c13` to `cX`**, for a block that fits (`MerkleFits`), under any step relation that takes the steps within
`absorb`'s accesses. The claim's panics are unreachable: the flags' count is the blocks' `N >> log2 n` (`w13P296`)
and the block's index `first >> log2 n` is below it (`w13P321`). -/
theorem c13_stepR {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Lift σ0 S m0 st np first xs tr) (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13
      (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
        (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  obtain ⟨hdf, hsh, hbl, hon, hkx⟩ := hA.p
  have hk64 := hbl.2.1
  obtain ⟨σ, ⟨f, nf⟩, -, -, ⟨-, hu0, hu8, hmapf⟩, hnw, hfl, hfn, hfs, -⟩ := id hon
  -- the block fits: its size `2^kb` (ghost 25 its log), the flags' count the blocks'
  have hff := fits_facts h hfit
  have h25 : (g 25).toNat = kb :=
    Nat.pow_right_injective (le_refl 2) (hbl.1.symm.trans (hsh.2.2.1.trans (fits_rows h hfit)))
  have hnf : nf = (g 24).toNat := by
    rcases hfp : fp with _ | ⟨f0, n0⟩
    · exact (hfn hfp).1
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (hfs _ hfp)
      rw [hff.2.2.2.1 f0 nf hfp, hbl.2.2.2.2, h25, Nat.shiftRight_eq_div_pow]
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hf4 : (g 4).toNat = first := by rw [h4]; exact apre_first h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb1 : (c13.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have l288 : (c13.envAt k g s0.data).load 1 288 8 = f := by
    rw [load_usize hb1 hu0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l296 : (c13.envAt k g s0.data).load 1 296 8 = BitVec.ofNat 64 nf := by
    refine load_usize hb1 ?_
    have := hu8
    simp only [off] at this
    rw [addr_add] at this
    exact this
  have hin := cut_in h hS hA rfl rfl rfl
  refine At2.walkR hlift hp hA hin (cuts := cuts) (jt := jumpTable code) w13 ⟨trivial, trivial, trivial, trivial⟩ ?_
  have hcnt : CmpOp.apply .eq .W64 ((c13.envAt k g s0.data).load 1 296 8) (g 24) = true := by
    rw [l296, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu8.1]
    exact hnf
  have hix : CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (g 4) (g 25)) (g 24) = true := by
    simp only [CmpOp.apply, low_W64]
    refine BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr ?_)
    rw [shr_toNat _ _ hk64, hf4, h25, hbl.2.2.2.2, h25, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hk := Nat.two_pow_pos kb
    calc first / 2 ^ kb < first / 2 ^ kb + 1 := Nat.lt_succ_self _
      _ = (first + 2 ^ kb) / 2 ^ kb := (Nat.add_div_right _ hk).symm
      _ ≤ st.numLeaves / 2 ^ kb := Nat.div_le_div_right hff.2.2.1
  refine ⟨fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨_, hcP, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the flags' count not the blocks'
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, Bool.not_eq_true'] at hcP
    exact absurd (hcnt.symm.trans hcP) (by decide)
  · -- the block's index past the flags
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, Bool.not_eq_true'] at hcP
    exact absurd (hix.symm.trans hcP.1) (by decide)
  -- the conditions: the flags' count the blocks', the block's index below it
  have hult := hc.1
  have heq := hc.2.1
  simp only [SBool.eval, Sym.eval, Bool.not_eq_false'] at hult heq
  rw [l296] at heq
  change CmpOp.apply .eq .W64 (BitVec.ofNat 64 nf) (g 24) = true at heq
  change CmpOp.apply .ult .W64 (BinOp.apply .shr .W64 (g 4) (g 25)) (g 24) = true at hult
  rw [eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu8.1] at heq
  simp only [CmpOp.apply, low_W64] at hult
  have hidx := BitVec.lt_def.mp (BitVec.ult_iff_lt.mp hult)
  -- the ghosts at `cX`
  generalize hg' : gOf σX (c13.envAt k g s0.data) = g' at *
  have e : ∀ j, j ≤ 25 → g' j = g j := fun j hj => by
    have h1 : (j == 26) = false := by simp; omega
    have h2 : (j == 27) = false := by simp; omega
    have h3 : (j == 28) = false := by simp; omega
    have h4 : (j == 29) = false := by simp; omega
    rw [← hg']; unfold gOf sv
    rw [show σX.lookup j = none by simp only [σX, List.lookup, h1, h2, h3, h4]]
    rfl
  have e26 : g' 26 = f := by rw [← hg']; exact l288
  have e27 : g' 27 = BinOp.apply .shr .W64 (g 4) (g 25) := by rw [← hg']; rfl
  have e29 : g' 29 = off f (g' 27).toNat := by
    rw [e27, ← hg']
    show BinOp.apply .add .W64 ((c13.envAt k g s0.data).load 1 288 8) (BinOp.apply .shr .W64 (g 4) (g 25)) = _
    rw [l288]
    simp only [BinOp.apply, low_W64, ext_W64, off, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hidx' : (g' 27).toNat < nf := by rw [e27, heq]; exact hidx
  have hsame := same_leaf hrt hS hA rfl hm eX_ww
  have hk : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hown0, -, -, -⟩ := hfl _ hidx'
  -- the flag: region 3
  have hcx : cX.regions g' = [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328),
      (gotAddr "memcpy", 8), (g' 29, 1)] := by
    have h3 : [(g 17, fsz + 8), (g 5, 328), (g 18, (8 : Nat))] = [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8),
        (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] := hreg
    show [(g' 17, fsz + 8), (g' 5, 328), (g' 18, 8), (g' 29, 1)] = _
    rw [e 17 (by decide), e 5 (by decide), e 18 (by decide)]
    exact congrArg (· ++ [(g' 29, 1)]) h3
  have hfr : Fresh2 m0 s.data (OutF σ0 S fsz m0 (Xa m0 st np up ups fp)) cX g' 3 := by
    refine fresh2_new (by rfl) (by decide) (by rw [hcx]; rfl) ?_ ?_ ?_ ?_
    · intro j hj
      rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e29]
      exact hk _ (hmapf _ hidx')
    · rw [e29]; exact NoWrap.shift hnw (by omega) (by omega)
    · intro r2 b2 n2 hne hr2 _
      rw [hcx] at hr2
      have hlt : r2 < 4 := by have := (List.getElem?_eq_some_iff.mp hr2).1; simpa using this
      have hr3 : [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (reg m0 .rdi, 328),
          (gotAddr "memcpy", 8)][r2]? = some (b2, n2) := by
        rw [← List.getElem?_append_left (l₂ := [(g' 29, 1)]) (by simp; omega)]; exact hr2
      have hok := aregs_ok h (List.mem_of_getElem? hr3)
      have hnw2 : NoWrap b2 n2 := hA.wf.noWrap r2 b2 n2 (by rw [hreg]; exact hr3)
      rw [e29]
      unfold Apart
      by_contra hc'
      have hnw1 : NoWrap (off f (g' 27).toNat) 1 := NoWrap.shift hnw (by omega) (by omega)
      unfold NoWrap at hnw1 hnw2
      obtain ⟨i, hi, hai⟩ := addr_of_range (b := b2) (a := off f (g' 27).toNat) (n := n2) (by omega) (by omega)
      obtain ⟨hmap, hout⟩ := hok.facts hrt hS hX hi
      rw [← hai] at hmap hout
      rcases hown0 with h0 | h0 | h0
      · exact hout (.inl h0)
      · unfold Unm at h0; rw [Option.isNone_iff_eq_none.mp h0] at hmap; cases hmap
      · exact hout (.inr (.inr h0))
    · intro j hj
      rw [show j = 0 by omega, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, e29]
      rcases hown0 with h0 | h0 | h0
      · exact .inl (.inl h0)
      · exact .inr (Option.isNone_iff_eq_none.mp h0)
      · exact .inl (.inr (.inr h0))
  refine .done _ ⟨g', ?_⟩
  rw [← hg'] at hfr ⊢
  refine hA.nextF (B := cX) hm hpc (k0 := 18) (σ := σX) (p := 3) (lim := limF) eX_ok hfr ?_
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eX_cov h)) .inr) ?_
  · intro q hq
    simp only [cX, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf σX (c13.envAt k g s0.data) 26) (gOf σX (c13.envAt k g s0.data) 27) =
      (cX.envAt k (gOf σX (c13.envAt k g s0.data)) s.data).base 3 + BitVec.ofInt 64 0
    rw [Env.base_eq (env := cX.envAt k (gOf σX (c13.envAt k g s0.data)) s.data)
      (b := gOf σX (c13.envAt k g s0.data) 29) (n := 1) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  · rw [hg']
    have e28 : g' 28 = BinOp.apply .merge .W8 ((c13.envAt k g s0.data).regs .rcx) (BitVec.ofNat 64 1) := by
      rw [← hg']; rfl
    have hoff : ∀ o i, o + i < 328 → ¬scratchRet m0 S (off (reg m0 .rdi) o + BitVec.ofNat 64 i) :=
      fun o i hi => by simp only [off]; rw [addr_add]; exact (p_mine h hi).2.2.1
    have hu8' : UsizeAt s0.data.dmem (off (reg m0 .rdi) 296) nf := by
      have := hu8; simp only [off] at this ⊢; rw [addr_add] at this; exact this
    refine ⟨⟨(df_leaf hm).trans hdf, hsh.of_eq fun j _ h2 => e j (by omega),
      hbl.of_eq (e 20 (by decide)) (e 24 (by decide)) (e 25 (by decide)),
      hon.of_same hrt hsame hk (once_off h) (e 24 (by decide)),
      fun a ha hm0 => (hsame a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e27, e 25 (by decide), shr_toNat _ _ hk64, hf4]
    · rw [e27, e 24 (by decide)]; exact hidx
    · rw [e26]
      exact ProverAsm.Bus.X64.UsizeAt.of_eq hu0 fun i hi => hsame _ (hoff 288 i (by omega))
    · rw [e 24 (by decide), ← heq]
      exact ProverAsm.Bus.X64.UsizeAt.of_eq hu8' fun i hi => hsame _ (hoff 296 i (by omega))
    · rw [e28]; exact low8_merge _ _

/-- **From `c13` to `cX`** (`c13_stepR`). -/
theorem c13_step (hp : Placed code k) (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) c13
      (PO rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    {kb : Nat} (hfit : MerkleFits (reg m0 .rdi) kb first xs.length m0.dmem) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
        (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s) s0 :=
  c13_stepR lift_step1 hp h hS hA hfit

end

end

end ProverAsm.Commit.X64.Absorb
