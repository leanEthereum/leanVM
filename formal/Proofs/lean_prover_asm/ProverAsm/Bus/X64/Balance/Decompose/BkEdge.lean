module

public import ProverAsm.Bus.X64.Balance.Decompose.BlockIn
public import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.Cfg.Div
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
import ProverAsm.Witness.X64.Tramp.Run.Kit
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Commit.X64.Absorb.Div
import ProverAsm.Model.Layout.Stack

/-!
# `prove_balance`'s sides loop: from `cO s` to the side's first block

The leaf of `cO s`'s walk at a side with blocks reaches `cBk0 s` under `σO s` (`cBk_edge`): ghost 85 the side's
first block, 81 its index `0`, 82 to 84 the empty jobs, 88 and 89 `owners[s]`' buffer and length, 90 the owner
entry, 140 `.LCPI332_6`. The new regions (`fresh_bk`): 7 `.LCPI332_6` (`nib_facts`), 8 the block and 9 the owner
entry's tag, inputs (`input_region`). `BlkFacts` at block `0`: the leaf's conditions give the side nonempty and
`ζ`'s length the layout's `μ`, the forms are `BusForm::new`'s (`formsIn_new`), the jobs empty.

`cBk_of`: the block's words (ghosts 91 to 93, `At2.update`) make `cBk0 s` the loop's `cBk s` (`At2.reshape`).
`cO_walk`: `cO s`'s walk, the side's end (`cS_edge`) and its first block. Its two panics are never reached: `ζ`'s
length is every side's `μ` (`cO_mu_ok`, the pull side's by `LayoutBounded`), and a side with blocks has as many owners
(`cO_owners_ok`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (and15_toNat load_of_bytes)
open ProverAsm.Commit.X64.Absorb (and_self_apply eq_apply)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-- The block's words' ghosts (91 to 93) are free in `cBk0 s`. -/
theorem cBk0_free : ∀ s < 3, ∀ j ∈ [91, 92, 93],
    (∀ p ∈ (cBk0 s).rs, p.1 ≠ j) ∧ stFree (some j) (cBk0 s).S = true := by
  decide +kernel

/-- `cO s`'s walk's check, by part. -/
theorem cOChk_parts {s : Nat} {S1 S3 : SState} (h : cOChk s S1 S3 = true) :
    edgeOk2 [] (cO s) (cS s) 7 S1 limO = true ∧
      ((cO s).dirty ++ limO).all (covered [] [] (cO s) (cS s)) = true ∧
      edgeOk2 (σO s) (cO s) (cBk0 s) 7 S3 limO = true ∧
      ((cO s).dirty ++ limO).all (covered (σO s) [] (cO s) (cBk0 s)) = true := by
  simp only [cOChk, Bool.and_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

section
variable [Kraken.Labels] {env : Env} {s : Nat}

omit [Kraken.Labels] in
theorem σO_ge : ∀ q ∈ σO s, 81 ≤ q.1 := by
  intro q hq
  simp only [σO, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A ghost below 81 is the cut's. -/
theorem gO_lt {j : Nat} (hj : j < 81) : gOf (σO s) env j = env.vars j :=
  sv_eval_of (fun q hq he => by have := σO_ge q hq; omega) env

/-- A `test x, x` taken: `x` zero. -/
theorem cond_zero {x : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var x) (.var x)) (.lit 0)).eval env = true) : env.vars x = 0 := by
  simp only [SBool.eval, Sym.eval, and_self_apply, eq_apply, decide_eq_true_eq] at h
  exact BitVec.eq_of_toNat_eq h

/-- A `test x, x` not taken: `x` nonzero. -/
theorem cond_nz {x : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.var x) (.var x)) (.lit 0)).eval env = false) : env.vars x ≠ 0 :=
  fun h0 => by simp [SBool.eval, Sym.eval, and_self_apply, eq_apply, h0] at h

/-- A `cmp x, y; jne` not taken: `x = y`. -/
theorem cond_eq {x y : Nat}
    (h : (SBool.not (SBool.cmp .eq .W64 (.var x) (.var y))).eval env = false) : env.vars x = env.vars y := by
  simp only [SBool.eval, Sym.eval, eq_apply, Bool.not_eq_false', decide_eq_true_eq] at h
  exact BitVec.eq_of_toNat_eq h

/-- A `cmp x, y; je` taken: `x = y`. -/
theorem cond_true {x y : Sym} (h : (SBool.cmp .eq .W64 x y).eval env = true) : x.eval env = y.eval env := by
  simp only [SBool.eval, eq_apply, decide_eq_true_eq] at h
  exact BitVec.eq_of_toNat_eq h

/-- A `cmp x, y; je` not taken: `x ≠ y`. -/
theorem cond_ne {x y : Sym} (h : (SBool.cmp .eq .W64 x y).eval env = false) : x.eval env ≠ y.eval env :=
  fun he => by simp only [SBool.eval, eq_apply, he, decide_true, Bool.true_eq_false] at h

/-- A load compared with zero, not equal. -/
theorem cond_load {r o : Nat} (h : (SBool.cmp .eq .W64 (.lit 0) (.load r o 8)).eval env = false) :
    env.load r o 8 ≠ 0 :=
  fun h0 => by simp [SBool.eval, Sym.eval, eq_apply, h0] at h

/-- A `cmp x, y; jne` taken: `x ≠ y`. -/
theorem cond_not_eq {x y : Sym} (h : (SBool.not (SBool.cmp .eq .W64 x y)).eval env = true) :
    x.eval env ≠ y.eval env :=
  fun he => by simp [SBool.eval, eq_apply, he] at h

/-- A `cmp x, y; jae` taken: `y ≤ x`. -/
theorem cond_ge {x y : Sym} (h : (SBool.not (SBool.cmp .ult .W64 x y)).eval env = true) :
    (y.eval env).toNat ≤ (x.eval env).toNat := by
  change (!((low .W64 (x.eval env)).ult (low .W64 (y.eval env)))) = true at h
  rw [low_W64, low_W64, Bool.not_eq_true'] at h
  exact Nat.le_of_not_lt fun hl => by rw [BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr hl)] at h; cases h

/-- A `cmp x, y; ja` taken: `y < x`. -/
theorem cond_gt {x y : Sym}
    (h : ((SBool.cmp .ult .W64 x y).not.and (SBool.cmp .eq .W64 x y).not).eval env = true) :
    (y.eval env).toNat < (x.eval env).toNat := by
  change (!((low .W64 (x.eval env)).ult (low .W64 (y.eval env))) &&
    !(decide (low .W64 (x.eval env) = low .W64 (y.eval env)))) = true at h
  rw [low_W64, low_W64, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨h1, h2⟩ := h
  have hle : (y.eval env).toNat ≤ (x.eval env).toNat := Nat.le_of_not_lt fun hl => by
    rw [BitVec.ult_iff_lt.mpr (BitVec.lt_def.mpr hl)] at h1; cases h1
  exact Nat.lt_of_le_of_ne hle fun he => h2 (BitVec.eq_of_toNat_eq he.symm)

end

/-- **Side `s`'s owners**, one per block. -/
theorem sideOwners_len (a : BalanceArgs) {s : Nat} (hs : s < 3) :
    (sideOwners a s).length = (sideBlks a s).length := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  all_goals simp [sideOwners, ownersOfLayout, ownersOf, sideBlks, push, pull, count, sidesOf, frameworkPush,
    frameworkPull]

/-- **Side `s`'s offsets**, one per block. -/
theorem sideLay_offsets (a : BalanceArgs) {s : Nat} (hs : s < 3) :
    (sideLay a s).offsets.length = (sideBlks a s).length := by
  have key : ∀ bs : List Block, (layout bs).offsets.length = bs.length := fun bs =>
    (ProverAsm.Model.Layout.length_stackOffsets _).trans (List.length_map ..)
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact key (push a)
  · exact key (pull a)
  · exact key (count a)

/-- **Each side's `μ` is the push side's**: the pull side's by `LayoutBounded`, the count side's by the code. -/
theorem sideLay_mu {a : BalanceArgs} (hL : LayoutBounded a.L) {s : Nat} (hs : s < 3) :
    (sideLay a s).mu = (layout (push a)).mu := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · rfl
  · exact hL.2.2.2.2.2.2.1
  · rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A range of inputs as a new region**: data memory where the inputs are kept, not wrapping, apart from the frame
and the result, not outer memory. -/
theorem input_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {x : BitVec 64} {n : Nat}
    (hn : 0 < n) (hnw : NoWrap x n) (hin : ∀ i < n, a.inputs (x + BitVec.ofNat 64 i)) {d : DataMem}
    (hd : InputsKept a m0 d) :
    Mapped d x n ∧ NoWrap x n ∧ Apart x n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
      Apart x n (reg m0 .rdi) 120 ∧ ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i) :=
  ⟨fun i hi => by rw [hd _ (hin i hi)]; exact (input_facts h (hin i hi)).2.2, hnw,
    inputs_apart_frame h hS hn hnw hin, inputs_apart_res h hn hnw hin, fun i hi => input_not_out h (hin i hi)⟩

/-- **A cut's new regions** (from 7 of its `n`, regions 2 to `n` read-only, 0 and 1 the frame and the result), each
with its facts: born ones outer memory or not data memory at the entry, the others not outer memory. -/
theorem fresh_ro {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {n : Nat} (hlen : B.rs.length = n)
    (hro : ∀ r, 2 ≤ r → r < n → r ∈ B.ro) (h0 : (B.regions g)[0]? = some (g 17, fsz + 72))
    (h1 : (B.regions g)[1]? = some (g 5, 120))
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg m0 .rdi)
    (hnew : ∀ r, 7 ≤ r → ∀ b n', (B.regions g)[r]? = some (b, n') →
      Mapped d.dmem b n' ∧ NoWrap b n' ∧ Apart b n' (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
        Apart b n' (reg m0 .rdi) 120 ∧ (r ∉ B.born → ∀ i < n', ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i)) ∧
        (r ∈ B.born → ∀ i < n', Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) ∨
          m0.dmem.get? (b + BitVec.ofNat 64 i) = none)) :
    Fresh2 m0 d (Out σ0 S pool wp T sc a m0) B g 7 := by
  intro r hr b n' hb
  obtain ⟨hm, hnw, hf, hres, ho, hbo⟩ := hnew r hr b n' hb
  have hrn : r < n := Classical.byContradiction fun hc => by
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
    cases hb
  refine ⟨hm, hnw, fun r2 b2 n2 hne hb2 hro' => ?_, ho, hbo⟩
  have hr2 : r2 ∉ B.ro := hro'.resolve_left (not_not.mpr (hro r (by omega) hrn))
  have h2n : r2 < n := Classical.byContradiction fun hc => by
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
    cases hb2
  rcases Nat.lt_or_ge r2 2 with h2 | h2
  · obtain rfl | rfl : r2 = 0 ∨ r2 = 1 := by omega
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h17]
      exact hf
    · rw [h1, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h5]
      exact hres
  · exact absurd (hro r2 h2 h2n) hr2

/-- **A blocks loop's cut's new regions** (from 7 of its 10, all read-only, none born, regions 0 and 1 the frame and
the result), each with its facts. -/
theorem fresh_bk {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hlen : B.rs.length = 10)
    (hro : B.ro = c0.ro ++ [7, 8, 9]) (hborn : B.born = []) (h0 : (B.regions g)[0]? = some (g 17, fsz + 72))
    (h1 : (B.regions g)[1]? = some (g 5, 120))
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg m0 .rdi)
    (hnew : ∀ r, 7 ≤ r → ∀ b n, (B.regions g)[r]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
        Apart b n (reg m0 .rdi) 120 ∧ ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i)) :
    Fresh2 m0 d (Out σ0 S pool wp T sc a m0) B g 7 :=
  fresh_ro hlen (fun r h2 hr => by
      rw [hro]
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · exact List.mem_append_left _ (c0_ro_got r h7 h2)
      · exact List.mem_append_right _ (by interval_cases r <;> decide)) h0 h1 h17 h5
    fun r hr b n hb => by
      obtain ⟨hm, hnw, hf, hres, ho⟩ := hnew r hr b n hb
      exact ⟨hm, hnw, hf, hres, fun _ => ho, fun hb' => by rw [hborn] at hb'; cases hb'⟩

/-- **The blocks loop's facts on other ghosts** that agree below 91. -/
theorem blk_ghosts (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat}
    {acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)} (hs : s < 3)
    {g g' : Nat → BitVec 64} {d : MachineData} (hP : PSide rt S σ0 m0 a s jobsW (BlkFacts m0 a s b acc) g d)
    (hg : ∀ j < 91, g' j = g j) : PSide rt S σ0 m0 a s jobsW (BlkFacts m0 a s b acc) g' d :=
  PSide.keep h (by omega) hP hP.1 hP.2.1 (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
    (fun j hj => hg j (by omega)) (jobsW_ghosts (hg 82 (by omega)) (hg 84 (by omega))) fun _ _ _ _ _ _ _ hq => by
      simp only [BlkFacts, JobsAt, hg 81 (by omega), hg 85 (by omega), hg (57 + 7 * s) (by omega),
        hg 89 (by omega), hg 88 (by omega), hg (78 + s) (by omega), hg 82 (by omega), hg 83 (by omega),
        hg 84 (by omega)]
      exact hq

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **`cBk0 s`'s aliases**: `.LCPI332_6` at its label, the owner entry at `owners[s]`' buffer at index ghost 81. -/
theorem bk_aliases {s : Nat} {g : Nat → BitVec 64} {d : MachineData} (h140 : g 140 = nibAt)
    (h90 : g 90 = g 88 + (g 81 + g 81 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8) :
    ∀ q ∈ (cBk0 s).aliases, q.1.eval ((cBk0 s).envAt k g d) =
      ((cBk0 s).envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hr : ∀ r, ((cBk0 s).envAt k g d).base r = ((((cBk0 s).regions g)[r]?).map (·.1)).getD 0 := fun _ => rfl
  simp only [show (cBk0 s).aliases = [nibA, (ownerAddr, 9, 0)] from rfl, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · rw [hr, cBk0_regions]
    simp [nibA, Sym.eval, h140]
  · have hv : ((cBk0 s).envAt k g d).vars = g := rfl
    rw [hr, cBk0_regions]
    simp [ownerAddr, Sym.eval, BinOp.apply, hv, h90]

/-- **`owners[s]`' length** at `cO s`: region 7's word at `24 s + 16`. -/
theorem cO_owners (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st) :
    ((cO s).envAt k g st.data).load 7 (24 * s + 16) 8 = BitVec.ofNat 64 (sideOwners a s).length ∧
      (sideOwners a s).length < 2 ^ 64 := by
  have h28 : g 28 = ownersAt m0 := args_ofNat h hA.p.2.2.1 (k := 5) (by decide)
  have hb7 : ((cO s).envAt k g st.data).base 7 = ownersAt m0 := by
    have h7 : ((cO s).envAt k g st.data).regions[7]? = some (g 28, 72) := by
      show ((cO s).regions g)[7]? = _
      rw [Cut.regions_get, cO_rs, c0_rs]
      rfl
    rw [Env.base_eq h7, h28]
  obtain ⟨p, hp⟩ := owners_vec h hs
  obtain ⟨cap, -, -, h16, -⟩ := (hp _ hA.p.2.1).1
  simp only [off, off_off] at h16
  exact ⟨load_of_bytes fun i hi => by rw [hb7]; exact bytes_of_usizeAt h16 i hi, h16.1⟩

/-- **`cO s`'s first panic is never reached**: `ζ`'s length is side `s`'s `μ`. -/
theorem cO_mu_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st)
    (hc : (SBool.cmp .eq .W64 (.var 56) (.var (45 + 4 * s))).not.eval ((cO s).envAt k g st.data) = true) : False := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -⟩ := hA.p
  obtain ⟨-, -, h56, -, hzl, -, -, -, hsd, -⟩ := hDS
  obtain ⟨-, -, -, -, -, -, -, -, -, h45⟩ := hsd s hs
  refine cond_not_eq hc (BitVec.eq_of_toNat_eq ?_)
  show (g 56).toNat = (g (45 + 4 * s)).toNat
  rw [h56, h45, hzl]
  exact (sideLay_mu (pre_bounded h) hs).symm

/-- **`cO s`'s second panic is never reached**: a side with blocks has as many owners. -/
theorem cO_owners_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st)
    (h0 : (SBool.cmp .eq .W64 (.lit 0) (.load 7 (24 * s + 16) 8)).eval ((cO s).envAt k g st.data) = true)
    (h58 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var (58 + 7 * s)) (.var (58 + 7 * s))) (.lit 0)).eval
      ((cO s).envAt k g st.data) = false) : False := by
  obtain ⟨hl, hlt⟩ := cO_owners h hs hA
  have hz := cond_true h0
  have hn := cond_nz h58
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨-, hX2, -⟩ := hsd s hs
  have hpos : 0 < (sideOwners a s).length := by
    rw [sideOwners_len a hs, ← sideBlocks_len h hs, ← hX2]
    exact Nat.pos_of_ne_zero fun e => hn (BitVec.eq_of_toNat_eq e)
  simp only [Sym.eval] at hz
  rw [hl] at hz
  have := congrArg BitVec.toNat hz
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  omega

/-- **From `cO s` to the side's first block** (`cBk0 s`), the side nonempty (`g (58 + 7 s)` nonzero), `ζ`'s length
the layout's `μ`, `owners[s]` nonempty: `PBk s 0`. -/
theorem cBk_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st) {Sy : SState}
    (hm : Match ((cO s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cBk0 s).i))
    (hok : edgeOk2 (σO s) (cO s) (cBk0 s) 7 Sy limO = true)
    (hcv : ((cO s).dirty ++ limO).all (covered (σO s) [] (cO s) (cBk0 s)) = true)
    (h56 : g 56 = g (45 + 4 * s)) (h58 : g (58 + 7 * s) ≠ 0)
    (hown : ((cO s).envAt k g st.data).load 7 (24 * s + 16) 8 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk0 s) (PBk rt S σ0 m0 a s 0)
      (gOf (σO s) ((cO s).envAt k g st.data)) st' := by
  have hP := hA.p
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hlt : ∀ j < 81, gOf (σO s) ((cO s).envAt k g st.data) j = g j := fun j hj => gO_lt hj
  have h28 : g 28 = ownersAt m0 := args_ofNat h hP.2.2.1 (k := 5) (by decide)
  have hb7 : ((cO s).envAt k g st.data).base 7 = ownersAt m0 := by
    have h7 : ((cO s).envAt k g st.data).regions[7]? = some (g 28, 72) := by
      show ((cO s).regions g)[7]? = _
      rw [Cut.regions_get, cO_rs, c0_rs]
      rfl
    rw [Env.base_eq h7, h28]
  have hin : InputsKept a m0 st.data.dmem := hP.2.1
  obtain ⟨p, hp⟩ := owners_vec h hs
  obtain ⟨cap, -, h8, h16, -, -, -, hp8⟩ := (hp _ hin).1
  simp only [off, off_off] at h8 h16
  have hl88 : ((cO s).envAt k g st.data).load 7 (24 * s + 8) 8 = p := load_of_bytes fun i hi => by
    rw [hb7]
    have := bytes_of_usizeAt h8 i hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact this
  have hl89 : ((cO s).envAt k g st.data).load 7 (24 * s + 16) 8 = BitVec.ofNat 64 (sideOwners a s).length :=
    load_of_bytes fun i hi => by
      rw [hb7]
      exact bytes_of_usizeAt h16 i hi
  have hlen : 0 < (sideOwners a s).length := Nat.pos_of_ne_zero fun h0 => hown (by rw [hl89, h0]; rfl)
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  obtain ⟨hX, hX2, -⟩ := hsd s hs
  have hb0 : 0 < (sideBlks a s).length := by
    rw [← sideBlocks_len h hs, ← hX2]
    exact Nat.pos_of_ne_zero fun h0 => h58 (BitVec.eq_of_toNat_eq h0)
  have hP' : PBk rt S σ0 m0 a s 0 (gOf (σO s) ((cO s).envAt k g st.data)) st'.data :=
    psideO_leaf h hS (by omega) hA (region0 (cO_rs0 s) (base17 hA)) hA.p hm hw hlt
      (by simp only [jobsW, noW]; rfl)
      fun σ r cs L hDS hB hLk hq => by
        obtain ⟨-, -, h56', -, -, -, -, -, hsd', -⟩ := hDS
        obtain ⟨-, h58', -, -, -, -, -, -, -, h45⟩ := hsd' s hs
        have hnw : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
        refine ⟨?_, rfl, ?_, ?_, ?_, ?_, fun d' hd' i hi => ?_, ?_, ?_, ?_⟩
        · rw [← sideBlocks_len h hs, ← h58']
          exact Nat.pos_of_ne_zero fun h0 => h58 (BitVec.eq_of_toNat_eq h0)
        · show g (57 + 7 * s) = off (gOf (σO s) ((cO s).envAt k g st.data) (57 + 7 * s)) (40 * 0)
          rw [hlt _ (by omega)]
          simp
        · rw [← h56', h56]
          exact h45
        · show (((cO s).envAt k g st.data).load 7 (24 * s + 16) 8).toNat = _
          rw [hl89, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16.1]
        · exact hlen
        · show OptPairAt d' (off (((cO s).envAt k g st.data).load 7 (24 * s + 8) 8) (24 * i)) _
          rw [hl88]
          exact (hp d' hd').2 i hi
        · rw [hlt _ (by omega)]
          exact formsIn_new hnw (SideOk.keep hnw hLk (hq hs))
        · exact ⟨rfl, Nat.zero_le _, ⟨by unfold NoWrap; exact (by decide : (8 : Nat) + 16 * 0 ≤ 2 ^ 64),
            fun i hi => absurd hi (Nat.not_lt_zero _)⟩, fun _ => rfl⟩
        · show (((cO s).envAt k g st.data).load 7 (24 * s + 8) 8).toNat % 8 = 0
          rw [hl88]
          exact hp8
  have hin' : InputsKept a m0 st'.data.dmem := hP'.2.1
  have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine hA.next (σ := σO s) (p := 7) (lim := limO) hm hpc hok
    (fresh_bk (B := cBk0 s) rfl (cBk0_ro s) (cBk0_born s) (by rw [cBk0_regions]; rfl) (by rw [cBk0_regions]; rfl)
      ((hlt 17 (by decide)).trans (base17 hA)) ((hlt 5 (by decide)).trans (hA.fixed.regs .rdi))
      fun r hr b n hb => ?_)
    (bk_aliases rfl (by
      rw [show gOf (σO s) ((cO s).envAt k g st.data) 81 = 0 from rfl,
        show gOf (σO s) ((cO s).envAt k g st.data) 90 = gOf (σO s) ((cO s).envAt k g st.data) 88 from rfl]
      simp)) (fun q hq => ?_) (fun x hx => ?_) hP'
  · rw [cBk0_regions] at hb
    have hr10 : r < 10 := Classical.byContradiction fun hc => by
      rw [List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    obtain rfl | rfl | rfl : r = 7 ∨ r = 8 ∨ r = 9 := by omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
      exact ⟨fun i hi => hk' _ (hmap i hi), hnw, hfr, hres, hout⟩
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have e : off (sideBlocks m0 s).1 (40 * 0) = g (57 + 7 * s) := by rw [hX]; simp
      have hnw := block_nowrap h hs hb0
      rw [e] at hnw
      exact input_region h hS (by decide) hnw (fun i hi => by have := block_inputs h hs hb0 hi; rwa [e] at this)
        hin'
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show gOf (σO s) ((cO s).envAt k g st.data) 90 = p from hl88]
      refine input_region h hS (by decide) (by unfold NoWrap; have := p.isLt; omega)
        (fun i hi => inputs_words (m0 := m0) (n := 1) (fun j hj d hd => ?_) (by omega)) hin'
      obtain rfl : j = 0 := by omega
      obtain ⟨v, hv⟩ := OptPairAt.tag ((hp d hd).2 0 hlen)
      exact ⟨v, by simpa using hv⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cBk0 s) rfl ((hlt 17 (by decide)).trans (base17 hA))) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      show (BinOp.apply .and .W64 (nibAt + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

/-- **The block's words** (ghosts 91 to 93: its coordinates' buffer and count, `κ`) make `cBk0 s` the blocks loop's
`cBk s`. -/
theorem cBk_of (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState}
    (hB : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk0 s) (PBk rt S σ0 m0 a s b) g st) :
    ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g' st := by
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, L, -, -, -, -, -, -, -,
    hbf⟩ := hB.p
  obtain ⟨hlen, -, h85, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  have e : off (sideBlocks m0 s).1 (40 * b) = g 85 := by rw [h85, (hsd s hs).1]
  obtain ⟨⟨ptr, ⟨cap, -, h8, h16, -⟩, -⟩, h24, -⟩ := (side_blocks h hs hin).2 b hlen
  rw [e] at h8 h16 h24
  have hf := cBk0_free s hs
  have hB1 := hB.update (j := 91) (x := BitVec.ofNat 64 ptr.toNat) (by decide) (hf 91 (by simp)).1
    (hf 91 (by simp)).2 (fun _ => Iff.rfl) (blk_ghosts h hs hB.p fun j hj => setG_ne (by omega))
  have hB2 := hB1.update (j := 92) (x := BitVec.ofNat 64 ((sideBlks a s)[b]'hlen).coords.length) (by decide)
    (hf 92 (by simp)).1 (hf 92 (by simp)).2 (fun _ => Iff.rfl)
    (blk_ghosts h hs hB.p fun j hj => (setG_ne (by omega)).trans (setG_ne (by omega)))
  have hB3 := hB2.update (j := 93) (x := BitVec.ofNat 64 ((sideBlks a s)[b]'hlen).kappa) (by decide)
    (hf 93 (by simp)).1 (hf 93 (by simp)).2 (fun _ => Iff.rfl)
    (blk_ghosts h hs hB.p fun j hj => ((setG_ne (by omega)).trans (setG_ne (by omega))).trans (setG_ne (by omega)))
  refine ⟨_, hB3.reshape (ws := (cBk s).words) (al := (cBk s).aliases) (fun w hw i hi => ?_) ?_ hB3.p⟩
  · rcases List.mem_append.mp hw with hw | hw
    · exact hB3.m.known w hw i hi
    · simp only [blkW, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact usize_bytes h8 i hi
      · exact usize_bytes h16 i hi
      · exact usize_bytes h24 i hi
  · intro q hq
    simp only [show (cBk s).aliases = [nibA, (ownerAddr, 9, 0)] from rfl, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl
    · exact hB3.m.aliases _ _ _ rfl
    · exact hB3.m.aliases _ _ _ rfl

/-- **`cO s`'s walk**: the side's end at a side with no blocks (`cS s`, `PDec (s + 1)`), or its first block (`cBk s`,
`PBk s 0`). Its two panics are never reached (`cO_mu_ok`, `cO_owners_ok`). -/
theorem cO_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cO s) (PDec rt S σ0 m0 a s) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s 0) g st) st := by
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cO0 ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cO_mu_ok h hs hA hc.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, cS_edge h hS hs hA hm hpc (cOChk_parts w_cO0_ok).1
        (cOChk_parts w_cO0_ok).2.1 (cond_zero hc.1)⟩),
       fun _ ⟨_, hc, _⟩ => (cO_owners_ok h hs hA hc.1 hc.2.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (cBk_of h hs (cBk_edge h hS hs hA hm hpc
        (cOChk_parts w_cO0_ok).2.2.1 (cOChk_parts w_cO0_ok).2.2.2 (cond_eq hc.2.2.1) (cond_nz hc.2.1)
        (cond_load hc.1)))), trivial⟩
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cO1 ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cO_mu_ok h hs hA hc.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, cS_edge h hS hs hA hm hpc (cOChk_parts w_cO1_ok).1
        (cOChk_parts w_cO1_ok).2.1 (cond_zero hc.1)⟩),
       fun _ ⟨_, hc, _⟩ => (cO_owners_ok h hs hA hc.1 hc.2.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (cBk_of h hs (cBk_edge h hS hs hA hm hpc
        (cOChk_parts w_cO1_ok).2.2.1 (cOChk_parts w_cO1_ok).2.2.2 (cond_eq hc.2.2.1) (cond_nz hc.2.1)
        (cond_load hc.1)))), trivial⟩
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w_cO2 ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun _ ⟨_, hc, _⟩ => (cO_mu_ok h hs hA hc.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨_, cS_edge h hS hs hA hm hpc (cOChk_parts w_cO2_ok).1
        (cOChk_parts w_cO2_ok).2.1 (cond_zero hc.1)⟩),
       fun _ ⟨_, hc, _⟩ => (cO_owners_ok h hs hA hc.1 hc.2.1).elim,
       fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (cBk_of h hs (cBk_edge h hS hs hA hm hpc
        (cOChk_parts w_cO2_ok).2.2.1 (cOChk_parts w_cO2_ok).2.2.2 (cond_eq hc.2.2.1) (cond_nz hc.2.1)
        (cond_load hc.1)))), trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Decompose
