module

public import ProverAsm.Bus.X64.Balance.Decompose.Coords
public import ProverAsm.Bus.X64.Balance.Decompose.WalkClaims
import ProverAsm.Bus.X64.Balance.Decompose.BkEnd
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.Reg
import ProverAsm.Commit.X64.Absorb.Div
import Elf.X64.Sym.LinSound

/-!
# `prove_balance`'s blocks loop: the coordinates loop's own leaves

`kq_next`: a leaf that writes nothing, into a cut of the blocks loop whose new regions (from 8) are read-only, each
with its facts (`RgOk`).

The coordinates loop's leaves that write nothing and read no claim or job:

- `cK s` (coordinate `i`, `PK s b i`) to the loop's step `cKs s` (`PKs s b i`, the coordinate's jobs added, none at a
  tag not `1` or `2`) or to `cKv s` (`PKv s b i`, a `Col` or `Scaled` coordinate, its tag and column region 8);
- `cKs s` to the blocks loop's head (`PH s b`, `i + 1` the coordinates' count) or to `cK s` at `i + 1`.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (and15_toNat)
open ProverAsm.Commit.X64.Absorb (eq_apply)
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

/-! ## The model -/

/-- The column a `Col` or `Scaled` coordinate names. -/
def colOf : Coord → Option Nat
  | .col i => some i
  | .scaled i _ => some i
  | _ => none

theorem coordJob_none {cs : List ColumnClaim} {pt : List E} {κ : Nat} {js : List (Nat × Nat)} {c : Coord}
    (h : colOf c = none) : coordJob cs pt κ js c = js := by
  cases c <;> simp_all [colOf, coordJob]

/-- **A coordinate's jobs**: coordinate `i`'s added to the first `i`'s. -/
theorem kJobs_succ {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} {b i : Nat}
    (hi : i < (blkOf a s b).coords.length) :
    kJobs a r s cs b (i + 1) = coordJob cs (r.2.2.take (blkOf a s b).kappa) (blkOf a s b).kappa
      (kJobs a r s cs b i) (blkOf a s b).coords[i] := by
  rw [kJobs, kJobs, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

/-- **A `None` block's pass**: the forms as they were, the jobs all its coordinates'. -/
theorem blocksRun_none {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} {b : Nat}
    (hb : b < (sideBlks a s).length) (hown : (sideOwners a s).getD b none = none) :
    blocksRun a r s cs (b + 1) = ((blocksRun a r s cs b).1, kJobs a r s cs b (blkOf a s b).coords.length) := by
  rw [blocksRun_succ hb, kJobs, List.take_length, blkOf_eq hb]
  simp only [decomposeStep, hown]

/-- Coordinate `i` of the `Coord`s at `p`, `32 i` bytes on. -/
theorem _root_.ProverAsm.Contract.Bus.Balance.CoordsAt.get {d : DataMem} : ∀ {p : BitVec 64} {cs : List Coord} {i : Nat} (h : CoordsAt d p cs)
    (hi : i < cs.length), CoordAt d (off p (32 * i)) cs[i]
  | p, c :: cs, 0, h, _ => by simpa [off] using h.1
  | p, c :: cs, i + 1, h, hi => by
    have := ProverAsm.Contract.Bus.Balance.CoordsAt.get h.2 (i := i) (by simp at hi; omega)
    rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + 32 * i = 32 * (i + 1) by omega] at this
    exact this

/-- `x + (y << 5)`, `y` holding `n`: `32 n` bytes on. -/
theorem shl5_off {x y : BitVec 64} {n : Nat} (hy : y.toNat = n) :
    BinOp.apply .add .W64 x (BinOp.apply .shl .W64 y (BitVec.ofNat 64 5)) = off x (32 * n) := by
  obtain rfl : y = BitVec.ofNat 64 n := by rw [← hy, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [NativeRustcX64.Sym.Lin.shl_apply _ (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 5 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_mul, off,
    Nat.mul_comm]

theorem off_succ32 (x : BitVec 64) (n : Nat) : BitVec.ofNat 64 32 + off x (32 * n) = off x (32 * (n + 1)) := by
  rw [off, off, BitVec.add_comm (BitVec.ofNat 64 32), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 32 * n + 32 = 32 * (n + 1) by omega]

/-- A range inside one that does not wrap does not wrap. -/
theorem nowrap_sub {x : BitVec 64} {n o m : Nat} (h : NoWrap x n) (hm : o + m ≤ n) : NoWrap (off x o) m := by
  unfold NoWrap at *
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact Nat.le_of_lt (off x o).isLt
  · have ho : x.toNat + o < 2 ^ 64 := by omega
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt ho]
    omega

/-- **A `Col` or `Scaled` coordinate's column**, the `usize` 8 bytes on. -/
theorem _root_.ProverAsm.Contract.Bus.Balance.CoordAt.col {d : DataMem} {x : BitVec 64} {c : Coord} (h : CoordAt d x c) {v : Nat} (hv : colOf c = some v) :
    UsizeAt d (off x 8) v := by
  cases c with
  | col i => cases hv; exact h.2
  | scaled i k => cases hv; exact h.2.1
  | _ => cases hv

/-! ## The facts -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **At the coordinates loop's step** (`cKs s`), coordinate `i`'s jobs added. -/
def PKs (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW (KFacts m0 a s b i (i + 1))

/-- **At a `Col` or `Scaled` coordinate** (`cKv s`). -/
def PKv (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW fun r cs L g d =>
    KFacts m0 a s b i i r cs L g d ∧ ∃ c, colOf ((blkOf a s b).coords.getD i .index) = some c

end

theorem KFacts.dmem [Kraken.Labels] {m0 : MachineData} {a : BalanceArgs} {s b i j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d d' : MachineData}
    (hd : d'.dmem = d.dmem) (h : KFacts m0 a s b i j r cs L g d) : KFacts m0 a s b i j r cs L g d' := by
  unfold KFacts BlkFacts at *
  rw [hd]
  exact h

/-- The facts a cut's new region needs (`fresh_ro`), born (`bn`) or not. -/
def RgOk [Kraken.Labels] (σ0 : RtState) (S : Nat) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (a : BalanceArgs)
    (m0 : MachineData) (d : DataMem) (x : BitVec 64) (n : Nat) (bn : Bool) : Prop :=
  Mapped d x n ∧ NoWrap x n ∧ Apart x n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
    Apart x n (reg m0 .rdi) 120 ∧ (bn = false → ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i)) ∧
    (bn = true → ∀ i < n, Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i) ∨
      m0.dmem.get? (x + BitVec.ofNat 64 i) = none)

/-- An input region's facts. -/
theorem RgOk.of_input [Kraken.Labels] {σ0 : RtState} {S : Nat} {pool wp : BitVec 64} {T : Nat} {sc : Scratches}
    {a : BalanceArgs} {m0 : MachineData} {d : DataMem} {x : BitVec 64} {n : Nat}
    (h : Mapped d x n ∧ NoWrap x n ∧ Apart x n (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧
      Apart x n (reg m0 .rdi) 120 ∧ ∀ i < n, ¬Out σ0 S pool wp T sc a m0 (x + BitVec.ofNat 64 i)) :
    RgOk σ0 S pool wp T sc a m0 d x n false :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ => h.2.2.2.2, fun h => by cases h⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A side's facts across a leaf that writes nothing**, the ghosts below 85 kept (so the jobs' block). -/
theorem PSide.quiet (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s : Nat} (hs : s < 3)
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hQd : ∀ r cs L g (d d' : MachineData), d'.dmem = d.dmem → Q r cs L g d → Q r cs L g d')
    (hP : PSide rt S σ0 m0 a s jobsW Q g d) (hdm : d'.dmem = d.dmem) (hdf : d'.df = d.df)
    (hg : ∀ j < 85, g' j = g j)
    (hQ : ∀ σ r cs L, DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d' → Blocks (widen a σ0) m0 σ d' (jobsW g ++ claimsW g ++ L) →
      ClaimsIn d'.dmem (claimsW g ++ L) g cs → Q r cs L g d' → Q' r cs L g' d') :
    PSide rt S σ0 m0 a s jobsW Q' g' d' := by
  have hP1 : PSide rt S σ0 m0 a s jobsW (fun r cs L g d => ClaimsIn d.dmem (claimsW g ++ L) g cs ∧ Q r cs L g d) g
      d' := by
    obtain ⟨h1, h2, h3, σ, hrt, h4, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, h8, h9, hW, h10,
      h11, h12, h13, hq⟩ := PSideG.same hQd hP hdm hdf
    exact ⟨h1, h2, h3, σ, hrt, h4, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, h8, h9, hW, h10,
      h11, h12, h13, h11.mono (fun _ h => h) fun _ h => List.mem_append_right _ h, hq⟩
  exact PSideG.keep h (by omega) hP1 hP1.1 hP1.2.1 (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
    (fun j hj => hg j (by omega)) (jobsW_ghosts (hg 82 (by decide)) (hg 84 (by decide)))
    (claimsW_ghosts (hg 34 (by decide)) (hg 35 (by decide)))
    fun σ r cs L hDS hB _ hq => hQ σ r cs L hDS hB hq.1 hq.2

/-- A side's facts: the inputs kept; the blocks, the claims (within them), the data and its own facts. -/
theorem PSide.parts {s : Nat} {W : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSide rt S σ0 m0 a s W Q g d) :
    InputsKept a m0 d.dmem ∧ ∃ σ r cs L, Blocks (widen a σ0) m0 σ d (W g ++ (claimsW g ++ L)) ∧
      ClaimsIn d.dmem (W g ++ (claimsW g ++ L)) g cs ∧ DecStatic a (widen a σ0) m0 r.1 r.2.1 r.2.2 σ g d ∧ Q r cs L g d := by
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, -, -, -, hS, -, -, cs, -, -, L, -, -, -, hB, hC, -, -, hq⟩ := hP
  exact ⟨hin, σ, (w, beta, zeta), cs, L, by rw [← List.append_assoc]; exact hB,
    hC.mono (fun _ h => List.mem_append_right _ h) fun _ h => List.mem_append_right _ (List.mem_append_right _ h),
    hS, hq⟩

omit [Host] in
theorem c0_rs : c0.rs = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)] := rfl

/-- `.LCPI332_6`'s ghost at a cut with its regions and aliases (region 7, `nibA`). -/
theorem cut_nib {B : Cut2} {extra : List (Nat × Nat)} (hBrs : B.rs = c0.rs ++ (140, 16) :: extra)
    (hBal : B.S.aliases.lookup (.label ".LCPI332_6") = some (7, 0)) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H B P g st) : g 140 = nibAt := by
  have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 hBal
  have : (B.envAt k g st.data).regions[7]? = some (g 140, 16) := by
    show (B.regions g)[7]? = _
    rw [Cut.regions_get, hBrs, c0_rs]
    rfl
  rw [Env.base_eq this, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
  exact hal.symm

/-- `.LCPI332_6`'s ghost at a cut of the blocks loop. -/
theorem bCut_nib {s i : Nat} {blk : Sym} {extra : List (Nat × Nat)} {regs : List (Reg64 × Sym)}
    {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {born : List Nat} {ret : Nat}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (bCut s i blk extra regs words ro al born ret) P g st) :
    g 140 = nibAt :=
  cut_nib rfl rfl hA

/-- **A cut of the blocks loop's aliases and bounds** (`B`, as `bCut` makes it): `.LCPI332_6` at region 7 and
16-aligned, the frame's alignment, under ghosts with the frame at 17 and `.LCPI332_6` at 140. -/
theorem bCut_ab (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {B : Cut2} {extra : List (Nat × Nat)}
    (hBrs : B.rs = c0.rs ++ (140, 16) :: extra) {al : List (Sym × Nat × Int)} (hBal : B.aliases = nibA :: al)
    (hBbd : B.bounds = alignD ++ [alignFact 7 16]) {g' : Nat → BitVec 64} {d : MachineData}
    (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 fsz) (h140 : g' 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    (∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  have hreg : ∀ r, (B.regions g')[r]? =
      ((c0.rs ++ (140, 16) :: extra)[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    fun r => (Cut.regions_get B.toCut g' r).trans (by rw [hBrs])
  have h7 : (B.regions g')[7]? = some (g' 140, 16) := by rw [hreg, c0_rs]; rfl
  have h0 : B.rs[0]? = some (17, fsz + 72) := by rw [hBrs, c0_rs]; rfl
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [hBal, List.mem_cons] at hq
    rcases hq with rfl | hq
    swap
    · exact hal q hq
    show (Kraken.Labels.label! ".LCPI332_6").toBitVec = (B.envAt k g' d).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq h7, BitVec.ofInt_ofNat, BitVec.add_zero, h140]
  · rw [hBbd] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := B) h0 h17) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      show (BinOp.apply .and .W64 ((B.envAt k g' d).base 7 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq h7, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, h140, (nib_facts h hS).2.2.2.1]
      decide

/-- **A leaf into a cut of the blocks loop** (`B`, as `bCut` makes it) writing `lim`, its new regions (from 8)
given (`Fresh2`) and the bytes it may have changed in `B`'s dirty ranges or the heap part (`hcov`). -/
theorem bq_core (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {extra : List (Nat × Nat)} {σ : List (Nat × Sym)}
    (hBrs : B.rs = c0.rs ++ (140, 16) :: extra) {al : List (Sym × Nat × Int)} (hBal : B.aliases = nibA :: al)
    (hBbd : B.bounds = alignD ++ [alignFact 7 16]) (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} (he : edgeOk2 σ A B 8 Sy lim = true)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) B (gOf σ (A.envAt k g st.data)) 8)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x ∨ Hp σ0 m0 g x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        Hp σ0 m0 (gOf σ (A.envAt k g st.data)) x ∨ Out σ0 S pool wp T sc a m0 x)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g st.data)) st' :=
  have hab := bCut_ab h hS hBrs hBal hBbd (h17.trans (base17 hA)) h140 hal
  hA.next_out (σ := σ) (p := 8) (lim := lim) hm hpc he hF hab.1 hab.2 hcov hP

/-- **A leaf that writes nothing into a cut of the blocks loop** (`B`, as `bCut` makes it), its new regions (from 8)
given (`Fresh2`). -/
theorem kq_core (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {extra : List (Nat × Nat)} {σ : List (Nat × Sym)}
    (hBrs : B.rs = c0.rs ++ (140, 16) :: extra) {al : List (Sym × Nat × Int)} (hBal : B.aliases = nibA :: al)
    (hBbd : B.bounds = alignD ++ [alignFact 7 16])
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : quietChk σ A B 8 Sy = true)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) B (gOf σ (A.envAt k g st.data)) 8)
    (hP : st'.data.dmem = st.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  exact bq_core h hS hA hm hBrs hBal hBbd hpc he h17 h140 hal hF
    (fun x hx => (hx.imp_left fun hx => covered_all (ex := []) (fun _ _ => rfl) hcv hx).imp_right .inl)
    (hP (hm.dmem_eq_ro hA.wf hmem))

/-- **A leaf that writes nothing into a cut of the blocks loop** (`B`, as `bCut` makes it) whose new regions (from 8,
`extra`) are read-only, each with its facts. -/
theorem kq_next' (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {extra : List (Nat × Nat)} {ro : List Nat}
    {σ : List (Nat × Sym)} {bn : List Nat} (hBrs : B.rs = c0.rs ++ (140, 16) :: extra) (hBro : B.ro = c0.ro ++ 7 :: ro)
    {al : List (Sym × Nat × Int)} (hBal : B.aliases = nibA :: al) (hBbd : B.bounds = alignD ++ [alignFact 7 16]) (hBborn : B.born = bn)
    (h7b : 7 ∉ bn)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : quietChk σ A B 8 Sy = true)
    (hro : ∀ r, 8 ≤ r → r < 8 + extra.length → r ∈ ro)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h5 : gOf σ (A.envAt k g st.data) 5 = g 5)
    (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hnew : ∀ j (hj : j < extra.length),
      RgOk σ0 S pool wp T sc a m0 st.data.dmem (gOf σ (A.envAt k g st.data) extra[j].1) extra[j].2
        (decide (8 + j ∈ bn)))
    (hP : st'.data.dmem = st.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hdm : st'.data.dmem = st.data.dmem := by
    simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
    exact hm.dmem_eq_ro hA.wf hok.2
  have hreg : ∀ g' r, (B.regions g')[r]? =
      ((c0.rs ++ (140, 16) :: extra)[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    fun g' r => (Cut.regions_get B.toCut g' r).trans (by rw [hBrs])
  have h7 : ∀ g', (B.regions g')[7]? = some (g' 140, 16) := fun g' => by rw [hreg, c0_rs]; rfl
  have hF := fresh_ro (B := B) (d := st'.data) (g := gOf σ (A.envAt k g st.data)) (σ0 := σ0) (S := S)
    (pool := pool) (wp := wp) (T := T) (sc := sc) (a := a) (n := 8 + extra.length)
    (by rw [hBrs, c0_rs, List.length_append, List.length_cons]; simp only [List.length_cons, List.length_nil]; omega)
    (fun r h2 hr => by
      rw [hBro]
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · exact List.mem_append_left _ (c0_ro_got r h7 h2)
      · rcases Nat.lt_or_ge r 8 with h8 | h8
        · obtain rfl : r = 7 := by omega
          exact List.mem_append_right _ (List.mem_cons_self ..)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (hro r h8 hr)))
    (by rw [hreg, c0_rs]; rfl) (by rw [hreg, c0_rs]; rfl) (h17.trans (base17 hA)) (h5.trans (hA.fixed.regs .rdi))
    fun r hr b' n hb' => by
      suffices hx : RgOk σ0 S pool wp T sc a m0 st'.data.dmem b' n (decide (r ∈ bn)) from
        ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, fun hb => hx.2.2.2.2.1 (by rw [hBborn] at hb; simpa using hb),
          fun hb => hx.2.2.2.2.2 (by rw [hBborn] at hb; simpa using hb)⟩
      rcases Nat.lt_or_ge r 8 with h8 | h8
      · obtain rfl : r = 7 := by omega
        rw [h7, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h140]
        obtain ⟨-, hmap, hnw, -, hfr, hres, hout⟩ := nib_facts h hS
        rw [decide_eq_false h7b]
        exact .of_input ⟨fun i hi => (hdm ▸ hA.kept) _ (hmap i hi), hnw, hfr, hres, hout⟩
      · rw [hreg, List.getElem?_append_right (by rw [c0_rs]; omega), c0_rs,
          show r - [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)].length = (r - 8) + 1 by
            simp only [List.length_cons, List.length_nil]; omega,
          List.getElem?_cons_succ] at hb'
        rcases hj : extra[r - 8]? with _ | ⟨x, n'⟩
        · rw [hj] at hb'; cases hb'
        · rw [hj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp hj
          have := hnew (r - 8) hlt
          rw [hx, show 8 + (r - 8) = r by omega] at this
          rw [hdm]
          exact this
  exact kq_core h hS hA hm hBrs hBal hBbd hpc hok h17 h140 hal (fun r hr => hF r (by omega)) hP

/-- `kq_next'` at a cut `bCut` makes. -/
theorem kq_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {s i : Nat} {blk : Sym} {extra : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {words : List Write} {ro : List Nat} {al : List (Sym × Nat × Int)} {bn : List Nat}
    {ret : Nat} {σ : List (Nat × Sym)} (hpc : st'.pc = Host.addrOf (k + i))
    (hok : quietChk σ A (bCut s i blk extra regs words ro al bn ret) 8 Sy = true) (h7b : 7 ∉ bn)
    (hro : ∀ r, 8 ≤ r → r < 8 + extra.length → r ∈ ro)
    (h17 : gOf σ (A.envAt k g st.data) 17 = g 17) (h5 : gOf σ (A.envAt k g st.data) 5 = g 5)
    (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval ((bCut s i blk extra regs words ro al bn ret).envAt k (gOf σ (A.envAt k g st.data))
      st'.data) = ((bCut s i blk extra regs words ro al bn ret).envAt k (gOf σ (A.envAt k g st.data)) st'.data).base
        q.2.1 + BitVec.ofInt 64 q.2.2)
    (hnew : ∀ j (hj : j < extra.length),
      RgOk σ0 S pool wp T sc a m0 st.data.dmem (gOf σ (A.envAt k g st.data) extra[j].1) extra[j].2
        (decide (8 + j ∈ bn)))
    (hP : st'.data.dmem = st.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (bCut s i blk extra regs words ro al bn ret) P'
      (gOf σ (A.envAt k g st.data)) st' :=
  kq_next' h hS hA hm (al := al) rfl rfl rfl rfl rfl h7b hpc hok hro h17 h5 h140 hal hnew hP

/-- **A leaf writing `lim` into a cut of the blocks loop whose one new region, 8, is writable**: a part of a block
the runtime handed out (`NewBlk`), so apart from the frame, the result and the GOT slots (the entry's, none of the
runtime's) and from `.LCPI332_6` (data memory and none of the runtime's), and born. -/
theorem bq_nextW (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {ext : List (Nat × Nat)}
    (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {s i j n : Nat} {blk : Sym} {regs : List (Reg64 × Sym)}
    {words : List Write} {al : List (Sym × Nat × Int)} {σ : List (Nat × Sym)} (hpc : st'.pc = Host.addrOf (k + i))
    {lim : List (Nat × Nat × Nat)} (he : edgeOk2 σ A (bCut s i blk [(j, n)] regs words [] al [8]) 8 Sy lim = true)
    (hlow : ∀ r < 23, gOf σ (A.envAt k g st.data) r = g r) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval ((bCut s i blk [(j, n)] regs words [] al [8]).envAt k (gOf σ (A.envAt k g st.data))
      st'.data) = ((bCut s i blk [(j, n)] regs words [] al [8]).envAt k (gOf σ (A.envAt k g st.data)) st'.data).base
        q.2.1 + BitVec.ofInt 64 q.2.2)
    {σ1 : RtState} (hnb : NewBlk (widen a σ0) m0 σ1 st.data (gOf σ (A.envAt k g st.data) j) n) (hn : 0 < n)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x ∨ Hp σ0 m0 g x →
      InLim ((bCut s i blk [(j, n)] regs words [] al [8]).envAt k (gOf σ (A.envAt k g st.data)) st'.data)
        (bCut s i blk [(j, n)] regs words [] al [8]).dirty x ∨ Hp σ0 m0 (gOf σ (A.envAt k g st.data)) x ∨
          Out σ0 S pool wp T sc a m0 x)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (bCut s i blk [(j, n)] regs words [] al [8]) P'
      (gOf σ (A.envAt k g st.data)) st' := by
  set B := bCut s i blk [(j, n)] regs words [] al [8]
  set g' := gOf σ (A.envAt k g st.data)
  have hnb' : NewBlk (widen a σ0) m0 σ1 st'.data (g' j) n := hnb.kept (hm.kept_ro hA.wf)
  have hreg : ∀ r, (B.regions g')[r]? = ((c0.rs ++ [(140, 16), (j, n)])[r]?).map fun (p : Nat × Nat) => (g' p.1, p.2) :=
    fun r => Cut.regions_get B.toCut g' r
  have hAreg : ∀ r, r < 7 → (B.regions g')[r]? = (A.regions g)[r]? := fun r hr => by
    rw [hreg, Cut.regions_get, hArs, List.getElem?_append_left (by rw [c0_rs]; omega),
      List.getElem?_append_left (by rw [c0_rs]; omega), c0_rs]
    interval_cases r <;> simp [hlow 17 (by decide), hlow 5 (by decide), hlow 18 (by decide), hlow 19 (by decide),
      hlow 20 (by decide), hlow 21 (by decide), hlow 22 (by decide)]
  have hst : ∀ r, r < 7 → ∀ b2 n2, (B.regions g')[r]? = some (b2, n2) → (startRegions m0)[r]? = some (b2, n2) :=
    fun r hr b2 n2 hb2 => by
      rw [hAreg r hr] at hb2
      have e := hb2
      rw [Cut.regions_get, hArs, List.getElem?_append_left (by rw [c0_rs]; omega), c0_rs] at e
      have hl : ∀ l, A.labels.lookup (gotLabel l) = c0.labels.lookup (gotLabel l) := fun _ => by rw [hAlab]
      interval_cases r <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
      · rw [base17 hA]; rfl
      · rw [show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]; rfl
      · rw [got_base hA (l := "malloc") ((hl _).trans rfl) hb2]; rfl
      · rw [got_base hA (l := "free") ((hl _).trans rfl) hb2]; rfl
      · rw [got_base hA (l := "memcpy") ((hl _).trans rfl) hb2]; rfl
      · rw [got_base hA (l := "memset") ((hl _).trans rfl) hb2]; rfl
      · rw [got_base hA (l := "syscall") ((hl _).trans rfl) hb2]; rfl
  refine bq_core h hS hA hm (extra := [(j, n)]) rfl rfl rfl hpc he (hlow 17 (by decide)) h140 hal ?_ hcov hP
  intro r hr b n' hb
  have hr8 : r = 8 := by
    rcases Nat.lt_or_ge r 9 with h9 | h9
    · omega
    · rw [hreg, List.getElem?_eq_none (by rw [c0_rs]; simp; omega)] at hb; cases hb
  subst hr8
  rw [hreg, c0_rs] at hb
  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  refine ⟨hnb'.1, hnb'.2.1, fun r2 b2 n2 hne hb2 _ => ?_, fun hb => absurd (List.mem_singleton_self 8) hb,
    fun _ i hi => ?_⟩
  · have h9 : r2 < 9 := Classical.byContradiction fun hc => by
      rw [hreg, List.getElem?_eq_none (by rw [c0_rs]; simp; omega)] at hb2; cases hb2
    rcases Nat.lt_or_ge r2 7 with h7 | h7
    · exact new_apartW h hS hnb hn (hst r2 h7 b2 n2 hb2)
    · obtain rfl : r2 = 7 := by omega
      rw [hreg, c0_rs] at hb2
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      rw [h140]
      obtain ⟨-, hmap, -, -, -, -, hout⟩ := nib_facts h hS
      exact LayoutTables.apart_of_new hn (fun i hi => (hnb.2.2 i hi).1) (by decide)
        fun i hi => ⟨hmap i hi, fun ho => ho.elim (fun ho => hout i hi (.inl ho)) fun hp => hout i hi (pb_out h hS hp)⟩
  · exact (newW_out h hS hnb i hi).imp id Option.isNone_iff_eq_none.mp

/-- **A leaf that writes nothing into a cut of the blocks loop whose one new region, 8, is writable**
(`bq_nextW`). -/
theorem kq_nextW (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A P g st) {ext : List (Nat × Nat)}
    (hArs : A.rs = c0.rs ++ ext) (hAlab : A.labels = c0.labels) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {s i j n : Nat} {blk : Sym} {regs : List (Reg64 × Sym)}
    {words : List Write} {al : List (Sym × Nat × Int)} {σ : List (Nat × Sym)} (hpc : st'.pc = Host.addrOf (k + i))
    (hok : quietChk σ A (bCut s i blk [(j, n)] regs words [] al [8]) 8 Sy = true)
    (hlow : ∀ r < 23, gOf σ (A.envAt k g st.data) r = g r) (h140 : gOf σ (A.envAt k g st.data) 140 = nibAt)
    (hal : ∀ q ∈ al, q.1.eval ((bCut s i blk [(j, n)] regs words [] al [8]).envAt k (gOf σ (A.envAt k g st.data))
      st'.data) = ((bCut s i blk [(j, n)] regs words [] al [8]).envAt k (gOf σ (A.envAt k g st.data)) st'.data).base
        q.2.1 + BitVec.ofInt 64 q.2.2)
    {σ1 : RtState} (hnb : NewBlk (widen a σ0) m0 σ1 st.data (gOf σ (A.envAt k g st.data) j) n) (hn : 0 < n)
    (hP : st'.data.dmem = st.data.dmem → P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (bCut s i blk [(j, n)] regs words [] al [8]) P'
      (gOf σ (A.envAt k g st.data)) st' := by
  simp only [quietChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  exact bq_nextW h hS hA hArs hAlab hm hpc he hlow h140 hal hnb hn
    (fun x hx => (hx.imp_left fun hx => covered_all (ex := []) (fun _ _ => rfl) hcv hx).imp_right .inl)
    (hP (hm.dmem_eq_ro hA.wf hmem))

/-! ## The tag's test -/

/-- The coordinates loop's test of the tag: not `1` or `2` (`tag - 1 ≥ 2`, 32 bits). -/
def kTag : SBool := (SBool.cmp .ult .W32 (.bin .sub .W32 (.load 8 0 4) (.lit 1)) (.lit 2)).not

omit [Host] in
/-- **The tag's test** at a coordinate in region 8: whether it names no column. -/
theorem kTag_eval [Kraken.Labels] {env : Env} {x : BitVec 64} {c : Coord} (hb : env.base 8 = x)
    (hc : CoordAt env.mem0 x c) : kTag.eval env = (colOf c).isNone := by
  have ht := hc.usize
  have hl : env.load 8 0 4 =
      BitVec.ofInt 64 (Int.ofBytes ((List.range 4).map fun j => byteOf (BitVec.ofNat 64 (coordTag c)) j)) := by
    unfold Env.load
    congr 2
    refine List.map_congr_left fun j hj => ?_
    rw [hb, Nat.zero_add, bytes_of_usizeAt ht j (by simp at hj; omega)]
    rfl
  simp only [kTag, SBool.eval, Sym.eval, hl]
  cases c <;> simp only [coordTag, colOf, Option.isNone_some, Option.isNone_none] <;> decide

/-- Region `r`'s base at a cut, its ghost. -/
theorem cut_base {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r j n : Nat} (hr : c.rs[r]? = some (j, n)) :
    (c.envAt k g d).base r = g j :=
  Env.base_eq (by show (c.regions g)[r]? = _; rw [Cut.regions_get, hr, Option.map_some])

/-- Under no ghost map, the ghosts as they were. -/
theorem gOf_nil {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} : gOf [] (c.envAt k g d) = g :=
  funext fun _ => sv_eval_of (fun _ hq => by cases hq) _

/-- **A coordinate's first `n` words as a region**: coordinate `i` of a buffer of `len` that does not wrap, its words
inputs. -/
theorem k_region (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {x y : BitVec 64} {len i n : Nat}
    {d : DataMem} (hin : InputsKept a m0 d) (hi : i < len) (hnw : NoWrap x (32 * len)) (hy : y = off x (32 * i))
    (hn : 0 < n) (hn32 : 8 * n ≤ 32)
    (hw : ∀ t < n, ∀ d' : DataMem, InputsKept a m0 d' → ∃ v, UsizeAt d' (y + BitVec.ofNat 64 (8 * t)) v) :
    RgOk σ0 S pool wp T sc a m0 d y (8 * n) false := by
  refine .of_input <| input_region h hS (by omega) ?_ (fun t ht => inputs_words (m0 := m0) (n := n) hw ht) hin
  rw [hy]
  exact nowrap_sub hnw (by
    have : 32 * (i + 1) ≤ 32 * len := Nat.mul_le_mul_left _ hi
    omega)

omit [Host] in
/-- Coordinate `i` of `PK s b i`'s facts, at ghost 94. -/
theorem k_coord {s b i j : Nat} {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (hq : KFacts m0 a s b i j r cs L g d) {d' : DataMem}
    (hd : InputsKept a m0 d') :
    ∃ hi : i < (blkOf a s b).coords.length, CoordAt d' (g 94) (blkOf a s b).coords[i] := by
  obtain ⟨-, -, hi, -, -, -, -, -, hcs, h94, -⟩ := hq
  exact ⟨hi, h94 ▸ (hcs d' hd).get hi⟩

/-- **A coordinate that names no column**: from `cK s` to the loop's step `cKs s` under `σK`, writing nothing;
`PK s b i` to `PKs s b i`. -/
theorem cKs_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cK s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKs s).i))
    (hok : quietChk σK (cK s) (cKs s) 8 Sy = true) (htag : kTag.eval ((cK s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st' := by
  have hg : gOf σK ((cK s).envAt k g st.data) = g := funext fun j => by
    by_cases hj : j = 94
    · subst hj
      show ((cK s).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = g 94
      rw [cut_base (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    · exact sv_eval_of (fun q hq he => by simp only [σK, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  obtain ⟨hin, _, _, _, _, _, _, _, hq⟩ := PSide.parts hA.p
  obtain ⟨hi, hc⟩ := k_coord hq hin
  have hnone : colOf (blkOf a s b).coords[i] = none := by
    rw [kTag_eval (cut_base (n := 8) rfl) hc] at htag
    exact Option.isNone_iff_eq_none.mp htag
  have hacc : (fun r cs => ((blocksRun a r s cs b).1, kJobs a r s cs b (i + 1))) =
      fun r cs => ((blocksRun a r s cs b).1, kJobs a r s cs b i) :=
    funext₂ fun r cs => by rw [kJobs_succ hi, coordJob_none hnone]
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet (Q := KFacts m0 a s b i i) h hs (fun _ _ _ _ _ _ hd hq => KFacts.dmem hd hq) hA.p hdm hm.df
    (fun _ _ => rfl) fun _ _ _ _ _ _ _ hq => by unfold KFacts at hq ⊢; rw [hacc]; exact hq

/-- **A `Col` or `Scaled` coordinate**: from `cK s` to `cKv s`, writing nothing; `PK s b i` to `PKv s b i`. Region 8,
the coordinate's tag and column, is inputs. -/
theorem cKv_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cK s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKv s).i))
    (hok : quietChk [] (cK s) (cKv s) 8 Sy = true) (htag : kTag.eval ((cK s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cK s).envAt k g st.data) = g := gOf_nil
  obtain ⟨hin, _, _, _, _, _, _, _, hq⟩ := PSide.parts hA.p
  obtain ⟨hi, hc⟩ := k_coord hq hin
  obtain ⟨v, hv⟩ : ∃ v, colOf (blkOf a s b).coords[i] = some v := by
    rw [kTag_eval (cut_base (n := 8) rfl) hc] at htag
    exact Option.isSome_iff_exists.mp (by simpa using htag)
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (by rw [hg]) (by rw [hg]) (by rw [hg]; exact bCut_nib hA)
    (fun _ hq => by cases hq) (fun j hj => ?_) fun hdm => ?_
  · obtain rfl : j = 0 := by simpa using hj
    rw [hg]
    refine k_region (n := 2) h hS hin hi hq.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      fun t ht d' hd => ?_
    obtain ⟨_, hc'⟩ := k_coord hq hd
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · exact ⟨_, by simpa using hc'.usize⟩
    · exact ⟨_, hc'.col hv⟩
  · rw [hg]
    exact PSide.quiet (Q := KFacts m0 a s b i i) h hs (fun _ _ _ _ _ _ hd hq => KFacts.dmem hd hq) hA.p hdm hm.df
      (fun _ _ => rfl) fun _ _ _ _ _ _ _ hq =>
        ⟨hq, v, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]; exact hv⟩

/-- The loop's step's test: the next coordinate's address (`32` past ghost 94) the coordinates' end (ghost 95). -/
def kEnd : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 32) (.var 94)) (.var 95)

/-- **The coordinates' end**: at `KFacts s b i j`, the test true makes `i + 1` the coordinates' count. -/
theorem k_end {s b i j : Nat} {r : List E × E × List E} {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {d : MachineData} (hq : KFacts m0 a s b i j r cs L g d) {env : Env} (hv : env.vars = g) :
    kEnd.eval env = decide (i + 1 = (blkOf a s b).coords.length) := by
  obtain ⟨-, -, hi, -, h92, -, -, hnw, -, h94, h95⟩ := hq
  have e : (BitVec.ofNat 64 32 + g 94 = g 95) ↔ i + 1 = (blkOf a s b).coords.length := by
    rw [h94, off_succ32, h95, shl5_off h92]
    unfold NoWrap at hnw
    refine ⟨fun he => (Nat.lt_or_ge (i + 1) (blkOf a s b).coords.length).elim
      (fun hlt => absurd he (off_ne (by omega) (by omega) (by omega))) (fun hge => by omega), fun he => by rw [he]⟩
  simp only [kEnd, SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, hv, eq_apply]
  rw [decide_eq_decide, BitVec.toNat_inj]
  exact e

/-- **The coordinates' end**: from `cKs s` to the blocks loop's head, writing nothing; `PKs s b i` at the last
coordinate to `PH s b`. -/
theorem cKs_head (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cKs s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cH s).i))
    (hok : quietChk [] (cKs s) (cH s) 8 Sy = true) (hend : kEnd.eval ((cKs s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st' := by
  have hg : gOf [] ((cKs s).envAt k g st.data) = g := gOf_nil
  obtain ⟨-, _, _, _, _, _, _, _, hq⟩ := PSide.parts hA.p
  have hlen : i + 1 = (blkOf a s b).coords.length := by
    rw [k_end hq rfl] at hend
    exact of_decide_eq_true hend
  have hb := hq.1.1
  have hown := hq.2.1
  have hacc : (fun r cs => blocksRun a r s cs (b + 1)) =
      fun r cs => ((blocksRun a r s cs b).1, kJobs a r s cs b (i + 1)) :=
    funext₂ fun r cs => by rw [blocksRun_none hb hown, hlen]
  rw [← hg]
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by simp at h2; omega) (by rw [hg]) (by rw [hg])
    (by rw [hg]; exact bCut_nib hA) (fun _ hq => by cases hq) (fun j hj => absurd hj (by simp)) fun hdm => ?_
  rw [hg]
  exact PSide.quiet (Q := KFacts m0 a s b i (i + 1)) h hs (fun _ _ _ _ _ _ hd hq => KFacts.dmem hd hq) hA.p hdm
    hm.df (fun _ _ => rfl) fun _ _ _ _ _ _ _ hq => by rw [hacc]; exact hq.1

/-- **The next coordinate**: from `cKs s` to `cK s` under `σKs`, writing nothing; `PKs s b i` to `PK s b (i + 1)`.
Region 8, the next coordinate's tag, is inputs. -/
theorem cK_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cKs s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cK s).i))
    (hok : quietChk σKs (cKs s) (cK s) 8 Sy = true) (hend : kEnd.eval ((cKs s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b (i + 1))
      (gOf σKs ((cKs s).envAt k g st.data)) st' := by
  set g' := gOf σKs ((cKs s).envAt k g st.data) with hg'
  have gne : ∀ j, j ≠ 94 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σKs, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  obtain ⟨hin, _, _, _, _, _, _, _, hq⟩ := PSide.parts hA.p
  have hlt : i + 1 < (blkOf a s b).coords.length := by
    rw [k_end hq rfl] at hend
    exact Nat.lt_of_le_of_ne hq.2.2.1 (of_decide_eq_false hend)
  have g94 : g' 94 = off (g 91) (32 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofInt 64 32) (g 94) = _
    rw [hq.2.2.2.2.2.2.2.2.2.1, ← off_succ32]
    rfl
  have hQ : ∀ {r cs L} {d : MachineData}, KFacts m0 a s b i (i + 1) r cs L g d →
      (∀ x ∈ jobsW g ++ L, NoWrap x.1 x.2) →
      KFacts m0 a s b (i + 1) (i + 1) r cs L g' d := fun hq hnw => by
    obtain ⟨q1, q2, -, q4, q5, q6, q7, q8, q9, -, q11⟩ := hq
    refine ⟨blkFacts_keep hs (fun j hj => gne j (by omega)) hnw (fun _ _ => rfl) q1, q2, hlt, q4, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [gne 92 (by decide)]; exact q5
    · rw [gne 93 (by decide)]; exact q6
    · rw [gne 91 (by decide)]; exact q7
    · rw [gne 91 (by decide)]; exact q8
    · rw [gne 91 (by decide)]; exact q9
    · rw [gne 91 (by decide)]; exact g94
    · rw [gne 95 (by decide), gne 91 (by decide), gne 92 (by decide)]; exact q11
  refine kq_next h hS hA hm hpc hok (by decide) (fun r h1 h2 => by
      have : r = 8 := by simp at h2; omega
      subst this; simp) (gne 17 (by decide)) (gne 5 (by decide))
    ((gne 140 (by decide)).trans (bCut_nib hA)) (fun _ hq => by cases hq) (fun j hj => ?_) fun hdm => ?_
  · obtain rfl : j = 0 := by simpa using hj
    refine k_region (n := 1) h hS hin hlt hq.2.2.2.2.2.2.2.1 g94 (by decide) (by decide) fun t ht d' hd => ?_
    obtain rfl : t = 0 := by omega
    have hc' := (hq.2.2.2.2.2.2.2.2.1 d' hd).get hlt
    rw [← g94] at hc'
    exact ⟨_, by simpa using hc'.usize⟩
  · exact PSide.quiet (Q := KFacts m0 a s b i (i + 1)) h hs (fun _ _ _ _ _ _ hd hq => KFacts.dmem hd hq) hA.p hdm
      hm.df (fun j hj => gne j (by omega)) fun _ _ _ _ _ hB _ hq => hQ hq hB.drop_mid.nw

/-- **`cK s`'s walk**: the loop's step (`PKs s b i`, a coordinate that names no column) or `cKv s` (`PKv s b i`). -/
theorem cK_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b i) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cK s).i (cK s).S = some
      [⟨[(kTag, true)], S0, .at 4946⟩, ⟨[(kTag, false)], S0, .at 4955⟩] → cKChk s S0 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKv s) (PKv rt S σ0 m0 a s b i) g st) st :=
    fun hw hc => by
      simp only [cKChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cKs_edge h hS hs hA hm hpc hc.1 hc'.1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cKv_edge h hS hs hA hm hpc hc.2 hc'.1⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cK0 w_cK0_ok
  · exact go w_cK1 w_cK1_ok
  · exact go w_cK2 w_cK2_ok

/-- **`cKs s`'s walk**: the blocks loop's head (`PH s b`, the last coordinate) or the next coordinate
(`PK s b (i + 1)`). -/
theorem cKs_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b (i + 1)) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cKs s).i (cKs s).S = some
      [⟨[(kEnd, true)], S0, .at 4871⟩, ⟨[(kEnd, false)], S0, .at 4950⟩] → cKsChk s S0 = true →
      Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cK s) (PK rt S σ0 m0 a s b (i + 1)) g st) st :=
    fun hw hc => by
      simp only [cKsChk, Bool.and_eq_true] at hc
      exact At2.walk hp hA hw ⟨trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cKs_head h hS hs hA hm hpc hc.1 hc'.1⟩),
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, cK_next h hS hs hA hm hpc hc.2 hc'.1⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cKs0 w_cKs0_ok
  · exact go w_cKs1 w_cKs1_ok
  · exact go w_cKs2 w_cKs2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
