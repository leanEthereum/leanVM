module

public import ProverAsm.Bus.X64.Balance.Decompose.BkEdge
import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s blocks loop: a block with nothing to do

At a block (`cBk s`) whose owner entry is `None` (its tag's first byte zero) and which has no coordinates (its
count, ghost 92, zero), the pass is done: `decomposeStep` leaves the forms and the jobs (`blocksRun_none_nil`), and
the walk goes back to the loop's head writing nothing (`cH_skip`, `PBk s b` to `PH s b`).

`owner_none`: the tag's byte zero is a `None`, a `Some`'s tag being `1`. `coords_nil`: the count's word is the
block's coordinates' length, an input.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Bus.X64.LayoutTables (and15_toNat)
open ProverAsm.Commit.X64 (word_of_bytes)

@[expose] public section

/-- **A pass at a `None` block with no coordinates** leaves the forms and the jobs. -/
theorem blocksRun_none_nil {a : BalanceArgs} {r : List E × E × List E} {l : Nat} {cs : List ColumnClaim} {b : Nat}
    (hb : b < (sideBlks a l).length) (hown : (sideOwners a l).getD b none = none)
    (hc : ((sideBlks a l)[b]'hb).coords = []) : blocksRun a r l cs (b + 1) = blocksRun a r l cs b := by
  rw [blocksRun_succ hb]
  simp only [decomposeStep, hown, hc, List.foldl_nil]

/-- A `Some`'s tag's first byte is `1`. -/
theorem tag_byte {d : DataMem} {x : BitVec 64} {o : Option (Nat × Nat)} (h : OptPairAt d x o) (hs : o.isSome) :
    d.get? (x + BitVec.ofNat 64 0) = some 1 := by
  cases o with
  | none => cases hs
  | some q =>
    rw [bytes_of_usizeAt h.1 0 (by decide)]
    rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

omit [Host] in
theorem cBk_rs (s : Nat) : (cBk s).rs = c0.rs ++ [(140, 16), (85, 40), (90, 8)] := rfl
omit [Host] in
theorem cH_rs (s : Nat) : (cH s).rs = c0.rs ++ [(140, 16)] := rfl

/-- `cBk s`'s region `r`'s base. -/
theorem cBk_base {s : Nat} {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {j n : Nat}
    (hr : (cBk s).rs[r]? = some (j, n)) : ((cBk s).envAt k g d).base r = g j := by
  have : ((cBk s).envAt k g d).regions[r]? = some (g j, n) := by
    show ((cBk s).regions g)[r]? = _
    rw [Cut.regions_get, hr, Option.map_some]
  exact Env.base_eq this

/-- **The owner entry's address** at `cBk s` (ghost 90, region 9's base), block `b`: `24 b` bytes into `owners[s]`'
buffer. -/
theorem cBk_base9 {s b : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) (h81 : (g 81).toNat = b) :
    g 90 = off (g 88) (24 * b) := by
  have hal := hA.m.aliases ownerAddr 9 0 rfl
  rw [cBk_base (r := 9) (j := 90) (n := 8) rfl] at hal
  have hv : ((cBk s).envAt k g st.data).vars = g := rfl
  simp only [ownerAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, hv, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
  rw [← hal, ← h81, off, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  grind

/-- The test of the owner entry's tag's byte, zero at a `None`. -/
def tagZ : SBool := .cmp .eq .W8 (.load 9 0 1) (.lit 0)

/-- The owner entry's tag's byte at `cBk s`: its byte at `24 b` into `owners[s]`' buffer. -/
theorem owner_tag {s b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) (h81 : (g 81).toNat = b) :
    ((cBk s).envAt k g st.data).load 9 0 1 =
      BitVec.ofInt 64 (Int.ofBytes [(st.data.dmem.get? (off (g 88) (24 * b) + BitVec.ofNat 64 0)).getD 0]) := by
  unfold Env.load
  rw [show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, cBk_base (r := 9) (j := 90) (n := 8) rfl,
    cBk_base9 hA h81]
  rfl

/-- **The owner entry's tag's byte nonzero** at `cBk s`: `owners[s][b]` is a `Some`. -/
theorem owner_some {s b : Nat} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) (h81 : (g 81).toNat = b)
    (hb : b < (sideOwners a s).length)
    (hown : OptPairAt st.data.dmem (off (g 88) (24 * b)) (sideOwners a s)[b])
    (htag : tagZ.eval ((cBk s).envAt k g st.data) = false) : ∃ q, (sideOwners a s)[b] = some q := by
  cases ho : (sideOwners a s)[b] with
  | some q => exact ⟨q, rfl⟩
  | none =>
    rw [ho] at hown
    simp only [tagZ, SBool.eval, Sym.eval] at htag
    rw [owner_tag hA h81, bytes_of_usizeAt hown 0 (by decide)] at htag
    exact absurd htag (by decide)

/-- **The owner entry's tag's byte zero** at `cBk s`: `owners[s][b]` is `None`. -/
theorem owner_none {s b : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) (h81 : (g 81).toNat = b)
    (hb : b < (sideOwners a s).length)
    (hown : OptPairAt st.data.dmem (off (g 88) (24 * b)) (sideOwners a s)[b])
    (htag : tagZ.eval ((cBk s).envAt k g st.data) = true) : (sideOwners a s).getD b none = none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
  cases ho : (sideOwners a s)[b] with
  | none => rfl
  | some q =>
    exfalso
    rw [ho] at hown
    simp only [tagZ, SBool.eval, Sym.eval] at htag
    rw [owner_tag hA h81, tag_byte hown rfl] at htag
    exact absurd htag (by decide)

/-- **The block's count's word zero** at `cBk s`: block `b` has no coordinates. -/
theorem coords_nil (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H (cBk s) P g st) (hin : InputsKept a m0 st.data.dmem)
    (hb : b < (sideBlks a s).length) (h85 : g 85 = off (sideBlocks m0 s).1 (40 * b)) (h92 : g 92 = 0) :
    ((sideBlks a s)[b]'hb).coords = [] := by
  obtain ⟨⟨p, ⟨cap, -, -, h16, -⟩, -⟩, -⟩ := (side_blocks h hs hin).2 b hb
  have hk := hA.m.known ⟨8, 16, 8, .var 92⟩ (List.mem_append_right _ (by simp [blkW]))
  rw [cBk_base (r := 8) (j := 85) (n := 40) rfl, h85] at hk
  have w1 := word_of_usizeAt h16
  have w2 := word_of_bytes (d := st.data.dmem) (a := off (off (sideBlocks m0 s).1 (40 * b)) 16) (x := g 92)
    fun i hi => by rw [off_off]; exact hk i hi
  rw [w2, h92] at w1
  have := congrArg BitVec.toNat w1
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16.1] at this
  exact List.eq_nil_of_length_eq_zero this.symm

/-- **A `None` block with no coordinates**: from `cBk s` back to the blocks loop's head, `PBk s b` to `PH s b`. -/
theorem cH_skip (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cBk s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cH s).i))
    (hok : cBkHChk s Sy = true) (h92 : g 92 = 0) (htag : tagZ.eval ((cBk s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st' := by
  simp only [cBkHChk, Bool.and_eq_true, List.isEmpty_iff] at hok
  obtain ⟨⟨he, hcv⟩, hmem⟩ := hok
  have hP := hA.p
  have hdm : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
  obtain ⟨-, hin, -, σ, -, -, w, beta, zeta, sp, bytes, -, hDS, -, fs, cs, -, -, -, -, -, L, -, -, -, -,
    hbf⟩ := hP
  obtain ⟨hb, h81, h85, -, -, hbo, hown, -⟩ := hbf
  obtain ⟨-, -, -, -, -, -, -, -, hsd, -⟩ := hDS
  have h85' : g 85 = off (sideBlocks m0 s).1 (40 * b) := by rw [h85, (hsd s hs).1]
  have hnone := owner_none hA h81 hbo (hown _ hin b hbo) htag
  have hnil := coords_nil h hs hA hin hb h85' h92
  have h140 : g 140 = nibAt := by
    have hal := hA.m.aliases (.label ".LCPI332_6") 7 0 rfl
    rw [cBk_base (r := 7) (j := 140) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    exact hal.symm
  have hP' : PH rt S σ0 m0 a s b g st.data :=
    PSide.keep h (by omega) hA.p hA.p.1 hin (fun _ h => h) (fun _ h => h) (fun _ hne => absurd rfl hne)
      (fun _ _ => rfl) rfl fun _ r cs _ _ _ _ hq => by
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
        refine ⟨q1, q2, q3, q4, q5, q6, q7, ?_⟩
        beta_reduce at q8 q9 ⊢
        rw [blocksRun_none_nil hb hnone hnil]
        exact ⟨q8, q9⟩
  have hgH : gOf σH ((cBk s).envAt k g st.data) = g := funext fun j => by
    by_cases hj : j = 85
    · subst hj
      show ((cBk s).envAt k g st.data).base 8 + BitVec.ofInt 64 0 = g 85
      rw [cBk_base (r := 8) (j := 85) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    · exact sv_eval_of (fun q hq he => by simp only [σH, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  rw [← hgH]
  refine hA.next (σ := σH) (p := 8) (lim := []) hm hpc he (fresh2_none (by rw [cH_rs]; decide))
    (fun q hq => ?_) (fun q hq => ?_) (fun x hx => ?_)
    (by rw [hgH]; exact PSideG.same (fun _ _ _ _ _ _ hd hq => by
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
      unfold BlkFacts
      rw [hd]
      exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩) hP' hdm hm.df)
  · rw [show (cH s).aliases = [nibA] from rfl, List.mem_singleton] at hq
    rw [hgH]
    subst hq
    show (Kraken.Labels.label! ".LCPI332_6").toBitVec = ((cH s).envAt k g st'.data).base 7 + BitVec.ofInt 64 0
    have : ((cH s).envAt k g st'.data).regions[7]? = some (g 140, 16) := by
      show ((cH s).regions g)[7]? = _
      rw [Cut.regions_get, cH_rs]
      rfl
    rw [Env.base_eq this, BitVec.ofInt_ofNat, BitVec.add_zero, h140]
  · rw [hgH]
    rcases List.mem_append.mp hq with hq | hq
    · exact alignD_ok h hS (region0 (c := cH s) rfl (base17 hA)) q hq
    · rw [List.mem_singleton] at hq
      subst hq
      have : ((cH s).envAt k g st'.data).regions[7]? = some (g 140, 16) := by
        show ((cH s).regions g)[7]? = _
        rw [Cut.regions_get, cH_rs]
        rfl
      show (BinOp.apply .and .W64 (((cH s).envAt k g st'.data).base 7 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [Env.base_eq this, and15_toNat, BitVec.ofInt_ofNat, BitVec.add_zero, h140, (nib_facts h hS).2.2.2.1]
      decide
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · rw [hgH]; exact .inr hx

end

end

end ProverAsm.Bus.X64.Balance.Decompose
