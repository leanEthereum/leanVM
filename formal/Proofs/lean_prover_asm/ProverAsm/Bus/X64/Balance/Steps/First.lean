module

public import ProverAsm.Bus.X64.Balance.Steps.Scan
public import ProverAsm.Bus.X64.Balance.Steps.Alloc
public import ProverAsm.Bus.X64.Balance.Stops

/-!
# `prove_balance`'s shapes: the shapes' `Vec`, its first pair

The first chunked block found (`c1595`), the code allocates the shapes' `Vec<(usize, usize)>` (`malloc(64)`, four
pairs): after the call (`c1596`, `Q1596`) RAX is the block, the blocks before `L0` and the scan as it was; a null
block stops at `handle_alloc_error` (1768); else the block is region 7 (`c1598`, `Q1598`), the newest of the blocks.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq and_self)

@[expose] public section

/-- **After `malloc(64)`** (1596): its result in RAX (ghost 31), the blocks before it `L0`; block `i`'s `kappa` in
RBX (32), its `rows` in R14 (35), R12 (33) at block `i + 1`, R13 (34) past the last. -/
def Q1596 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i, L = got (g 31) 64 ++ L0 ∧ Scan L0 d.dmem p ks i ∧ i < ks.length ∧ 4 ≤ (ks.getD i (0, 0)).1 ∧
    g 32 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧ g 35 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 ∧
    g 33 = off p (88 * (i + 1)) ∧ g 34 = off p (88 * ks.length) ∧ BlkG g p ks

/-- **The shapes' block** (1598), region 7 (ghost 101), the newest of the blocks; `kappa` in RBX (31), `rows` in R14
(34), R12 (32) at block `i + 1`, R13 (33) past the last. -/
def Q1598 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i, L = (g 101, 64) :: L0 ∧ Scan L0 d.dmem p ks i ∧ i < ks.length ∧ 4 ≤ (ks.getD i (0, 0)).1 ∧
    g 31 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧ g 34 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 ∧
    g 32 = off p (88 * (i + 1)) ∧ g 33 = off p (88 * ks.length) ∧ BlkG g p ks

/-- The scan in more blocks. -/
theorem Scan.mono {L L' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)} {i : Nat}
    (h : Scan L d p ks i) (hL : ∀ x ∈ L, x ∈ L') : Scan L' d p ks i := by
  obtain ⟨hkr, ⟨x, hx, h1, h2⟩, hi, hs⟩ := h
  exact ⟨hkr, ⟨x, hL x hx, h1, h2⟩, hi, hs⟩

/-- A call's ghost that is no result's: `σ`'s. -/
theorem gC_sv [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {j : Nat}
    (hj : res.find? (fun q => q.2 == j) = none) (env : Env) (d : MachineData) :
    gC σ res [] env d j = (sv σ j).eval env := by
  unfold gC
  rw [hj]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The shapes' `malloc(64)`** (1595 to 1596). -/
theorem e1595_1596 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1595 (BaseB rt S σ0 m0 a c1595 Q1595) g st)
    {lf : Leaf} (hok : leafOk c1595 (.callTo
      { B := c1596, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1595.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1596) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1596
      (BaseB rt S σ0 m0 a c1596 Q1596) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h32, -, -⟩ := hA.p
  have hrdi : (reg st1.data .rdi).toNat = 64 := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 32) (by simp))]
    show (g 32).toNat = 64
    rw [h32]
    rfl
  have hrsA : c1595.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1595.labels = labsF := rfl
  have hrs : c1596.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1596.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1596.rs.length - 7)).all c1596.born.contains = true := by decide
  have hbd : c1596.bounds = alignF ++ [] := (List.append_nil _).symm
  refine (alloc_stepB h hSr hA hrsA hlabA hok hl hstop rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 64) (by decide) (al := MallocAligned 64)
    (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep _
  obtain ⟨p, ks, i, hsc, hi, hk4, h31, h35, h32', h33, h34, hbg⟩ := hq
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c1595 c1596 lf.S (exOf [(.rax, 31)] []) = [(32, .var 31)] := hσ
  have hg : ∀ j, j ≠ 31 → gC (sigmaOf c1595 c1596 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
      (c1595.envAt k g st.data) st2.data j = (sv [(32, .var 31)] j).eval (c1595.envAt k g st.data) := fun j hj => by
    rw [hσ', gC_sv]
    simp only [List.find?]
    split <;> simp_all
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L, p, ks, i, ?_, ?_, hi, hk4, ?_, ?_, ?_, ?_,
    hbg.keep ((hg 1082 (by decide)).trans rfl) ((hg 1083 (by decide)).trans rfl)⟩
  · exact congrArg (· ++ L) (congrArg (got · 64) (gC_rax _ 31 _ _).symm)
  · exact hsc.keep fun q hq => (hkeep q hq).trans (hk0 q hq)
  · exact (hg 32 (by decide)).trans h31
  · exact (hg 35 (by decide)).trans h35
  · exact (hg 33 (by decide)).trans h33
  · exact (hg 34 (by decide)).trans h34

end

end

end ProverAsm.Bus.X64.Balance.Steps
