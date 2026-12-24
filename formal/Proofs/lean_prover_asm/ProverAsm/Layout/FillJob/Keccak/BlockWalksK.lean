module

public import ProverAsm.Layout.FillJob.Keccak.BlockWalks
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the walks of the copy, the groups and `keccak_f`'s loop

One walk from `cC1`, from each group's cuts `cGr q`, `cM1 q` and `cA q` (`q < 8`), from `cR`, `cK` and `cKr`; their
edges (`edge_A_B_j`) and call edges (`call_A_B`), and the checks of their leaves the steps use
(`Keccak.StepsGroups`). The checks are in the module of the walks, so the kernel reads the walks' states from this
module.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf svKeep svIs)

set_option Elab.async false

@[expose] public section

sym_walk wC1 := run code jt cuts cC1.i cC1.S
sym_walk wGr0 := run code jt cuts (cGr 0).i (cGr 0).S
sym_walk wM1_0 := run code jt cuts (cM1 0).i (cM1 0).S
sym_walk wA0 := run code jt cuts (cA 0).i (cA 0).S
sym_walk wGr1 := run code jt cuts (cGr 1).i (cGr 1).S
sym_walk wM1_1 := run code jt cuts (cM1 1).i (cM1 1).S
sym_walk wA1 := run code jt cuts (cA 1).i (cA 1).S
sym_walk wGr2 := run code jt cuts (cGr 2).i (cGr 2).S
sym_walk wM1_2 := run code jt cuts (cM1 2).i (cM1 2).S
sym_walk wA2 := run code jt cuts (cA 2).i (cA 2).S
sym_walk wGr3 := run code jt cuts (cGr 3).i (cGr 3).S
sym_walk wM1_3 := run code jt cuts (cM1 3).i (cM1 3).S
sym_walk wA3 := run code jt cuts (cA 3).i (cA 3).S
sym_walk wGr4 := run code jt cuts (cGr 4).i (cGr 4).S
sym_walk wM1_4 := run code jt cuts (cM1 4).i (cM1 4).S
sym_walk wA4 := run code jt cuts (cA 4).i (cA 4).S
sym_walk wGr5 := run code jt cuts (cGr 5).i (cGr 5).S
sym_walk wM1_5 := run code jt cuts (cM1 5).i (cM1 5).S
sym_walk wA5 := run code jt cuts (cA 5).i (cA 5).S
sym_walk wGr6 := run code jt cuts (cGr 6).i (cGr 6).S
sym_walk wM1_6 := run code jt cuts (cM1 6).i (cM1 6).S
sym_walk wA6 := run code jt cuts (cA 6).i (cA 6).S
sym_walk wGr7 := run code jt cuts (cGr 7).i (cGr 7).S
sym_walk wM1_7 := run code jt cuts (cM1 7).i (cM1 7).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S
sym_walk wR := run code jt cuts cR.i cR.S
sym_walk wK := run code jt cuts cK.i cK.S
sym_walk wKr := run code jt cuts cKr.i cKr.S

theorem edge_cC1_cR_0 : edgeOk2 (kσ cC1 cR wC1.S0) cC1 cR (pOf edgeCap cC1 cR) wC1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cC1_cGr0_1 : edgeOk2 (kσ cC1 (cGr 0) wC1.S1) cC1 (cGr 0) (pOf edgeCap cC1 (cGr 0)) wC1.S1 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_0_cP0_0 : edgeOk2 (kσ (cM1 0) (cP 0) wM1_0.S0) (cM1 0) (cP 0) (pOf edgeCap (cM1 0) (cP 0)) wM1_0.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_1_cP1_0 : edgeOk2 (kσ (cM1 1) (cP 1) wM1_1.S0) (cM1 1) (cP 1) (pOf edgeCap (cM1 1) (cP 1)) wM1_1.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_2_cP2_0 : edgeOk2 (kσ (cM1 2) (cP 2) wM1_2.S0) (cM1 2) (cP 2) (pOf edgeCap (cM1 2) (cP 2)) wM1_2.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_3_cP3_0 : edgeOk2 (kσ (cM1 3) (cP 3) wM1_3.S0) (cM1 3) (cP 3) (pOf edgeCap (cM1 3) (cP 3)) wM1_3.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_4_cP4_0 : edgeOk2 (kσ (cM1 4) (cP 4) wM1_4.S0) (cM1 4) (cP 4) (pOf edgeCap (cM1 4) (cP 4)) wM1_4.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_5_cP5_0 : edgeOk2 (kσ (cM1 5) (cP 5) wM1_5.S0) (cM1 5) (cP 5) (pOf edgeCap (cM1 5) (cP 5)) wM1_5.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_6_cP6_0 : edgeOk2 (kσ (cM1 6) (cP 6) wM1_6.S0) (cM1 6) (cP 6) (pOf edgeCap (cM1 6) (cP 6)) wM1_6.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cM1_7_cP7_0 : edgeOk2 (kσ (cM1 7) (cP 7) wM1_7.S0) (cM1 7) (cP 7) (pOf edgeCap (cM1 7) (cP 7)) wM1_7.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cR_cW_0 : edgeOk2 (kσ cR cW wR.S0) cR cW (pOf edgeCap cR cW) wR.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cR_cK_1 : edgeOk2 (kσ cR cK wR.S1) cR cK (pOf edgeCap cR cK) wR.S1 dirtyAll = true := by
  decide +kernel
theorem edge_cKr_cK_0 : edgeOk2 (kσ cKr cK wKr.S0) cKr cK (pOf edgeCap cKr cK) wKr.S0 dirtyAll = true := by
  decide +kernel
theorem edge_cKr_cW_1 : edgeOk2 (kσ cKr cW wKr.S1) cKr cW (pOf edgeCap cKr cW) wKr.S1 dirtyAll = true := by
  decide +kernel
theorem call_cK_cKr : callOk2 (cσ cRes cK cKr wK.S0) cRes [] cK cKr (pOf edgeCap cK cKr) wK.S0 dirtyAll
    [(0, 10000, 16400)] [] = true := by
  decide +kernel

/-! ## The copy's leaves and the groups' `memset` -/

/-- The ghosts past the gather that every cut keeps: `keepL` and `PostW`'s. -/
def postKeep : List Nat := keepL ++ [1006, 1007, 1040, 1043, 1117]

/-- The groups' count, as `cC1` computes it in RBX: `n & 60`, 32 bits. -/
def grSym : Sym := .bin .and .W32 (.un .trunc .W32 (.var 1006)) (.lit 60)

/-- `cC1`'s leaves: to `cR` (no group) and to `cG 0`, RBX `grSym`; neither writes. -/
theorem leaf_cC1 : wC1.S0.mem = [] ∧ svKeep (kσ cC1 cR wC1.S0) postKeep = true ∧ wC1.S1.mem = [] ∧
    svKeep (kσ cC1 (cGr 0) wC1.S1) postKeep = true ∧ svIs (kσ cC1 (cGr 0) wC1.S1) [(101, grSym)] = true := by
  decide +kernel

/-- **`cGr q`'s leaf**: the call of `memset` on the 4-way lanes (`1760(%rsp)`, 800 bytes) to `cM1 q`, RBX kept. -/
def GrOk (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    lf.stop == .callAt (.load 5 0 8) 418 &&
      callOk2 (cσ cRes (cGr q) (cM1 q) lf.S) cRes [] (cGr q) (cM1 q) (pOf edgeCap (cGr q) (cM1 q)) lf.S dirtyAll
        [(0, 1768, 2568)] [] &&
      decide ((cM1 q).rs.length ≤ pOf edgeCap (cGr q) (cM1 q)) &&
      svKeep (cσ cRes (cGr q) (cM1 q) lf.S) (postKeep ++ [101]) &&
      lf.S.reg .rdi == some (.ptr 0 1768) && lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.lit 800) &&
      lf.S.reg .rsp == some (.ptr 0 0) && writesWithin lf.S [(0, 0, 8)]

theorem chk_cGr0 : ∀ lv, run code jt cuts (cGr 0).i (cGr 0).S = some lv → GrOk 0 lv = true := by
  intro lv h
  rw [wGr0] at h
  cases h
  decide +kernel
theorem chk_cGr1 : ∀ lv, run code jt cuts (cGr 1).i (cGr 1).S = some lv → GrOk 1 lv = true := by
  intro lv h
  rw [wGr1] at h
  cases h
  decide +kernel
theorem chk_cGr2 : ∀ lv, run code jt cuts (cGr 2).i (cGr 2).S = some lv → GrOk 2 lv = true := by
  intro lv h
  rw [wGr2] at h
  cases h
  decide +kernel
theorem chk_cGr3 : ∀ lv, run code jt cuts (cGr 3).i (cGr 3).S = some lv → GrOk 3 lv = true := by
  intro lv h
  rw [wGr3] at h
  cases h
  decide +kernel
theorem chk_cGr4 : ∀ lv, run code jt cuts (cGr 4).i (cGr 4).S = some lv → GrOk 4 lv = true := by
  intro lv h
  rw [wGr4] at h
  cases h
  decide +kernel
theorem chk_cGr5 : ∀ lv, run code jt cuts (cGr 5).i (cGr 5).S = some lv → GrOk 5 lv = true := by
  intro lv h
  rw [wGr5] at h
  cases h
  decide +kernel
theorem chk_cGr6 : ∀ lv, run code jt cuts (cGr 6).i (cGr 6).S = some lv → GrOk 6 lv = true := by
  intro lv h
  rw [wGr6] at h
  cases h
  decide +kernel
theorem chk_cGr7 : ∀ lv, run code jt cuts (cGr 7).i (cGr 7).S = some lv → GrOk 7 lv = true := by
  intro lv h
  rw [wGr7] at h
  cases h
  decide +kernel

/-! ## The groups: the gather into the 4-way lanes, and the scatter back -/

/-- Lane `i` of state `j` of group `q`: its word in the permuted states, region 0's `10000 + 800 q + 200 j + 8 i`. -/
def grLane (q j i : Nat) : Sym := .load 0 (10000 + 800 * q + 200 * j + 8 * i) 8

/-- The parity of column `x` of state `j` of group `q`, as the gather computes it. -/
def grPar (q j x : Nat) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (grLane q j (x + 5)) (grLane q j x))
    (.bin .xor .W64 (grLane q j (x + 10)) (grLane q j (x + 15)))) (grLane q j (x + 20))

/-- Lane `j` of location `L` in a walk's state is `v`: its frame slot's word (region 0's `o + 8 + 8 j`, the slot
`o(%rsp)`) or its register's lane. -/
def locHas (S : SState) (L : ProverAsm.Keccak.X64.Loc) (j : Nat) (v : Sym) : Bool :=
  match L with
  | .slot o => (List.range 8).all fun u => findWrite 0 (o + 8 + 8 * j + u) S.mem == some (v, u)
  | .reg r => vlaneAt ((S.vreg r).getD []) j == v

/-- **`cM1 q`'s leaf**: at the 4-way Keccak-f's head (`permOff`), RAX `8`, RCX the round constants, RSP the frame's
`8`, RBX kept, R12 the group's states; lane `i` of state `j` at `inLoc[i]`, the column parities in `parReg`; the
gather writes the loop's slots and the 4-way lanes. -/
def M1Ok (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf => lf.stop == .at 502 &&
    lf.S.reg .rax == some (.lit 8) && lf.S.reg .rcx == some (.label ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.142") &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .rbx == some (.var 101) &&
    lf.S.reg .r12 == some (.ptr 0 (10000 + 800 * q)) &&
    (List.finRange 25).all (fun i => (List.range 4).all fun j => locHas lf.S inLoc[i] j (grLane q j i)) &&
    (List.finRange 5).all (fun x => (List.range 4).all fun j =>
      vlaneAt ((lf.S.vreg parReg[x]).getD []) j == grPar q j x) &&
    writesWithin lf.S [(0, 72, 904), (0, 1768, 2568)]

/-- The ghost number of a vector register that holds lanes at `cA` (`Keccak.BlockFacts.aRegs`). -/
def mmIx : RegMm → Nat
  | .mm12 => 12 | .mm6 => 6 | .mm5 => 5 | .mm7 => 7 | .mm8 => 8 | _ => 0

/-- Lane `j` of location `L` at `cA`: its slot's word, or its register's lane's ghost. -/
def aSym (L : ProverAsm.Keccak.X64.Loc) (j : Nat) : Sym :=
  match L with
  | .slot o => .load 0 (o + 8 + 8 * j) 8
  | .reg r => .var (300 + 4 * mmIx r + j)

/-- `cA`'s test: RBX less four is not zero (another group). -/
def aCond : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551612) (.var 101)) (.lit 0))

/-- **`cA q`'s leaves**: each writes lane `i` of state `4 q + j` back from `inLoc[i]` (and the 4-way lanes), RBX less
four; to the next group's head (none from group 7) or to `cR`. -/
def AOk (q : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf =>
    (List.finRange 25).all (fun i => (List.range 4).all fun j => (List.range 8).all fun u =>
      findWrite 0 (10000 + 800 * q + 200 * j + 8 * i + u) lf.S.mem == some (aSym inLoc[i] j, u)) &&
    writesWithin lf.S [(0, 1768, 2568), (0, 10000 + 800 * q, 10800 + 800 * q)] &&
    ((lf.stop == .at 412 && lf.conds == [(aCond, true)] &&
      (decide (q = 7) ||
        edgeOk2 (kσ (cA q) (cGr (q + 1)) lf.S) (cA q) (cGr (q + 1)) (pOf edgeCap (cA q) (cGr (q + 1))) lf.S dirtyAll &&
        svKeep (kσ (cA q) (cGr (q + 1)) lf.S) postKeep &&
        svIs (kσ (cA q) (cGr (q + 1)) lf.S) [(101, .bin .add .W64 (.lit 18446744073709551612) (.var 101))])) ||
     (lf.stop == .at 1003 && lf.conds == [(aCond, false)] &&
        edgeOk2 (kσ (cA q) cR lf.S) (cA q) cR (pOf edgeCap (cA q) cR) lf.S dirtyAll && svKeep (kσ (cA q) cR lf.S) postKeep))

theorem chk_cM10 : ∀ lv, run code jt cuts (cM1 0).i (cM1 0).S = some lv → M1Ok 0 lv = true := by
  intro lv h
  rw [wM1_0] at h
  cases h
  decide +kernel
theorem chk_cA0 : ∀ lv, run code jt cuts (cA 0).i (cA 0).S = some lv → AOk 0 lv = true := by
  intro lv h
  rw [wA0] at h
  cases h
  decide +kernel
theorem chk_cM11 : ∀ lv, run code jt cuts (cM1 1).i (cM1 1).S = some lv → M1Ok 1 lv = true := by
  intro lv h
  rw [wM1_1] at h
  cases h
  decide +kernel
theorem chk_cA1 : ∀ lv, run code jt cuts (cA 1).i (cA 1).S = some lv → AOk 1 lv = true := by
  intro lv h
  rw [wA1] at h
  cases h
  decide +kernel
theorem chk_cM12 : ∀ lv, run code jt cuts (cM1 2).i (cM1 2).S = some lv → M1Ok 2 lv = true := by
  intro lv h
  rw [wM1_2] at h
  cases h
  decide +kernel
theorem chk_cA2 : ∀ lv, run code jt cuts (cA 2).i (cA 2).S = some lv → AOk 2 lv = true := by
  intro lv h
  rw [wA2] at h
  cases h
  decide +kernel
theorem chk_cM13 : ∀ lv, run code jt cuts (cM1 3).i (cM1 3).S = some lv → M1Ok 3 lv = true := by
  intro lv h
  rw [wM1_3] at h
  cases h
  decide +kernel
theorem chk_cA3 : ∀ lv, run code jt cuts (cA 3).i (cA 3).S = some lv → AOk 3 lv = true := by
  intro lv h
  rw [wA3] at h
  cases h
  decide +kernel
theorem chk_cM14 : ∀ lv, run code jt cuts (cM1 4).i (cM1 4).S = some lv → M1Ok 4 lv = true := by
  intro lv h
  rw [wM1_4] at h
  cases h
  decide +kernel
theorem chk_cA4 : ∀ lv, run code jt cuts (cA 4).i (cA 4).S = some lv → AOk 4 lv = true := by
  intro lv h
  rw [wA4] at h
  cases h
  decide +kernel
theorem chk_cM15 : ∀ lv, run code jt cuts (cM1 5).i (cM1 5).S = some lv → M1Ok 5 lv = true := by
  intro lv h
  rw [wM1_5] at h
  cases h
  decide +kernel
theorem chk_cA5 : ∀ lv, run code jt cuts (cA 5).i (cA 5).S = some lv → AOk 5 lv = true := by
  intro lv h
  rw [wA5] at h
  cases h
  decide +kernel
theorem chk_cM16 : ∀ lv, run code jt cuts (cM1 6).i (cM1 6).S = some lv → M1Ok 6 lv = true := by
  intro lv h
  rw [wM1_6] at h
  cases h
  decide +kernel
theorem chk_cA6 : ∀ lv, run code jt cuts (cA 6).i (cA 6).S = some lv → AOk 6 lv = true := by
  intro lv h
  rw [wA6] at h
  cases h
  decide +kernel
theorem chk_cM17 : ∀ lv, run code jt cuts (cM1 7).i (cM1 7).S = some lv → M1Ok 7 lv = true := by
  intro lv h
  rw [wM1_7] at h
  cases h
  decide +kernel
theorem chk_cA7 : ∀ lv, run code jt cuts (cA 7).i (cA 7).S = some lv → AOk 7 lv = true := by
  intro lv h
  rw [wA7] at h
  cases h
  decide +kernel

end

end ProverAsm.Layout.FillJob.Keccak
