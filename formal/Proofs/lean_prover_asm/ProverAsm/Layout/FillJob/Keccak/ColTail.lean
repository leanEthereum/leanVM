module

public import ProverAsm.Layout.FillJob.Keccak.ColStep
public import ProverAsm.Layout.FillJob.Keccak.LoopWalk
public import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring

/-!
# `KECCAK`'s fill's trampoline: a column's middle and tail

After the head's copy (`c2539`): with no whole 64-byte chunk left, to the tail's copy (`c2497`);
else to the streaming loop (`c2555`), whose iterations (`loop_iter`, `ntLoop`) copy the middle, to
`c2566`, then to the tail's copy. The tail's `memcpy` (`c2497`) writes the rest: the column's rows
of the window are written (`c2507`, `ColDone` past the column). At `c2507` the loop goes on to the
next column or, after the last, to the task's end (`c52`).
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of ntLoop)
open ProverX64V3Clmul.Witness.Closure0Closure2

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The written prefix after the middle: the head's and the middle's bytes. -/
def P2497 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2514 x g d ∧ CopyG x g ∧ (g 50).toNat = midN x (g 26).toNat (g 40).toNat ∧
    ColBytes x (g 26).toNat (g 40).toNat (headN x (g 26).toNat (g 40).toNat + midN x (g 26).toNat (g 40).toNat)
      d.dmem

/-- **The streaming loop's start** (`c2555`): the middle's bytes, its destination (`70`) and its
source plus `32` (`72`). -/
def P2555 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2539 x g d ∧ (g 61).toNat = midN x (g 26).toNat (g 40).toNat ∧ 0 < midN x (g 26).toNat (g 40).toNat ∧
    g 70 = dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat) ∧
    g 72 = srcA x (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat) + 32#64

/-- **After the streaming loop** (`c2566`). -/
def P2566 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2514 x g d ∧ CopyG x g ∧ (g 61).toNat = midN x (g 26).toNat (g 40).toNat ∧
    ColBytes x (g 26).toNat (g 40).toNat (headN x (g 26).toNat (g 40).toNat + midN x (g 26).toNat (g 40).toNat)
      d.dmem

/-- **After the tail's copy** (`c2507`): the column's rows of the window written. -/
def P2507 (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P2481 x g d ∧ ColG x g ∧ ColDone x (g 26).toNat ((g 40).toNat + 1) d.dmem

end

/-- The tail's bytes, evaluated: the bytes after the head modulo `64`. -/
theorem tailN_eval {a : BitVec 64} (h : a.toNat < 2 ^ 32) :
    (BinOp.apply .and .W32 a (BitVec.ofNat 64 63)).toNat = a.toNat % 64 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide]
  have e : ∀ n : Nat, n % 2 ^ 32 &&& (2 ^ 6 - 1) % 2 ^ 32 = n % 2 ^ 32 % 2 ^ 6 := fun n ↦ by
    rw [show (2 ^ 6 - 1) % 2 ^ 32 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [e, Nat.mod_eq_of_lt h]
  omega

/-- The tail's offset: the middle's bytes `or` the head's, their sum. -/
theorem tailOff_eval {mid head : BitVec 64} (hm : mid.toNat % 64 = 0) (hh : head.toNat < 64) :
    BinOp.apply .or .W64 mid head = mid + head := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add]
  obtain ⟨q, hq⟩ : ∃ q, mid.toNat = q <<< 6 := ⟨mid.toNat / 64, by rw [Nat.shiftLeft_eq]; omega⟩
  rw [hq, ← Nat.shiftLeft_add_eq_or_of_lt (show head.toNat < 2 ^ 6 by omega)]
  have := mid.isLt
  rw [← hq, Nat.mod_eq_of_lt]
  have : head.toNat ≤ 63 := by omega
  rw [Nat.shiftLeft_eq] at hq
  have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
  rw [hb]
  omega

section
variable [Kraken.Labels] {x : Ctx}

/-- The middle's bytes, evaluated. -/
theorem midE_eval (E : Env) : (midE.eval E).toNat = (E.vars 47).toNat - (E.vars 47).toNat % 64 := by
  show (BinOp.apply .and .W64 (E.vars 47) (BitVec.ofNat 64 18446744073709551552)).toNat = _
  simp only [BinOp.apply, low, Width.bits, BitVec.setWidth_eq]
  exact toNat_and_m64 _

/-- The head's bytes reach the 64-byte boundary when bytes are left after it. -/
theorem head_align {t c : Nat} (hlt : 64 ≤ 8 * rowsOf x t - headN x t c) :
    (dstA x t c).toNat + headN x t c ≡ 0 [MOD 64] := by
  unfold headN at *
  unfold Nat.ModEq
  have := Nat.mod_lt (dstA x t c).toNat (by decide : 64 > 0)
  rcases Nat.lt_or_ge ((64 - (dstA x t c).toNat % 64) % 64) (8 * rowsOf x t) with h | h <;> omega

theorem midN_mod (t c : Nat) : midN x t c % 64 = 0 := by unfold midN; omega

theorem headN_lt (t c : Nat) : headN x t c < 64 := by
  unfold headN; have := Nat.mod_lt (64 - (dstA x t c).toNat % 64) (by decide : 64 > 0); omega

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- The facts after the head's copy under other ghosts that agree from `20` to `49`. -/
theorem P2539.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : P2539 x g d)
    (e : ∀ j, 20 ≤ j → j < 50 → g' j = g j) : P2539 x g' d := by
  obtain ⟨h1, ⟨hw, h45, h46, h4647, h48, h49⟩, hb⟩ := h
  have e26 := e 26 (by decide) (by decide)
  have e40 := e 40 (by decide) (by decide)
  refine ⟨h1.congr fun j a b ↦ e j a (by omega), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [e40]; exact hw
  · rw [e 45 (by decide) (by decide), e40]; exact h45
  · rw [e 46 (by decide) (by decide), e26, e40]; exact h46
  · rw [e 46 (by decide) (by decide), e 47 (by decide) (by decide), e26]; exact h4647
  · rw [e 48 (by decide) (by decide), e26, e40]; exact h48
  · rw [e 49 (by decide) (by decide), e40]; exact h49
  · rw [e26, e40]; exact hb

/-- **After the head's copy**: to the tail's copy with no whole chunk left, else to the streaming
loop. -/
theorem c2539_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out NoH c2539 (P2539 x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 48 x.Out NoH c2497 (P2497 x) g' st' ∧ g' 26 = g 26 ∧ g' 40 = g 40) ∨
      (∃ g', At2 k x.m0 48 x.Out NoH c2555 (P2555 x) g' st' ∧ g' 26 = g 26 ∧ g' 40 = g 40)) st := by
  have hP := hA.p
  obtain ⟨⟨⟨⟨⟨f20, f21, f22, f23, f24, f25⟩, ht, -, -, hdf⟩, -, -⟩, ⟨c40, c41, c42, c43, c44⟩, -⟩,
    ⟨hw, h45, h46, h4647, h48, h49⟩, hcb⟩ := hP
  let env := c2539.envAt k g st.data
  have hmid : (midE.eval env).toNat = midN x (g 26).toNat (g 40).toNat := by
    rw [midE_eval]
    show (g 47).toNat - (g 47).toNat % 64 = _
    unfold midN; omega
  have hcond : ∀ b, SBool.eval env (.cmp .eq .W64 (.bin .and .W64 (.var 47) (.lit 18446744073709551552))
      (.lit 0)) = b → (b = true ↔ midN x (g 26).toNat (g 40).toNat = 0) := by
    intro b hb
    rw [← hb, ← hmid]
    simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    show (midE.eval env == BitVec.ofNat 64 0) = true ↔ _
    rw [beq_iff_eq]
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact BitVec.eq_of_toNat_eq (by rw [h]; rfl)
  have aliasesOk : ∀ (B : Cut2) (σ : List (Nat × Sym)), B.rs = rsC →
      B.aliases = baseAliases ++ [(.var 44, 7, 0), (tagA, 7, 0), (tagB, 7, 0)] →
      gOf σ env 25 = g 25 → gOf σ env 40 = g 40 → gOf σ env 44 = g 44 → ∀ (d : MachineData),
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ env) d) =
        (B.envAt k (gOf σ env) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro B σ hrs hal e25 e40 e44 d
    exact colAliases hrs hal (by rw [e25, e40, e44, c44, f25])
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w2539 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  all_goals
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hW := hm.sameOutside_within hA.wf (lim := [])
      (show writesWithin _ [] = true from by first | exact chk_2539.1 | exact chk_2539.2.2.1)
    have hP' : P2539 x g st'.data :=
      ⟨hA.p.1.walk hx hk hW (hm.df.trans hdf), hA.p.2.1, hcb.frame hW fun i _ h ↦ noLim _ h⟩
  · -- no whole chunk: the tail's copy
    have h0 := (hcond true hc.1).mp rfl
    refine .done _ (.inl ⟨_, hA.next hm hpc (B := c2497) (σ := σ2497a) (p := 8) (lim := []) chk_2539.2.1
      (fresh2_none (by decide)) (aliasesOk _ _ rfl rfl rfl rfl rfl _) ?_
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨(hP'.congr fun j a b ↦ by
          show (sv σ2497a j).eval env = g j
          simp only [sv, σ2497a, List.lookup, show (j == 50) = false by simp only [beq_eq_false_iff_ne]; omega,
            Option.getD_none]; rfl).1,
        (hP'.congr fun j a b ↦ by
          show (sv σ2497a j).eval env = g j
          simp only [sv, σ2497a, List.lookup, show (j == 50) = false by simp only [beq_eq_false_iff_ne]; omega,
            Option.getD_none]; rfl).2.1, hmid,
        show ColBytes x (g 26).toNat (g 40).toNat
          (headN x (g 26).toNat (g 40).toNat + midN x (g 26).toNat (g 40).toNat) st'.data.dmem by
          rw [h0, Nat.add_zero]; exact hP'.2.2⟩, rfl, rfl⟩)
    intro q hq
    simp only [c2497, colBase, base, List.mem_singleton] at hq
    subst hq
    exact alignAt_ok (o := 8) hx (show g 20 = _ from f20) (by decide) (by decide)
  · -- the streaming loop
    have hpos : 0 < midN x (g 26).toNat (g 40).toNat :=
      Nat.pos_of_ne_zero fun h ↦ absurd ((hcond false hc.1).mpr h) (by decide)
    have hge : 64 ≤ 8 * rowsOf x (g 26).toNat - headN x (g 26).toNat (g 40).toNat := by
      have := midN_mod (x := x) (g 26).toNat (g 40).toNat; unfold midN at hpos this; omega
    have hal := head_align (x := x) hge
    -- `head2E` is the head's bytes again
    have hh2 : head2E.eval env = g 46 := by
      have e46 := h46
      have ha := alignUp (dstA x (g 26).toNat (g 40).toNat)
      have hX : (Sym.bin .sub .W64 (.bin .add .W64 (.var 31) (.bin .and .W64 (.bin .add .W64 (.var 30) (.var 45))
          (.lit 18446744073709551552))) (.var 45)).eval env =
          ((63#64 + dstA x (g 26).toNat (g 40).toNat) &&& 18446744073709551552#64) -
            dstA x (g 26).toNat (g 40).toNat := by
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
        change (g 31 + ((g 30 + g 45) &&& 18446744073709551552#64)) - g 45 = _
        rw [ht.2.2.2.2.2.2, ht.2.2.2.2.2.1, h45]
        unfold dstA
        rw [show BitVec.ofNat 64 (256 * (g 26).toNat + 63) + (win x (g 40).toNat).1 =
            63#64 + ((win x (g 40).toNat).1 + BitVec.ofNat 64 (256 * (g 26).toNat)) by
          rw [BitVec.ofNat_add]; ac_rfl]
        generalize (63#64 + ((win x (g 40).toNat).1 + BitVec.ofNat 64 (256 * (g 26).toNat))) &&&
          18446744073709551552#64 = y
        rw [BitVec.zero_sub]
        ring
      apply BitVec.eq_of_toNat_eq
      rw [e46]
      have e : head2E.eval env = if CmpOp.apply .ult .W64 (g 43) ((Sym.bin .sub .W64 (.bin .add .W64 (.var 31)
          (.bin .and .W64 (.bin .add .W64 (.var 30) (.var 45)) (.lit 18446744073709551552))) (.var 45)).eval env) = true
          then g 43 else (Sym.bin .sub .W64 (.bin .add .W64 (.var 31) (.bin .and .W64 (.bin .add .W64 (.var 30)
            (.var 45)) (.lit 18446744073709551552))) (.var 45)).eval env := rfl
      rw [e, hX, c43]
      simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
      unfold headN
      split <;> rename_i h
      · simp only [BitVec.ult, decide_eq_true_eq] at h; rw [ha] at h; omega
      · simp only [BitVec.ult, Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt] at h
        rw [ha] at h ⊢; omega
    let g' := gOf σ2555 env
    have hg : ∀ j, j ≠ 61 → j ≠ 70 → j ≠ 72 → g' j = g j := fun j a b c ↦ by
      show (sv σ2555 j).eval env = g j
      simp only [sv, σ2555, List.lookup, show (j == 61) = false by simpa using a,
        show (j == 70) = false by simpa using b, show (j == 72) = false by simpa using c, Option.getD_none]
      rfl
    refine .done _ (.inr ⟨_, hA.next hm hpc (B := c2555) (σ := σ2555) (p := 8) (lim := []) chk_2539.2.2.2
      (fresh2_none (by decide))
      (aliasesOk _ _ rfl rfl (hg 25 (by decide) (by decide) (by decide)) (hg 40 (by decide) (by decide) (by decide))
        (hg 44 (by decide) (by decide) (by decide)) _) ?_
      (covered_cov (ex := []) (fun _ _ ↦ rfl) (by decide +kernel) (fun _ h ↦ h))
      ⟨hP'.congr fun j a b ↦ hg j (by omega) (by omega) (by omega), ?_, hpos, ?_, ?_⟩,
      hg 26 (by decide) (by decide) (by decide), hg 40 (by decide) (by decide) (by decide)⟩)
    · intro q hq
      simp only [c2555, colBase, base, List.mem_singleton] at hq
      subst hq
      exact alignAt_ok (o := 8) hx (show g' 20 = _ from (hg 20 (by decide) (by decide) (by decide)).trans f20)
        (by decide) (by decide)
    · show (midE.eval env).toNat = midN x (g' 26).toNat (g' 40).toNat
      rw [hmid]; rfl
    · show BinOp.apply .add .W64 (head2E.eval env) (BinOp.apply .add .W64 (g 29) (g 45)) =
        dstA x (g 26).toNat (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat)
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [hh2, ht.2.2.2.2.1, h45]
      apply BitVec.eq_of_toNat_eq
      rw [← h46]
      unfold dstA
      have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      have := (g 46).isLt
      omega
    · show BinOp.apply .add .W64 (head2E.eval env) (g 41) =
        srcA x (g 40).toNat + BitVec.ofNat 64 (headN x (g 26).toNat (g 40).toNat) + 32#64
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [hh2, c41]
      apply BitVec.eq_of_toNat_eq
      rw [← h46]
      have hb : (2 : Nat) ^ Width.W64.bits = 2 ^ 64 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      have := (g 46).isLt
      omega

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
