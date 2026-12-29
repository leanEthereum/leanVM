module

public import ProverAsm.Bus.X64.LayoutTables.Tables.A.Fmt
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.A.Lab

/-!
# `tables`' phase A: the four `format!` loops

The loops push `keccakColumnsRs`' names 18 to 135: the 25 `in_{lane}` (`aF1 j`, `format!("{}_{}", "in", j)`), the
36 `out_{w}` (`aF2 j`), the 27 `inw_{v}` (`aF3 j`) and the first 29 of the 30 `cnt_{c}` (`aF4 j`); `cnt_29` is the
last `format!` (`aF4 29` to `aF4' 29`), its push the exit's (`A/Exit.lean`). Each kind of cut has one check over its
`j`s (`chkF1_ok` to `chkF4P_ok`, by `decide +kernel`); `fmt_loop` chains a loop's steps.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The cut after the push of a loop's `j`th name: the next head, or the next loop's after the last (`N` names). -/
def nxtF (N : Nat) (C : Nat → Cut2) (E : Cut2) (j : Nat) : Cut2 := if j + 1 = N then E else C (j + 1)

theorem chkF1_ok : ∀ j < 25, chkPair (aF1 j) (aF1R j) j = true := by decide +kernel

theorem chkF1P_ok : ∀ j < 25, chkPush (aF1R j) (nxtF 25 aF1 (aF2 0) j) (18 + j) 88 = true := by decide +kernel

theorem chkF2_ok : ∀ j < 36, chkLit (aF2 j) (aF2R j) tmplOut j = true := by decide +kernel

theorem chkF2P_ok : ∀ j < 36, chkPush (aF2R j) (nxtF 36 aF2 (aF3 0) j) (43 + j) 1416 = true := by decide +kernel

theorem chkF3_ok : ∀ j < 27, chkLit (aF3 j) (aF3R j) tmplInw j = true := by decide +kernel

theorem chkF3P_ok : ∀ j < 27, chkPush (aF3R j) (nxtF 27 aF3 (aF4 0) j) (79 + j) 1416 = true := by decide +kernel

theorem chkF4_ok : ∀ j < 30, chkLit (aF4 j) (aF4' j) tmplCnt j = true := by decide +kernel

theorem chkF4P_ok : ∀ j < 29, chkPush (aF4' j) (nxtF 29 aF4 (aF4 29) j) (106 + j) 1416 = true := by decide +kernel

/-- The loops' names in `keccakColumnsRs`. -/
theorem names_in : ∀ j < 25, keccakColumnsRs.getD (18 + j) "" = "in" ++ "_" ++ displayUsize j := by decide +kernel

theorem names_out : ∀ j < 36, keccakColumnsRs.getD (43 + j) "" = "out_" ++ displayUsize j := by decide +kernel

theorem names_inw : ∀ j < 27, keccakColumnsRs.getD (79 + j) "" = "inw_" ++ displayUsize j := by decide +kernel

theorem names_cnt : ∀ j < 30, keccakColumnsRs.getD (106 + j) "" = "cnt_" ++ displayUsize j := by decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **A loop of `N` names from slot `base`**, from its `j`th head: each name's call (`hcall`, the result pending at
the frame's `o`) and push (`hpush`), to `E` with the `N` names pushed, or a stop entry. -/
theorem fmt_loop {N base o : Nat} {C R : Nat → Cut2} {E : Cut2} {x : Nat → String}
    (hcall : ∀ j < N, ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtT k S σ0 m0 (C j) (fun g d => AFacts rt σ0 m0 (rA (base + j) cbP) [] g d ∧ True) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (R j)
        (fun g d => AFacts rt σ0 m0 (rA (base + j) (cbP ++ [(o, x j)])) [] g d ∧ True) g' st') st)
    (hpush : ∀ j < N, ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtT k S σ0 m0 (R j) (fun g d => AFacts rt σ0 m0 (rA (base + j) (cbP ++ [(o, x j)])) [] g d ∧ True) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (nxtF N C E j)
        (fun g d => AFacts rt σ0 m0 (rA (base + j + 1) cbP) [] g d ∧ True) g' st') st) :
    ∀ m j, N - j = m → j < N → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtT k S σ0 m0 (C j) (fun g d => AFacts rt σ0 m0 (rA (base + j) cbP) [] g d ∧ True) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
        ∃ g', AtT k S σ0 m0 E (fun g d => AFacts rt σ0 m0 (rA (base + N) cbP) [] g d ∧ True) g' st') st
  | 0, j, hm, hj, _, _, _ => absurd hm (by omega)
  | m + 1, j, hm, hj, g, st, hA => by
    refine Eventually.bind (hcall j hj hA) fun st h => ?_
    obtain h | ⟨g, hA⟩ := h
    · exact .done _ (.inl h)
    refine Eventually.bind (hpush j hj hA) fun st ⟨g, hA⟩ => ?_
    by_cases hN : j + 1 = N
    · simp only [nxtF, hN, ↓reduceIte] at hA
      subst hN
      exact .done _ (.inr ⟨g, hA⟩)
    · simp only [nxtF, hN, ↓reduceIte] at hA
      exact fmt_loop hcall hpush m (j + 1) (by omega) (by omega) hA

/-- **The `in_{lane}` loop**, from `aF1 0` to `aF2 0`. -/
theorem loop_in (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aF1 0) (fun g d => AFacts rt σ0 m0 (rA 18 cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (aF2 0) (fun g d => AFacts rt σ0 m0 (rA 43 cbP) [] g d ∧ True) g' st') st :=
  fmt_loop (N := 25) (base := 18) (o := 88) (C := aF1) (R := aF1R) (x := fun j => "in" ++ "_" ++ displayUsize j)
    (fun j hj _ _ hA => fmt_call_pair hp hfmt hSr hpre (chkF1_ok j hj) (by omega) hA)
    (fun j hj _ _ hA => fmt_push_step hp hpre (by omega) (chkF1P_ok j hj) (by omega) (by omega) (by omega)
      (names_in j hj) hA) 25 0 rfl (by omega) hA

/-- **The `out_{w}` loop**, from `aF2 0` to `aF3 0`. -/
theorem loop_out (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aF2 0) (fun g d => AFacts rt σ0 m0 (rA 43 cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (aF3 0) (fun g d => AFacts rt σ0 m0 (rA 79 cbP) [] g d ∧ True) g' st') st :=
  fmt_loop (N := 36) (base := 43) (o := 1416) (C := aF2) (R := aF2R) (x := fun j => "out_" ++ displayUsize j)
    (fun j hj _ _ hA => fmt_call_lit hp hfmt hSr hpre (chkF2_ok j hj) fmt_rod.2.2.1 lit_ok.1 (by omega) hA)
    (fun j hj _ _ hA => fmt_push_step hp hpre (by omega) (chkF2P_ok j hj) (by omega) (by omega) (by omega)
      (names_out j hj) hA) 36 0 rfl (by omega) hA

/-- **The `inw_{v}` loop**, from `aF3 0` to `aF4 0`. -/
theorem loop_inw (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aF3 0) (fun g d => AFacts rt σ0 m0 (rA 79 cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', AtT k S σ0 m0 (aF4 0) (fun g d => AFacts rt σ0 m0 (rA 106 cbP) [] g d ∧ True) g' st') st :=
  fmt_loop (N := 27) (base := 79) (o := 1416) (C := aF3) (R := aF3R) (x := fun j => "inw_" ++ displayUsize j)
    (fun j hj _ _ hA => fmt_call_lit hp hfmt hSr hpre (chkF3_ok j hj) fmt_rod.2.2.2.1 lit_ok.2.1 (by omega) hA)
    (fun j hj _ _ hA => fmt_push_step hp hpre (by omega) (chkF3P_ok j hj) (by omega) (by omega) (by omega)
      (names_inw j hj) hA) 27 0 rfl (by omega) hA

/-- **The `cnt_{c}` loop to its last name**, from `aF4 0` to `aF4' 29`, `cnt_29` pending at the frame's 1416. -/
theorem loop_cnt (hp : Placed code k) (hfmt : FormatSpecI rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (aF4 0) (fun g d => AFacts rt σ0 m0 (rA 106 cbP) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (aF4' 29) (fun g d =>
      AFacts rt σ0 m0 (rA 135 (cbP ++ [(1416, "cnt_" ++ displayUsize 29)])) [] g d ∧ True) g' st') st := by
  refine Eventually.bind (fmt_loop (N := 29) (base := 106) (o := 1416) (C := aF4) (R := aF4') (E := aF4 29)
    (x := fun j => "cnt_" ++ displayUsize j)
    (fun j hj _ _ hA => fmt_call_lit hp hfmt hSr hpre (chkF4_ok j (by omega)) fmt_rod.2.2.2.2 lit_ok.2.2 (by omega) hA)
    (fun j hj _ _ hA => fmt_push_step hp hpre (by omega) (chkF4P_ok j hj) (by omega) (by omega) (by omega)
      (names_cnt j (by omega)) hA) 29 0 rfl (by omega) hA) fun st h => ?_
  obtain h | ⟨g, hA⟩ := h
  · exact .done _ (.inl h)
  exact fmt_call_lit hp hfmt hSr hpre (chkF4_ok 29 (by omega)) fmt_rod.2.2.2.2 lit_ok.2.2 (by omega) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
