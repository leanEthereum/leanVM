module

public import ProverAsm.Bus.X64.LayoutOf.Tail.CutsE
public import ProverAsm.Runtime.X64.ReserveVerifier
import ProverAsm.Heavy

/-!
# `layout_of`, directives 584 to 763: the checks

The leaves of the walks of `CutsE` (`u…`), the edges and calls to the next cuts (`v…`), the arguments of the calls
(`x…`) and the words that the code writes (`wd…`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-! ## The leaves -/

def nulE (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)
def cRmE (j : Nat) : SBool := .and (.not (.cmp .ult .W64 (.lit (wdT j)) (.bin .sub .W64 (.var 124) (.lit (lnT j)))))
  (.not (.cmp .eq .W64 (.lit (wdT j)) (.bin .sub .W64 (.var 124) (.lit (lnT j)))))
def cLpE : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 104) (.var 123)) (.var 126))

theorem uA : shape tA [([], .call ProverAsm.Bus.X64.LayoutTables.tablesLabel 587)] = true := by decide +kernel
theorem uB : shape tB [([], .call "malloc" 592)] = true := by decide +kernel
theorem uC : shape tC [([(nulE 125, true)], .call ProverAsm.Runtime.handleAllocErrorLabel 1942),
    ([(nulE 125, false)], .at 594)] = true := by decide +kernel
theorem uD : shape tD [([], .at 622)] = true := by decide +kernel
theorem uE : ∀ j < 6, shape (tE j) [([(nulE (70 + j), true)], .at 653), ([(nulE (70 + j), false)],
    .at 631)] = true := by
  decide +kernel
theorem uE0 : ∀ j < 6, shape (tE0 j) [([], .call "calloc" 659)] = true := by decide +kernel
theorem uE1 : ∀ j < 6, shape (tE1 j) [([], .call "malloc" 636)] = true := by decide +kernel
theorem uF : ∀ j < 6, shape (tF j) [([(nulE 127, true)], .call ProverAsm.Runtime.rawVecHandleErrorLabel 2007),
    ([(nulE 127, false)], .at 638)] = true := by
  decide +kernel
theorem uG : ∀ j < 6, shape (tG j) [([(nulE 127, true)], .call ProverAsm.Runtime.rawVecHandleErrorLabel 2007),
    ([(nulE 127, false)], .at 710)] = true := by
  decide +kernel
theorem uH : ∀ j < 6, shape (tH j) [([], .at 710)] = true := by decide +kernel
theorem uI : ∀ j < 6, shape (tI j) [([(cRmE j, true)], .call ProverAsm.Runtime.X64.ReserveVerifier.reserveSym 737),
    ([(cRmE j, false)], .at 715)] = true := by decide +kernel
theorem uJ : ∀ j < 6, shape (tJ j) [([], .at 715)] = true := by decide +kernel
theorem uK : ∀ j < 6, shape (tK j) [([], .call "memcpy" 722)] = true := by decide +kernel
theorem uL : ∀ j < 6, shape (tL j) [([], .call "free" 726)] = true := by decide +kernel
theorem uM : ∀ j < 6, shape (tM j) [([(cLpE, true)], .at 622), ([(cLpE, false)], .at 741)] = true := by decide +kernel
theorem uN : shape tN [([], .at 746)] = true := by decide +kernel
theorem uO : shape tO [([], .call dropTablesLabel 759)] = true := by decide +kernel
theorem uP : shape tP [([(.cmp .eq .W64 (.var 90) (.lit 0), true)], .at 763),
    ([(.cmp .eq .W64 (.var 90) (.lit 0), false)], .call "free" 763)] = true := by decide +kernel

/-! ## The checks -/

def limO (n : Nat) : List (Nat × Nat × Nat) := [(0, 0, 912), (8, 0, n)]
theorem vA : kN 8 [] [] [(0, 248, 90), (0, 256, 91), (0, 264, 92)] e584 (e587 (.var 92)) (leafS tA 0) limF
    [(0, 248, 272)] = true := by decide +kernel
theorem vB : kN 8 [] [(.rax, 125)] [] (e587 (.lit 6)) e592 (leafS tB 0) limF [] = true := by decide +kernel
theorem vC : eN 8 [] e592 e594 (leafS tC 1) limF = true := by decide +kernel
def σD : List (Nat × Sym) := [(123, .var 91), (124, .lit 6), (125, .ptr 8 0), (126, .bin .add .W64 (.var 91)
    (.lit 624))]
theorem vD : eN 8 σD e594 (e622 0) (leafS tD 0) (limO 48) = true := by decide +kernel
def wD : List Write := [⟨8, 0, 8, .var 3⟩, ⟨8, 8, 8, .var 3⟩, ⟨8, 16, 8, .var 3⟩, ⟨8, 24, 8, .var 3⟩, ⟨8, 32, 8,
    .var 4⟩,
  ⟨8, 40, 8, .bin .add .W64 (.lit 6) (.var 75)⟩]
theorem wdD : wD.all (wordOk [] [] e594.toCut e594.toCut (leafS tD 0)) = true := by decide +kernel
theorem vEo : ∀ j < 6, eN 8 [] (e622 j) (o622 j) (e622 j).S [] = true := by decide +kernel
def σEp : List (Nat × Sym) := (List.range 13).map fun i ↦ (140 + i, .load 8 (8 * i) 8)
theorem vEp : ∀ j < 6, eN 8 σEp (o622 j) (o622 j) (o622 j).S [] = true := by decide +kernel
theorem wEp : ∀ j < 6, ∀ w ∈ (p622 j).words, w ∈ (o622 j).words ∨ w ∈ tbW j := by decide +kernel
theorem vEa : ∀ j < 6, eN 8 [] (p622 j) (b622 j 653 659) (leafS (tE j) 0) limF = true := by decide +kernel
theorem vEb : ∀ j < 6, eN 8 [] (p622 j) (b622 j 631 636) (leafS (tE j) 1) limF = true := by decide +kernel
theorem vE0 : ∀ j < 6, kN 8 [] [(.rax, 127)] [] (b622 j 653 659) (e636 j 659) (leafS (tE0 j) 0) limF [] = true := by
  decide +kernel
theorem vE1 : ∀ j < 6, kN 8 [] [(.rax, 127)] [] (b622 j 631 636) (e636 j 636) (leafS (tE1 j) 0) limF [] = true := by
  decide +kernel
theorem wdF : ∀ j < 6, (tbW j).all (wordOk [] [] (e636 j 636).toCut (e636 j 636).toCut (leafS (tF j) 1)) = true ∧
    (tbW j).all (wordOk [] [] (e636 j 659).toCut (e636 j 659).toCut (leafS (tG j) 1)) = true := by decide +kernel
def σF : List (Nat × Sym) := [(123, .ptr 8 0)]
theorem vF : ∀ j < 6, eN 8 σF (e636 j 636) (e638 j) (leafS (tF j) 1) limF = true := by decide +kernel
theorem vG : ∀ j < 6, eN 8 σF (e636 j 659) (e710 j) (leafS (tG j) 1) limF = true := by decide +kernel
def σHe : List (Nat × Sym) := [(127, .ptr 8 0)]
theorem vH : ∀ j < 6, eN 8 σHe (e638 j) (e710 j) (leafS (tH j) 0) (limO (8 * wdT j)) = true := by decide +kernel
/-- The copies. -/
def fiW (j : Nat) : List Write := (List.range (wdT j)).map fun i ↦ ⟨8, 8 * i, 8, .var (70 + j)⟩
theorem wdH : ∀ j < 6, (fiW j).all (wordOk [] [] (e638 j).toCut (e638 j).toCut (leafS (tH j) 0)) = true := by
  decide +kernel
theorem vI0 : ∀ j < 6, kN 8 [] [] [(0, 24, 124), (0, 32, 125)] (e710 j) (e737 j) (leafS (tI j) 0) limF
    [(0, 24, 40)] = true := by decide +kernel
theorem vI1 : ∀ j < 6, eN 8 [] (e710 j) (e715 j) (leafS (tI j) 1) limF = true := by decide +kernel
theorem vJ : ∀ j < 6, eN 8 [] (e737 j) (e715 j) (leafS (tJ j) 0) limF = true := by decide +kernel
def σKo (j : Nat) : List (Nat × Sym) := [(130, .bin .add .W64 (.var 125) (.lit (8 * lnT j)))]
theorem vKo : ∀ j < 6, eN 8 (σKo j) (e715 j) (o715 j) (e715 j).S [] = true := by decide +kernel
def cpR (j : Nat) : List (Nat × Nat × Nat) := (List.range (wdT j)).map fun i ↦ (8, 8 * i, 200 + i)
theorem vK : ∀ j < 6, kN 8 [] [] (cpR j) (o715 j) (e722 j) (leafS (tK j) 0) limF [(8, 0, 8 * wdT j)] = true := by
  decide +kernel
theorem vL : ∀ j < 6, kN 8 [] [] [] (e722 j) (e726 j) (leafS (tL j) 0) limF [] = true := by decide +kernel
theorem wdM : ∀ j < 6, (cpW j).all (wordOk [] [] (e726 j).toCut (e726 j).toCut (leafS (tM j) 0)) = true ∧
    (cpW j).all (wordOk [] [] (e726 j).toCut (e726 j).toCut (leafS (tM j) 1)) = true := by decide +kernel
def σM : List (Nat × Sym) := [(123, .bin .add .W64 (.var 123) (.lit 104))]
theorem vM : ∀ j < 5, eN 8 σM (e726 j) (e622 (j + 1)) (leafS (tM j) 0) limF = true := by decide +kernel
theorem vM5 : eN 8 [] (e726 5) e741 (leafS (tM 5) 1) limF = true := by decide +kernel
/-- The register with the flag. -/
def flE : Sym := .bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.var 124) (.lit 0)) (.lit 1) (.lit 0))
theorem vN : eN 8 [(133, flE)] e741 e746 (leafS tN 0) limF = true := by decide +kernel
theorem vO : kN 8 [] [] [] e746 e759 (leafS tO 0) limF [] = true := by decide +kernel
theorem vP : kN 8 [] [] [] e759 e763 (leafS tP 1) limF [] = true := by decide +kernel
def σQ : List (Nat × Sym) := [(90, .var 125), (91, .var 124)]
theorem vQ : eN 8 σQ k763 c763 k763.S [] = true := by decide +kernel

/-! ## The arguments -/

theorem yA : regsAre (leafS tA 0) [(.rdi, .ptr 0 248)] = true := by decide +kernel
theorem yB : regsAre (leafS tB 0) [(.rdi, .lit 48)] = true := by decide +kernel
theorem yC : regsAre (leafS tC 0) [(.rdi, .lit 8)] = true := by decide +kernel
theorem yE : ∀ j < 6, regsAre (leafS (tE0 j) 0) [(.rdi, .lit (8 * wdT j)), (.rsi, .lit 1)] = true ∧
    regsAre (leafS (tE1 j) 0) [(.rdi, .lit (8 * wdT j))] = true := by decide +kernel
theorem yF : ∀ j < 6, regsAre (leafS (tF j) 0) [(.rdi, .lit 8)] = true ∧
    regsAre (leafS (tG j) 0) [(.rdi, .lit 8)] = true := by decide +kernel
theorem yI : ∀ j < 6, regsAre (leafS (tI j) 0) [(.rdi, .ptr 0 24), (.rsi, .lit (lnT j)), (.rdx, .lit (wdT j)),
    (.rcx, .lit 8)] = true := by decide +kernel
def hdI : List Write := [⟨0, 24, 8, .var 124⟩, ⟨0, 32, 8, .var 125⟩]
theorem wdI : ∀ j < 6, hdI.all (wordOk [] [] (e710 j).toCut (e710 j).toCut (leafS (tI j) 0)) = true := by decide +kernel
theorem yK : ∀ j < 6, regsAre (leafS (tK j) 0) [(.rdi, .bin .add .W64 (.var 125) (.lit (8 * lnT j))), (.rsi, .var 127),
    (.rdx, .lit (8 * wdT j))] = true := by decide +kernel
theorem yL : ∀ j < 6, regsAre (leafS (tL j) 0) [(.rdi, .var 127)] = true := by decide +kernel
theorem yO : regsAre (leafS tO 0) [(.rdi, .var 91), (.rsi, .lit 6)] = true := by decide +kernel
theorem yP : regsAre (leafS tP 1) [(.rdi, .var 91)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.Tail
