module

public import ProverAsm.Bus.X64.Sort.QsP.Head

/-!
# `quicksort<(usize, Placement)>`: the entry and the loop's head

`entry_step`: fewer than `33` elements tail-call the small sort, else the loop's head.
-/

namespace ProverAsm.Bus.X64.Sort.QsP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Witness.SplitStackClosure1Closure05

set_option Elab.async false

@[expose] public section

/-- The frame's writes are the frame's. -/
theorem limF_fr : ∀ q ∈ limF, q.1 = 0 ∧ q.2.2 ≤ 96 := by
  intro q hq; simp only [limF, frD, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem limF_ok : LimOk 24 96 xs m0 A g limF := fun q hq => .inl (limF_fr q hq)

/-- The function's end. -/
abbrev DoneQ (rt : Runtime) (S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) : MachineState → Prop :=
  DoneP TripleAt 24 Le rt S σ xs m0

/-- The entry's length, as a word. -/
theorem rsi_eq (hpre : Pre rt S L σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length :=
  eq_ofNat_of (by have := len_bound hpre; omega) hpre.1.1.2.2.1

/-- **From the entry**: the small sort's tail call below `33` elements, else the loop's head. -/
theorem entry_step (hp : Placed code k) (hss : UnstableSpec smallSortLabel rt S TripleAt 24 0 32 Le)
    (hpre : Pre rt S L σ xs m0) (hS : 96 ≤ S) :
    Eventually (step1 Host.exe) (fun st => DoneQ rt S σ xs m0 st ∨
      ∃ g, AtP k S σ xs m0 lp (PLp TripleAt 24 Le rt S L σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hlb := len_bound hpre
  have hA0 : entry.rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ entry.dirty, q = (0, 0, 96) := fun q h => nomatch h
  have e5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi
  have e4 : g0 m0 4 = BitVec.ofNat 64 xs.length := (g0_reg .rsi).trans (rsi_eq hpre)
  have hrt0 := rtNow_entry hpre
  have hv0 : ElemsAt TripleAt 24 m0.dmem (reg m0 .rdi) xs := hpre.1.1.2.1
  have off0 : reg m0 .rdi = off (reg m0 .rdi) (24 * ([] : List T).length) := by
    simp [off]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (SBool.not (.cmp .ult .W64 (.var 4) (.lit 33))).eval (entry.envAt k (g0 m0) m0) = true := hc.1
    rw [ev_not, ult_lit (a := .var 4) (show (Sym.var 4).eval (entry.envAt k (g0 m0) m0) = _ from e4) (by omega) (by decide)] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
    have hw := ww_of_edgeOk2 okELp
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw limF_ok
    have hv' := leaf_keep tripleAt_local hpre hS hA hA0 hm hw limF_fr rfl hv0
    refine .done _ (.inr ⟨_, to_lp (pre := []) (cur := xs) hpre hS hA hA0 hAd hm hpc okELp limF_ok (by simp)
      (by show g0 m0 5 = _; rw [e5]; exact off0) e4 hc1 ⟨(Coarsen.df_leaf hm).trans hA.p, ?_, ?_, σ, [], xs,
        hrtf hrt0, (by simpa using hv'), (by simp), done_nil _, (by show g0 m0 5 = _; rw [e5]; exact off0), e4, ?_⟩⟩)
    · show 33 ≤ (g0 m0 4).toNat
      rw [e4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc1
    · show ((Sym.un .trunc .W32 (.var 2)).eval _).toNat < 2 ^ 32 ∧ ((Sym.un .trunc .W32 (.var 2)).eval _).toNat ≤ L
      rw [ev_trunc32]
      exact ⟨Nat.mod_lt _ (by decide), hpre.1.2.2.2⟩
    · show AncOk TripleAt 24 Le m0 (g0 m0 3) [] xs
      rw [show g0 m0 3 = reg m0 .rdx from g0_reg .rdx]
      rcases hpre.1.2.1 with h | ⟨p, hp', hle⟩
      · exact .inl h
      · by_cases h0 : reg m0 .rdx = 0
        · exact .inl h0
        · exact .inr (.inl ⟨rfl, rfl, h0, p, hp', hle⟩)
  · have hc1 : (SBool.not (.cmp .ult .W64 (.var 4) (.lit 33))).eval (entry.envAt k (g0 m0) m0) = false := hc.1
    rw [ev_not, ult_lit (a := .var 4) (show (Sym.var 4).eval (entry.envAt k (g0 m0) m0) = _ from e4) (by omega) (by decide)] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    have hw := ww_of_tailOk okESmall
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw limF_ok
    have hv' := leaf_keep tripleAt_local hpre hS hA hA0 hm hw limF_fr rfl hv0
    have hrdi : reg st'.data .rdi = off (reg m0 .rdi) (24 * ([] : List T).length) :=
      (hm.regs .rdi _ regsE1.1).trans (by show g0 m0 5 = _; rw [e5]; exact off0)
    have hrsi : reg st'.data .rsi = BitVec.ofNat 64 xs.length := (hm.regs .rsi _ regsE1.2).trans e4
    exact Eventually.mono (tail_sort tripleAt_local tripleAt_mapped (by decide) hss hpre hA hm hpc okESmall
      (pre := []) (cur := xs) (hrtf hrt0) (by simpa using hv') (by simp) (done_nil _) hrdi hrsi (Nat.zero_le _)
      (by omega) ((Coarsen.df_leaf hm).trans hA.p)) fun _ h => .inl h

end

end

end ProverAsm.Bus.X64.Sort.QsP
