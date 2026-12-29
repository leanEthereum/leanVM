module

public import ProverAsm.Bus.X64.Sort.QsL.Code

/-!
# A Lomuto `quicksort`'s entry

`entry_step`: from the entry, fewer than `33` elements tail-call the small sort, else the loop's head.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Commit.X64.Finish (tailOk)

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {s : Shape} {α : Type} {E : Elem α s.sz s.ko} {rt : Runtime} {S L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData}

/-- The function's end, or `Stp`. -/
abbrev DoneQ (Stp : MachineState → Prop) (s : Shape) {α : Type} (E : Elem α s.sz s.ko) (rt : Runtime) (S : Nat)
    (σ : RtState) (xs : List α) (m0 : MachineData) : MachineState → Prop :=
  DonePS Stp E.At s.sz E.Le rt S σ xs m0

/-- The entry's length, as a word. -/
theorem rsi_eq (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length :=
  eq_ofNat_of (by have := len_bound hpre; have := Nat.mul_le_mul_right xs.length hs.sz8; omega) hpre.1.1.2.2.1

/-- **From the entry**: the small sort's tail call below `33` elements, else the loop's head. -/
theorem entry_step (C : Code s) (hs : ShapeOk s) (hp : Placed C.code k)
    (hss : UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S) :
    Eventually (step1 Host.exe) (fun st => DoneQ Stp s E rt S σ xs m0 st ∨
      ∃ g, AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hs hpre hS
  have hlb := len_bound hpre
  have hsz8 := hs.sz8
  have hL8 := Nat.mul_le_mul_right xs.length hsz8
  have hA0 : (entry s).rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ (entry s).dirty, q = (0, 0, 96) := fun q h => nomatch h
  have e5 : g0 m0 5 = reg m0 .rdi := g0_reg .rdi
  have e4 : g0 m0 4 = BitVec.ofNat 64 xs.length := (g0_reg .rsi).trans (rsi_eq hs hpre)
  have hrt0 := rtNow_entry hpre
  have hv0 : ElemsAt E.At s.sz m0.dmem (reg m0 .rdi) xs := hpre.1.1.2.1
  have off0 : reg m0 .rdi = off (reg m0 .rdi) (s.sz * ([] : List α).length) := by
    simp [off]
  obtain ⟨S0, S1, hw, okL, okS, hrdi1, hrsi1⟩ := C.wE
  have v4 : (Sym.var 4).eval ((entry s).envAt k (g0 m0) m0) = BitVec.ofNat 64 xs.length := e4
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : c33.eval ((entry s).envAt k (g0 m0) m0) = true := hc.1
    rw [c33, ev_not, ult_lit v4 (by omega) (by decide)] at hc1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc1
    have hw' := ww_of_edgeOk2 okL
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr rfl hv0
    have h20 : gOf (σE s) ((entry s).envAt k (g0 m0) m0) 20 = off (reg m0 .rdi) (s.sz * ([] : List α).length) := by
      show g0 m0 5 = _; rw [e5]; exact off0
    have h21 : gOf (σE s) ((entry s).envAt k (g0 m0) m0) 21 = BitVec.ofNat 64 xs.length := e4
    refine .done _ (.inr ⟨_, to_lp (pre := []) (cur := xs) hs hpre hS hA hA0 hAd hm hpc okL limF_ok (by simp) rfl
      h20 h21 ?_ ?_ hc1 ⟨(Coarsen.df_leaf hm).trans hA.p, ?_, ?_, σ, [], xs,
        hrtf hrt0, (by simpa using hv'), (by simp), done_nil _, h20, h21, ?_⟩⟩)
    · show (s.vBOf (.var 5) (.var 4)).eval _ = _
      rw [hs.hvB _ (.var 5) (.var 4) _ _ (show (Sym.var 5).eval ((entry s).envAt k (g0 m0) m0) = reg m0 .rdi from e5) v4
        (by omega)]
      simp [off]
    · show (s.vCOf (.var 5) (.var 4)).eval _ = _
      rw [hs.hvC _ (.var 5) (.var 4) _ _ (show (Sym.var 5).eval ((entry s).envAt k (g0 m0) m0) = reg m0 .rdi from e5) v4
        (by omega)]
      simp [off]
    · rw [h21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hc1
    · show ((Sym.un .trunc .W32 (.var 2)).eval _).toNat < 2 ^ 32 ∧ ((Sym.un .trunc .W32 (.var 2)).eval _).toNat ≤ L
      rw [ev_trunc32]
      exact ⟨Nat.mod_lt _ (by decide), hpre.1.2.2.2⟩
    · show AncOk E.At s.sz E.Le m0 (g0 m0 3) [] xs
      rw [show g0 m0 3 = reg m0 .rdx from g0_reg .rdx]
      rcases hpre.1.2.1 with h | ⟨p, hp', hle⟩
      · exact .inl h
      · by_cases h0 : reg m0 .rdx = 0
        · exact .inl h0
        · exact .inr (.inl ⟨rfl, rfl, h0, p, hp', hle⟩)
  · have hc1 : c33.eval ((entry s).envAt k (g0 m0) m0) = false := hc.1
    rw [c33, ev_not, ult_lit v4 (by omega) (by decide)] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    have hw' := ww_of_tailOk okS
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' limF_ok
    have hv' := leaf_keep E.moves.local hpre hS hA hA0 hm hw' limF_fr rfl hv0
    have hrdi : reg st'.data .rdi = off (reg m0 .rdi) (s.sz * ([] : List α).length) :=
      (hm.regs .rdi _ hrdi1).trans (by show g0 m0 5 = _; rw [e5]; exact off0)
    have hrsi : reg st'.data .rsi = BitVec.ofNat 64 xs.length := (hm.regs .rsi _ hrsi1).trans e4
    exact Eventually.mono (tail_sort E.moves.local E.mapped (by omega) hss hpre hA hm hpc okS
      (pre := []) (cur := xs) (hrtf hrt0) (by simpa using hv') (by simp) (done_nil _) hrdi hrsi (Nat.zero_le _)
      (by omega) ((Coarsen.df_leaf hm).trans hA.p)) fun _ h => .inl h

end

end

end ProverAsm.Bus.X64.Sort.QsL
