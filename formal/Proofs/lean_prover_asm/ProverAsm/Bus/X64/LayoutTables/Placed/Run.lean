module

public import ProverAsm.Bus.X64.LayoutTables.Placed.S5
public import ProverAsm.Heavy

/-!
# `placed` meets its contract

The steps in order: a term with a column (`term_run`), the terms' loop by induction on the terms left (`terms_run`),
the body of a write that reaches the limb (`body_run`), and the writes' loop by induction on the writes left
(`loop_run`), which ends at the return (`exit_post`) or a stop entry. `keccakPlaced_spec`: from the entry.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure8

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm Sf Sa Sd : Nat} {σ0 : RtState} {place : List Nat} {fb : FormRs}
  {tb : Option Node} {m0 : MachineData}

/-- The facts at the second `add`, after the four terms. -/
abbrev HA (rt : Runtime) (σ0 : RtState) (place : List Nat) (fb : FormRs) (tb : Option Node) (m0 : MachineData)
    (c : Nat) (es : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Held rt (σT σ0 tb) m0 384 (GE place c es) (rP (recI place fb (kOf m0) c es 4 true)) [] g d ∧ XR m0 True 280 d

/-- **A term with a column**, from its key's `malloc(16)` to the next term's head or the second `add`. -/
theorem term_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 384 ≤ S) (hfree : FreeSpec rt Sf)
    (hSf : Sf + 384 ≤ S) (hads : AddScaledSpec rt Sd) (hSd : addScaledStack Sd + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} {i : Nat} (s : Bool)
    (hs : s = false → i = 0) (hi : i < 4) (hl4 : es.length = 4) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 (cTM1 s) (HM1 rt σ0 place fb tb m0 c es i s) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (i + 1 = 4 ∧ ∃ g', AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384 (GE place c es)
        (rP (recI place fb (kOf m0) c es (i + 1) true)) [] g d ∧ XR m0 True 280 d) g' st') ∨
      (i + 1 < 4 ∧ ∃ g', AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es (i + 1)) g' st')) st := by
  have hS : 384 ≤ S := by omega
  refine Eventually.bind (tm1_step hp h hS s hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (tn1_step hp hmal hSm h s hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (tm2_step hp h hS s hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (tn2_step hp hads hSd h s hs (by omega) hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (ts_step hp hfree hSf h hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (tf1_step hp hfree hSf h hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact Eventually.mono (tf2_step hp h hS hi hA) fun _ h => .inr h

/-- **The terms' loop**, from term `i`'s head to the second `add`, by induction on the terms left. -/
theorem terms_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 384 ≤ S) (hfree : FreeSpec rt Sf)
    (hSf : Sf + 384 ≤ S) (hads : AddScaledSpec rt Sd) (hSd : addScaledStack Sd + 384 ≤ S)
    (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} {es : List (Nat × Nat)} (hl4 : es.length = 4) :
    ∀ n i g st, 4 - i = n → i < 4 → AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es i) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cAdd
        (HA rt σ0 place fb tb m0 c es) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i g st hn hi hA
    have next : ∀ st', ((i + 1 = 4 ∧ ∃ g', AtP k S σ0 tb m0 cAdd (fun g d => Held rt (σT σ0 tb) m0 384
        (GE place c es) (rP (recI place fb (kOf m0) c es (i + 1) true)) [] g d ∧ XR m0 True 280 d) g' st') ∨
        (i + 1 < 4 ∧ ∃ g', AtP k S σ0 tb m0 cT1 (HT1 rt σ0 place fb tb m0 c es (i + 1)) g' st')) →
        Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cAdd
          (HA rt σ0 place fb tb m0 c es) g' st') st' := fun st' hx => by
      rcases hx with ⟨h4, g', hA'⟩ | ⟨hlt, g', hA'⟩
      · rw [h4] at hA'
        exact .done _ (.inr ⟨g', hA'⟩)
      · exact ih (4 - (i + 1)) (by omega) (i + 1) g' st' rfl hlt hA'
    refine Eventually.bind (t1_step hp hmal hSm h hi hA) fun st1 hx => ?_
    rcases hx with hx | hx | ⟨g1, hA1⟩
    · exact next _ (.inl hx)
    · exact next _ (.inr hx)
    · refine Eventually.bind (term_run hp hmal hSm hfree hSf hads hSd h true (fun h => nomatch h) hi hl4 hA1)
        fun st2 hx => ?_
      rcases hx with hx | hx
      · exact .done _ (.inl hx)
      · exact next _ hx

/-- **The body of write `c`** that reaches the limb, from `cB` to the loop's head at `c + 1`. -/
theorem body_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 384 ≤ S) (hfree : FreeSpec rt Sf)
    (hSf : Sf + 384 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 384 ≤ S) (hads : AddScaledSpec rt Sd)
    (hSd : addScaledStack Sd + 384 ≤ S) (h : KeccakPlacedPre rt S σ0 place fb tb m0) {c : Nat} (hc : c < 8)
    (hr : kOf m0 < 2 * placedCellsRs (2 * c)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k S σ0 tb m0 cB (fun g d => Held rt (σT σ0 tb) m0 384 (GL c) (rP [(40, accF place fb (kOf m0) c)]) []
      g d ∧ XR m0 True 40 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cL
      (HL rt σ0 place fb tb m0 (c + 1)) g' st') st := by
  have hS : 384 ≤ S := by omega
  refine Eventually.bind (b_step hp hmal hSm h hc hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (m1_step hp h hS hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (n1_step hp hmal hSm h hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (m2_step hp h hS hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  refine Eventually.bind (n2_step hp h hS hA) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  refine Eventually.bind (p1_step hp hadd hSa h hA) fun st hx => ?_
  rcases hx with hx | ⟨g, hA⟩
  · exact .done _ (.inl hx)
  -- the table: at `cT0`, with the table `es`
  have tab : ∀ st es, es.filterMap entSel = keccakPlaceLimbRs c (kOf m0) → ∀ g,
      AtP k S σ0 tb m0 cT0 (HT0 rt σ0 place fb tb m0 c es) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtP k S σ0 tb m0 cL
        (HL rt σ0 place fb tb m0 (c + 1)) g' st') st := fun st es hfm g hA => by
    have hl4 : es.length = 4 := by rw [← hA.p.1.2.1.2]; rfl
    refine Eventually.bind (t0_step hp hmal hSm h hA) fun st hx => ?_
    obtain ⟨g, hA⟩ := hx
    refine Eventually.bind (term_run hp hmal hSm hfree hSf hads hSd h false (fun _ => rfl) (by decide) hl4 hA)
      fun st hx => ?_
    rcases hx with hx | ⟨h4, -⟩ | ⟨-, g, hA⟩
    · exact .done _ (.inl hx)
    · exact absurd h4 (by decide)
    refine Eventually.bind (terms_run hp hmal hSm hfree hSf hads hSd h hl4 _ 1 g st rfl (by decide) hA)
      fun st hx => ?_
    rcases hx with hx | ⟨g, hA⟩
    · exact .done _ (.inl hx)
    refine Eventually.bind (add_step hp hadd hSa h hr hl4 hfm hA) fun st hx => ?_
    rcases hx with hx | ⟨g, hA⟩
    · exact .done _ (.inl hx)
    exact Eventually.mono (f_step hp h hS hA) fun _ h => .inr h
  refine Eventually.bind (a1_step hp h hS hc hA) fun st hx => ?_
  rcases hx with ⟨es, hfm, g, hA⟩ | ⟨hp1, hp2, g, hA⟩
  · exact tab st es hfm g hA
  · refine Eventually.bind (w_step hp h hS hc hp1 hp2 hA) fun st hx => ?_
    obtain ⟨es, hfm, g, hA⟩ := hx
    exact tab st es hfm g hA

/-- **The writes' loop**, from the loop's head at `c`, by induction on the writes left. -/
theorem loop_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 384 ≤ S) (hfree : FreeSpec rt Sf)
    (hSf : Sf + 384 ≤ S) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 384 ≤ S) (hads : AddScaledSpec rt Sd)
    (hSd : addScaledStack Sd + 384 ≤ S) (h : KeccakPlacedPre rt S σ0 place fb tb m0) :
    ∀ n c g st, 8 - c = n → c ≤ 8 → AtP k S σ0 tb m0 cL (HL rt σ0 place fb tb m0 c) g st →
      Eventually (step1 Host.exe) (Done rt S σ0 place fb tb m0) st := by
  have hS : 384 ≤ S := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c g st hn hc hA
    refine Eventually.bind (l_step hp h hS hc hA) fun st1 hx => ?_
    rcases hx with hx | ⟨hc8, g1, hA1⟩ | ⟨hc8, hr, g1, hA1⟩
    · exact .done _ hx
    · exact ih (8 - (c + 1)) (by omega) (c + 1) g1 st1 rfl (by omega) hA1
    · refine Eventually.bind (body_run hp hmal hSm hfree hSf hadd hSa hads hSd h hc8 hr hA1) fun st2 hx => ?_
      rcases hx with hx | ⟨g2, hA2⟩
      · exact .done _ (.inr hx)
      · exact ih (8 - (c + 1)) (by omega) (c + 1) g2 st2 rfl (by omega) hA2

end

section
variable [Host] {k : Nat} {rt : Runtime} {Sr : Nat}

/-- **`placed` meets its contract**, with `malloc`'s, `free`'s, `add`'s and `add_scaled`'s for stacks within `Sr`. -/
theorem keccakPlaced_spec (hp : Placed code k) {Sm Sf Sa Sd : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm ≤ Sr)
    (hfree : FreeSpec rt Sf) (hSf : Sf ≤ Sr) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa ≤ Sr)
    (hads : AddScaledSpec rt Sd) (hSd : addScaledStack Sd ≤ Sr) : KeccakPlacedSpec rt Sr := by
  intro S σ0 place fb tb hst m0 h
  have hl : Kraken.label! keccakPlacedLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  unfold keccakPlacedStack at hst
  refine Eventually.bind (entry_step hp h (by omega)) fun st hx => ?_
  obtain ⟨g, hA⟩ := hx
  exact loop_run hp hmal (by omega) hfree (by omega) hadd (by omega) hads (by omega) h _ 0 g st rfl (by decide) hA

end

#guard_axioms keccakPlaced_spec

end

end ProverAsm.Bus.X64.LayoutTables.Placed
