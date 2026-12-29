module

public import ProverAsm.Bus.X64.Sort.QsL.Fs

/-!
# A Lomuto `quicksort`'s contract

- `part_loop`: a partition's turns, to the pivot's swap back, by induction on the turns' phase `phT`.
- `loop`: from the loop's head, the function's end or `Stp`, by induction on the elements' count (ghost 21): after
  a partition the loop goes on with fewer.
- `spec`: a monomorph meets `QuicksortSpec` for limits at most `L` with `B + 96 (L + 1)` bytes of stack, `B` its
  callees', by induction on the limit: the call on the left part is on a limit one less, `96` bytes lower. A run ends
  where the callees' may (`Stp`): the code itself calls no stop entry, and its `ud2` is refuted by the count.
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime}
  {S S' L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData}

/-- **A partition's turns**: from a turn's cut with phase below `μ`, the pivot's swap back, ghost 21 kept. -/
theorem part_loop (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS : 96 ≤ S)
    (hp : Placed C.code k) (eq : Bool) (n : BitVec 64) :
    ∀ (μ : Nat) (last same : Bool) (g : Nat → BitVec 64) (st : MachineState), phT last g < μ → g 21 = n →
      AtP s k S σ xs m0 (tcut s eq last same) (PT s E rt S L σ xs m0 eq last same) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ zero g', AtP s k S σ xs m0 (bcut s eq zero)
        (PFs s E rt S L σ xs m0 eq zero) g' st' ∧ g' 21 = n) st := by
  intro μ
  induction μ with
  | zero => intro _ _ _ _ h; omega
  | succ μ ih =>
    intro last same g st hlt e21 hA
    refine (turn_step C hs hpre hS hp hA).bind fun st1 h => ?_
    rcases h with ⟨last', same', g', hA', e', hph⟩ | ⟨zero, g', hA', e'⟩
    · exact ih last' same' g' st1 (by omega) (e'.trans e21) hA'
    · exact .done _ ⟨zero, g', hA', e'.trans e21⟩

/-- **The loop**: from the loop's head on fewer than `n` elements, the function's end or `Stp`. -/
theorem loop (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS' : S' + 96 ≤ S)
    (hp : Placed C.code k) {n1 : Nat} (hn1 : xs.length ≤ n1)
    (hheap : UnstableS Stp C.heapL rt S E.At s.sz 1 n1 E.Le) (hm3 : Median3S Stp C.m3L rt S' E.At s.sz)
    (hss : UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le) {L' : Nat} (hL' : L - 1 ≤ L')
    (hq : 0 < L → QuicksortS Stp C.selfL rt S' E.At s.sz E.Le L') :
    ∀ (n : Nat) (g : Nat → BitVec 64) (st : MachineState), (g 21).toNat < n →
      AtP s k S σ xs m0 (lp s) (PLp E.At s.sz E.Le rt S L σ xs m0) g st →
      Eventually (step1 Host.exe) (DoneQ Stp s E rt S σ xs m0) st := by
  have hS : 96 ≤ S := by omega
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro g st hlt hA
    -- the loop's next turn: on fewer elements
    have next : ∀ (m : Nat) st', m ≤ (g 21).toNat → RNext Stp s E k S L rt σ xs m0 m st' →
        Eventually (step1 Host.exe) (DoneQ Stp s E rt S σ xs m0) st' := by
      rintro m st' hm (hd | ⟨g', hA', hlt'⟩)
      · exact .done _ hd
      · exact ih g' st' (by omega) hA'
    -- from a partition's start
    have part : ∀ st1, PcNext s E k S L rt σ xs m0 (g 21) st1 →
        Eventually (step1 Host.exe) (DoneQ Stp s E rt S σ xs m0) st1 := by
      rintro st1 ⟨eq, r, o, g1, hA1, e1⟩
      refine (pc_step C hs hpre hS hp hA1).bind fun st2 ⟨g2, hA2, e2⟩ => ?_
      refine (part_loop C hs hpre hS hp eq (g 21) (phT false g2 + 1) false true g2 st2 (Nat.lt_succ_self _)
        (e2.trans e1) hA2).bind fun st3 ⟨zero, g3, hA3, e3⟩ => ?_
      have t3 := congrArg BitVec.toNat e3
      cases eq with
      | true => exact (fe_step C hs hpre hS hp hss hA3).bind fun st4 h => next _ st4 (Nat.le_of_eq t3) h
      | false =>
        refine (fs_step C hs hpre hS' hp hL' hq hA3).bind fun st4 h => ?_
        rcases h with ⟨g4, hA4, hlt4⟩ | hstop
        · exact (rq_step C hs hpre hS hp hss hA4).bind fun st5 h => next _ st5 (by omega) h
        · exact .done _ (.inr hstop)
    -- from the pivot's choice
    have piv : ∀ st1, PivNext s E k S L rt σ xs m0 (g 21) st1 →
        Eventually (step1 Host.exe) (DoneQ Stp s E rt S σ xs m0) st1 := by
      rintro st1 (⟨born, g1, hA1, e1⟩ | hpc)
      · exact (an_step C hs hpre hS hp hA1).bind fun st2 h => part st2 (e1 ▸ h)
      · exact part st1 hpc
    refine (lp_step C hs hpre hS' hp hn1 hheap hm3 hA).bind fun st1 h => ?_
    rcases h with hd | ⟨g1, hA1, e1⟩ | hpv
    · exact .done _ hd
    · exact (m3_step C hs hpre hS hp hA1).bind fun st2 h => piv st2 (e1 ▸ h)
    · exact piv st1 hpv

/-- **A limit's step**: the contract for limits at most `L` with `St` bytes of stack, given it for `L - 1` with `96`
bytes less. -/
theorem spec_step (C : Code s) (hs : ShapeOk s) (hp : Placed C.code k) (hl : Kraken.label! C.selfL = Host.addrOf k)
    {B : Nat} (hss : ∀ S, B ≤ S → UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le)
    (hheap : ∀ S n1, B ≤ S → UnstableS Stp C.heapL rt S E.At s.sz 1 n1 E.Le)
    (hm3 : ∀ S, B ≤ S → Median3S Stp C.m3L rt S E.At s.sz) (Lm St : Nat) (hS : B + 96 * (Lm + 1) ≤ St)
    (hq : 0 < Lm → QuicksortS Stp C.selfL rt (St - 96) E.At s.sz E.Le (Lm - 1)) :
    QuicksortS Stp C.selfL rt St E.At s.sz E.Le Lm := by
  intro σ0 ys d0 hqp
  have hpre : Pre s E rt St Lm σ0 ys d0 := ⟨hqp, ElemsAt.mapped E.mapped (pre_parts hqp.1).2.1⟩
  rw [hl]
  refine (entry_step C hs hp (hss St (by omega)) hpre (by omega)).bind fun st h => ?_
  rcases h with hd | ⟨g, hA⟩
  · exact .done _ hd
  · exact loop C hs hpre (S' := St - 96) (by omega) hp le_rfl (hheap St ys.length (by omega)) (hm3 _ (by omega))
      (hss St (by omega)) le_rfl hq _ g st (Nat.lt_succ_self _) hA

/-- **A monomorph meets its contract** for limits at most `L` with `B + 96 (L + 1)` bytes of stack, given the
small sort's, `heapsort`'s and `median3_rec`'s with `B`: by induction on the limit. -/
theorem spec (C : Code s) (hs : ShapeOk s) (hp : Placed C.code k) (hl : Kraken.label! C.selfL = Host.addrOf k)
    {B : Nat} (hss : ∀ S, B ≤ S → UnstableS Stp C.smallL rt S E.At s.sz 0 32 E.Le)
    (hheap : ∀ S n1, B ≤ S → UnstableS Stp C.heapL rt S E.At s.sz 1 n1 E.Le)
    (hm3 : ∀ S, B ≤ S → Median3S Stp C.m3L rt S E.At s.sz) :
    ∀ Lm St, B + 96 * (Lm + 1) ≤ St → QuicksortS Stp C.selfL rt St E.At s.sz E.Le Lm := by
  intro Lm
  induction Lm with
  | zero => exact fun St hS => spec_step C hs hp hl hss hheap hm3 0 St hS fun h => absurd h (by omega)
  | succ Lm ih =>
    exact fun St hS => spec_step C hs hp hl hss hheap hm3 (Lm + 1) St hS fun _ =>
      ih (St - 96) (by rw [Nat.mul_succ] at hS; omega)

end

end

end ProverAsm.Bus.X64.Sort.QsL
