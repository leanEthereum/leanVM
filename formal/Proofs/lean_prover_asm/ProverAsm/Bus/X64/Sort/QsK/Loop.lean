module

public import ProverAsm.Bus.X64.Sort.QsK.Fin

/-!
# The 16-byte quicksorts: the loop

`loop`: from the loop's head, the function's end, a stop or the small sort. Each step keeps ghost 21, the elements'
count, from the head to `fs` or `fe`; after the partition the loop goes on with fewer (`Back`), so the loop ends by
induction on the count.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

theorem posOf_mem (i : Nat) : ((posOf i).1, (posOf i).2) ∈ [((1 : Nat), (0 : Int)), (1, 16), (2, 0)] := by
  unfold posOf
  split
  · simp
  · split <;> simp

section
variable [Host] {rt : Runtime} {S S' L L' k n0 n1 : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}

/-- **The loop**: from the loop's head on fewer than `n` elements, the function's end, a stop or the small sort. -/
theorem loop (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS' : S' + s.F ≤ S)
    (hp : Placed C.code k) (hn0 : n0 ≤ 33) (hn1 : xs.length ≤ n1)
    (hheap : UnstableSpec C.lH rt S PairAt 16 n0 n1 C.Le) (hm3 : Median3Spec C.lM rt S' PairAt 16) (hL' : L - 1 ≤ L')
    (hq : 0 < L → QuicksortSpec C.lQ rt S' PairAt 16 C.Le L') :
    ∀ (n : Nat) (g : Nat → BitVec 64) (st : MachineState), (g 21).toNat < n →
      AtK s k S σ xs m0 (lp s) (PLp PairAt 16 C.Le rt S L σ xs m0) g st →
      Eventually (step1 Host.exe) (fun st => DoneP PairAt 16 C.Le rt S σ xs m0 st ∨
        ∃ g, AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st) st := by
  have hS : s.F ≤ S := by omega
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro g st hlt hA
    -- back at the loop's head with fewer elements, or the small sort
    have back : ∀ st', Back s C.Le rt S L σ xs m0 k (g 21).toNat st' →
        Eventually (step1 Host.exe) (fun st => DoneP PairAt 16 C.Le rt S σ xs m0 st ∨
          ∃ g, AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st) st' := by
      rintro st' (⟨g', hA', hlt'⟩ | hss)
      · exact ih g' st' (by omega) hA'
      · exact .done _ (.inr hss)
    -- from a partition's start
    have part : ∀ eq i g1 st1, AtK s k S σ xs m0 (pcOf s eq (posOf i).1 (posOf i).2)
        (PPc C.Le rt S L σ xs m0 eq (posOf i).1 (posOf i).2) g1 st1 → g1 21 = g 21 →
        Eventually (step1 Host.exe) (fun st => DoneP PairAt 16 C.Le rt S σ xs m0 st ∨
          ∃ g, AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st) st1 := by
      intro eq i g1 st1 hA1 e1
      refine (pl_step C hs hpre hS hp (posOf_mem i) hA1).bind fun st2 ⟨g2, μ, hA2, e2⟩ => ?_
      refine (part_loop C hs hpre hS hp μ 0 true g2 st2 (by omega) hA2).bind fun st3 ⟨zero, g3, hA3, e3⟩ => ?_
      have e : g3 21 = g 21 := e3.trans (e2.trans e1)
      cases eq with
      | true => exact (fe_step C hs hpre hS hp hA3).bind fun st4 h => back st4 (by rw [← e]; exact h)
      | false =>
        refine (fs_step C hs hpre hS' hp hL' hq hA3).bind fun st4 h => ?_
        rcases h with ⟨g4, hA4⟩ | hstop
        · exact (rq_step C hs hpre hS hp hA4).bind fun st5 h => back st5 (by rw [← e]; exact h)
        · exact .done _ (.inl (.inr hstop))
    -- from the pivot's choice
    have piv : ∀ st1, PivNext s C.Le rt S L σ xs m0 k (g 21) st1 →
        Eventually (step1 Host.exe) (fun st => DoneP PairAt 16 C.Le rt S σ xs m0 st ∨
          ∃ g, AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st) st1 := by
      rintro st1 (⟨born, g1, hA1, e1⟩ | ⟨i, g1, hA1, e1⟩)
      · exact (an_step C hs hpre hS hp hA1).bind fun st2 ⟨eq, i, g2, hA2, e2⟩ => part eq i g2 st2 hA2 (e2.trans e1)
      · exact part false i g1 st1 (AtQ.withP hA1 (Piv.mono (fun _ _ _ h => ⟨h, fun h => nomatch h⟩) hA1.p)) e1
    refine (lp_step C hs hpre hS' hp hn0 hn1 hheap hm3 hA).bind fun st1 h => ?_
    rcases h with hd | ⟨g1, hA1, e1⟩ | hpv
    · exact .done _ (.inl hd)
    · exact (m3_step C hs hpre hS hp hA1).bind fun st2 h => piv st2 (by rw [← e1]; exact h)
    · exact piv st1 hpv

end

end

end ProverAsm.Bus.X64.Sort.QsK
