module

public import ProverAsm.Bus.X64.Sort.QsK.Loop

/-!
# The 16-byte quicksorts' contract from the small sort's step

`spec_of_ss`: a monomorph meets `QuicksortSpec` for limits at most `L` with `B + F (L + 1)` bytes of stack, `B` the
callees' and the small sort's, given its small sort's step (from `ss`, the function's end or a stop). By induction on
the limit: the recursive call is on a limit one less, with `F` bytes less of stack.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {k : Nat} {s : Shape}

/-- The small sort's step: from `ss`, with `Ss` bytes of stack, the function's end or a stop. -/
def SsStep (C : Code s) (rt : Runtime) (k Ss : Nat) : Prop :=
  ∀ S L σ xs m0 g st, Ss ≤ S → Pre C.Le rt S L σ xs m0 →
    AtK s k S σ xs m0 (ss s) (PSs C.Le rt S σ xs m0) g st →
    Eventually (step1 Host.exe) (DoneP PairAt 16 C.Le rt S σ xs m0) st

/-- **A monomorph meets its contract** for limits at most `L`, with `Sm + Sh + Ss + F (L + 1)` bytes of stack, given
`median3_rec`'s with `Sm`, `heapsort`'s with `Sh` and the small sort's step with `Ss`. -/
theorem spec_of_ss (C : Code s) (hs : FrameOk s) (hp : Placed C.code k) (hl : Kraken.label! C.lQ = Host.addrOf (k + 0))
    {Sm Sh Ss n0 : Nat} (hm3 : ∀ S, Sm ≤ S → Median3Spec C.lM rt S PairAt 16) (hn0 : n0 ≤ 33)
    (hheap : ∀ S n1, Sh ≤ S → UnstableSpec C.lH rt S PairAt 16 n0 n1 C.Le) (hss : SsStep C rt k Ss) :
    ∀ L S, Sm + Sh + Ss + s.F * (L + 1) ≤ S → QuicksortSpec C.lQ rt S PairAt 16 C.Le L := by
  intro L
  induction L with
  | zero => exact fun S hS => go 0 S hS fun h => absurd h (by omega)
  | succ L ih => exact fun S hS => go (L + 1) S hS fun _ => ih (S - s.F) (by rw [Nat.mul_succ] at hS; omega)
where
  go (L S : Nat) (hS : Sm + Sh + Ss + s.F * (L + 1) ≤ S)
      (hq : 0 < L → QuicksortSpec C.lQ rt (S - s.F) PairAt 16 C.Le (L - 1)) :
      QuicksortSpec C.lQ rt S PairAt 16 C.Le L := by
    have hF : s.F ≤ s.F * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
    intro σ xs m0 hqp
    have hpre : Pre C.Le rt S L σ xs m0 := ⟨hqp, ElemsAt.mapped pairAt_mapped (pre_parts hqp.1).2.1⟩
    rw [hl, Nat.add_zero]
    refine (entry_step C hs hpre (by omega) hp).bind fun st h => ?_
    rcases h with ⟨g, hA⟩ | ⟨g, hA⟩
    · refine (loop C hs hpre (S' := S - s.F) (by omega) hp hn0 le_rfl (hheap S xs.length (by omega))
        (hm3 _ (by omega)) le_rfl hq _ g st (Nat.lt_succ_self _) hA).bind fun st' h => ?_
      rcases h with hd | ⟨g', hA'⟩
      · exact .done _ hd
      · exact hss S L σ xs m0 g' st' (by omega) hpre hA'
    · exact hss S L σ xs m0 g st (by omega) hpre hA

end

end

end ProverAsm.Bus.X64.Sort.QsK
