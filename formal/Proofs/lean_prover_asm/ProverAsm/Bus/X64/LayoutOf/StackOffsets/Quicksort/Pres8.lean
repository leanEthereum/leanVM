module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Final

/-!
# `quicksort`'s small sort: the 8-word presort

Below `16` words (`s4`): from `8` words a `sort4_stable` of each half's first four words into the
scratch's words `0` and `n / 2` (`j1`, `j2`); below `8`, the copy of each half's first word there
(`t1`, regions 5 to 8: `v[0]`, `v[n / 2]`, the scratch's words `0` and `n / 2`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at `j1`: from `8` words, the first four sorted into the scratch's word `0`. -/
def PJ1 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ 8 ≤ xs.length ∧ xs.length < 16 ∧ Piece m0 d 0 (keySort sizes (W xs 0 4))

/-- The facts at `j2`: the presort done with `4` words. -/
def PJ2 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PP 4 m0 sizes xs e c g d ∧ 8 ≤ xs.length ∧ xs.length < 16

/-- The facts at `t1`: below `8` words, ghosts 24 and 25 `v`'s and the scratch's words `n / 2`. -/
def PT1 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ xs.length < 8 ∧
    g 24 = reg m0 .rdi + BitVec.ofNat 64 (8 * (xs.length / 2)) ∧
    g 25 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2))

theorem frameCut_t1 : FrameCut t1 := ⟨rfl, fun q hq => by simpa [t1] using hq⟩

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *; omega

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`s4`**: below `8` words to `t1`; else `sort4_stable` of the first four into the scratch's
word `0`. -/
theorem s4_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) s4 (Pq rt σ S m0 s4 (PS4 m0 xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) t1 (Pq rt σ S m0 t1 (PT1 m0 xs e c)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) j1 (Pq rt σ S m0 j1 (PJ1 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hsf, h16⟩ := hA.p
  obtain ⟨e22, e3, -, ehalf⟩ := sf_evals (k := k) (B := s4) (d' := st.data) hpre hsf
    (hA.fixed.regs .rdx)
  have ⟨hclo, _, h23, h2, hN, _⟩ := hsf
  have hn64 : xs.length < 2 ^ 64 := by omega
  have h23' : (s4.envAt k g st.data).vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, h23, rsi_eq hpre]
  have hroom := room hpre hN
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS4 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below eight words: `t1`
    have h8 : xs.length < 8 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, h23', ult_nat (m := 7) hn64 (by decide),
        eq_nat (m := 7) hn64 (by decide), Bool.or_eq_true, decide_eq_true_eq] at this
      omega
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okS4T1
    obtain ⟨-, -, hk', hsf', -⟩ := sf_leaf hpre hS128 hA frameCut_s4 rfl hm hww hsf
    set g' := gOf σT1 (s4.envAt k g st.data)
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
    have e24 : g' 24 = reg m0 .rdi + BitVec.ofNat 64 (8 * (xs.length / 2)) := by
      show (add64 (.var 22) (mul8 half)).eval _ = _
      rw [ev_add, e22, ehalf]
    have e25 : g' 25 = reg m0 .rdx + BitVec.ofNat 64 (8 * (xs.length / 2)) := by
      show (add64 (.var 3) (mul8 half)).eval _ = _
      rw [ev_add, e3, ehalf]
    have e22' : g' 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * 0) := by
      show g 22 = _; rw [hsf.2.1]; simp
    have e3' : g' 3 = reg m0 .rdx + BitVec.ofNat 64 (8 * 0) := by
      show g Reg64.rdx.idx = _; rw [hA.fixed.regs .rdx]; simp
    have hclo' : Clo m0 e c g' := hclo
    have hreg : RegsOk σ S m0 t1 g' := fun r b n hbr => by
      by_cases hr : r < 5
      · exact rs0_ok hpre (B := t1) rfl (by decide) (by decide) e17 hclo' hr hbr
      · match r, hr, hbr with
        | 5, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          exact e22' ▸ v_born hpre (B := t1) (r := 5) (m := 1) (by decide) (by decide) (by decide)
            (by omega)
        | 6, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          exact e24 ▸ v_born hpre (B := t1) (r := 6) (m := 1) (by decide) (by decide) (by decide)
            (by omega)
        | 7, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          exact e3' ▸ s_born hpre (B := t1) (r := 7) (m := 1) (by decide) (by decide) (by decide)
            (by omega)
        | 8, _, hbr =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
          exact e25 ▸ s_born hpre (B := t1) (r := 8) (m := 1) (by decide) (by decide) (by decide)
            (by omega)
        | r + 9, _, hbr => cases hbr
    have hba : BornApart t1 g' := by
      have a56 := vv_apart hpre (j := 0) (m := 1) (j' := xs.length / 2) (m' := 1) (by omega)
        (by omega) (by decide) (by decide) (by omega)
      have a78 := ss_apart hpre (j := 0) (m := 1) (j' := xs.length / 2) (m' := 1) (by omega)
        (by omega) (by decide) (by decide) (by omega)
      have avs : ∀ j j', j + 1 ≤ xs.length → j' + 1 ≤ (reg m0 .rcx).toNat →
          Apart (reg m0 .rdi + BitVec.ofNat 64 (8 * j)) (8 * 1)
            (reg m0 .rdx + BitVec.ofNat 64 (8 * j')) (8 * 1) := fun j j' h h' =>
        vs_apart hpre h h' (by decide) (by decide)
      intro r r2 b b2 n n2 hne hr hr2 hb hb2
      simp only [t1, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
      rcases hr with rfl | rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl | rfl <;>
        (try exact absurd rfl hne) <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm) <;>
        (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm) <;>
        simp only [e22', e24, e3', e25]
      · exact a56
      · exact avs _ _ (by omega) (by omega)
      · exact avs _ _ (by omega) (by omega)
      · exact Apart.symm' a56
      · exact avs _ _ (by omega) (by omega)
      · exact avs _ _ (by omega) (by omega)
      · exact Apart.symm' (avs _ _ (by omega) (by omega))
      · exact Apart.symm' (avs _ _ (by omega) (by omega))
      · exact a78
      · exact Apart.symm' (avs _ _ (by omega) (by omega))
      · exact Apart.symm' (avs _ _ (by omega) (by omega))
      · exact Apart.symm' a78
    refine .done _ (.inl ⟨_, next_at hpre hS128 hA frameCut_s4 frameCut_t1 (by decide) hm hpc okS4T1
      hreg hba (fun q hq => ?_) (fun q hq => by cases hq) ⟨hsf', h8, e24, e25⟩⟩)
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := t1) rfl e17 hclo' hk' q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
      rcases hq with rfl | rfl | rfl | rfl <;>
        exact (BitVec.add_zero _).symm.trans (by rw [z0]; rfl)
  · -- from eight words: `sort4_stable` of the first four into the scratch's word `0`
    have h8 : 8 ≤ xs.length := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, h23', ult_nat (m := 7) hn64 (by decide),
        eq_nat (m := 7) hn64 (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
      omega
    exact Eventually.mono (sort4_kstep hS h4 hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm
      argsS4 hpc rfl okS4J1 (o := 0) (j := 0) (by omega) (by omega) (by rw [e22]; simp)
      (by rw [e3]; simp) fun d2 hsf2 hp2 _ => ⟨hsf2, h8, h16, hp2⟩)
      fun _ h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)

/-- **`j1` to `j2`**: the second half's first four words sorted into the scratch's word `n / 2`. -/
theorem j1_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) j1 (Pq rt σ S m0 j1 (PJ1 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) j2 (Pq rt σ S m0 j2 (PJ2 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
        Stp st) st := by
  obtain ⟨-, -, -, -, hsf, h8, h16, hp0⟩ := hA.p
  obtain ⟨e22, e3, -, ehalf⟩ := sf_evals (B := j1) (d' := st.data) hpre hsf (hA.fixed.regs .rdx)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine sort4_kstep hS h4 hpre rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hsf hm argsJ1 hpc rfl okJ1J2
    (o := xs.length / 2) (j := xs.length / 2) (by omega) (by omega) ?_ ?_ fun d2 hsf2 hp2 carry =>
      ⟨⟨hsf2, by omega, carry _ _ (by rw [length_keySort_W _ _ (by omega)]; decide)
        (by rw [length_keySort_W _ _ (by omega)]; omega)
        (.inr (by rw [length_keySort_W _ _ (by omega)]; omega)) hp0, hp2⟩, h8, h16⟩
  · show (add64 (.var 22) (mul8 half)).eval _ = _
    rw [ev_add, e22, ehalf]
  · show (add64 (.var 3) (mul8 half)).eval _ = _
    rw [ev_add, e3, ehalf]

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
