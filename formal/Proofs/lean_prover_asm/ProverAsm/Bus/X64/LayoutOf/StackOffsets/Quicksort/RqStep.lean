module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CopyLoop

/-!
# `quicksort`'s first partition: back to the loop

After the recursion on the right part (`rq`), the loop goes on with the left part as `cur` and the
limit less one: at the loop's head (`lp`) from `33` words, else at the small sort (`ss`). `v` holds
`A ++ l ++ (keySort R ++ B)`, and sorting `l` there sorts `xs` (`keySort_ltP`). `lp_regs`: the loop
head's regions, `cur`'s three candidates.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **`lp`'s regions**: `rs0`, `cur`'s words `0`, `4 (n / 8)` and `7 (n / 8)` (born). -/
theorem lp_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (h8 : 8 ≤ cur.length)
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length))
    (e45 : g 45 = g 22 + BitVec.ofNat 64 (8 * (4 * (cur.length / 8))))
    (e46 : g 46 = g 22 + BitVec.ofNat 64 (8 * (7 * (cur.length / 8)))) :
    RegsOk σ S m0 lp g ∧ BornApart lp g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e22, show reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) =
        reg m0 .rdi + BitVec.ofNat 64 (8 * A.length) + BitVec.ofNat 64 (8 * 0) by simp]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e45, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 7, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e46, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | r + 8, hbr => cases hbr
  · simp only [lp, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    have hv : ∀ j j' : Nat, j < j' → j' < cur.length →
        Apart (g 22 + BitVec.ofNat 64 (8 * j)) (8 * 1) (g 22 + BitVec.ofNat 64 (8 * j')) (8 * 1) :=
      fun j j' hj hj' => by
        rw [e22, cur_addr, cur_addr]
        exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (.inl (by omega))
    rcases hr with rfl | rfl | rfl <;> rcases hr2 with rfl | rfl | rfl <;>
      (try exact absurd hlt (by decide)) <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm <;>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    · show Apart (g 22) 8 (g 45) 8
      rw [e45]; simpa using hv 0 (4 * (cur.length / 8)) (by omega) (by omega)
    · show Apart (g 22) 8 (g 46) 8
      rw [e46]; simpa using hv 0 (7 * (cur.length / 8)) (by omega) (by omega)
    · show Apart (g 45) 8 (g 46) 8
      rw [e45, e46]; simpa using hv (4 * (cur.length / 8)) (7 * (cur.length / 8)) (by omega) (by omega)

omit [Host] in
/-- **The left part as `cur`**: `v` holds `A ++ l ++ (keySort R ++ B)`, a permutation of `xs` whose
sort is `A ++ keySort l ++ (keySort R ++ B)`. -/
theorem sub_left {A cur B : List Nat} {pp : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : SubW m0 sizes xs A cur B (cur.filter (qP sizes cur pp) ++
      keySort sizes (cur.filter fun x => !qP sizes cur pp x)) g d) {g' : Nat → BitVec 64}
    (e22 : g' 22 = g 22) (e23 : g' 23 = BitVec.ofNat 64 (cur.filter (qP sizes cur pp)).length) :
    Sub m0 sizes xs A (cur.filter (qP sizes cur pp))
      (keySort sizes (cur.filter fun x => !qP sizes cur pp x) ++ B) g' d := by
  obtain ⟨h22, -, hv, hperm, hks⟩ := h
  refine ⟨e22.trans h22, e23, by simpa only [List.append_assoc] using hv, ?_, ?_⟩
  · have h1 := List.Perm.append_left A
      ((((split_perm (qP sizes cur pp) cur).symm.trans
        (List.Perm.append_left _ (keySort_perm sizes _).symm))).append_right B)
    simp only [List.append_assoc] at h1 hperm ⊢
    exact h1.symm.trans hperm
  · rw [hks, keySort_ltP (cur.getD pp 0) cur]
    simp only [List.append_assoc]

/-- **After the recursion on the right part** (`rq`): the loop on the left part, at its head from `33`
words (`lp`), else at the small sort (`ss`), the limit less one. -/
theorem rq_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) rq (Pq rt σ S m0 rq (PRQ L ℓ m0 sizes xs A cur B e c pp)) g st
        (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L (ℓ - 1) m0 sizes xs A
        (cur.filter (qP sizes cur pp)) (keySort sizes (cur.filter fun x => !qP sizes cur pp x) ++ B) e c))
        g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PSL m0 sizes xs A
        (cur.filter (qP sizes cur pp)) (keySort sizes (cur.filter fun x => !qP sizes cur pp x) ++ B) e c))
        g st (rtRel σ.own))) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hclo, hsub, h33, e25, hℓ, hℓL, hanc, hℓ0, e32, hl0⟩ := hP
  set lft := cur.filter (qP sizes cur pp) with hlft
  set R := cur.filter fun x => !qP sizes cur pp x with hR
  have hperm := hsub.2.2.2.1
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hn := v_end hpre
  have hll : lft.length ≤ cur.length := List.length_filter_le _ _
  have hlt : lft.length < 2 ^ 64 := by omega
  have hsub' := hsub
  set E := rq.envAt k g st.data with hE
  have hfr : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun hm hw a ha => frame_kept hpre hS hA frameCut_rq hm hw ha
  have hanc' : ∀ {g' : Nat → BitVec 64}, g' 24 = g 24 → Anc m0 sizes lft g' := fun h24 => by
    unfold Anc
    rw [h24]
    exact hanc.imp (fun h => h) fun ⟨h, a, ha, has, hle⟩ =>
      ⟨h, a, ha, has, fun x hx => hle x (List.mem_of_mem_filter hx)⟩
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 lft.length := e32
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRq ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- from `33` words: the loop's head
    have h : (!(SBool.cmp .ult .W64 (.var 32) (.lit 33)).eval E) = true := hc.1
    rw [ev_ultN v32 rfl hlt (by decide)] at h
    have h33' : 33 ≤ lft.length := by simpa using h
    have hk' := keeps_leaf hpre hS hA frameCut_rq hreg.bornVS hm (ww_of_edgeOkF okRqLp).1
    have e17' := e17_edge hA okRqLp
    have f : ∀ j, j ∈ [18, 19, 20, 21, 42, 24] → gOf σRqLp E j = g j := fix_of (by decide)
    have hclo' : Clo m0 e c (gOf σRqLp E) := by
      obtain ⟨a, b, c', d', e'⟩ := hclo
      exact ⟨(f 18 (by decide)).trans a, (f 19 (by decide)).trans b, (f 20 (by decide)).trans c',
        (f 21 (by decide)).trans d', (f 42 (by decide)).trans e'⟩
    have g22 : gOf σRqLp E 22 = g 22 := gOf_sv (s := .var 22) rfl
    have g23 : gOf σRqLp E 23 = BitVec.ofNat 64 lft.length := (gOf_sv (s := .var 32) rfl).trans e32
    have hs := sub_left hsub' g22 g23
    have hq : (Sym.bin .shr .W64 (.var 32) (.lit 3)).eval E = BitVec.ofNat 64 (lft.length / 8) :=
      ev_shr3 v32 hlt
    have e45 : gOf σRqLp E 45 = gOf σRqLp E 22 + BitVec.ofNat 64 (8 * (4 * (lft.length / 8))) := by
      rw [gOf_sv (s := add64 (.var 22) (.bin .shl .W64 (.bin .shr .W64 (.var 32) (.lit 3)) (.lit 5))) rfl,
        ev_add, ev_shl5 hq (by omega), g22]
      show g 22 + _ = _
      congr 2
      omega
    have e46 : gOf σRqLp E 46 = gOf σRqLp E 22 + BitVec.ofNat 64 (8 * (7 * (lft.length / 8))) := by
      rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (.bin .shr .W64 (.var 32) (.lit 3)) (.lit 56))) rfl,
        ev_add, ev_mulLit hq, g22]
      show g 22 + _ = _
      congr 2
      omega
    have g25 : gOf σRqLp E 25 = BitVec.ofNat 64 (ℓ - 1) :=
      (gOf_sv (s := lim1S) rfl).trans (ev_lim1 e25 hℓ0 hℓ)
    have hperm' := hs.2.2.2.1
    obtain ⟨hreg', hba'⟩ := lp_regs hpre (cur := lft) hperm' (by omega) hclo' e17' hs.1 e45 e46
    refine .done _ (.inl ⟨_, next_at hpre hS hA frameCut_rq frameCut_lp (by decide) hm hpc okRqLp hreg'
      hba' (fun q hq => ?_) (fun q hq => by cases hq)
      ⟨⟨hclo', hs.keep hpre (hfr hm wrRq.1), h33', g25, by omega, by omega, hanc' (f 24 (by decide))⟩,
        e45, e46⟩⟩)
    set E' := lp.envAt k (gOf σRqLp E) st'.data
    have h22' : E'.vars 22 = gOf σRqLp E 22 := rfl
    have h23' : E'.vars 23 = BitVec.ofNat 64 lft.length := g23
    change q ∈ clos2 ++ _ at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := lp) rfl e17' hclo' hk' q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact al_var (B' := lp) (r := 5) 8 rfl
    · show vBS.eval E' = E'.base 6 + BitVec.ofInt 64 0
      rw [base_of (B := lp) (r := 6) (j := 45) (n := 8) rfl, ev_vBS h22' h23' (by omega), e45]
      exact (BitVec.add_zero _).symm
    · show vCS.eval E' = E'.base 7 + BitVec.ofInt 64 0
      rw [base_of (B := lp) (r := 7) (j := 46) (n := 8) rfl, ev_vCS h22' h23' (by omega), e46]
      exact (BitVec.add_zero _).symm
  · -- below `33` words: the small sort
    have h : (!(SBool.cmp .ult .W64 (.var 32) (.lit 33)).eval E) = false := hc.1
    rw [ev_ultN v32 rfl hlt (by decide)] at h
    have h33' : lft.length < 33 := by simpa using h
    have hk' := keeps_leaf hpre hS hA frameCut_rq hreg.bornVS hm (ww_of_edgeOkF okRqSs).1
    have e17' := e17_edge hA okRqSs
    have f : ∀ j, j ∈ [18, 19, 20, 21, 42, 22] → gOf σRqSs E j = g j := fix_of (by decide)
    have hclo' : Clo m0 e c (gOf σRqSs E) := by
      obtain ⟨a, b, c', d', e'⟩ := hclo
      exact ⟨(f 18 (by decide)).trans a, (f 19 (by decide)).trans b, (f 20 (by decide)).trans c',
        (f 21 (by decide)).trans d', (f 42 (by decide)).trans e'⟩
    have g23 : gOf σRqSs E 23 = BitVec.ofNat 64 lft.length := (gOf_sv (s := .var 32) rfl).trans e32
    have hs := sub_left hsub' (f 22 (by decide)) g23
    obtain ⟨hreg', hba'⟩ := rs0_regsOk hpre (B := ss) (g := gOf σRqSs E) rfl (by decide) rfl e17' hclo'
    exact .done _ (.inr ⟨_, next_at hpre hS hA frameCut_rq frameCut_ss (by decide) hm hpc okRqSs hreg'
      hba' (clos2_al hpre rfl e17' hclo' hk') (fun q hq => by cases hq)
      ⟨hclo', hs.keep hpre (hfr hm wrRq.2), hl0, by omega⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
