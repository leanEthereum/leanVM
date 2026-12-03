/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Next

  **A form's clone, one term further** (the memory and heap part of the inner loop's step): from the inner loop's
  state with `j` terms cloned at `M`, a monomial's clone at `Mc` (a new block `nb` in use, fresh, or none for an empty
  monomial, its words at `pm`, the memory changed only in `Wf top lv'`), and the term's five stores at
  `q + 40 j`, the state with `j + 1` terms (`TS`), which `Cl` or `Sf` then repackage with their registers.

  ## Main definitions

  * `TS`

  ## Main results

  * `mcost_succ`, `term_next`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.TermStore
import Rv64mcFaithful.ProofF.Layout.SpecExtend.MonoClone

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link)

/-- **The memory and heap of a form's clone with `j` terms cloned** at `M`, from the form's start (`Mk`, blocks
`lv`): `Cl`'s and `Sf`'s facts but the registers. -/
def TS (env : EnvH) (top : Word) (m0 : MachineState) (R0 : Reg → Word) (live own : List Hole) (τ : Nat) (s : Nat)
    (lv : List Hole) (Mk : MachineState) (f : Form) (q : Word) (qB : List Hole) (j : Nat) (sk : Nat)
    (M : MachineState) (g' : LHeap) (lv' : List Hole) (T : List (List Hole)) : Prop :=
  FrameW (Wf env top lv) Mk M ∧ env.Static M ∧ M.code = m0.code ∧
    M.getMem (top + 18446744073709551480#64) = q ∧ T.length = j ∧ ArrH 40 TermAtH M q (f.terms.take j) T ∧
    AllocAt env.alloc M g' lv' ∧ lv'.Perm (qB ++ T.flatten ++ lv) ∧
    g'.list.hi ≤ τ + (sk + bufCost 40 f.terms.length + mcost (f.terms.take j)) ∧
    NewB live own lv (R0 .x10) τ s (qB ++ T.flatten)

theorem mcost_succ {ts : List (List Nat × LeanVM.Parameters.E)} {j : Nat} (hj : j < ts.length) :
    mcost (ts.take (j + 1)) = mcost (ts.take j) + bufCost 8 ts[j].1.length := by
  unfold mcost
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil]
  omega

theorem mcost_take_le {ts : List (List Nat × LeanVM.Parameters.E)} {j : Nat} :
    mcost (ts.take j) ≤ mcost ts := by
  have hs := List.take_append_drop j ts
  have := congrArg mcost hs
  simp only [mcost, List.map_append, List.sum_append] at this
  unfold mcost; omega

/-- **One term further.** -/
theorem term_next {env : EnvH} {top : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ s : Nat}
    {lv : List Hole} {Mk : MachineState} {f : Form} {q : Word} {qB : List Hole} {j sk : Nat} {M : MachineState}
    {g' : LHeap} {lv' : List Hole} {T : List (List Hole)}
    (hTS : TS env top m0 R0 live own τ s lv Mk f q qB j sk M g' lv' T)
    (hsl : env.stackLimit.toNat + 176 ≤ top.toNat) (hj : j < f.terms.length) (hqB : BufH q (40 * f.terms.length) qB)
    (hlvL : ∀ b ∈ live, b ∉ own → b ∈ lv)
    (hhdr : (top.toNat ≤ (R0 .x10).toNat) ∨
      ∃ b ∈ lv, b.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b.stop)
    (hs : sk + bufCost 40 f.terms.length + mcost f.terms ≤ s)
    {Mc : MachineState} (hfrc : FrameW (Wf env top lv') M Mc)
    (hslc : Mc.getMem (top + 18446744073709551480#64) = M.getMem (top + 18446744073709551480#64))
    (hSc : env.Static Mc) (hcodec : Mc.code = m0.code)
    {g'' : LHeap} {nb lv'' : List Hole} (hAc : AllocAt env.alloc Mc g'' lv'') (hpc : lv''.Perm (nb ++ lv'))
    (hnbf : ∀ b ∈ nb, b ∉ lv') (hhic : g''.list.hi ≤ g'.list.hi + bufCost 8 f.terms[j].1.length)
    {pm : Word} (hnb : BufH pm (8 * f.terms[j].1.length) nb) (hpm : pm.toNat + 8 * f.terms[j].1.length < 2 ^ 64)
    (hw : ∀ i (h : i < f.terms[j].1.length), f.terms[j].1[i] < 2 ^ 64 ∧
      Mc.getMem (pm + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 f.terms[j].1[i])
    (hl64 : f.terms[j].1.length < 2 ^ 64) {c0 c1 : Word} (hc : Model.limbs f.terms[j].2 = (c0, c1)) :
    TS env top m0 R0 live own τ s lv Mk f q qB (j + 1) sk
      (((((Mc.setMem (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551600#64)
        (BitVec.ofNat 64 f.terms[j].1.length)).setMem (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551608#64)
        pm).setMem (q + BitVec.ofNat 64 (40 * j + 16)) (BitVec.ofNat 64 f.terms[j].1.length)).setMem
        (q + BitVec.ofNat 64 (40 * j + 16) + 8#64) c0).setMem (q + BitVec.ofNat 64 (40 * j + 16) + 16#64) c1)
      g'' lv'' (T ++ [nb]) := by
  obtain ⟨hfr, hS, hcode, hslq, hTl, harrT, hA', hperm', hhi', hnew⟩ := hTS
  have hcan' := hA'.1.2.2.1
  have hcanc := hAc.1.2.2.1
  obtain ⟨qb, rfl, hqa, hqs⟩ : ∃ qb, qB = [qb] ∧ qb.addr = q.toNat ∧
      qb.size = alignSize (40 * f.terms.length) := by
    rcases hqB with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hqb' : qb ∈ lv' := hperm'.mem_iff.2 (by simp)
  have hqbc : qb ∈ lv'' := hpc.mem_iff.2 (List.mem_append_right _ hqb')
  have hqbn : qb ∉ lv := (hnew qb (by simp)).1
  have hlvl' : ∀ b ∈ lv, b ∈ lv' := fun b hb => hperm'.mem_iff.2 (List.mem_append_right _ hb)
  have hlvc : ∀ b ∈ lv', b ∈ lv'' := fun b hb => hpc.mem_iff.2 (List.mem_append_right _ hb)
  have hqk := hcan'.block qb hqb'
  have e1 := hA'.1.1
  have e2 := hA'.1.2.1
  have hlay := env.layout
  have htl := env.staticLo.isLt
  have halq := le_alignSize' (40 * f.terms.length)
  simp only [Hole.stop] at hqk
  have hqn : q.toNat + 40 * f.terms.length < 2 ^ 64 := by omega
  have hx9 : (q + BitVec.ofNat 64 (40 * j + 16)).toNat = q.toNat + 40 * j + 16 := toNat_add_ofNat (by omega)
  have ea0 : (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551600#64).toNat = q.toNat + 40 * j := by
    rw [toNat_neg (k := 16) rfl (by omega), hx9]; omega
  have ea1 : (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551608#64).toNat = q.toNat + 40 * j + 8 := by
    rw [toNat_neg (k := 8) rfl (by omega), hx9]; omega
  have ea3 : (q + BitVec.ofNat 64 (40 * j + 16) + 8#64).toNat = q.toNat + 40 * j + 24 := by
    rw [toNat_add_ofNat (by omega), hx9]
  have ea4 : (q + BitVec.ofNat 64 (40 * j + 16) + 16#64).toNat = q.toNat + 40 * j + 32 := by
    rw [toNat_add_ofNat (by omega), hx9]
  -- the blocks of the array before the term, other than `qb`
  have hTb : ∀ b ∈ T.flatten, b ∈ lv'' ∧ b ≠ qb := fun b hb => by
    refine ⟨hlvc b (hperm'.mem_iff.2 (by simp [hb])), fun e => ?_⟩
    subst e
    have hnd := hperm'.nodup_iff.1 (canon_nodup hcan')
    exact (List.nodup_cons.1 hnd).1 (List.mem_append_left _ hb)
  have hnbq : ∀ b ∈ nb, b ∈ lv'' ∧ b ≠ qb := fun b hb =>
    ⟨hpc.mem_iff.2 (List.mem_append_left _ hb), fun e => hnbf b hb (e ▸ hqb')⟩
  -- the frame: `Wf top lv'` is inside `Wf top lv`
  have hfr2 : FrameW (Wf env top lv) Mk Mc := hfr.trans (hfrc.mono fun y hy => wf_mono hlvl' hy) fun _ h => h
  -- the array before the term is kept from `M` to `Mc`
  have harrc : ArrH 40 TermAtH Mc q (f.terms.take j) T := by
    refine harrT.keepT (by rw [List.length_take]; omega) fun y hy => hfrc y ?_
    rcases hy with hy | ⟨b, hb, hm⟩
    · rw [List.length_take] at hy
      have hb := hcan'.block qb hqb'
      exact not_wf_block hsl hqb' (by rw [e1] at hb; omega) (by rw [e2] at hb; simp only [Hole.stop]; omega)
        ⟨by omega, by simp only [Hole.stop]; omega⟩
    · have hbl : b ∈ lv' := hperm'.mem_iff.2 (by simp [hb])
      have hk := hcan'.block b hbl
      simp only [Hole.stop] at hk
      exact not_wf_block hsl hbl (by omega) (by simp only [Hole.stop]; omega) hm
  have hts : (f.terms.take j).length = j := by rw [List.length_take]; omega
  obtain ⟨hfr4, hS4, hA4, harr4⟩ := term_store (t := f.terms[j]) hAc (fun b hb => hlvc b (hlvl' b hb)) hfr2 hSc
    hqbc hqbn hqa (by rw [hqs]; exact halq) hj hts harrc hTb hnb hnbq hpm hw hl64 hc
    ea0 ea1 hx9 ea3 ea4
  have htake : f.terms.take (j + 1) = f.terms.take j ++ [f.terms[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hmc := mcost_succ hj
  have hml := mcost_take_le (ts := f.terms) (j := j + 1)
  refine ⟨hfr4, hS4, by simp only [MachineState.code_setMem, hcodec], ?_, by simp [hTl], by rw [htake]; exact harr4,
    hA4, ?_, by omega, ?_⟩
  · -- the slot `sp + 40`: below `q`'s block and above the stores
    have es : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    rw [getMem_setMem_nat (by rw [ea4, es]; omega), getMem_setMem_nat (by rw [ea3, es]; omega),
      getMem_setMem_nat (by rw [hx9, es]; omega), getMem_setMem_nat (by rw [ea1, es]; omega),
      getMem_setMem_nat (by rw [ea0, es]; omega)]
    rw [hslc, hslq]
  · refine hpc.trans ?_
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.perm_iff_count.2 fun a => by
      have h1 := hperm'.count_eq a
      simp only [List.count_append] at h1 ⊢
      omega
  · intro b hb
    by_cases hbN : b ∈ nb
    · have hb := hbN
      have hbc := (hnbq b hb).1
      have hbn : b ∉ lv' := hnbf b hb
      have hst := hcanc.stop_le_hi hbc
      refine ⟨fun h => hbn (hlvl' b h), ?_, fun _ => by omega, ?_⟩
      · by_cases h1 : b ∈ live
        · by_cases h2 : b ∈ own
          · exact .inr h2
          · exact absurd (hlvl' b (hlvL b h1 h2)) hbn
        · exact .inl h1
      · have hbk := hcanc.block b hbc
        have ec1 := hAc.1.1
        have ec2 := hAc.1.2.1
        simp only [Hole.stop] at hbk ⊢
        rcases hhdr with h | ⟨bh, hbh, hb1, hb2⟩
        · omega
        · have hne : b ≠ bh := fun e => hbn (e ▸ hlvl' bh hbh)
          have hd := canon_disj hcanc hbc (hlvc bh (hlvl' bh hbh)) hne
          simp only [Disj, Hole.stop] at hd hb2
          omega
    · refine hnew b ?_
      rcases List.mem_append.1 hb with h | h
      · exact List.mem_append_left _ h
      · simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at h
        rcases List.mem_append.1 h with h | h
        · exact List.mem_append_right _ h
        · exact absurd h hbN

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.term_next' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.term_next
