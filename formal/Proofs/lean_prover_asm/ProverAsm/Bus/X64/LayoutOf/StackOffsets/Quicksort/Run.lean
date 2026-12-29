module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.ScanRun
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Small32

/-!
# `quicksort`'s run: the partition loop and the contract

`c2_lp`: above `32` words the entry goes to the loop's head with all of `v` as `cur`, the entry's
limit and ancestor. `loop_run`: every round of the loop ends the run or comes back to the loop's head
or the small sort with a shorter `cur` (the left part after the first partition and the recursion on
the right part; the right part after the equal partition); by induction on `cur`'s length.
`quick_spec`: `quicksort`'s contract for limits at most `L` and slices of at most `N` words, given its
callees' contracts and, when it partitions, its own for limits at most `L - 1`; `qs_step` is it as
`SortStepsS.qs`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `c2` to the loop's head** above `32` words: `cur` all of `v`, the entry's limit (R8's low
32 bits) and ancestor (R9). -/
theorem c2_lp (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    (hN : 32 < xs.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) c2 (Pq rt σ S m0 c2 (P2 m0 xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp
        (PLP L ((reg m0 .r8).toNat % 2 ^ 32) m0 sizes xs [] xs [] e c)) g st (rtRel σ.own)) st := by
  obtain ⟨-, -, -, -, hclo, hv⟩ := hA.p
  have e17 := base17 hA
  obtain ⟨-, -, hn, -, -, -, -, -, hL, -, -, hanc, -⟩ := pre_parts hpre
  have hend := v_end hpre
  have hx64 : xs.length < 2 ^ 64 := by omega
  have e4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have e8 : g 8 = reg m0 .r8 := hA.fixed.regs .r8
  have e9 : g 9 = reg m0 .r9 := hA.fixed.regs .r9
  have hrsi : reg m0 .rsi = BitVec.ofNat 64 xs.length :=
    BitVec.eq_of_toNat_eq (by rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64])
  set E := c2.envAt k g st.data with hE
  have v4 : (Sym.var 4).eval E = BitVec.ofNat 64 xs.length := e4.trans hrsi
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC2 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ ⟨gOf σC2Lp E, ?_⟩, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  swap
  · -- at most 32 words: not here
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low, Sym.eval, Width.bits, BitVec.setWidth_eq] at h
    rw [show E.vars 4 = g 4 from rfl, e4, hrsi] at h
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64] at h
    revert h
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq]
    omega
  obtain ⟨hww, -⟩ := ww_of_edgeOkF okC2Lp
  have hk' := keeps_leaf hpre hS hA frameCut_c2 (fun r hr => by cases hr) hm hww
  set g' := gOf σC2Lp E with hg'
  have f : ∀ j, j ∈ [18, 19, 20, 21, 42] → g' j = g j := fix_of (by decide)
  have hclo' : Clo m0 e c g' := by
    obtain ⟨a, b, c', d', e'⟩ := hclo
    exact ⟨(f 18 (by decide)).trans a, (f 19 (by decide)).trans b, (f 20 (by decide)).trans c',
      (f 21 (by decide)).trans d', (f 42 (by decide)).trans e'⟩
  have e17' := e17_edge hA okC2Lp
  have g22 : g' 22 = reg m0 .rdi := (gOf_sv (s := .var 5) rfl).trans e5
  have g23 : g' 23 = BitVec.ofNat 64 xs.length := (gOf_sv (s := .var 4) rfl).trans v4
  have g25 : g' 25 = BitVec.ofNat 64 ((reg m0 .r8).toNat % 2 ^ 32) := by
    show UnOp.apply .trunc .W32 (g 8) = _
    rw [e8]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have e22 : g' 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * ([] : List Nat).length) := by
    rw [g22]; exact (BitVec.add_zero _).symm
  have hq : (Sym.bin .shr .W64 (.var 4) (.lit 3)).eval E = BitVec.ofNat 64 (xs.length / 8) :=
    ev_shr3 v4 hx64
  have e45 : g' 45 = g' 22 + BitVec.ofNat 64 (8 * (4 * (xs.length / 8))) := by
    rw [hg', gOf_sv (s := add64 (.var 5) (.bin .shl .W64 (.bin .shr .W64 (.var 4) (.lit 3)) (.lit 5))) rfl,
      ev_add, ev_shl5 hq (by omega), ← hg', g22]
    show g 5 + _ = _
    rw [e5]
    congr 2
    omega
  have e46 : g' 46 = g' 22 + BitVec.ofNat 64 (8 * (7 * (xs.length / 8))) := by
    rw [hg', gOf_sv (s := add64 (.var 5) (.bin .mul .W64 (.bin .shr .W64 (.var 4) (.lit 3)) (.lit 56))) rfl,
      ev_add, ev_mulLit hq, ← hg', g22]
    show g 5 + _ = _
    rw [e5]
    congr 2
    omega
  have hperm : ([] ++ xs ++ []).Perm xs := by simp
  have hv' := v_leaf hpre hS hA frameCut_c2 rfl hm hww hv
  have hanc' : Anc m0 sizes xs g' := by
    unfold Anc
    show g 9 = 0 ∨ g 9 = reg m0 .r9 ∧ _
    rw [e9]
    rcases hanc with h | h
    · exact .inl h
    · exact .inr ⟨rfl, h⟩
  obtain ⟨hreg', hba'⟩ := lp_regs hpre hperm (by omega) hclo' e17' e22 e45 e46
  refine next_at hpre hS hA frameCut_c2 frameCut_lp (by decide) hm hpc okC2Lp hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq)
    ⟨⟨hclo', ⟨e22, g23, by simpa using hv', hperm, by simp⟩, by omega, g25,
      Nat.mod_lt _ (by decide), hL, hanc'⟩, e45, e46⟩
  set E' := lp.envAt k g' st'.data
  have h22' : E'.vars 22 = g' 22 := rfl
  have h23' : E'.vars 23 = BitVec.ofNat 64 xs.length := g23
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

omit [Host] in
/-- The equal partition's left part is the pivot alone: every word of `cur` is at least it. -/
theorem left_eq {cur : List Nat} {pp : Nat} (hpp : pp < cur.length) (hnd : cur.Nodup)
    (hle : ∀ x ∈ cur, KeyLe sizes (cur.getD pp 0) x) :
    cur.filter (qE sizes cur pp) = [cur.getD pp 0] :=
  leP_left (getD_mem hpp) hnd hle (by simp [KeyLt])

omit [Host] in
/-- The equal partition's right part is shorter than `cur`: the pivot is on the left. -/
theorem right_lt {cur : List Nat} {pp : Nat} (hpp : pp < cur.length) :
    (cur.filter fun x => !qE sizes cur pp x).length < cur.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨_, getD_mem hpp, by
    show ¬(!leP sizes (cur.getD pp 0) (cur.getD pp 0)) = true
    rw [leP_self]; decide⟩

/-- **The partition loop runs to the end**: from the loop's head, by induction on `cur`'s length,
given the callees' contracts and, for the recursion on a first partition's right part, `quicksort`'s
own for limits at most `L - 1`. -/
theorem loop_run (hp : Placed code k) (hS : 200 ≤ S) (h3 : 0 < L → Median3S Stp rt (S - 128))
    (h4 : Sort4S Stp rt (S - 128)) (hmg : MergeS Stp rt (S - 128)) (hcpy : MemcpySpec (S - 128))
    {Sd : Nat} (hSd : Sd + 128 ≤ S) (hdr : DriftSortS Stp rt Sd true) {Sr N : Nat} (hSr : Sr + 128 ≤ S)
    (hqs : 0 < L → QuicksortLeS Stp rt Sr (L - 1) N) (hN : xs.length ≤ N)
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) :
    ∀ n ℓ (A cur B : List Nat) g st, cur.length = n →
      At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own) →
      Ends Stp rt S σ sizes xs m0 st := by
  have hS128 : 128 ≤ S := by omega
  have stop : ∀ {st}, Stp st → Ends Stp rt S σ sizes xs m0 st := fun h => .done _ (.inr h)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ℓ A cur B g st hn hA
  -- the loop on a shorter `cur`, or the small sort
  have next : ∀ {A' cur' B' : List Nat} {ℓ' : Nat}, cur'.length < cur.length → ∀ st,
      ((∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L ℓ' m0 sizes xs A' cur' B' e c))
        g st (rtRel σ.own)) ∨ (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss
            (PSL m0 sizes xs A' cur' B' e c))
        g st (rtRel σ.own))) → Ends Stp rt S σ sizes xs m0 st := fun hlt st h => by
    rcases h with ⟨_, hA'⟩ | ⟨_, hA'⟩
    · exact ih _ (hn ▸ hlt) _ _ _ _ _ _ rfl hA'
    · exact small_from_loop hp hS h4 hmg hpre hA'
  -- the equal partition, from its start
  have eq0_run : ∀ {pp : Nat} {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) eq0
      (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp)) g st
          (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st := by
    intro pp g st hA
    obtain ⟨-, -, -, -, ⟨hlf, -, hpv, -, hle, -⟩⟩ := hA.p
    have hl1 := left_eq hpv.1 (cur_nodup hpre hlf.2.1.2.2.2.1) hle
    refine Eventually.bind (part2_run (Stp := Stp) hp hS128 hcpy hpre hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · refine Eventually.bind (cp2_done (Stp := Stp) hp hS128 hpre hl1 hA) fun st h => ?_
      rcases h with h | h | h
      · exact next (ℓ' := ℓ - 1) (right_lt hpv.1) st (.inl h)
      · exact next (ℓ' := ℓ - 1) (right_lt hpv.1) st (.inr h)
      · exact stop h
    · exact stop h
  -- the first partition, from its left part's copy
  have cp1_run : ∀ {pp : Nat} {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
      (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st
          (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st := by
    intro pp g st hA
    obtain ⟨-, -, -, -, hP⟩ := hA.p
    have hL : 0 < L := by have := hP.2.2.2.2.2.1; have := hP.2.2.2.2.2.2.2.1; omega
    have hlt := left_lt (sizes := sizes) hP.2.2.2.2.2.2.2.2.1.1
    refine Eventually.bind (cp1_done hp hS128 hpre hSr (hqs hL) hN hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | h
    · exact eq0_run hA
    · exact Eventually.bind (rq_step hp hS128 hpre hA) fun st h => next hlt st h
    · exact stop h
  -- the scans, from the pivot's choice
  have pk_run : ∀ {g st}, At2 k m0 128 (Out σ S m0) (Hv m0) pk
      (Pq rt σ S m0 pk (PPK L ℓ m0 sizes xs A cur B e c)) g st (rtRel σ.own) → Ends Stp rt S σ sizes xs m0 st := by
    intro g st hA
    have toCp1 : ∀ {pp st}, OrStop Stp (fun st => ∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) cp1
        (Pq rt σ S m0 cp1 (PCP1 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) st →
        Ends Stp rt S σ sizes xs m0 st := fun h => h.elim (fun ⟨_, hA⟩ => cp1_run hA) stop
    refine Eventually.bind (pk_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
    rcases h with ⟨pp, _, hA⟩ | ⟨pp, t, _, hA⟩ | ⟨pp, t, _, hA⟩ | ⟨pp, _, hA⟩ | h
    · refine Eventually.bind (an_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
      rcases h with ⟨a, _, hA⟩ | h
      · refine Eventually.bind (an1_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
        rcases h with ⟨_, hA⟩ | ⟨t, _, hA⟩ | ⟨t, _, hA⟩ | ⟨_, hA⟩ | h
        · exact eq0_run hA
        · exact Eventually.bind (part1_run (Stp := Stp) hp hS128 hcpy hpre (.inl hA)) fun _ h => toCp1 h
        · exact Eventually.bind (part1_run (Stp := Stp) hp hS128 hcpy hpre (.inr hA)) fun _ h => toCp1 h
        · exact Eventually.bind (pv_run (Stp := Stp) hp hS128 hcpy hpre hA) fun _ h => toCp1 h
        · exact stop h
      · exact stop h
    · exact Eventually.bind (part1_run (Stp := Stp) hp hS128 hcpy hpre (.inl hA)) fun _ h => toCp1 h
    · exact Eventually.bind (part1_run (Stp := Stp) hp hS128 hcpy hpre (.inr hA)) fun _ h => toCp1 h
    · exact Eventually.bind (pv_run (Stp := Stp) hp hS128 hcpy hpre hA) fun _ h => toCp1 h
    · exact stop h
  refine Eventually.bind (lp_step hp hS h3 hpre hA) fun st h => ?_
  rcases h with ⟨_, hA⟩ | ⟨_, hA⟩ | ⟨_, hA⟩ | h
  · refine Eventually.bind (dc_step hp hS hSd hdr hpre hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · refine Eventually.bind (d0_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
      rcases h with ⟨_, hA⟩ | h
      · exact x_step hp hS128 hpre hA
      · exact stop h
    · exact stop h
  · refine Eventually.bind (m3r_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · exact pk_run hA
    · exact stop h
  · refine Eventually.bind (md_step (Stp := Stp) hp hS128 hpre hA) fun st h => ?_
    rcases h with ⟨_, hA⟩ | h
    · exact pk_run hA
    · exact stop h
  · exact stop h

/-- **`quicksort`'s contract** for limits at most `L` and slices of at most `N` words, given its
callees' contracts with `S - 128` bytes of stack (`median3_rec` when the limit is positive, eager
`drift::sort` and `memcpy` above `32` words) and, when it partitions, its own for limits at most
`L - 1` with `Sr` bytes. -/
theorem quick_spec (hp : Placed code k) {N : Nat} (hS : 200 ≤ S) (h3 : 0 < L → 32 < N → Median3S Stp rt (S - 128))
    (h4 : Sort4S Stp rt (S - 128)) (hmg : MergeS Stp rt (S - 128)) {Sr Sd : Nat}
    (hrec : 0 < L → 32 < N → Sr + 128 ≤ S ∧ QuicksortLeS Stp rt Sr (L - 1) N)
    (hdr : 32 < N → Sd + 128 ≤ S ∧ DriftSortS Stp rt Sd true ∧ MemcpySpec (S - 128)) :
    QuicksortLeS Stp rt S L N := by
  intro σ sizes xs e c sp m0 ⟨hpre, hN⟩
  by_cases h32 : xs.length ≤ 32
  · exact small_spec hp hS h4 hmg σ sizes xs e c sp m0 ⟨hpre, h32⟩
  have hS128 : 128 ≤ S := by omega
  have hN32 : 32 < N := by omega
  obtain ⟨hSd, hdr, hcpy⟩ := hdr hN32
  have hl : Kraken.label! quicksortLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hS128 hpre) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c0_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c1_step hp hS128 hpre hA) fun _ ⟨_, hA⟩ => ?_
  refine Eventually.bind (c2_lp hp hS128 hpre (by omega) hA) fun _ ⟨_, hA⟩ => ?_
  by_cases hL : 0 < L
  · obtain ⟨hSr, hqs⟩ := hrec hL hN32
    exact loop_run hp hS (fun _ => h3 hL hN32) h4 hmg hcpy hSd hdr hSr (fun _ => hqs) hN hpre _ _ _ _ _ _ _
      rfl hA
  · exact loop_run (Sr := 0) (N := N) hp hS (fun h => absurd h hL) h4 hmg hcpy hSd hdr (by omega)
      (fun h => absurd h hL) hN hpre _ _ _ _ _ _ _ rfl hA

/-- **`quicksort`'s step** (`SortStepsS.qs`), given `median3_rec`'s, `sort4_stable`'s and
`bidirectional_merge`'s contracts with the stacks they need. -/
theorem qs_step (hp : Placed code k) (hm3 : ∀ S, 1408 ≤ S → Median3S Stp rt S)
    (h4 : ∀ S, 56 ≤ S → Sort4S Stp rt S) (hmg : ∀ S, 72 ≤ S → MergeS Stp rt S) :
    ∀ {S L N : Nat} (Sr Sd : Nat), 200 ≤ S →
      (0 < L → 32 < N → 1536 ≤ S ∧ Sr + 128 ≤ S ∧ QuicksortLeS Stp rt Sr (L - 1) N) →
      (32 < N → Sd + 128 ≤ S ∧ DriftSortS Stp rt Sd true ∧ MemcpySpec (S - 128)) →
      QuicksortLeS Stp rt S L N :=
  fun _ _ hS hrec hdr => quick_spec hp hS
    (fun hL hN => hm3 _ (by have := (hrec hL hN).1; omega)) (h4 _ (by omega)) (hmg _ (by omega))
    (fun hL hN => (hrec hL hN).2) hdr

end

end

#guard_axioms quick_spec
#guard_axioms qs_step

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
