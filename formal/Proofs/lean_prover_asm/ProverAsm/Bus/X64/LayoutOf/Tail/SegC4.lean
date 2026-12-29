module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegC3
public import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Heavy

/-!
# `layout_of`, directives 398 to 416: the tables are dropped

`drop_step`: one table of the six. `drops`: all, and the free of their buffer. The pairs stay.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Same Al8 inRegions_one inRegions_nil inRegions_append inRegions_perm
  off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Model.Layout.Verifier (tablesRs)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The pairs, and the buffer `B` of the tables. -/
def PrsP (P : (Nat → BitVec 64) → DataMem → Prop) (hp B : List Blk) (q : BitVec 64) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  P g d ∧ HdrOk (g 90).toNat (g 91) 6 ∧ ArrAt PairE 48 d (g 93) prs hp ∧ Al8 (g 93) ∧ g 93 = q ∧ B = bufT g

/-- **The loop of the drops**, `j` tables dropped. -/
def DrP (P : (Nat → BitVec 64) → DataMem → Prop) (hp B hr : List Blk) (q : BitVec 64) (j : Nat) (g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  PrsP P hp B q g d ∧ g 95 = off (g 91) (104 * j) ∧ (g 96).toNat = 7 - j ∧
    ArrAt TableE 104 d (g 95) (tablesRs.drop j) hr

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {bl hp B hr : List Blk} {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {q : BitVec 64}

theorem gC_nil {env : Env} {d : MachineData} : gC [] [] [] env d = env.vars := by
  funext j
  rfl

/-- The pairs' facts in other memory. -/
theorem PrsP.move {g g' : Nat → BitVec 64} {d d' : DataMem} (hP : Keeps 40 bl P) (h : PrsP P hp B q g d)
    (hg : ∀ j < 95, g' j = g j) (hd : Agr (([(q, 288)] ++ hp) ++ bl) d d') : PrsP P hp B q g' d' := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h
  unfold PrsP bufT
  rw [hg 90 (by decide), hg 91 (by decide), hg 93 (by decide)]
  refine ⟨hP g g' d d' (fun j _ hj ↦ hg j (by omega)) (hd.sub fun b hb ↦ List.mem_append_right _ hb) p1, p2, ?_, p4,
    p5, p6⟩
  refine arr_agr pairE_movable p3 (c := 6) (Nat.le_of_eq prs_len) (hd.sub fun b hb ↦ List.mem_append_left _ ?_)
  rw [p5] at hb
  exact List.perm_append_comm.mem_iff.mp hb

theorem c403_bl (g : Nat → BitVec 64) : blks (nbT []) c403 g = [] := rfl

/-- The loop's test. -/
theorem one_test {env : Env} {b : Bool} (h : (SBool.cmp .eq .W64 (.var 96) (.lit 1)).eval env = b) :
    (env.vars 96).toNat = 1 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq]
  exact ⟨fun h ↦ BitVec.eq_of_toNat_eq h, fun h ↦ congrArg BitVec.toNat h⟩

/-- **The drop of table `j`.** -/
theorem drop_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hD : DropTableTo Stp rt Sc) (hP : Keeps 40 bl P) {j : Nat}
    (hj : j < 6) (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c403 (fun _ ↦ hr ++ (([(q, 288)] ++ hp) ++ (B ++ bl)))
      (DrP P hp B hr q j) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hr' g', AtO (lz rt S σ0 m0) k (nbT []) [1] c403
      (fun _ ↦ hr' ++ (([(q, 288)] ++ hp) ++ (B ++ bl))) (DrP P hp B hr' q (j + 1)) g' st1) ∨ Stp st1) st := by
  obtain ⟨p1, p2, p3, p4⟩ := hA.facts
  have hj' : j < tablesRs.length := hj
  rw [List.drop_eq_getElem_cons hj'] at p4
  obtain ⟨h1, h2, rfl, ⟨s, hs, rfl⟩, p5⟩ := p4
  obtain ⟨-, q2, -, -, -, q6⟩ := p1
  have hpm : (s.blocks ++ h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl))).Perm
      (s.blocks ++ (h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl)))) := by rw [List.append_assoc]
  have hB : (g 91, 104 * (g 90).toNat) ∈ h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl)) := by
    rw [q6]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have hin : ∀ x, InRange (off (g 91) (104 * j)) 104 x → (g 91).toNat + 104 * (g 90).toNat ≤ 2 ^ 64 →
      InRegions (h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl))) x := fun x hx hw ↦
    ⟨_, hB, part_in hw (by have := q2.1; omega) (by decide) hx⟩
  refine Eventually.bind (p := fun st1 ↦ (∃ came g', AtO (lz rt S σ0 m0) k (nbT []) [1] c409
    (fun _ ↦ came ++ (h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl)))) (fun G d ↦ came = [] ∧ G = g ∧
      Agr (h2 ++ (([(q, 288)] ++ hp) ++ (B ++ bl))) st.data.dmem d) g' st1) ∨ Stp st1) ?_ fun st1 h ↦ ?_
  · refine At2.walk e.hp hA (cuts := [411]) (jt := J) w403 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_,
      fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    · have := (one_test (env := c403.envAt k g st.data) hc.1).mpr rfl
      rw [show (c403.envAt k g st.data).vars 96 = g 96 from rfl, p3] at this
      omega
    · obtain ⟨k1, k2⟩ := bAnd ck403b
      have rdi : reg st1.data .rdi = off (g 91) (104 * j) := (hm.regs .rdi _ rg403).trans p2
      refine AtO.callH (B := c409) (P' := fun came G d ↦ came = [] ∧ G = g ∧ Agr _ st.data.dmem d) e.ok hA.snap hm hpc
        (hD (tablesRs[j]'hj') s) k1 k2 e.hS hpm (fun a h ↦ (inRegions_nil h).elim) (fun σ H hsp b hb ↦ ?_)
        (List.pairwise_singleton _ _) (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
        (fun σ H _ ↦ ⟨List.getElem_mem hj', ?_⟩) fun σ came d2 H hq hs' _ d' hd' ↦ ?_
      · obtain rfl := List.mem_singleton.mp hb
        have hw := H.wrap (hpm.mem_iff.mpr (List.mem_append_right _ hB))
        refine ⟨Nat.succ_pos 103, ?_, fun a ha ↦ ?_⟩
        · show NoWrap (reg st1.data .rdi) 104
          rw [rdi]
          exact part_wrap hw (by have := q2.1; omega) (by decide)
        · have ha' := hin a ((congrArg (InRange · 104 a) rdi).mp ha) hw
          exact ⟨.inr ha', (H.quiet e.ok hsp e.hS ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inr ha')))).1⟩
      · obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
        have hw := H.wrap (hpm.mem_iff.mpr (List.mem_append_right _ hB))
        rw [rdi, ← p2]
        refine hs.move (fun i hi ↦ hag _ ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inr (hin _ ?_ hw))))
          fun h ↦ (inRegions_nil h).elim) fun y hy ↦ hag y ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inl hy)))
            fun h ↦ (inRegions_nil h).elim
        rw [p2]
        exact inRange_base hi
      · obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
        refine ⟨hq, gC_nil, fun a ha ↦ (hd' a (inRegions_append.mpr (.inr ha)) fun h ↦ (inRegions_nil h).elim).trans
          ((hs' a ha).trans (hag a ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inr ha)))
            fun h ↦ (inRegions_nil h).elim))⟩
  rcases h with ⟨came, g', hB'⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨rfl, rfl, -⟩ := hB'.facts
  refine At2.walk e.hp hB' (cuts := [403]) (jt := J) w409 ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ (.inl ⟨h2, _, AtO.go (B := c403) (σs := σ409) e.ok hB' hm hpc ck409 rfl (fun _ ↦ rfl) .rfl
    fun d ⟨_, _, hd⟩ ↦ ?_⟩)
  have e95 : gOf σ409 (c409.envAt k g' st1.data) 95 = off (g' 95) 104 := rfl
  have e96 : (gOf σ409 (c409.envAt k g' st1.data) 96).toNat = (g' 96).toNat - 1 := by
    show (BinOp.apply .sub .W64 (g' 96) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, p3]; show 1 ≤ _; omega)]
    rfl
  have hlow : ∀ i < 95, gOf σ409 (c409.envAt k g' st1.data) i = g' i := fun i hi ↦ by
    unfold gOf sv
    rw [show σ409.lookup i = none from List.lookup_eq_none_iff.mpr fun p hp ↦ by
      simp only [σ409, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [bne_iff_ne, ne_eq] <;> omega]
    rfl
  refine ⟨hA.facts.1.move hP hlow (hd.sub fun b hb ↦ List.mem_append_right _ ?_), ?_, ?_, ?_⟩
  · simp only [List.mem_append] at hb ⊢
    tauto
  · rw [e95, p2, off_off, hlow 91 (by decide), show 104 * j + 104 = 104 * (j + 1) by omega]
  · rw [e96, p3]
    omega
  · rw [e95]
    refine p5.move tableE_movable (fun i hi ↦ hd _ ?_) fun y hy ↦ hd y (inRegions_append.mpr (.inl hy))
    rw [List.length_drop, tables_len] at hi
    rw [p2, off_off]
    refine ⟨_, hB, ?_⟩
    show InRange _ _ (off (off (g' 91) (104 * j + 104)) i)
    rw [off_off]
    exact inRange_base (by have := q2.1; omega)

/-- **All six.** -/
theorem drops (e : TailEnv Stp rt S Sc σ0 m0 k) (hD : DropTableTo Stp rt Sc) (hP : Keeps 40 bl P) :
    ∀ (i j : Nat) (hr : List Blk) (g : Nat → BitVec 64) (st : MachineState), j + i = 6 →
      AtO (lz rt S σ0 m0) k (nbT []) [1] c403 (fun _ ↦ hr ++ (([(q, 288)] ++ hp) ++ (B ++ bl)))
          (DrP P hp B hr q j) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c411
        (fun _ ↦ ([(q, 288)] ++ hp) ++ (B ++ bl)) (PrsP P hp B q) g' st1) ∨ Stp st1) st
  | 0, j, hr, g, st, hj, hA => by
    obtain rfl : j = 6 := by omega
    obtain ⟨-, -, p3, p4⟩ := hA.facts
    obtain rfl : hr = [] := p4
    refine At2.walk e.hp hA (cuts := [411]) (jt := J) w403 ⟨trivial, rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
      fun st1 ⟨_, hc, _⟩ ↦ ?_, trivial⟩
    · exact .done _ (.inl ⟨_, AtO.go (B := c411) (σs := []) e.ok hA hm hpc ck403a rfl (fun _ ↦ rfl) .rfl
        fun d hd ↦ hd.1⟩)
    · exact nomatch (one_test (env := c403.envAt k g st.data) hc.1).mp p3
  | i + 1, j, hr, g, st, hj, hA => by
    refine Eventually.bind (drop_step e hD hP (j := j) (by omega) hA) fun st1 h ↦ ?_
    rcases h with ⟨hr', g', hB⟩ | h
    · exact drops e hD hP i (j + 1) hr' g' st1 (by omega) hB
    · exact .done _ (.inr h)

/-- **398 to 416.** -/
theorem step398 (e : TailEnv Stp rt S Sc σ0 m0 k) (hD : DropTableTo Stp rt Sc) (hfree : FreeSpec rt Sc)
    (hP : Keeps 40 bl P) {hT : List Blk}
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] c398 (fun _ ↦ [(q, 288)] ++ hp ++ (hT ++ B ++ bl)) (LpP P hT hp B 6) g st)
    (hq : g 93 = q) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c416
      (fun _ ↦ [(q, 288)] ++ hp ++ bl) (PrsP P hp B q) g' st1) ∨ Stp st1) st := by
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] c403
    (fun _ ↦ hT ++ (([(q, 288)] ++ hp) ++ (B ++ bl))) (DrP P hp B hT q 0) g' st1) ?_ fun st1 ⟨g1, hB⟩ ↦ ?_
  · refine At2.walk e.hp hA (cuts := [403]) (jt := J) w398 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    refine .done _ ⟨_, AtO.go (B := c403) (σs := σ398) e.ok hA hm hpc ck398 rfl (fun _ ↦ rfl) (List.perm_iff_count.mpr
      fun y ↦ by simp only [List.count_append]; omega) fun d hd ↦ ?_⟩
    obtain ⟨r1, ⟨r2, r3⟩, r4, r5, -, -, -, -, r9⟩ := hd
    refine ⟨⟨hP g _ d d (fun j _ hj ↦ gOf_low (by decide) hj) (fun _ _ ↦ rfl) r1, r2, ?_, r5, hq, r9⟩, ?_, rfl, r3⟩
    · rwa [List.take_of_length_le (Nat.le_of_eq prs_len)] at r4
    · exact (BitVec.add_zero _).symm
  refine Eventually.bind (drops e hD hP 6 0 hT g1 st1 rfl hB) fun st2 h ↦ ?_
  rcases h with ⟨g2, hC⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨-, u2, -, -, -, u6⟩ := hC.facts
  refine At2.walk e.hp hC (cuts := [416]) (jt := J) w411 ⟨trivial, rfl, trivial⟩ ⟨fun st3 ⟨_, hc, _⟩ ↦ ?_,
    fun st3 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : g2 90 = 0 := by
      have := hc.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, beq_iff_eq] at this
      exact this
    have := u2.1
    rw [h0] at this
    exact absurd this (by decide)
  · obtain ⟨k1, k2⟩ := bAnd ck411
    have hpm : (([(q, 288)] ++ hp) ++ (B ++ bl)).Perm ([(g2 91, 104 * (g2 90).toNat)] ++ ([(q, 288)] ++ hp ++ bl)) := by
      rw [u6]
      exact List.perm_iff_count.mpr fun y ↦ by simp only [bufT, List.count_append]; omega
    refine (AtO.callH (B := c416) (P' := fun came G d ↦ came = [] ∧ G = g2 ∧
      Agr ([(q, 288)] ++ hp ++ bl) st2.data.dmem d) e.ok hC.snap hm hpc
      (freeTo hfree (g2 91) (104 * (g2 90).toNat)) k1 k2 e.hS hpm (fun a h ↦ (inRegions_nil h).elim)
      (fun _ _ _ _ hb ↦ nomatch hb) .nil (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
      (fun σ H _ ↦ hm.regs .rdi _ rg411) fun σ came d2 H hq hs' _ d' hd' ↦ ?_).mono fun st4 h ↦
        h.imp_left fun ⟨came, g3, hE⟩ ↦ ?_
    · obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
      exact ⟨hq, gC_nil, fun a ha ↦ (hd' a (inRegions_append.mpr (.inr ha)) fun h ↦ (inRegions_nil h).elim).trans
        ((hs' a ha).trans (hag a ((inRegions_perm hpm).mpr (inRegions_append.mpr (.inr ha)))
          fun h ↦ (inRegions_nil h).elim))⟩
    · obtain ⟨rfl, -, -⟩ := hE.facts
      exact ⟨g3, weak hE fun d ⟨_, h2, hd⟩ ↦ hC.facts.move hP (fun j _ ↦ congrFun h2 j) hd⟩

end

#guard_axioms step398

end ProverAsm.Bus.X64.LayoutOf.Tail
