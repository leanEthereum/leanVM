/-
  Rv64mcFaithful.ProofF.Layout.FormEval.Parts

  **The parts of `Form::evaluate` around its product** (`Cut.lean`'s cuts): the epilogue (`epi`), one factor
  (`mono_step`: the index checked, the product through `MulBlock`, the next factor or the term's tail), the monomial
  loop (`mono_loop`), and the term's tail (`tail_step`). Not yet here: the prologue, the term's head (label 69) and
  the term loop's induction, and `MulBlock` itself (`maps/form_evaluate.md`).

  ## Main results

  * `Kept.at`, `Consts.keep`, `Acc.keep`, `Consts.set`, `shl4_ofNat`
  * `epi`, `mono_step`, `mono_loop`, `tail_step`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Cut
import Rv64mc.GenF.Tmpl.Verifier.Layout.Form.Evaluate
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Form.Evaluate (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {f : Form} {cols : List E} {regs : Reg → Word} {m0 : MachineState}

/-- The entry's continuation, as `HoldsTH` hands it over. -/
abbrev Cont (env : EnvH) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (f : Form) (cols : List E) (regs : Reg → Word) (m0 : MachineState) : Prop :=
  ∀ r' m', HoldsTH.post env (FormEvalPost f cols) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a) ret top
    regs m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

set_option rv_sym.heap true in
/-- **The epilogue** (labels 812 to 827): the value returned, the saves restored. -/
theorem epi (hp : p[i]? = some (tmpl L)) (hra : regs .x1 = ret) (hsp : regs .x2 = top)
    (hW : WindowsH env top m0) (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk : Cont env p Q ret top rest f cols regs m0) {r : Reg → Word} {M : MachineState}
    (hX : HX env f cols top regs m0 r M) : At p i Q ret top rest 1624 r M := by
  obtain ⟨h2, h13, h11, hnf, hC, hfr, hst, hcode⟩ := hX
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hC
  apply hk
  exact ⟨⟨⟨rfl, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩,
    hfr.mono fun a h => .inl (by rw [hsp]; exact h), hst, hnf, h13, h11⟩, hcode⟩

/-- The frame slots `MulBlock` keeps: below `0x48` or from `0xa8`, but `0xd8`. -/
def Kept (top : Word) (M M' : MachineState) : Prop :=
  ∀ o : Word, (o.toNat < 0x48 ∨ 0xa8 ≤ o.toNat) → o.toNat < 0x150 → o.toNat ≠ 0xd8 →
    M'.getMem (top + 18446744073709551280#64 + o) = M.getMem (top + 18446744073709551280#64 + o)

theorem Kept.at {top : Word} {M M' : MachineState} (h : Kept top M M') (o c : Word)
    (hc : 18446744073709551280#64 + o = c) (h1 : o.toNat < 0x48 ∨ 0xa8 ≤ o.toNat) (h2 : o.toNat < 0x150)
    (h3 : o.toNat ≠ 0xd8) : M'.getMem (top + c) = M.getMem (top + c) := by
  rw [← hc, ← BitVec.add_assoc]; exact h o h1 h2 h3

theorem Consts.keep {top : Word} {regs : Reg → Word} {ptrT nT : Word} {M M' : MachineState} (h : Kept top M M')
    (hC : Consts top regs ptrT nT M) : Consts top regs ptrT nT M' := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26⟩ := hC
  exact ⟨(h.at 0x148#64 _ rfl (by decide) (by decide) (by decide)).trans c1,
    (h.at 0x140#64 _ rfl (by decide) (by decide) (by decide)).trans c2,
    (h.at 0x138#64 _ rfl (by decide) (by decide) (by decide)).trans c3,
    (h.at 0x130#64 _ rfl (by decide) (by decide) (by decide)).trans c4,
    (h.at 0x128#64 _ rfl (by decide) (by decide) (by decide)).trans c5,
    (h.at 0x120#64 _ rfl (by decide) (by decide) (by decide)).trans c6,
    (h.at 0x118#64 _ rfl (by decide) (by decide) (by decide)).trans c7,
    (h.at 0x110#64 _ rfl (by decide) (by decide) (by decide)).trans c8,
    (h.at 0x108#64 _ rfl (by decide) (by decide) (by decide)).trans c9,
    (h.at 0x100#64 _ rfl (by decide) (by decide) (by decide)).trans c10,
    (h.at 0xf8#64 _ rfl (by decide) (by decide) (by decide)).trans c11,
    (h.at 0xf0#64 _ rfl (by decide) (by decide) (by decide)).trans c12,
    (h.at 0xe8#64 _ rfl (by decide) (by decide) (by decide)).trans c13,
    (h.at 0x40#64 _ rfl (by decide) (by decide) (by decide)).trans c14,
    (h.at 0x38#64 _ rfl (by decide) (by decide) (by decide)).trans c15,
    (h.at 0x8#64 _ rfl (by decide) (by decide) (by decide)).trans c16,
    (h.at 0x0#64 _ rfl (by decide) (by decide) (by decide)).trans c17,
    (h.at 0xd0#64 _ rfl (by decide) (by decide) (by decide)).trans c18,
    (h.at 0xc8#64 _ rfl (by decide) (by decide) (by decide)).trans c19,
    (h.at 0xc0#64 _ rfl (by decide) (by decide) (by decide)).trans c20,
    (h.at 0xb8#64 _ rfl (by decide) (by decide) (by decide)).trans c21,
    (h.at 0xe0#64 _ rfl (by decide) (by decide) (by decide)).trans c22,
    (h.at 0xb0#64 _ rfl (by decide) (by decide) (by decide)).trans c23,
    (h.at 0xa8#64 _ rfl (by decide) (by decide) (by decide)).trans c24,
    (h.at 0x30#64 _ rfl (by decide) (by decide) (by decide)).trans c25,
    (h.at 0x28#64 _ rfl (by decide) (by decide) (by decide)).trans c26⟩

theorem Acc.keep {f : Form} {cols : List E} {top : Word} {k : ℕ} {M M' : MachineState} (h : Kept top M M')
    (hA : Acc f cols top k M) : Acc f cols top k M' := by
  obtain ⟨a1, a2, a3⟩ := hA
  exact ⟨(h.at 0x10#64 _ rfl (by decide) (by decide) (by decide)).trans a1,
    (h.at 0x18#64 _ rfl (by decide) (by decide) (by decide)).trans a2,
    (h.at 0x20#64 _ rfl (by decide) (by decide) (by decide)).trans a3⟩

/-- **A store into a slot apart from the constants keeps them.** -/
theorem Consts.set {top : Word} {regs : Reg → Word} {ptrT nT : Word} {M : MachineState} {c0 v : Word}
    (hC : Consts top regs ptrT nT M)
    (hc : c0 ∉ [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
      18446744073709551512#64, 18446744073709551344#64, 18446744073709551336#64, 18446744073709551288#64,
      18446744073709551280#64, 18446744073709551488#64, 18446744073709551480#64, 18446744073709551472#64,
      18446744073709551464#64, 18446744073709551504#64, 18446744073709551456#64, 18446744073709551448#64,
      18446744073709551328#64, 18446744073709551320#64]) :
    Consts top regs ptrT nT (M.setMem (top + c0) v) := by
  have ne : ∀ c : Word, c ≠ c0 → top + c ≠ top + c0 := fun c h e => h (by simpa using e)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23,
    n24, n25, n26⟩ := hc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26⟩ := hC
  unfold Consts
  simp only [MachineState.getMem_setMem_ne (ne _ (Ne.symm n1)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n2)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n3)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n4)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n5)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n6)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n7)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n8)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n9)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n10)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n11)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n12)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n13)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n14)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n15)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n16)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n17)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n18)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n19)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n20)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n21)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n22)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n23)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n24)),
    MachineState.getMem_setMem_ne (ne _ (Ne.symm n25)), MachineState.getMem_setMem_ne (ne _ (Ne.symm n26))]
  exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23,
    c24, c25, c26⟩

/-- `x <<< 4` of an index as a number. -/
theorem shl4_ofNat {n : Nat} (h : n < 2 ^ 59) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

set_option rv_sym.heap true in
/-- **One factor** (labels 82 to 811): the index checked (`panic_bounds_check` where it is past the column, the
Model's failure), the product (`MulBlock`), then the next factor (label 82) or the term's tail (label 61). -/
theorem mono_step (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hMB : MulBlock env p i)
    (hW : WindowsH env top m0) (hroom : env.stackLimit.toNat + 0x150 + needB ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hstop : ∀ (fr : Frame) (st : List Frame) (r' : Reg → Word) (m' : MachineState),
      r' .x10 = 2 ∧ FormFail f cols → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {ptrT mptr : Word} {k j : ℕ} (hk : k < f.terms.length) (hmo : MonoAt env top m0 mptr f.terms[k].1)
    (hml : f.terms[k].1.length < 2 ^ 64) (hcol : ColAt env top m0 (regs .x11) cols)
    (hlen : regs .x12 = BitVec.ofNat 64 cols.length)
    (hcl : cols.length < 2 ^ 28) {r : Reg → Word} {M : MachineState}
    (hH : HM env f cols top regs ptrT mptr m0 k j hk r M)
    (hn : ∀ r' M', HM env f cols top regs ptrT mptr m0 k (j + 1) hk r' M' → At p i Q ret top rest 164 r' M')
    (hx : ∀ r' M', H61 env f cols top regs ptrT m0 k hk r' M' → At p i Q ret top rest 122 r' M') :
    At p i Q ret top rest 164 r M := by
  obtain ⟨h2, h11, h12, hj, h15, h16', hg, hgj, hacc, hC, hfr, hst, hcode⟩ := hH
  have hR := And.intro h2 h11
  unfold At
  rv_introT hR
  rv_symTH hp stop [170] with [hL] using [hB]
  · exact (hmo j hj).2.2.1
  · exact (hmo j hj).2.2.2.1
  all_goals
    have hidx : M.getMem (mptr + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 f.terms[k].1[j] := by
      rw [hfr _ (hmo j hj).2.2.2.2]; exact (hmo j hj).1
    have hlen' : M.getMem (top + 18446744073709551344#64) = BitVec.ofNat 64 cols.length := by
      rw [hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hlen]
    have hi64 := (hmo j hj).2.1
  · -- the index past the column: the Model fails
    refine fail_of_bad hk hj ?_
    rw [hidx, hlen'] at hc
    have := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
      Nat.mod_eq_of_lt (by omega : cols.length < 2 ^ 64)] at this
    exact this
  · rw [hidx, hlen'] at hc
    have hlt : f.terms[k].1[j] < cols.length := by
      have := BitVec.lt_def.1 hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64,
      Nat.mod_eq_of_lt (by omega : cols.length < 2 ^ 64)] at this
      exact this
    obtain ⟨⟨e0, e1⟩, rd0, rd1⟩ := hcol _ hlt
    have ha : regs .x11 + (BitVec.ofNat 64 f.terms[k].1[j] <<< 4) =
        regs .x11 + BitVec.ofNat 64 (16 * f.terms[k].1[j]) := by
      rw [shl4_ofNat (by have := hcl; omega)]
    have w0 := inWindow_iff.1 rd0.1
    have w1 := inWindow_iff.1 rd1.1
    have ht8 : (regs .x11 + BitVec.ofNat 64 (16 * f.terms[k].1[j]) + 8#64).toNat =
        (regs .x11 + BitVec.ofNat 64 (16 * f.terms[k].1[j])).toNat + 8 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine hMB Q ret top rest _ M m0 regs ptrT _ (Model.limbs (tvJ cols f.terms[k] j))
      (Model.limbs cols[f.terms[k].1[j]]) ?_ hW ?_ ?_ h16 hC ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rfl
    · exact ⟨hfr, hst, hcode⟩
    · exact Nat.le_trans (Nat.le_add_right _ needB) hroom
    · exact Prod.ext h15 h16'
    · show M.getMem (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4)) = _
      rw [hidx, ha, hfr _ rd0.2.2]
      simpa only [GenF.Layouts.E.c0, BitVec.add_zero] using e0
    · show M.getMem (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4) + 8#64) = _
      rw [hidx, ha, hfr _ rd1.2.2]
      simpa only [GenF.Layouts.E.c1] using e1
    · show inWindow (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4)) 16 = true
      rw [hidx, ha, inWindow_iff]; rw [ht8] at w1; omega
    · show (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4)).toNat % 8 = 0
      rw [hidx, ha]; exact rd0.2.1
    · show Rd env top (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4))
      rw [hidx, ha]; exact rd0
    · show Rd env top (regs .x11 + (M.getMem (mptr + BitVec.ofNat 64 (8 * j)) <<< 4) + 8#64)
      rw [hidx, ha]; exact rd1
    intro r' M' h2' hv hx12 hx11 hK hFr
    obtain ⟨hfr', hst', hcode'⟩ := hFr
    have hv1 : r' .x15 = (Model.limbs (tvJ cols f.terms[k] (j + 1))).1 := by
      rw [tvJ_succ hj, colF_eq hlt, ← Model.eMul_eq]; exact congrArg Prod.fst hv
    have hv2 : r' .x16 = (Model.limbs (tvJ cols f.terms[k] (j + 1))).2 := by
      rw [tvJ_succ hj, colF_eq hlt, ← Model.eMul_eq]; exact congrArg Prod.snd hv
    have hx12' : r' .x12 = BitVec.ofNat 64 (f.terms[k].1.length - (j + 1)) := by
      rw [hx12]; show r .x12 + _ = _; rw [h12]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hx11' : r' .x11 = mptr + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [hx11]; show mptr + BitVec.ofNat 64 (8 * j) + 8#64 = _; rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hgj' : ∀ j' (h : j' < f.terms[k].1.length), j' < j + 1 → f.terms[k].1[j'] < cols.length := by
      intro j' h hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
      · exact hgj j' h h'
      · exact hlt
    have hA' := hacc.keep hK
    have hC' := hC.keep hK
    have h2'' : r' .x2 = top + 18446744073709551280#64 := by rw [h2']; rfl
    have hR' := And.intro h2'' hx12'
    unfold At
    rv_introT hR'
    rv_symTH hp stop [164, 122]
    · -- the next factor
      have hz : f.terms[k].1.length - (j + 1) ≠ 0 := fun h0 => hc (by rw [h0])
      apply hn
      exact ⟨rfl, hx11', rfl, by omega, hv1, hv2, hg, hgj', hA', hC', hfr', hst', hcode'⟩
    · -- the term's last factor: its tail
      have hz : f.terms[k].1.length - (j + 1) = 0 := by
        have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      have hjl : j + 1 = f.terms[k].1.length := by omega
      apply hx
      refine ⟨rfl, ?_, ?_, ?_, hA', hC', hfr', hst', hcode'⟩
      · show r' .x15 = _; rw [hv1, hjl, tvJ_len]
      · show r' .x16 = _; rw [hv2, hjl, tvJ_len]
      · exact good_succ hk hg fun j' h => hgj' j' h (by omega)

/-- **The monomial loop** (label 82): every factor, then the term's tail (label 61), by induction on the factors
left. -/
theorem mono_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hMB : MulBlock env p i)
    (hW : WindowsH env top m0) (hroom : env.stackLimit.toNat + 0x150 + needB ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hstop : ∀ (fr : Frame) (st : List Frame) (r' : Reg → Word) (m' : MachineState),
      r' .x10 = 2 ∧ FormFail f cols → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {ptrT mptr : Word} {k : ℕ} (hk : k < f.terms.length) (hmo : MonoAt env top m0 mptr f.terms[k].1)
    (hml : f.terms[k].1.length < 2 ^ 64) (hcol : ColAt env top m0 (regs .x11) cols)
    (hlen : regs .x12 = BitVec.ofNat 64 cols.length) (hcl : cols.length < 2 ^ 28)
    (hx : ∀ r' M', H61 env f cols top regs ptrT m0 k hk r' M' → At p i Q ret top rest 122 r' M') :
    ∀ (n j : ℕ) (r : Reg → Word) (M : MachineState), f.terms[k].1.length - j = n →
      HM env f cols top regs ptrT mptr m0 k j hk r M → At p i Q ret top rest 164 r M
  | 0, j, r, M, hn, hH => absurd hH.2.2.2.1 (by omega)
  | n + 1, j, r, M, hn, hH =>
    mono_step hp hL hB hMB hW hroom h16 hstop hk hmo hml hcol hlen hcl hH
      (fun r' M' hH' => mono_loop hp hL hB hMB hW hroom h16 hstop hk hmo hml hcol hlen hcl hx n (j + 1) r' M'
        (by omega) hH') hx

set_option rv_sym.heap true in
/-- **The term's tail** (labels 61 to 68): its value added to the accumulator; the next term (label 69) or the
epilogue (label 812). -/
theorem tail_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top m0)
    (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {ptrT : Word} {k : ℕ}
    (hk : k < f.terms.length) (hn64 : f.terms.length < 2 ^ 64) {r : Reg → Word} {M : MachineState}
    (hH : H61 env f cols top regs ptrT m0 k hk r M)
    (hT : ∀ r' M', HT env f cols top regs ptrT m0 (k + 1) r' M' → At p i Q ret top rest 138 r' M')
    (hX : ∀ r' M', HX env f cols top regs m0 r' M' → At p i Q ret top rest 1624 r' M') :
    At p i Q ret top rest 122 r M := by
  obtain ⟨h2, h15, h16', hg, ⟨a1, a2, a3⟩, hC, hfr, hst, hcode⟩ := hH
  have hR := And.intro h2 (And.intro h15 h16')
  unfold At
  rv_introT hR
  rv_symTH hp stop [138, 1624]
  all_goals
    have c16 := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e1 : (Model.limbs (termValue (colF cols) f.terms[k])).1 ^^^ M.getMem (top + 18446744073709551304#64) =
        (Model.limbs (accK f cols (k + 1))).1 := by
      rw [a2, accK_succ hk, ← Model.eAdd_eq]; simp only [Model.eAdd]; exact BitVec.xor_comm _ _
    have e2 : (Model.limbs (termValue (colF cols) f.terms[k])).2 ^^^ M.getMem (top + 18446744073709551312#64) =
        (Model.limbs (accK f cols (k + 1))).2 := by
      rw [a3, accK_succ hk, ← Model.eAdd_eq]; simp only [Model.eAdd]; exact BitVec.xor_comm _ _
    have hk1 : M.getMem (top + 18446744073709551296#64) + 1#64 = BitVec.ofNat 64 (k + 1) := by
      rw [a1]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · -- the last term: the epilogue
    rw [hk1, c16] at hc
    have hkl : k + 1 = f.terms.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn64] at this
      exact this
    apply hX
    refine ⟨rfl, ?_, ?_, notFail_of_good (hkl ▸ hg), hC.saves, hfr, hst, hcode⟩
    · show _ ^^^ _ = _; rw [e1, hkl, accK_len]
    · show _ ^^^ _ = _; rw [e2, hkl, accK_len]
  · -- the next term
    rw [hk1, c16] at hc
    have hkl : k + 1 ≠ f.terms.length := fun h => hc (by rw [h])
    apply hT
    exact ⟨rfl, hk1, e1, e2, by omega, hg, hC, hfr, hst, hcode⟩


end Rv64mc.ProofF.Layout.FormEval

