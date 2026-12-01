module

public import X86.Pilot.WhirCommitPDMRStep
public import X86.Pilot.WhirCommitPDMREntry

/-!
# `New_call_24` under `PreR`

`NC24`'s proof with the parents known over the range's only (`PreR`). The contract (`NC24Defs`): for each chunk `i` of
the range, parent `t` is Keccak-256 of child pair `t` from the zero state. The entry (`entryStep`), each chunk through
`hash_many` (`callStep`), the loop's test and the exit (`backStep`), the contract by `Sym.loop` on the chunks left
(`spec`).
-/

namespace X86.Pilot.NC24.R

open X86.Sym X86.Pilot.HashManyCall X86.Cfg X86.Code.F.New_call_de135192 X86.Pilot.NC24Walks
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
theorem pops_all : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → False := by
  intro q hq hn
  apply hn
  have h := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops]

omit [XHostV] in
theorem pops_words {m d : MachineData} (h : CallFrame m (B m) (ws m) d) :
    ∀ q ∈ pops, q.2 + 8 ≤ 88 ∧ word d.dmem (B m + BitVec.ofNat 64 q.2) = m.regs.get64 q.1 := by
  have w := h.words
  simp only [pops, List.forall_mem_cons]
  exact ⟨⟨by decide, w (32, m.regs.get64 .rbx) (by simp [ws])⟩, ⟨by decide, w (40, m.regs.get64 .r12) (by simp [ws])⟩,
    ⟨by decide, w (48, m.regs.get64 .r13) (by simp [ws])⟩, ⟨by decide, w (56, m.regs.get64 .r14) (by simp [ws])⟩,
    ⟨by decide, w (64, m.regs.get64 .r15) (by simp [ws])⟩, ⟨by decide, w (72, m.regs.get64 .rbp) (by simp [ws])⟩,
    fun _ h => absurd h List.not_mem_nil⟩

/-- **The loop's test**: the next chunk's head, or the exit. -/
theorem backStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i : Nat} (st : MachineState)
    (hB : AtB k m i st) : Eventually (stepX) (fun st' => Hd k m (i + 1) st' ∨ Ret m st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hB.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  let E := Env.ofMachine st.data [(B m, 88)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fm, fn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hx : 0 < eOf m - i := by have := hB.lt; omega
  have he : eOf m < 2 ^ 64 := BitVec.isLt _
  have hrbx : (E.regs .rbx).toNat = eOf m - i - 1 := by
    rw [show E.regs .rbx = _ from hB.rbx, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  ok_split wB_ok with k0 di0 r80 sp0 m0 p1 sp1 m1
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hlt : i + 1 < eOf m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0)) =
          true := hc.1
      rw [andZ, eqN, hrbx] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.zero_mod] at h
      omega
    obtain ⟨a, -⟩ := hpre.ch (i + 1) (by have := hB.lo; omega) hlt
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m0
    simp only [Stop.Ok] at hpc'
    refine ⟨hpc', by have := hB.lo; omega, hlt, ?_, (reg_all hm' k0 (q := .rbp) (by simp)).trans hB.rbp,
      (reg_of hm' di0).trans ((load_eq (r := 0) rfl fm (by decide)).trans hB.w24),
      (reg_of hm' r80).trans ((load_eq (r := 0) rfl fm (by decide)).trans hB.w16),
      (reg_all hm' k0 (q := .r12) (by simp)).trans hB.r12, ?_, (reg_all hm' k0 (q := .r14) (by simp)).trans hB.r14,
      (reg_all hm' k0 (q := .r15) (by simp)).trans hB.r15, (reg_of hm' sp0).trans (eval_ptr (sz := 88) rfl 8),
      by rw [hd]; exact hB.w8, ⟨by rw [hd]; exact hB.cf.words, hm'.df.trans hB.cf.df, by rw [hd]; exact hk⟩,
      by rw [hd]; exact hB.done, by rw [hd]; exact hB.fr⟩
    · rw [reg_all hm' k0 (q := .rbx) (by simp)]
      apply BitVec.eq_of_toNat_eq
      rw [hrbx, lt64 (by omega)]
      omega
    · rw [reg_all hm' k0 (q := .r13) (by simp), show E.regs .r13 = _ from hB.r13]
      apply BitVec.eq_of_toNat_eq
      have hw : wd m < 2 ^ 64 := BitVec.isLt _
      have hp : plen m < 2 ^ 64 := BitVec.isLt _
      have : wd m * (i + 1) = wd m * i + wd m := Nat.mul_succ _ _
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
  · have heq : i + 1 = eOf m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.regs .rbx) (E.regs .rbx)) (BitVec.ofNat 64 0)) =
          false := hc.1
      rw [andZ, eqN, hrbx] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq, BitVec.toNat_ofNat, Nat.zero_mod] at h
      have := hB.lt
      omega
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf m1
    refine ⟨exit_ret (r := 0) (o := 80) rfl fm (by decide) (hB.cf.words (80, word m.dmem (rspOf m)) (by simp [ws]))
      hpc', exit_rsp hm' rfl sp1 (b88 m), ?_, ?_, exit_saved hm' rfl fm p1 (pops_words hB.cf)
        fun q hq hn => (pops_all q hq hn).elim, by rw [hd]; exact hk, hm'.df.trans hB.cf.df⟩
    · rw [hd, ← heq]; exact hB.done
    · rw [hd, ← heq]; exact hB.fr

/-- **The contract**: placed anywhere, given `hash_many`'s, the task writes every chunk's parents. -/
theorem spec {k : Nat} (hp : Placed code k) (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post) :
    Spec (Host.addrOf k) PreR Post := by
  intro m hpre
  refine Eventually.bind (entryStep hp hpre) fun st h => ?_
  rcases h with hH | hr
  · exact Sym.loop (Q := Ret m)
      (fun n st => ∃ i, n = eOf m - i ∧ Hd k m i st)
      (fun _ st ⟨i, hn, hH⟩ => Eventually.bind (callStep hp hhm hpre st hH) fun st' hB =>
        Eventually.mono (backStep hp hpre st' hB) fun _ h => h.elim
          (fun hH' => .inr ⟨eOf m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩) .inl)
      ⟨sOf m, rfl, hH⟩
  · exact .done _ hr

end

end

end X86.Pilot.NC24.R
