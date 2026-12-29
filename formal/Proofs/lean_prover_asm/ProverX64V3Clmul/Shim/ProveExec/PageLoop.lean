module

public import ProverX64V3Clmul.Shim.ProveExec.LibRuns
public import ProverAsm.Runtime.Mono
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# The loop that frees the memory's pages in `cpu::prove_execution` (x86-64)

`pages_loop`, directives 2639 to 2645: from the loop's head with pages left, the run frees each page that the buffer names and leaves the loop. Each page and the
buffer are live blocks of the runtime, off the call's stack, and no two of them are the same block. After the loop the runtime's precondition holds again, with
these pages' blocks out of its live blocks.

- `rtPre_free`: the runtime's precondition after a call that gives back the bytes `G` (`free`, a drop), from the one before the call.
- `free_keep`: what such a call leaves as it is.

The state at 2639 and `free`'s contract are hypotheses.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

public section

/-- `2643` to `2645`: the loop's test. -/
theorem blk2643 : Runs (sl peCode 2643 2) (init []) fun S' x =>
    x = .cond (.not (.cmp .eq .W64 (.reg .r14) (.reg .r15))) ".LCpuProveExecution_430" ∧ S'.mem = [] ∧ Keeps [.rsp, .rbx, .r12, .r14, .r15, .rbp] S' := by
  decide +kernel

theorem pages_code : peCode[2639]? = some (.label ".LCpuProveExecution_430") := by decide +kernel

section
variable [Host] {k S : Nat} {rt : Runtime} {σ σ' : RtState} {G : BitVec 64 → Prop} {i : Nat} {l : Label} {m m' : MachineData} {c : MachineState}

/-- **The runtime's precondition after `free`**, or after a drop that gives back the bytes `G`: `m` is the state at the call, `c` the one at the callee's entry,
`m'` the one at the return. -/
theorem rtPre_free (e : Edge k i l m c) (h : RtPre rt (S + 8) σ m) (hr : rspOf m' = rspOf m)
    (hoff : ∀ q, G q → ¬ scratchRet m (S + 8) q) (post : RtPostRel rt S σ σ' G G c.data m') :
    RtPre rt (S + 8) σ' m' := by
  obtain ⟨⟨_, hk⟩, hi, hl, _, ho, hg, _⟩ := post
  have stk : ∀ {q}, scratchRet m' (S + 8) q → scratchRet m (S + 8) q := fun hq => by
    unfold scratchRet at hq ⊢
    rwa [hr] at hq
  have hc : ∀ {q}, scratchRet m (S + 8) q → (c.data.dmem.get? q).isSome := fun hq => e.kept _ (mapped_of_scratchRet h.1 hq)
  refine ⟨⟨by rw [hr]; exact h.1.1, by rw [hr]; exact h.1.2.1, fun j hj => ?_⟩, hi, hl, fun q hq hx => ?_, hg,
    fun l hl j hj hq => h.2.2.2.2.2 l hl j hj (stk hq)⟩
  · rw [hr]
    have hs : scratchRet m (S + 8) (rspOf m - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 j) := by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
    exact hk _ (fun hx => hx.elim (h.2.2.2.1 _ hs) fun hx => hoff _ hx hs) (hc hs)
  · rcases ho q hx with hx | hx | hx
    · exact h.2.2.2.1 q (stk hq) hx
    · have := hc (stk hq)
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this
    · exact hoff q hx (stk hq)

/-- **A byte that such a call leaves as it is**: data memory, not the runtime's, off the stack and not of `G`. It is not the runtime's after the call. -/
theorem free_keep (e : Edge k i l m c) (h : StackOk m (S + 8)) (post : RtPostRel rt S σ σ' G G c.data m') {q : BitVec 64}
    (hm : (m.dmem.get? q).isSome) (ho : ¬ σ.own q) (hs : ¬ scratchRet m (S + 8) q) (hp : ¬ G q) :
    m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q := by
  have h1 := e.get h hs
  have hn : ¬ (c.data.dmem.get? q).isNone := fun hx => by
    rw [h1] at hx
    rw [Option.isNone_iff_eq_none.mp hx] at hm
    cases hm
  refine ⟨(post.2.2.2.1 q fun hx => ?_).trans h1, fun hx => (post.2.2.2.2.1 q hx).elim ho fun hx => hx.elim hn hp⟩
  rcases hx with hx | hx | hx | hx
  · exact ho hx
  · refine hs (e.scratch_in h ?_)
    unfold scratch InRange at hx
    unfold scratchRet InRange
    omega
  · exact hp hx
  · exact hn hx

end

section
variable [Host] {k S N : Nat} {rt : Runtime} {b : BitVec 64} {cap : Nat}

/-- **The pages' loop** (2639 to 2645), with the pages `ps` left: RBX the buffer of `cap` bytes, R15 the index `i` of the first of them, R14 the count. Each page
is a live block of `N` bytes. A byte that is data memory, not the runtime's, off the stack and in no page is as it was, and not the runtime's after the loop. -/
theorem pages_loop (hp : NativeRustcX64.Placed peCode k) (hspec : FreeSpec rt S) : ∀ (ps : List (BitVec 64)) (i : Nat) (σ : RtState) (st : MachineState),
    ps ≠ [] → st.pc = Host.addrOf (k + 2639) → RtPre rt (S + 8) σ st.data → st.data.df = false → reg st.data .r12 = addrOf "free" →
    reg st.data .rbx = b → reg st.data .r14 = BitVec.ofNat 64 (i + ps.length) → reg st.data .r15 = BitVec.ofNat 64 i → 8 * (i + ps.length) ≤ cap →
    (∀ j (hj : j < ps.length), ProverAsm.Runtime.WordAt st.data.dmem (b + BitVec.ofNat 64 (8 * (i + j))) 8 ps[j].toNat) →
    ((b, cap) :: ps.map fun p => (p, N)).Nodup →
    (∀ x ∈ (b, cap) :: ps.map fun p => (p, N), x ∈ σ.live ∧ ∀ q, InRange x.1 x.2 q → ¬ scratchRet st.data (S + 8) q) →
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2645) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧ reg s.data .rbx = b ∧
      reg s.data .r12 = addrOf "free" ∧ reg s.data .rbp = reg st.data .rbp ∧
      ∃ σ', RtPre rt (S + 8) σ' s.data ∧ σ'.live = (ps.map fun p => (p, N)).foldl List.erase σ.live ∧
        ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q → (∀ p ∈ ps, ¬ InRange p N q) →
          s.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ'.own q) st := by
  intro ps
  induction ps with
  | nil => exact fun _ _ _ h => (h rfl).elim
  | cons p ps ih =>
  intro i σ st _ hpc hrt hdf h12 hbx h14 h15 hcap hw hnd hin
  obtain ⟨hbl, hbs⟩ := hin (b, cap) (by simp)
  obtain ⟨hpl, hps⟩ := hin (p, N) (by simp)
  obtain ⟨hbm, _, _, hb63, _, hb64⟩ := hrt.2.2.1.2.2 _ hbl
  obtain ⟨hpm, hpn, hp0, _, _, _⟩ := hrt.2.2.1.2.2 _ hpl
  simp only at hbs hps hbm hb63 hb64 hpm hpn hp0
  have hlen : (p :: ps).length = ps.length + 1 := rfl
  rw [hlen] at h14 hcap
  have ea : ∀ j, j < ps.length + 1 → (b + BitVec.ofNat 64 (8 * (i + j))).toNat = b.toNat + 8 * (i + j) := fun j hj => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have e0 : reg st.data .rbx + reg st.data .r15 * 8#64 = b + BitVec.ofNat 64 (8 * (i + 0)) := by
    rw [hbx, h15, Nat.add_zero, Nat.mul_comm, BitVec.ofNat_mul]
  -- the page's address
  refine Eventually.bind (page_load (p := p) hp hpc (by rw [e0]; exact hw 0 (by omega)) (by rw [e0]; unfold NoWrap; rw [ea 0 (by omega)]; omega))
    fun s1 ⟨hpc1, hd1, hdf1, hr1, hdi, hbx1, h141, h121, h151, hkr1⟩ => ?_
  have stk1 : ∀ {q}, scratchRet s1.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [hr1]
  have hrt1 : RtPre rt (S + 8) σ s1.data := RtPre.of_same (W := fun _ => False) hrt hr1 (by rw [hd1]; exact fun _ h => h)
    (fun q _ => by rw [hd1]) (fun _ h => h.elim) fun _ _ _ _ h => h
  -- its release
  refine .step _ _ (page_free (S := S) (n := N) hp hpc1 hrt1 (hdf1.trans hdf) (h121.trans h12) (by rw [hdi]; exact hpl) (by rw [hdi, hd1]; exact hpm)
    (by rw [hdi]; exact hpn) (by rw [hdi]; exact fun q hq hx => hps q hq (stk1.1 hx)) hspec) fun c ⟨e, ed, _, h⟩ => ?_
  refine Eventually.bind h fun s2 ⟨hpc2, hr2, hdf2, σ1, hpost, _⟩ => ?_
  have edi : reg c.data .rdi = p := ed.trans hdi
  simp only [edi] at hpost
  obtain ⟨_, post, hlive⟩ := hpost.resolve_left fun h => hp0 h.1
  have hrt2 : RtPre rt (S + 8) σ1 s2.data := rtPre_free e hrt1 hr2 (fun q hq hx => hps q hq (stk1.1 hx)) post
  have hr2' : rspOf s2.data = rspOf st.data := hr2.trans hr1
  have sv : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], s2.data.regs.get64 r = s1.data.regs.get64 r := fun r hr =>
    (post.1.1 r (by revert r; decide)).trans (e.saved r hr)
  have keep : ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q → ¬ InRange p N q →
      s2.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ1.own q := fun q h1 h2 h3 h4 => by
    have := free_keep e hrt1.1 post (q := q) (by rw [hd1]; exact h1) h2 (fun hx => h3 (stk1.1 hx)) h4
    rwa [hd1] at this
  -- the test
  obtain ⟨S3, x3, hx3, rfl, hm3, hk3⟩ := blk2643
  refine blkE hp hx3 (by decide) (by decide) nofun (Env.wf_nil _ (fun _ => 0) 0) (match_nil _ 0) hpc2 fun s3 M3 hpc3 => ?_
  have hd3 : s3.data.dmem = s2.data.dmem := M3.dmem_eq (Env.wf_nil _ _ _) hm3
  have kp : ∀ r ∈ [Reg64.rsp, .rbx, .r12, .r14, .r15, .rbp], s3.data.regs.get64 r = s2.data.regs.get64 r := fun r hr => M3.regs _ _ (hk3 r hr)
  have hr3 : rspOf s3.data = rspOf st.data := (kp .rsp (by simp)).trans hr2'
  have g : ∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], s3.data.regs.get64 r = s1.data.regs.get64 r := fun r hr =>
    (kp r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h <;> simp [h])).trans
      (sv r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with h | h | h | h <;> simp [h]))
  have gkr : reg s3.data .rbp = reg st.data .rbp := ((kp .rbp (by simp)).trans (sv .rbp (by simp))).trans hkr1
  have gbx : reg s3.data .rbx = b := (g .rbx (by simp)).trans (hbx1.trans hbx)
  have g12 : reg s3.data .r12 = addrOf "free" := (g .r12 (by simp)).trans (h121.trans h12)
  have g14 : reg s3.data .r14 = BitVec.ofNat 64 (i + 1 + ps.length) := (g .r14 (by simp)).trans (h141.trans (by rw [h14, show i + (ps.length + 1) = i + 1 + ps.length by omega]))
  have g15 : reg s3.data .r15 = BitVec.ofNat 64 (i + 1) := (g .r15 (by simp)).trans (h151.trans (by rw [h15, BitVec.ofNat_add]))
  have hrt3 : RtPre rt (S + 8) σ1 s3.data := RtPre.of_same (W := fun _ => False) hrt2 (kp .rsp (by simp)) (by rw [hd3]; exact fun _ h => h)
    (fun q _ => by rw [hd3]) (fun _ h => h.elim) fun _ _ _ _ h => h
  have t14 : s2.data.regs.get64 .r14 = BitVec.ofNat 64 (i + 1 + ps.length) := (kp .r14 (by simp)).symm.trans g14
  have t15 : s2.data.regs.get64 .r15 = BitVec.ofNat 64 (i + 1) := (kp .r15 (by simp)).symm.trans g15
  have hcond : (SBool.not (.cmp .eq .W64 (.reg .r14) (.reg .r15))).eval (Env.ofMachine s2.data [] (fun _ => 0) 0) = decide (ps ≠ []) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs]
    rw [t14, t15]
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq]
    refine ⟨fun h e => h (by rw [e]; rfl), fun h e => ?_⟩
    have h1 := congrArg BitVec.toNat e
    have h2 := List.length_pos_iff.2 h
    simp only [BitVec.toNat_ofNat] at h1
    omega
  simp only [PcOk, hcond] at hpc3
  have hdf3 : s3.data.df = false := M3.df.trans hdf2
  by_cases hnil : ps = []
  · subst hnil
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc3
    refine .done _ ⟨hpc3, hr3, hdf3, gbx, g12, gkr, σ1, hrt3, hlive, fun q h1 h2 h3 h4 => ?_⟩
    rw [hd3]
    exact keep q h1 h2 h3 (h4 p (by simp))
  simp only [ne_eq, hnil, not_false_eq_true, decide_true, ↓reduceIte] at hpc3
  rw [List.map_cons] at hnd hin
  have hnd' : ((b, cap) :: ps.map fun p => (p, N)).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    exact ⟨hnd.1.2, hnd.2.2⟩
  have hne : ∀ x ∈ (b, cap) :: ps.map (fun p => (p, N)), x ≠ (p, N) := fun x hx h => by
    subst h
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases List.mem_cons.1 hx with hx | hx
    · exact hnd.1.1 hx.symm
    · exact hnd.2.1 hx
  have stk3 : ∀ {q}, scratchRet s3.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [hr3]
  have hbp : ∀ q, InRange b cap q → (st.data.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRange p N q := fun q hq => by
    have eq : b + BitVec.ofNat 64 (q - b).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    refine ⟨by have := hbm _ hq; rwa [eq] at this, by have := hrt.2.2.1.1 _ hbl _ hq; rwa [eq] at this, fun hx => ?_⟩
    exact live_not_both hrt.2.2.1 hbl hpl (hne _ (by simp)) hq hx
  refine (ih (i + 1) σ1 s3 hnil (hpc3.trans (hp.label pages_code)) hrt3 hdf3 g12 gbx g14 g15 (by omega) (fun j hj => ?_) hnd' fun x hx => ?_).mono
    fun s ⟨a1, a2, a3, a4, a5, akr, σ', a6, a7, a8⟩ => ⟨a1, a2.trans hr3, a3, a4, a5, akr.trans gkr, σ', a6, ?_, fun q h1 h2 h3 h4 => ?_⟩
  · have hj' : j + 1 < (p :: ps).length := by rw [hlen]; omega
    have hwj := hw (j + 1) hj'
    rw [show i + (j + 1) = i + 1 + j by omega] at hwj
    refine hwj.of_agree fun t ht => ?_
    have hq : InRange b cap (b + BitVec.ofNat 64 (8 * (i + 1 + j)) + BitVec.ofNat 64 t) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Runtime.inRange_add (by omega) (by omega)
    obtain ⟨q1, q2, q3⟩ := hbp _ hq
    rw [hd3]
    exact (keep _ q1 q2 (hbs _ hq) q3).1
  · obtain ⟨x1, x2⟩ := hin x (by
      rcases List.mem_cons.1 hx with hx | hx
      · exact List.mem_cons.2 (.inl hx)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [hlive]; exact (List.mem_erase_of_ne (hne x hx)).2 x1, fun q hq hs => x2 q hq (stk3.1 hs)⟩
  · rw [a7, hlive]
    rfl
  · obtain ⟨b1, b2⟩ := keep q h1 h2 h3 (h4 p (by simp))
    have := a8 q (by rw [hd3, b1]; exact h1) b2 (fun hx => h3 (stk3.1 hx)) fun p' hp' => h4 p' (List.mem_cons_of_mem _ hp')
    rwa [hd3, b1] at this

end

end

#guard_axioms rtPre_free
#guard_axioms free_keep
#guard_axioms pages_loop

end ProverX64V3Clmul.Shim.ProveExec
