module

public import X86.Pilot.ExecScalarsRestDrop
public import X86.Pilot.DropCall2Program
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the end after the copy (`RestOk`)

`estep`: from 1263 the pops and the return, the contract's postcondition from the base and the frees' effect
(`fin_post`). `restOk`: the copy's end (1111) to the return, through `first`, the four vectors' frees, `dstep` and
`estep`; libc's `free`, the drop glue of `GPow` in the program, and `GDropLaw` given.
-/

namespace X86.Pilot.ExecScalarsRest

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ExecPages
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemAt X86.Pilot.DropKit
open X86.Pilot.ExecScalarsFinCopy X86.Pilot.ExecScalarsLiveKit
open X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- A block, if nonempty: itself, nonempty. -/
theorem mem_nzL {b x : BitVec 64 × Nat} (h : b ∈ nzL x) : b = x ∧ x.2 ≠ 0 := by
  unfold nzL at h
  split at h
  · exact absurd h List.not_mem_nil
  · rename_i h0
    exact ⟨List.mem_singleton.mp h, h0⟩

variable [AllocModel] [XHost]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData}

/-- **The return**: the pops, the return address, the postcondition. -/
theorem estep (hp : Placed code k) {sF : StW S.G} {d0 : MachineData} (hB : RB GR m sF d0)
    (hrun : runW S (ctx m) (piOf m) = .ok sF) {L : List (BitVec 64 × Nat)}
    (hLf : ∀ b ∈ L, b ∈ fgL GR d0.dmem (Fr m) (reg d0 .rdi) (ctx m).nops ∧ b.2 ≠ 0) {st : MachineState}
    (hP : RPt k 1263 m d0 L st) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post S m st'.data) st := by
  have hs := hB.hs
  have hL : ∀ b ∈ L, OwnR m d0.dmem b := fun b hb => hB.own b (hLf b hb).1 (hLf b hb).2
  have hF8 := pt_f8 hs hP
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  have hwN := hs.wNw
  unfold NoWrap at hwN
  change (Wn m).toNat + _ ≤ _ at hwN
  have e2 := wn_nat hs
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨hF8, trivial⟩
    · simp only [Env.ofMachine_regions, List.pairwise_cons, List.not_mem_nil, false_implies, implies_true,
        List.Pairwise.nil, and_true]
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := hP.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by match_with using [SF] [hrsp8] []
  -- the caller's words
  have hW : ∀ p ∈ ws m, word st.data.dmem (F8 m + BitVec.ofNat 64 (8 + p.1)) = p.2 := fun p hp' => by
    have hp1 : p.1 + 8 ≤ 1744 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [f8_at hs p.1, pt_fw hs hL hP.eff hp1]
    exact hB.words p hp'
  walk_open hp wE hwf hP.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wE_f with g1 g2 g3
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf g2
  obtain ⟨hk, hso, hex, hfr⟩ := fin_post hB hLf hP.eff
  refine .done _ ⟨exit_ret (r := 0) rfl hF8.1 (o := 1744) (by decide)
      ((hW (1736, word m.dmem (rspOf m)) (by simp [ws])).trans rfl) hpc1,
    exit_rsp hm1 rfl g1 (k := 1752) ?_, ⟨exit_saved hm1 (r := 0) rfl hF8.1 g3 (fun p hp' => ?_) fun q hq hn => ?_,
      by rw [hd]; exact hk, by rw [hm1.df]; exact hP.eff.2.2.2.2.trans (hB.df.trans hs.df.symm)⟩, by rw [hd]; exact hso,
    sF, hrun, by rw [hd]; exact hex, by rw [hd]; exact hfr⟩
  · have hr1744 : 1744 ≤ (rspOf m).toNat := by omega_only [hsp, hcs]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, e3]
    show ((rspOf m).toNat - 1744 + 1752 % 2 ^ 64) % 2 ^ 64 = ((rspOf m).toNat + 8 % 2 ^ 64) % 2 ^ 64
    have a1 : 1752 % 2 ^ 64 = 1752 := Nat.mod_eq_of_lt (by decide)
    have a2 : 8 % 2 ^ 64 = 8 := Nat.mod_eq_of_lt (by decide)
    rw [a1, a2, show (rspOf m).toNat - 1744 + 1752 = (rspOf m).toNat + 8 by omega_only [hr1744]]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hW (1688, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hW (1696, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hW (1704, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hW (1712, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hW (1720, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hW (1728, reg m .rbp) (by simp [ws])⟩
  · exact absurd (by cases q <;> simp_all [calleeSaved]) hn

/-- **The end after the copy** (`RestOk`): the hints table, the four vectors and the `GPow` freed, the return with
the postcondition; libc's `free`, the drop glue of `GPow` in the program and `GDropLaw` given. -/
theorem restOk (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (hlaw : GDropLaw GR) {BP : MachineData → Prop} :
    ExecScalarsFinOk.RestOk GR X86.Code.F.Execute_execute_scalars.offset BP := by
  intro m _ sF st0 st hrun ho hX
  have hp := X86.Code.F.Execute_execute_scalars.placed h
  have hfree := hlibc.free
  have hdrop : Spec (Labels.label X86.Code.F.Ptr_drop_glue_15.sym) DropGPow.Pre DropGPow.Post :=
    Spec.at_entry (X86.Code.F.Ptr_drop_glue_15.placed h) X86.Code.F.Ptr_drop_glue_15.entry_at
      (X86.Pilot.drop_gpow h hlibc)
  refine Eventually.bind (first hp hfree hX ho) fun st1 ⟨d0, hB, h1⟩ => ?_
  have hpw := hB.pw
  simp only [fgL] at hpw
  obtain ⟨hl, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hc, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨he, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hn, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨ht, -⟩ := List.pairwise_cons.mp hpw
  have hs := hB.hs
  have ow : ∀ b, b ∈ fgL GR d0.dmem (Fr m) (reg d0 .rdi) (ctx m).nops → b.2 ≠ 0 → OwnR m d0.dmem b := hB.own
  -- the blocks freed so far: each in `fgL`, nonempty, apart from the `GPow`'s
  have five : ∀ b ∈ [tB (reg d0 .rdi) (ctx m).nops] ++ nzL (nB d0.dmem (Fr m)) ++ nzL (lB d0.dmem (Fr m)) ++
      nzL (cB d0.dmem (Fr m)) ++ nzL (eB d0.dmem (Fr m)),
      (b ∈ fgL GR d0.dmem (Fr m) (reg d0 .rdi) (ctx m).nops ∧ b.2 ≠ 0) ∧
      ∀ g ∈ GR.blk d0.dmem (at' (Fr m) 640), RR b g := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (((rfl | hb) | hb) | hb) | hb
    · exact ⟨⟨by simp [fgL], hB.t0⟩, fun g hg => ht g hg⟩
    · obtain ⟨rfl, h0⟩ := mem_nzL hb
      exact ⟨⟨by simp [fgL], h0⟩, fun g hg => hn g (by simp [hg])⟩
    · obtain ⟨rfl, h0⟩ := mem_nzL hb
      exact ⟨⟨by simp [fgL], h0⟩, fun g hg => hl g (by simp [hg])⟩
    · obtain ⟨rfl, h0⟩ := mem_nzL hb
      exact ⟨⟨by simp [fgL], h0⟩, fun g hg => hc g (by simp [hg])⟩
    · obtain ⟨rfl, h0⟩ := mem_nzL hb
      exact ⟨⟨by simp [fgL], h0⟩, fun g hg => he g (by simp [hg])⟩
  have own5 : ∀ {L : List (BitVec 64 × Nat)}, (∀ b ∈ L,
    b ∈ [tB (reg d0 .rdi) (ctx m).nops] ++ nzL (nB d0.dmem (Fr m)) ++
      nzL (lB d0.dmem (Fr m)) ++ nzL (cB d0.dmem (Fr m)) ++ nzL (eB d0.dmem (Fr m))) → ∀ b ∈ L, OwnR m d0.dmem b :=
    fun hsub b hb => ow b (five b (hsub b hb)).1.1 (five b (hsub b hb)).1.2
  refine Eventually.bind (v0 hp hfree hB (own5 fun b hb => List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _
    (List.mem_append_left _ hb)))) (fun b' hb' => by
    rw [List.mem_singleton.mp hb']; exact (hn _ (by simp)).symm) h1) fun st2 h2 => ?_
  refine Eventually.bind (v1 hp hfree hB (own5 fun b hb => List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ hb))) (fun b' hb' => by
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with rfl | hb'
    · exact (hl _ (by simp)).symm
    · rw [(mem_nzL hb').1]; exact (hl _ (by simp)).symm) h2) fun st3 h3 => ?_
  refine Eventually.bind (v2 hp hfree hB (own5 fun b hb => List.mem_append_left _ (List.mem_append_left _ hb)) (fun b'
    hb' => by
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with (rfl | hb') | hb'
    · exact (hc _ (by simp)).symm
    · rw [(mem_nzL hb').1]; exact (hc _ (by simp)).symm
    · rw [(mem_nzL hb').1]; exact hl _ (by simp)) h3) fun st4 h4 => ?_
  refine Eventually.bind (v3 hp hfree hB (own5 fun b hb => List.mem_append_left _ hb) (fun b' hb' => by
    simp only [List.mem_append, List.mem_singleton] at hb'
    rcases hb' with ((rfl | hb') | hb') | hb'
    · exact (he _ (by simp)).symm
    · rw [(mem_nzL hb').1]; exact (he _ (by simp)).symm
    · rw [(mem_nzL hb').1]; exact hl _ (by simp)
    · rw [(mem_nzL hb').1]; exact hc _ (by simp)) h4) fun st5 h5 => ?_
  refine Eventually.bind (dstep hp hdrop hlaw hB (fun b hb => (five b hb).1) (fun b hb => (five b hb).2) h5)
    fun st6 ⟨L', h6, hL'⟩ => ?_
  refine estep hp hB hrun (fun b hb => ?_) h6
  rcases List.mem_append.mp hb with hb | hb
  · exact (five b hb).1
  · exact ⟨by simp [fgL, (hL' b hb).1], (hL' b hb).2⟩

end

end

end X86.Pilot.ExecScalarsRest
