module

public import ProverAsm.Bus.X64.Balance.Decompose.KClaimW
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Stops
import ProverAsm.Bus.X64.Balance.Edge
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Transcript.X64Tier.Common

/-!
# `prove_balance`'s jobs loop: the next job

At the claim's slot (`cJw s`) the walk's leaves write job `j`'s claim and the claims' new length (`claim_leaf`,
`PSideG.claim`) and go on: to the next job (`cJb s`, `PJb s (j + 1)`) while there is one (`cJw_next`), else to the
side's end through `free` of the jobs' buffer (`cJw_free`, `PDec (s + 1)`). With a job there is a jobs' buffer, so
the leaf that skips `free` is not reached.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Statement.Transcript

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The bytes a cut may have changed**, covered by `B`'s dirty ranges or in a born region of `A` (`coveredB`): `B`'s
dirty ranges, outer memory or not data memory at the entry. -/
theorem cov_born {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {d' : MachineData}
    (hA : At2 k m0 fsz Out H A P g st) {σ : List (Nat × Sym)} (hv : GOk σ [] (A.envAt k g st.data) g')
    {l : List (Nat × Nat × Nat)} (hc : l.all (coveredB σ [] A B) = true) :
    ∀ x, InLim (A.envAt k g st.data) l x →
      InLim (B.envAt k g' d') B.dirty x ∨ Out x ∨ Unm m0 x := by
  rintro x ⟨q, hq, b, sz, hb, h1, h2⟩
  have hq' := List.all_eq_true.mp hc q hq
  simp only [coveredB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hq'
  rcases hq' with hcv | ⟨hbn, hsz⟩
  · exact .inl (covered_spec hv hcv ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · have hb' : (A.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hsz
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (n := sz) (Nat.le_trans (Nat.le_add_right _ _) h1)
      (Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hsz _))
    rcases hA.born q.1 hbn b sz hb' i hi with ho | hn
    · exact .inr (.inl ho)
    · exact .inr (.inr (by unfold Unm; rw [hn]; rfl))

omit [Host] in
theorem cJw_rs (s : Nat) : (cJw s).rs = c0.rs ++ [(149, 56)] := rfl

/-- **The claim's leaf**: from `cJw s`, a leaf whose writes are `claimWs` (after the return address, at a call)
writes only the frame and the claim's slot: the claim there and the claims' new length; on ghosts `g'` that agree with
`g` below 141 but the claims' length, one more, the first `j + 1` jobs run (`JdF`). -/
theorem claim_leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat} (hs : s < 3)
    {g g' : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st)
    {Sy : SState} {d' : MachineData} (hm : Match ((cJw s).envAt k g st.data) Sy d')
    (hws : Sy.mem = claimWs ∨ Sy.mem = ⟨0, 0, 8, .retAddr⟩ :: claimWs)
    (hg : ∀ i < 141, i ≠ 36 → g' i = g i) (h36 : g' 36 = g 36 + 1#64) :
    PSideG rt S σ0 m0 a s (fun r => jobsRun a r s (j + 1)) claimsW jobsW noObs (JdF a s j) g' d' := by
  set env := (cJw s).envAt k g st.data with henv
  have hb7 : env.regions[7]? = some (g 149, 56) := by
    show ((cJw s).regions g)[7]? = _
    rw [Cut.regions_get, cJw_rs, c0_rs]; rfl
  have hw : writesWithin Sy [(0, 0, fsz), (7, 0, 56)] = true := by
    unfold writesWithin; rcases hws with hw | hw <;> rw [hw] <;> decide
  have hu : ∀ o (v : Sym), o + 8 ≤ 56 → (∀ t < 8, findWrite 7 (o + t) Sy.mem = some (v, t)) →
      UsizeAt d'.dmem (g 149 + BitVec.ofNat 64 o) (v.eval env).toNat := fun o v ho hf =>
    usizeAt_of_bytes (word_at hm hb7 ho hf)
  have hf : ∀ o (v : Sym), (∀ t < 8, findWrite 7 (o + t) claimWs = some (v, t)) →
      ∀ t < 8, findWrite 7 (o + t) Sy.mem = some (v, t) := fun o v h t ht => by
    rcases hws with hw | hw <;> rw [hw]
    · exact h t ht
    · rw [show findWrite 7 (o + t) (⟨0, 0, 8, .retAddr⟩ :: claimWs) = findWrite 7 (o + t) claimWs by
        simp [findWrite]]
      exact h t ht
  have e0 : g 149 + BitVec.ofNat 64 0 = g 149 := BitVec.add_zero _
  have hw0 := hu 0 (.var 141) (by decide) (hf 0 (.var 141) (by decide))
  rw [e0] at hw0
  have hw32 : BytesAt d'.dmem (off (g 149) 32) (wordsBytes [g 144, g 145, g 146]) := by
    have e : ∀ o, off (g 149) 32 + BitVec.ofNat 64 o = g 149 + BitVec.ofNat 64 (32 + o) := fun o => off_off _ _ _
    have u0 := hu 32 (.var 144) (by decide) (hf 32 (.var 144) (by decide))
    have u1 := hu 40 (.var 145) (by decide) (hf 40 (.var 145) (by decide))
    have u2 := hu 48 (.var 146) (by decide) (hf 48 (.var 146) (by decide))
    have v5 : (Sym.var 145).eval env = g 145 := rfl
    have v6 : (Sym.var 146).eval env = g 146 := rfl
    rw [v5] at u1
    rw [v6] at u2
    refine ProverAsm.Transcript.X64Tier.BytesAt.append u0.2 (ProverAsm.Transcript.X64Tier.BytesAt.append ?_ (ProverAsm.Transcript.X64Tier.BytesAt.append ?_ fun i hi => absurd hi (by simp)))
    · simpa [e, off, LeanVM.Protocol.KeccakHash.wordBytes, off_off] using u1.2
    · simpa [e, off, LeanVM.Protocol.KeccakHash.wordBytes, off_off] using u2.2
  refine PSideG.claim h hs hA.p (by rw [hm.df]; exact hA.p.1) (hm.kept_ro hA.wf) (fun p hne => ?_) hg h36 hw0
    (hu 8 (.var 147) (by decide) (hf 8 (.var 147) (by decide))) (hu 16 (.var 141) (by decide) (hf 16 (.var 141) (by decide)))
    (hu 24 (.var 142) (by decide) (hf 24 (.var 142) (by decide))) hw32
  have hin := Classical.byContradiction fun hn => hne (hm.sameOutside_within hA.wf hw p hn)
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact .inl (frame_lim h hS hA rfl ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).1
  · rw [hb7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := hA.wf.noWrap 7 _ _ hb7
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩)

end

/-- The ghosts at the next job: the job's address 16 on (143), the claims' length one more (36). -/
abbrev σJw : List (Nat × Sym) := [(143, addS (.lit 16) (.var 143)), (36, addS (.var 36) (.lit 1))]

/-- The jobs' end test (`16 + job = buffer + 16 · length`). -/
abbrev jEnd : SBool := .cmp .eq .W64 (addS (.lit 16) (.var 143)) (addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4)))

theorem off_succ16 (x : BitVec 64) (j : Nat) : BitVec.ofNat 64 16 + off x (16 * j) = off x (16 * (j + 1)) := by
  rw [off, off, BitVec.add_comm (BitVec.ofNat 64 16), BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * j + 16 = 16 * (j + 1) by omega]

/-- **The jobs' end test** at job `j` of `len`: true exactly at the last job. -/
theorem jEnd_eval [Kraken.Labels] {env : Env} {j len : Nat} (h143 : env.vars 143 = off (env.vars 82) (16 * j))
    (h83 : (env.vars 83).toNat = len) (hj : j < len) (hnw : (env.vars 82).toNat + 16 * len ≤ 2 ^ 64) :
    jEnd.eval env = decide (j + 1 = len) := by
  have e1 : (addS (.lit 16) (.var 143)).eval env = off (env.vars 82) (16 * (j + 1)) := by
    show BitVec.ofNat 64 16 + env.vars 143 = _
    rw [h143, off_succ16]
  have e2 : (addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4))).eval env = off (env.vars 82) (16 * len) := by
    show env.vars 82 + BinOp.apply .shl .W64 (env.vars 83) (BitVec.ofNat 64 4) = _
    rw [shl4 h83]
  by_cases hl : j + 1 = len
  · have : jEnd.eval env = true := by
      show decide (low .W64 _ = low .W64 _) = true
      rw [low_W64, low_W64, e1, e2, hl]; simp
    rw [this]; simp [hl]
  · have hne : off (env.vars 82) (16 * (j + 1)) ≠ off (env.vars 82) (16 * len) := off_ne (by omega) (by omega) (by omega)
    have : jEnd.eval env = false := by
      show decide (low .W64 _ = low .W64 _) = false
      rw [low_W64, low_W64, e1, e2]; simpa using hne
    rw [this]; simpa using hl

/-- `JbF`'s job address, at `cJw s`. -/
theorem PJw.job {s j : Nat} [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}
    {a : BalanceArgs} {g : Nat → BitVec 64} {d : MachineData} (hP : PJw rt S σ0 m0 a s j g d) :
    g 143 = off (g 82) (16 * j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨⟨⟨cs0, ⟨hb, _⟩, _⟩, _⟩, _⟩, _⟩⟩ := hP
  exact hb.2.2.2.2.1

/-- **The jobs, the next and the last**: at `JdF`'s, the jobs' length (ghost 83) and the jobs' block's room. -/
theorem JdF.jobs [Kraken.Labels] {a : BalanceArgs} {s j : Nat} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (hnw : ∀ x ∈ jobsW g, NoWrap x.1 x.2) (h : JdF a s j r cs L g d) :
    (g 83).toNat = (sideJobs a r s (sidesVal a r s).2).length ∧
      (g 82).toNat + 16 * (sideJobs a r s (sidesVal a r s).2).length ≤ 2 ^ 64 := by
  obtain ⟨-, hj, -, hJ, -⟩ := h
  refine ⟨hJ.1, ?_⟩
  have hc := hJ.2.1
  by_cases h0 : g 84 = 0
  · rw [h0] at hc; have : (sideJobs a r s (sidesVal a r s).2).length ≤ 0 := hc; omega
  · have := hnw (g 82, 16 * (g 84).toNat) (by simp only [jobsW, h0, ↓reduceIte, List.mem_singleton])
    unfold NoWrap at this
    dsimp only at this
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The next job**: from `cJw s`, the claim written, not the last job, to `cJb s` under `σJw`; `PJw s j` to
`PJb s (j + 1)`. -/
theorem cJw_next (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) {Sy : SState}
    (hok : leafOk (cJw s) (.edge (cJb s) 7 (some σJw) (some claimWs)) ⟨[], Sy, .at 5257⟩ = true)
    (hm : Match ((cJw s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJb s).i))
    (hc : jEnd.eval ((cJw s).envAt k g st.data) = false) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s (j + 1))
      (gOf σJw ((cJw s).envAt k g st.data)) st' := by
  have hσ : sigmaOf (cJw s) (cJb s) Sy = σJw := leafOk_edge_sigma (lf := ⟨[], Sy, .at 5257⟩) hok
  have hws : Sy.mem = claimWs := leafOk_edge_ws (lf := ⟨[], Sy, .at 5257⟩) hok
  have hE : edgeB (cJw s) (cJb s) 7 Sy = true := by
    unfold leafOk at hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.2
  unfold edgeB at hE
  rw [hσ] at hE
  simp only [Bool.and_eq_true] at hE
  obtain ⟨⟨⟨he, hcv⟩, -⟩, -⟩ := hE
  set env := (cJw s).envAt k g st.data with henv
  set g' := gOf σJw env with hg'
  have hg : ∀ i < 141, i ≠ 36 → g' i = g i := fun i hi h36 => sv_eval_of (fun q hq he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp at he <;> omega) _
  have h36 : g' 36 = g 36 + 1#64 := rfl
  have h143 : g' 143 = BitVec.ofNat 64 16 + g 143 := rfl
  have hP := claim_leaf h hS hs hA hm (.inl hws) hg h36
  have hj143 := PJw.job hA.p
  -- not the last job
  obtain ⟨-, -, -, ρ, hPI⟩ := id hP
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, L1, _, _, _, hB1, _, _, _, hJd⟩ := hPI
  have hnwJ : ∀ x ∈ jobsW g', NoWrap x.1 x.2 := fun x hx =>
    hB1.nw x (List.mem_append_left _ (List.mem_append_left _ hx))
  have h143' : g' 143 = off (g' 82) (16 * (j + 1)) := by
    rw [h143, hg 82 (by decide) (by decide), hj143, off_succ16]
  have hP' : PJb rt S σ0 m0 a s (j + 1) g' st'.data :=
    PSideG.script (fun _ _ _ h => h) (fun r _ _ _ _ _ _ _ hq => by
      obtain ⟨h83, hnw82⟩ := JdF.jobs hnwJ hq
      rw [hg 83 (by decide) (by decide)] at h83
      rw [hg 82 (by decide) (by decide)] at hnw82
      have hlast := jEnd_eval (env := env) hj143 h83 hq.2.1 hnw82
      rw [hc] at hlast
      have hlt : j + 1 < (sideJobs a r s (sidesVal a r s).2).length := by
        have := of_decide_eq_false hlast.symm; have := hq.2.1; omega
      exact ⟨_, hq.1, hlt, hq.2.2.1, hq.2.2.2.1, h143', hq.2.2.2.2, rfl⟩) hP
  -- region 7, job `j + 1`: 16 bytes of the jobs' block
  obtain ⟨-, -, -, ρ', hPI'⟩ := id hP'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, L0, _, _, _, hB0, _, _, _, cs00, hq0⟩ := hPI'
  obtain ⟨-, hj0, -, hJ0, -, -, -⟩ := hq0
  have hR := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0
    ((jobs_blk hJ0 (by omega)).mono fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx)
    (o := 16 * (j + 1)) (m := 16) (by have := hJ0.2.1; omega) (by decide)
  have hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) (cJb s) g' 7 :=
    fresh_ro (B := cJb s) (n := 8) rfl
      (fun r h2 hr => by
        show r ∈ c0.ro ++ [7]
        rcases Nat.lt_or_ge r 7 with h7 | h7
        · exact List.mem_append_left _ (c0_ro_got r h7 h2)
        · obtain rfl : r = 7 := by omega
          exact List.mem_append_right _ (List.mem_singleton_self _))
      (by rw [Cut.regions_get]; rfl) (by rw [Cut.regions_get]; rfl)
      ((hg 17 (by decide) (by decide)).trans (base17 hA)) ((hg 5 (by decide) (by decide)).trans (hA.fixed.regs .rdi))
      fun r hr b' n hb' => by
        have hr7 : r = 7 := by
          rcases Nat.lt_or_ge r 8 with h8 | h8
          · omega
          · rw [Cut.regions_get, List.getElem?_eq_none (by rw [cJb_rs, c0_rs]; simp; omega)] at hb'
            cases hb'
        subst hr7
        rw [Cut.regions_get, cJb_rs, c0_rs] at hb'
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        rw [h143']
        exact RgOk.fresh (B := cJb s) (r := 7) hR
  refine hA.next_out (σ := σJw) (p := 7) (lim := limOf Sy) hm hpc he hF
    (fun q hq => by rw [cJb_aliases] at hq; cases hq) (fun q hq => ?_) (fun x hx => ?_) hP'
  · rw [cJb_bounds] at hq
    exact alignD_ok h hS (region0 (c := cJb s) rfl ((hg 17 (by decide) (by decide)).trans (base17 hA))) q hq
  · rcases hx with hx | hx
    · rcases cov_born hA (d' := st'.data) (fun _ _ => rfl) hcv x hx with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inr h1)
      · exact .inr (.inl (.inr h1))
    · exact .inr (.inl hx)

end

/-! ## The side's end -/

/-- **After the last job**: all of side `s`'s jobs run, its forms in a block of `L`. -/
def JeF (a : BalanceArgs) (s : Nat) (j : Nat) (r : List E × E × List E) (_cs : List ColumnClaim)
    (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (sideJobs a r s (sidesVal a r s).2).length ≤ j + 1 ∧
    FormsIn d.dmem L (g (78 + s)) (blocksRun a r s (sidesVal a r s).2 (sideBlks a s).length).1

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **The side's end after its jobs**: the first `j + 1` jobs all of side `s`'s, no block written, give
`PDec (s + 1)`. -/
theorem pdec_jobs_done {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {d : MachineData}
    (hP : PSideG rt S σ0 m0 a s (fun r => jobsRun a r s (j + 1)) claimsW noW noObs (JeF a s j) g d) :
    PDec rt S σ0 m0 a (s + 1) g d := by
  obtain ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, fs, cs, sp', bytes', L, hrun, hT, hWf,
    hB, hC, hF, hO, ⟨hlen, hFs⟩⟩ := hP
  have hrun' := jobsRun_done hrun hlen
  have hfl : fs.length = s := by
    obtain ⟨sp0, bs0, hs0, rfl, -⟩ := jobsRun_eq hrun
    exact sidesRun_length hs0
  refine ⟨hdf, hin, hag, σ, hrt, hk0, w, beta, zeta, sp, bytes, hM, hS, hL, _, cs, sp', bytes', L, hrun', hT, hWf,
    hB, hC, fun l hl => ?_, fun l h1 h2 => hO l (by omega) h2, fun h3 => hO (s + 1) (by omega) h3⟩
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge l s with hl' | hl'
  · rw [List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    exact hF l hl'
  · obtain rfl : l = s := by omega
    rw [List.getElem?_append_right (by omega), hfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hFs

/-- `PJw`'s jobs' buffer: allocated, a job in it. -/
theorem PJw.cap {s j : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PJw rt S σ0 m0 a s j g d) : g 84 ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨⟨⟨cs0, ⟨hb, _⟩, _⟩, _⟩, _⟩, _⟩⟩ := hP
  obtain ⟨-, hj, -, hJ, -⟩ := hb
  intro h0
  have := hJ.2.1
  rw [h0] at this
  have : (sideJobs a _ s cs0).length ≤ 0 := this
  omega

/-- `PJw`'s claim's slot: within the claims' block. -/
theorem PJw.slot {s j : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PJw rt S σ0 m0 a s j g d) :
    g 34 ≠ 0 ∧ g 149 = off (g 35) (56 * (g 36).toNat) ∧ (g 36).toNat < (g 34).toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨⟨_, hroom⟩, h149⟩⟩ := hP
  exact ⟨fun h0 => by rw [h0] at hroom; exact absurd hroom (by simp), h149, hroom⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A byte of a region of `cJw s`**, at the side's facts `P` with the blocks `B` the claims' among them: none of
the runtime's, off the entry's stack but the frame's (region 0), and, past the start's regions, a byte of the claims'
block. -/
theorem cJw_bytes (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt (widen a σ0) m0 σ d) {L : List (BitVec 64 × Nat)}
    (hB : Blocks (widen a σ0) m0 σ d (claimsW g ++ L)) {d1 : MachineData}
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : ((cJw s).envAt k g d1).regions[r]? = some (b, n)) :
    ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) ∧
      (r < 7 → (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(widen a σ0).own (b + BitVec.ofNat 64 i)) ∧
      (7 ≤ r → InBlk (claimsW g) (b + BitVec.ofNat 64 i)) := by
  have hb' : ((cJw s).regions g)[r]? = some (b, n) := hb
  intro i hi
  rcases Nat.lt_or_ge r 7 with h7 | h7
  · have hfac : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬(widen a σ0).own (b + BitVec.ofNat 64 i) ∧
        (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) := by
      have hout : ¬Out σ0 S pool wp T sc a m0 (b + BitVec.ofNat 64 i) :=
        hA.outer r b n hb' (by simp [cJw, jCut]; omega) i hi
      rcases c0_reg h hA (ext := [(149, 56)]) rfl rfl h7 hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
      · obtain ⟨hm, hn, -⟩ := frame_entry h hS hi
        exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), .inl rfl⟩
      · obtain ⟨hm, hn, hsc⟩ := he i hi
        exact ⟨hm, fun ho => ho.elim hn fun hp => hout (pb_out h hS hp), .inr hsc⟩
    exact ⟨entry_not_ownW hrt hfac.1 (fun ho => hfac.2.1 (.inl ho)) (fun hp => hfac.2.1 (.inr hp)), hfac.2.2,
      fun _ => ⟨hfac.1, hfac.2.1⟩, fun h7' => absurd h7' (by omega)⟩
  · have hr7 : r = 7 := by
      rcases Nat.lt_or_ge r 8 with h8 | h8
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by rw [cJw_rs, c0_rs]; simp; omega)] at hb'
        cases hb'
    subst hr7
    rw [Cut.regions_get, cJw_rs, c0_rs] at hb'
    simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨hcap0, h149, hroom⟩ := PJw.slot hA.p
    have hcw : claimsW g = [(g 35, 56 * (g 34).toNat)] := by simp only [claimsW, hcap0, ↓reduceIte]
    have hnwC : (g 35).toNat + 56 * (g 34).toNat ≤ 2 ^ 64 :=
      hB.nw (g 35, 56 * (g 34).toNat) (List.mem_append_left _ (by rw [hcw]; exact List.mem_singleton_self _))
    have hC : InBlk (claimsW g) (g 149 + BitVec.ofNat 64 i) := by
      rw [hcw, h149]
      refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩ <;>
        · dsimp only
          rw [toNat_add_ofNat _ _ (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
          omega
    obtain ⟨hsrc, hno, -⟩ := blk_byte hB hC.left
    exact ⟨hno, .inr fun hs => stack_srcW h hs hsrc, fun h7' => absurd h7' (by omega), fun _ => hC⟩

/-- The ghosts after the claim of the last job: the claims' length one more. -/
abbrev σJf : List (Nat × Sym) := [(36, addS (.var 36) (.lit 1))]

/-- **The side's end after its last job**: from `cJw s`, the claim written, the last job, `free` of the jobs'
buffer (5313), after the call at the side's end (`cS s`); `PJw s j` to `PDec (s + 1)`. -/
theorem cJw_free (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st)
    {lf : Leaf} (hok : leafOk (cJw s) (.callTo (cbFw s)) lf = true) {st1 : MachineState}
    (hl : lf.Holds ((cJw s).envAt k g st.data) k st1) (hstop : lf.stop = .call "free" 5314)
    (hend : jEnd.eval ((cJw s).envAt k g st.data) = true) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s)
      (PDec rt S σ0 m0 a (s + 1)) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hσ := leafOk_call_sigma (c := cbFw s) rfl hok
  have hws : lf.S.mem = ⟨0, 0, 8, .retAddr⟩ :: claimWs := leafOk_call_ws (c := cbFw s) rfl hok
  have hm := hl.1
  have h0 : (cJw s).rs[0]? = some (17, fsz + 72) := rfl
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  set env := (cJw s).envAt k g st.data with henv
  set g1 := gOf σJf env with hg1d
  have hg1 : ∀ i < 141, i ≠ 36 → g1 i = g i := fun i _ h36 => sv_eval_of (fun q hq he => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact h36 he.symm) _
  have hj143 := PJw.job hA.p
  have h84 : g 84 ≠ 0 := PJw.cap hA.p
  have hP1 := claim_leaf h hS hs hA hm (.inr hws) hg1 rfl
  have hnwJ : ∀ x ∈ jobsW g1, NoWrap x.1 x.2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB0, _⟩ := hP1
    exact fun x hx => hB0.nw x (List.mem_append_left _ (List.mem_append_left _ hx))
  have hP2 : PSideG rt S σ0 m0 a s (fun r => jobsRun a r s (j + 1)) claimsW jobsW noObs (JeF a s j) g1 st1.data :=
    PSideG.script (fun _ _ _ h => h) (fun r _ _ _ _ _ _ _ hq => by
      obtain ⟨h83, hnw82⟩ := JdF.jobs hnwJ hq
      rw [hg1 83 (by decide) (by decide)] at h83
      rw [hg1 82 (by decide) (by decide)] at hnw82
      have hlast := jEnd_eval (env := env) hj143 h83 hq.2.1 hnw82
      rw [hend] at hlast
      exact ⟨by have := of_decide_eq_true hlast.symm; omega, hq.2.2.1⟩) hP1
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP2
  obtain ⟨hrt1, hk01, _, _, _, _, _, _, _, _, _, _, _, _, L1, _, _, _, hB1, _⟩ := id hPI
  have e82 : g1 82 = g 82 := hg1 82 (by decide) (by decide)
  have e84 : g1 84 = g 84 := hg1 84 (by decide) (by decide)
  have hjw : jobsW g1 = [(g 82, 16 * (g 84).toNat)] := by simp only [jobsW, e82, e84, h84, ↓reduceIte]
  have hcw : claimsW g1 = claimsW g := claimsW_ghosts (hg1 34 (by decide) (by decide)) (hg1 35 (by decide) (by decide))
  have hrdi : reg st1.data .rdi = g 82 :=
    (hm.regs .rdi (.var 82) (leafOk_call_arg hok (c := cbFw s) (by simp [cbFw]))).trans rfl
  have hpre : FreePre rt Sr σ (16 * (g 84).toNat) st1.data ∧ st1.data.df = false := by
    refine ⟨⟨callee_rtPreW h hSr hrsp1 (hA.kept.trans hk1) hrt1, .inr ?_⟩, hdf1⟩
    rw [hrdi]
    obtain ⟨-, hnb, hlv⟩ := hB1.2 _
      (List.mem_append_left _ (List.mem_append_left _ (by rw [hjw]; exact List.mem_singleton_self _)))
    exact ⟨hlv, hnb.1, hnb.2.1⟩
  have he : callEntry env lf.stop = some (Kraken.Labels.label! "free") := by rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => FreePost rt Sr σ (16 * (g 84).toNat) m m' ∧ m'.df = false)
    (fun m hm => (hfree σ _ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InBlk (jobsW g1) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PDec rt S σ0 m0 a (s + 1)) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq2
  obtain ⟨G, hpost, hGj, hkl⟩ : ∃ G : BitVec 64 → Prop, RtPost rt Sr σ σ' G st1.data st2.data ∧
      (∀ q, G q → InBlk (jobsW g1) q) ∧ ∀ x ∈ σ.live, x ∉ jobsW g1 → x ∈ σ'.live := by
    rcases hpost with ⟨-, hp, hlv⟩ | ⟨-, hp, hlv⟩
    · exact ⟨_, hp, fun _ h => h.elim, fun x hx _ => by rw [hlv]; exact hx⟩
    · rw [hrdi] at hp hlv
      refine ⟨_, hp, fun q hq => inBlk_of_inRegions hnwJ ⟨_, by rw [hjw]; exact List.mem_singleton_self _, hq⟩,
        fun x hx hxW => ?_⟩
      rw [hlv]
      exact (List.mem_erase_of_ne fun he => hxW (by rw [he, hjw]; exact List.mem_singleton_self _)).mpr hx
  -- the claims' block apart from the jobs'
  have hBC : Blocks (widen a σ0) m0 σ st1.data (claimsW g ++ (jobsW g1 ++ L1)) := hB1.perm
    (List.perm_iff_count.mpr fun _ => by rw [← hcw]; simp only [List.count_append]; omega)
  have hBJ : Blocks (widen a σ0) m0 σ st1.data (jobsW g1 ++ (claimsW g1 ++ L1)) := by
    rw [← List.append_assoc]; exact hB1
  have hcall := rt_call_eff_mixW (B := cS s) (g' := (cbFw s).ghosts (cJw s) lf.S env st2.data)
    (p := 7) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (jobsW g1)) (clim := []) (fun q hq => .inr (hGj q hq))
    (fun q hq => (blk_byte hB1 hq.left.left).1)
    (fun r b' n hr t ht hc => by
      obtain ⟨-, -, hlo, hhi⟩ := cJw_bytes h hS hA hrt1 hBC hr t ht
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · obtain ⟨hm0, hno⟩ := hlo h7
        exact not_srcW hm0 (fun ho => hno (.inl ho)) (fun hp => hno (.inr hp)) (blk_byte hB1 hc.left.left).1
      · exact hBJ.not_left (by rw [hcw]; exact (hhi h7).left) hc)
    (fun r b' n hr t ht => let x := cJw_bytes h hS hA hrt1 hBC hr t ht; ⟨x.1, x.2.1⟩)
  have hg' : (cbFw s).ghosts (cJw s) lf.S env st2.data = g1 := funext fun i => by
    show gC (sigmaOf (cJw s) (cbFw s).B lf.S (exOf (cbFw s).res (cbFw s).resM)) (cbFw s).res (cbFw s).resM _ _ i = _
    rw [hσ]
    rfl
  rw [hg'] at hcall ⊢
  have hB : (cbFw s).B = cS s := rfl
  refine ⟨hcall, fun q hq => by simp [cbFw] at hq, ?_⟩
  rw [hB]
  refine ⟨fresh2_none (show (cS s).rs.length ≤ 7 by rw [cS_rs]; decide), ?_, ?_, ?_⟩
  · intro q hq
    rw [cS_aliases] at hq
    cases hq
  · intro q hq
    rw [cS_bounds] at hq
    exact alignD_ok h hS (region0 (cS_rs0 s) ((hg1 17 (by decide) (by decide)).trans (base17 hA))) q hq
  -- the side's facts: the jobs' block freed
  have hnd : (noW g1 ++ claimsW g1).Nodup := by
    unfold noW claimsW; split <;> simp
  refine pdec_jobs_done hs (PSideG.call h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost (X := jobsW g1) (W' := noW)
    (C' := claimsW) (fun x hx => List.mem_append_left _ hx) (fun q hq => .inr (hGj q hq)) (fun q hq _ => hGj q hq)
    hkl hnd (fun x hx => .inl ⟨List.mem_append_right _ (by simpa [noW] using hx), fun hxJ => ?_⟩)
    (fun _ _ _ _ _ => rfl) (fun cs L hB hK hC => ?_) (fun r cs L _ hB hK hq => ?_))
  · have hx' : x ∈ claimsW g1 := by simpa [noW] using hx
    have hap := (List.pairwise_append.1 hB1.1).1
    have := (List.pairwise_append.1 hap).2.2 x hxJ x hx'
    have hpos := (hB1.2 x (List.mem_append_left _ (List.mem_append_right _ hx'))).1
    unfold Apart at this
    omega
  · have hBj : Blocks (widen a σ0) m0 σ st1.data (jobsW g1 ++ (claimsW g1 ++ L)) := by
      rw [← List.append_assoc]; exact hB
    exact ClaimsInP.keep hBj.right.nw (fun q hq => hK q (by rw [List.append_assoc]; exact hq.right)
      (hBj.not_left hq)) (fun _ h => List.mem_append_right _ h) hC
  · have hBj : Blocks (widen a σ0) m0 σ st1.data (jobsW g1 ++ (claimsW g1 ++ L)) := by
      rw [← List.append_assoc]; exact hB
    exact ⟨hq.1, hq.2.keep hBj.right.right.nw fun q hql => hK q hql.right (hBj.not_left hql.right)⟩

/-- **`cJw s`'s walk**: the claim written, the next job (`cJb s`, `PJb s (j + 1)`), or after the last, `free` of the
jobs' buffer and the side's end (`cS s`, `PDec (s + 1)`). With a job the jobs' buffer is allocated: the leaf that
skips `free` is not reached. -/
theorem cJw_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hfree : FreeSpec rt Sr) {s j : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJw s) (PJw rt S σ0 m0 a s j) g st) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s (j + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) st := by
  have hS : fsz ≤ S := by omega
  have h84 := PJw.cap hA.p
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsB (cJw s).i (cJw s).S = some
      [⟨[(.cmp .eq .W64 (.var 84) (.lit 0), true), (jEnd, true)], S0, .at 5314⟩,
       ⟨[(.cmp .eq .W64 (.var 84) (.lit 0), false), (jEnd, true)], S1, .call "free" 5314⟩,
       ⟨[(jEnd, false)], S2, .at 5257⟩] →
      cJwChk s S0 S1 S2 = true → Eventually (step1 Host.exe) (fun st =>
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s (j + 1)) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) st :=
    fun hw hc => by
      simp only [cJwChk, Bool.and_eq_true] at hc
      obtain ⟨⟨-, cF⟩, cN⟩ := hc
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial, trivial⟩
        ⟨fun _ ⟨_, hc', _⟩ => absurd (cond_true hc'.1) h84,
         fun st1 hl => (cJw_free h hSr hfree hs hA (leafOk_callTo_conds.trans cF) hl rfl hl.2.1.2.1).mono
          fun _ h => .inr h,
         fun _ ⟨hm, hc', hpc⟩ => .done _ (.inl ⟨_, cJw_next h hS hs hA cN hm hpc hc'.1⟩), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cJw0 w_cJw0_ok
  · exact go w_cJw1 w_cJw1_ok
  · exact go w_cJw2 w_cJw2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
