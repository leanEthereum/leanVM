module

public import ProverAsm.Bus.X64.Balance.Decompose.KPoint
import ProverAsm.Bus.X64.Balance.Forms.Step

/-!
# `prove_balance`'s coordinates loop: a new job

At the jobs' scan's end (no job the coordinate's) with room in the jobs' buffer (length below capacity), the walk
goes to `cN s` (`PN s b i`): region 8 the slot past the last job, 16 bytes of the jobs' block (`cN_edge`).

`cN s`'s one leaf (`cN_walk`) writes the job (the column, `κ`) to the slot and the jobs' length one more to the frame,
to the loop's step (`cKs_new`): the coordinate's job added (`kJobs_new`). The slot's bytes are the jobs' block's, so
the heap part's, and the side's facts hold across the leaf (`psideW_leaf`).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **A new job** (`cN s`): no claim and no job the coordinate's, room for one more job. -/
def PN (s b i : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSide rt S σ0 m0 a s jobsW fun r cs L g d =>
    CFacts m0 a s b i r cs L g d ∧ NoClaim cs (kCol a s b i) (kPt a r s b) cs.length ∧
      (kCol a s b i, (blkOf a s b).kappa) ∉ kJobs a r s cs b i ∧ (g 83).toNat < (g 84).toNat

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **The jobs' block**, at a nonzero capacity: a block the runtime handed out, below `2⁶³` bytes. -/
theorem PSide.jobs_new {s : Nat}
    {Q : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : PSide rt S σ0 m0 a s jobsW Q g d) (h0 : g 84 ≠ 0) :
    16 * (g 84).toNat < 2 ^ 63 ∧ ∃ σ1, NewBlk (widen a σ0) m0 σ1 d (g 82) (16 * (g 84).toNat) := by
  obtain ⟨-, -, -, σ, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, L, -, -, -, hB, -⟩ := hP
  have hx : (g 82, 16 * (g 84).toNat) ∈ jobsW g ++ claimsW g ++ L :=
    List.mem_append_left _ (List.mem_append_left _ (by simp only [jobsW, h0, ↓reduceIte, List.mem_singleton]))
  exact ⟨(hrt.2.1.1.2.2 _ (hB.2 _ hx).2.2).2.2.2.1, σ, (hB.2 _ hx).2.1⟩

omit [Kraken.Labels] in
/-- No claim among all of them: the column not known at the point. -/
theorem known_false {cs : List ColumnClaim} {v : Nat} {pt : List E} (h : NoClaim cs v pt cs.length) :
    knownClaim cs v pt = false := by
  rw [NoClaim, List.take_length] at h
  exact List.any_eq_false.mpr fun c hc hm => h c hc (by simpa using hm)

omit [Kraken.Labels] in
/-- **A coordinate that adds a job**: its column not known at the point and not yet a job. -/
theorem kJobs_new {r : List E × E × List E} {s : Nat} {cs : List ColumnClaim} {b i : Nat}
    (hi : i < (blkOf a s b).coords.length) (hsome : (colOf ((blkOf a s b).coords.getD i .index)).isSome)
    (hk : knownClaim cs (kCol a s b i) (kPt a r s b) = false)
    (hj : (kCol a s b i, (blkOf a s b).kappa) ∉ kJobs a r s cs b i) :
    kJobs a r s cs b (i + 1) = kJobs a r s cs b i ++ [(kCol a s b i, (blkOf a s b).kappa)] := by
  rw [kJobs_succ hi]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hv
  have hk' : kCol a s b i = v := by
    rw [kCol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hv]
    rfl
  rw [hk'] at hk hj ⊢
  unfold kPt at hk
  generalize (blkOf a s b).coords[i] = c at hv ⊢
  cases c <;> simp only [colOf, Option.some.injEq, reduceCtorEq] at hv <;> subst hv <;> simp [coordJob, hk, hj]

omit [Kraken.Labels] in
/-- **`KFacts` with the jobs' `Vec` replaced**: the ghosts below 96 but the jobs' (82 to 84) kept, the forms in a
memory that agrees on `L`. -/
theorem KFacts.jobsAt {s b i j j' : Nat} (hs : s < 3) {r : List E × E × List E} {cs : List ColumnClaim}
    {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ n < 96, n ≠ 82 → n ≠ 83 → n ≠ 84 → g' n = g n) (hnw : ∀ x ∈ L, NoWrap x.1 x.2)
    (hLk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) (hJ : JobsAt d'.dmem g' (kJobs a r s cs b j'))
    (h : KFacts m0 a s b i j r cs L g d) : KFacts m0 a s b i j' r cs L g' d' := by
  have e : ∀ n, n < 82 ∨ 84 < n ∧ n < 96 → g' n = g n := fun n hn => hg n (by omega) (by omega) (by omega) (by omega)
  obtain ⟨⟨q1, q2, q3, q4, q5, q6, q7, hF, -, q10⟩, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11⟩ := h
  refine ⟨⟨q1, by rw [e 81 (by omega)]; exact q2, by rw [e 85 (by omega), e (57 + 7 * s) (by omega)]; exact q3, q4,
    by rw [e 89 (by omega)]; exact q5, q6, fun d' hd i hi => by rw [e 88 (by omega)]; exact q7 d' hd i hi,
    by rw [e (78 + s) (by omega)]; exact hF.keep hnw hLk, hJ, by rw [e 88 (by omega)]; exact q10⟩, k2, k3, k4,
    by rw [e 92 (by omega)]; exact k5, by rw [e 93 (by omega)]; exact k6, by rw [e 91 (by omega)]; exact k7,
    by rw [e 91 (by omega)]; exact k8, by rw [e 91 (by omega)]; exact k9,
    by rw [e 94 (by omega), e 91 (by omega)]; exact k10,
    by rw [e 95 (by omega), e 91 (by omega), e 92 (by omega)]; exact k11⟩

omit [Kraken.Labels] in
/-- At the jobs' scan's end (no bytes left): the scan's index the jobs' count. -/
theorem jobs_end {n j : Nat} (hj : j ≤ n) (hn : 16 * n < 2 ^ 64) {x : BitVec 64}
    (hx : x = BitVec.ofNat 64 (16 * (n - j))) (h0 : x = 0) : j = n := by
  have := congrArg BitVec.toNat (hx.symm.trans h0)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  simp at this
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **A new job's slot**: from the jobs' scan's head at its end (ghost 122 zero), the jobs' length (83) not their
capacity (84), to `cN s`; `PJh s b i j` to `PN s b i`. Region 8, the slot past the last job, is a part of the jobs'
block: writable and born. -/
theorem cN_edge (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i j : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJh s) (PJh rt S σ0 m0 a s b i j) g st)
    {Sy : SState} (hm : Match ((cJh s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cN s).i))
    (hok : quietChk [] (cJh s) (cN s) 8 Sy = true) (h122 : g 122 = 0) (h84 : g 83 ≠ g 84) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a s b i) g st' := by
  have hg : gOf [] ((cJh s).envAt k g st.data) = g := gOf_nil
  have hlt84 : ∀ {n : Nat}, (g 83).toNat = n → n ≤ (g 84).toNat → n < (g 84).toNat := fun h83 hle =>
    Nat.lt_of_le_of_ne hle fun he => h84 (BitVec.eq_of_toNat_eq (h83.trans he))
  obtain ⟨-, σ, r0, cs0, L0, -, -, -, hq0⟩ := PSide.parts hA.p
  obtain ⟨hc, -, hj, h122', h123, -⟩ := hq0
  have hJ : JobsAt _ g (kJobs a r0 s cs0 b i) := hc.1.1.2.2.2.2.2.2.2.2.1
  have hcap := hlt84 hJ.1 hJ.2.1
  have h0 : g 84 ≠ 0 := fun he => by rw [he] at hcap; exact absurd hcap (by simp)
  obtain ⟨h63, σ1, hnb⟩ := PSide.jobs_new hA.p h0
  have hjn := jobs_end hj (by have := hJ.2.1; omega) h122' h122
  rw [← hg]
  refine kq_nextW h hS hA (ext := [(140, 16)]) rfl rfl hm hpc hok (fun r _ => by rw [hg]) (by rw [hg]; exact bCut_nib hA)
    (fun q hq => ?_) (σ1 := σ1) ?_ (by decide) fun hdm => ?_
  · simp only [List.mem_singleton] at hq
    subst hq
    rw [hg]
    show g 82 + BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
    rw [cut_base (n := 16) rfl, shl4 hJ.1, h123, hjn, BitVec.ofInt_ofNat, BitVec.add_zero]
  · rw [hg, h123]
    exact hnb.sub (o := 16 * j) (n' := 16) (by omega) (by decide)
  · rw [hg]
    exact PSide.quiet h hs (fun _ _ _ _ _ _ hd hq => ⟨⟨KFacts.dmem hd hq.1.1, hq.1.2⟩, hq.2⟩) hA.p hdm hm.df
      (fun _ _ => rfl) fun _ r cs L _ _ _ hq => by
        obtain ⟨hc, hn, hj, h122', -, hnot⟩ := hq
        have hJ : JobsAt _ g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
        have hjn := jobs_end hj (by have := hJ.2.1; omega) h122' h122
        refine ⟨hc, hn, ?_, by rw [hJ.1]; exact hlt84 hJ.1 hJ.2.1⟩
        rwa [hjn, List.take_length] at hnot

/-- **The new job written**: from `cN s` to the loop's step under `σNn`, the job (the column, `κ`) in its slot and
the jobs' length one more; `PN s b i` to `PKs s b i`. The slot's bytes are the jobs' block's, the heap part. -/
theorem cKs_new (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a s b i) g st) {Sy : SState}
    (hm : Match ((cN s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cKs s).i))
    (hok : cNChk s Sy = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i)
      (gOf σNn ((cN s).envAt k g st.data)) st' := by
  simp only [cNChk, Bool.and_eq_true] at hok
  obtain ⟨⟨he, hcv⟩, hwc⟩ := hok
  have hw : writesWithin Sy limN = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  set env := (cN s).envAt k g st.data with henv
  set g' := gOf σNn env with hg'
  have gne : ∀ j, j ≠ 83 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σNn, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  have g83 : g' 83 = g 83 + BitVec.ofNat 64 1 := by
    show BinOp.apply .add .W64 (g 83) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  obtain ⟨-, σ, r0, cs0, L0, hB0, -, -, hq0⟩ := PSide.parts hA.p
  have hlt0 := hq0.2.2.2
  have h84lt := (g 84).isLt
  have h0 : g 84 ≠ 0 := fun he => by rw [he] at hlt0; exact absurd hlt0 (by simp)
  have hjw : jobsW g = [(g 82, 16 * (g 84).toNat)] := by simp only [jobsW, h0, ↓reduceIte]
  have hnwJ : NoWrap (g 82) (16 * (g 84).toNat) :=
    hB0.nw _ (by rw [hjw]; exact List.mem_append_left _ (List.mem_singleton_self _))
  unfold NoWrap at hnwJ
  -- region 8, the slot past the last job
  have h8 : env.regions[8]? = some (g 123, 16) := by
    show ((cN s).regions g)[8]? = _
    rw [Cut.regions_get, show (cN s).rs[8]? = some (123, 16) from rfl, Option.map_some]
  have hb8 : env.base 8 = g 123 := Env.base_eq h8
  have h123 : g 123 = off (g 82) (16 * (g 83).toNat) := by
    have hal : (addS (.var 82) (.bin .shl .W64 (.var 83) (.lit 4))).eval env = env.base 8 + BitVec.ofInt 64 0 :=
      hA.m.aliases _ 8 0 rfl
    rw [hb8, BitVec.ofInt_ofNat, BitVec.add_zero] at hal
    rw [← hal]
    show g 82 + BinOp.apply .shl .W64 (g 83) (BitVec.ofNat 64 4) = _
    rw [shl4 rfl]
  have t123 : (g 123).toNat = (g 82).toNat + 16 * (g 83).toNat := by rw [h123]; exact toNat_off (by omega)
  have hslot : ∀ p, InLim env [(8, 0, 16)] p → InBlk (jobsW g) p := fun p hp => by
    obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := hp
    rw [List.mem_singleton] at hq
    subst hq
    rw [h8, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    simp only at h1 h2
    rw [hjw]
    exact ⟨_, List.mem_singleton_self _, show (g 82).toNat ≤ p.toNat by omega,
      show p.toNat < (g 82).toNat + 16 * (g 84).toNat by omega⟩
  have h0r := region0 (c := cN s) (k := k) (d := st.data) rfl (base17 hA)
  have hlim : ∀ p, InLim env limN p → scratchRet m0 S p ∨ InBlk (jobsW g) p := fun p hp =>
    (inLim_append.mp hp).imp (limO_stack h hS h0r) (hslot p)
  have hso := hm.sameOutside_within hA.wf hw
  -- a byte of the first `n` jobs is kept
  have hkeep : ∀ o, o + 8 ≤ 16 * (g 83).toNat → ∀ t < 8,
      st'.data.dmem.get? (off (g 82) o + BitVec.ofNat 64 t) = st.data.dmem.get? (off (g 82) o + BitVec.ofNat 64 t) :=
    fun o ho t ht => by
      have tq : (off (g 82) o + BitVec.ofNat 64 t).toNat = (g 82).toNat + o + t := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
      refine hso _ fun hp => ?_
      rcases inLim_append.mp hp with hp | hp
      · have hs' := limO_stack h hS h0r hp
        have hq : InBlk (jobsW g ++ (claimsW g ++ L0)) (off (g 82) o + BitVec.ofNat 64 t) := by
          rw [hjw]
          exact ⟨_, List.mem_append_left _ (List.mem_singleton_self _), show (g 82).toNat ≤ _ by omega, show _ < (g 82).toNat + _ by omega⟩
        exact stack_srcW h hs' (blk_byte hB0 hq).1
      · obtain ⟨q, hq, b', sz, hb', h1, -⟩ := hp
        rw [List.mem_singleton] at hq
        subst hq
        rw [h8, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        simp only at h1
        omega
  have hcov : ∀ x, InLim env ((cN s).dirty ++ limN) x ∨ Hp σ0 m0 g x →
      InLim ((cKs s).envAt k g' st'.data) (cKs s).dirty x ∨ Hp σ0 m0 g' x ∨ Out σ0 S pool wp T sc a m0 x :=
    fun x hx => by
    rcases hx with hx | hx
    · rw [limN, ← List.append_assoc] at hx
      rcases inLim_append.mp hx with hx | hx
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
      · rcases (blk_byte hB0 (hslot x hx).left).1 with (ho | hp) | hu
        · exact .inr (.inl (.inl ho))
        · exact .inr (.inr (pb_out h hS hp))
        · exact .inr (.inl (.inr hu))
    · exact .inr (.inl hx)
  refine bq_core h hS hA hm (extra := []) rfl rfl rfl hpc he (gne 17 (by decide))
    ((gne 140 (by decide)).trans (bCut_nib hA)) (fun _ hq => by cases hq)
    (fresh2_none (by rw [show (cKs s).rs = c0.rs ++ [(140, 16)] from rfl, c0_rs]; decide)) hcov ?_
  show PSide rt S σ0 m0 a s jobsW (KFacts m0 a s b i (i + 1)) g' st'.data
  refine psideW_leaf h (by omega) hA hA.p hm hw hlim (fun j hj => gne j (by omega))
    (jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))) fun _ r cs L _ hB hLk hq => ?_
  obtain ⟨hc, hncl, hnot, hlt⟩ := hq
  have hJ : JobsAt _ g (kJobs a r s cs b i) := hc.1.1.2.2.2.2.2.2.2.2.1
  refine hc.1.jobsAt hs (fun n _ _ h3 _ => gne n h3) (fun x hx => hB.nw x (List.mem_append_right _ hx)) hLk ?_
  rw [kJobs_new hc.1.2.2.1 hc.2.1 (known_false hncl) hnot]
  -- the jobs with the new one
  have hn := hJ.1
  have w0 := word_after hm hwc (w := ⟨8, 0, 8, .var 96⟩) List.mem_cons_self h8 (by decide)
    fun hf => absurd hf (by decide)
  have w8 := word_after hm hwc (w := ⟨8, 8, 8, .var 93⟩) (List.mem_cons_of_mem _ List.mem_cons_self) h8 (by decide)
    fun hf => absurd hf (by decide)
  refine ⟨?_, ?_, ⟨?_, fun j hj => ?_⟩, fun h0' => absurd ((gne 84 (by decide)).symm.trans h0') h0⟩
  · rw [g83, ← off, toNat_off (by omega), hn, List.length_append, List.length_singleton]
  · rw [gne 84 (by decide), List.length_append, List.length_singleton]
    omega
  · rw [gne 82 (by decide), List.length_append, List.length_singleton]
    unfold NoWrap
    omega
  rw [gne 82 (by decide)]
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j (kJobs a r s cs b i).length with hjn | hjn
  · rw [List.getElem_append_left hjn]
    obtain ⟨u0, u8⟩ := hJ.2.2.1.2 j hjn
    exact ⟨UsizeAt.of_eq u0 (hkeep (16 * j) (by omega)), UsizeAt.of_eq u8 (hkeep (16 * j + 8) (by omega))⟩
  · obtain rfl : j = (kJobs a r s cs b i).length := by omega
    rw [List.getElem_concat_length rfl, ← hn, ← h123]
    refine ⟨?_, ?_⟩
    · have u := usizeAt_of_bytes (d := st'.data.dmem) (a := g 123) (x := g 96) fun t ht => by
        have := w0 t ht
        rw [show (⟨8, 0, 8, .var 96⟩ : Write).off + t = t from Nat.zero_add t] at this
        exact this
      rwa [hc.2.2] at u
    · have u := usizeAt_of_bytes (d := st'.data.dmem) (a := off (g 123) 8) (x := g 93) fun t ht => by
        show st'.data.dmem.get? (g 123 + BitVec.ofNat 64 8 + BitVec.ofNat 64 t) = _
        rw [off_off]
        exact w8 t ht
      rw [hc.1.2.2.2.2.2.1, h123, off, off, off_off, ← off] at u
      exact u

/-- **`cN s`'s walk**: its one leaf, the new job written, to the loop's step (`PKs s b i`). -/
theorem cN_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b i : Nat}
    (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cN s) (PN rt S σ0 m0 a s b i) g st) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsB (cN s).i (cN s).S = some [⟨[], S0, .at 4946⟩] →
      cNChk s S0 = true → Eventually (step1 Host.exe)
        (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cKs s) (PKs rt S σ0 m0 a s b i) g st)
        st :=
    fun hw hc => At2.walk hp hA hw ⟨trivial, trivial⟩
      ⟨fun _ ⟨hm, _, hpc⟩ => .done _ ⟨_, cKs_new h hS hs hA hm hpc hc⟩, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cN0 w_cN0_ok
  · exact go w_cN1 w_cN1_ok
  · exact go w_cN2 w_cN2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
