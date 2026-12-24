module

public import ProverAsm.Bus.X64.Balance.Decompose.KFree
public import ProverAsm.Bus.X64.Balance.Decompose.BkEdge
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Stops

/-!
# `prove_balance`'s blocks loop: its head's walk, into the jobs loop

At the blocks loop's head (`cH s`) after block `b`, the walk (`cH_walk`) reaches: the side's end with no jobs and none
allocated (`cS_done`) or with the jobs' buffer freed (`cS_free`); the next
block (`cBk_next`); or, at the blocks' end with jobs, the jobs loop's first job (`cJb_first`). Its panic (the next index
past `owners[s]`) is never reached: `owners[s]` has one entry per block, so past the last block the blocks' end test
holds (`cH_next_ok`).

`PJb s j`, at job `j` of the jobs loop (`cJb s`): the transcript after the sides loop's first `s` passes and the
first `j` jobs (`jobsRun`), the claims the side started with and those jobs' (`jobClaims`); side `s`'s forms and
its jobs (`sideJobs`) in memory, job `j` at ghost 143; the jobs' block written (`jobsW`) and the claims' block
(`claimsW`). Region 7 is the job's 16 bytes, read-only and born. `cJb_first` reaches `PJb s 0` from the blocks
loop's head at its last block.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverAsm.Contract.Bus LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.LeafProveBalance
open ProverAsm.Statement.Transcript

@[expose] public section

/-- **Side `s`'s jobs** after its blocks, on the claims `cs0` it starts from. -/
def sideJobs (a : BalanceArgs) (r : List E × E × List E) (s : Nat) (cs0 : List ColumnClaim) : List (Nat × Nat) :=
  (blocksRun a r s cs0 (sideBlks a s).length).2

/-- **The claims the jobs `js` add**: each job's column at `ζ`'s first `κ`, its multilinear there. -/
def jobClaims (cols : Array (Array K)) (zeta : List E) (js : List (Nat × Nat)) : List ColumnClaim :=
  js.map fun x => ⟨x.1, zeta.take x.2, mleK (cols.getD x.1 #[]) (zeta.take x.2)⟩

/-- The sponge after sending the values of the jobs `js`, from `sp`. -/
def jobsSponge (cols : Array (Array K)) (zeta : List E) : List (Nat × Nat) → Sponge → Sponge
  | [], sp => sp
  | x :: js, sp => jobsSponge cols zeta js (observed sp (mleK (cols.getD x.1 #[]) (zeta.take x.2)))

/-- **`evalJobs` sends each job's value and appends its claim.** -/
theorem evalJobs_run (cols : Array (Array K)) (zeta : List E) :
    ∀ (js : List (Nat × Nat)) (cs : List ColumnClaim) (sp : Sponge),
      transcriptRun (evalJobs cols zeta js cs) sp = some (cs ++ jobClaims cols zeta js, jobsSponge cols zeta js sp,
        ((jobClaims cols zeta js).map (·.value)).flatMap E.toBytes)
  | [], cs, sp => by simp [evalJobs, jobClaims, jobsSponge, transcriptRun]
  | x :: js, cs, sp => by
    rw [evalJobs, transcriptRun_bind]
    show (transcriptRun (Script.send _ (.ret ())) sp).bind _ = _
    simp only [transcriptRun, Option.map_some, Option.bind_some]
    rw [evalJobs_run cols zeta js]
    simp [jobClaims, jobsSponge]

theorem jobClaims_append (cols : Array (Array K)) (zeta : List E) (js ks : List (Nat × Nat)) :
    jobClaims cols zeta (js ++ ks) = jobClaims cols zeta js ++ jobClaims cols zeta ks := by
  simp [jobClaims]

theorem jobsSponge_append (cols : Array (Array K)) (zeta : List E) :
    ∀ (js ks : List (Nat × Nat)) (sp : Sponge),
      jobsSponge cols zeta (js ++ ks) sp = jobsSponge cols zeta ks (jobsSponge cols zeta js sp)
  | [], _, _ => rfl
  | _ :: js, ks, _ => jobsSponge_append cols zeta js ks _

/-- **The sides loop's first `s` passes' value**: the sides' forms and the claims, which no transcript changes. -/
def sidesVal (a : BalanceArgs) (r : List E × E × List E) : Nat → List (Array BusForm) × List ColumnClaim
  | 0 => ([], [])
  | s + 1 => ((sidesVal a r s).1 ++ [(blocksRun a r s (sidesVal a r s).2 (sideBlks a s).length).1],
      (sidesVal a r s).2 ++ jobClaims a.colsA r.2.2 (sideJobs a r s (sidesVal a r s).2))

/-- **The sides loop's first `s` passes** leave `sidesVal` from any sponge. -/
theorem sidesRun_val (a : BalanceArgs) (r : List E × E × List E) :
    ∀ (s : Nat) (sp : Sponge), ∃ sp' bs, transcriptRun (sidesRun a r s) sp = some (sidesVal a r s, sp', bs)
  | 0, sp => ⟨sp, [], rfl⟩
  | s + 1, sp => by
    obtain ⟨sp0, bs0, hs⟩ := sidesRun_val a r s sp
    rw [sidesRun, transcriptRun_bind, hs, Option.bind_some, sideProve_eq]
    simp only [transcriptRun_bind, evalJobs_run, Option.bind_some, transcriptRun, Option.map_some]
    exact ⟨_, _, rfl⟩

/-- **The sides loop's first `s` passes and side `s`'s first `j` jobs.** -/
def jobsRun (a : BalanceArgs) (r : List E × E × List E) (s j : Nat) :
    Script (List (Array BusForm) × List ColumnClaim) :=
  (sidesRun a r s).bind fun st =>
    (evalJobs a.colsA r.2.2 ((sideJobs a r s st.2).take j) st.2).bind fun c => .ret (st.1, c)

/-- No job done: the sides loop's passes. -/
theorem jobsRun_zero {a : BalanceArgs} {r : List E × E × List E} {s : Nat} {sp sp' : Sponge}
    {fs : List (Array BusForm)} {cs : List ColumnClaim} {bs : List UInt8}
    (hr : transcriptRun (sidesRun a r s) sp = some ((fs, cs), sp', bs)) :
    transcriptRun (jobsRun a r s 0) sp = some ((fs, cs), sp', bs) := by
  rw [jobsRun, transcriptRun_bind, hr, Option.bind_some, List.take_zero]
  show Option.map _ (some ((fs, cs), sp', [])) = _
  rw [Option.map_some, List.append_nil]

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs)

/-- **The jobs loop's facts at job `j` of side `s`, the side started from the claims `cs0`**: the claims those and
the first `j` jobs'; side `s`'s forms in a block of `L`, its jobs at ghosts 82 to 84, job `j` one of them at ghost
143; `cs0` the claims the sides loop's first `s` passes leave (`sidesVal`). -/
def JbF (s j : Nat) (cs0 : List ColumnClaim) (r : List E × E × List E) (cs : List ColumnClaim)
    (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  cs = cs0 ++ jobClaims a.colsA r.2.2 ((sideJobs a r s cs0).take j) ∧ j < (sideJobs a r s cs0).length ∧
    FormsIn d.dmem L (g (78 + s)) (blocksRun a r s cs0 (sideBlks a s).length).1 ∧
    JobsAt d.dmem g (sideJobs a r s cs0) ∧ g 143 = off (g 82) (16 * j) ∧ r.2.2.length = (sideLay a s).mu ∧
    cs0 = (sidesVal a r s).2

/-- **The jobs loop's facts at job `j` of side `s`.** -/
def JbFacts (s j : Nat) (r : List E × E × List E) (cs : List ColumnClaim) (L : List (BitVec 64 × Nat))
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ cs0, JbF a s j cs0 r cs L g d

omit [Kraken.Labels] in
/-- `JbF` on ghosts that agree at 82 to 84, 143 and `78 + s`, in a memory with the same bytes. -/
theorem JbF.keep {a : BalanceArgs} {s j : Nat} {cs0 : List ColumnClaim} {r : List E × E × List E}
    {cs : List ColumnClaim} {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ i, i ∈ [82, 83, 84, 143, 78 + s] → g' i = g i) (hd : d'.dmem = d.dmem) (h : JbF a s j cs0 r cs L g d) :
    JbF a s j cs0 r cs L g' d' := by
  unfold JbF JobsAt at *
  rw [hd, hg 82 (by simp), hg 83 (by simp), hg 84 (by simp), hg 143 (by simp), hg (78 + s) (by simp)]
  exact h

/-- **At job `j` of side `s`** (`cJb s`). -/
def PJb (s j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  PSideG rt S σ0 m0 a s (fun r => jobsRun a r s j) claimsW jobsW noObs (JbFacts a s j)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {a : BalanceArgs}

/-- **A side's facts under another script and other facts of its own**, the new script's run the old's, the new facts
from the old and the old script's run. -/
theorem PSideG.script {s : Nat} {R R' : List E × E × List E → Script (List (Array BusForm) × List ColumnClaim)}
    {C W : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {O : TrMod}
    {Q Q' : List E × E × List E → List ColumnClaim → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData →
      Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hR : ∀ r sp x, transcriptRun (R r) sp = some x → transcriptRun (R' r) sp = some x)
    (hQ : ∀ r sp fs cs sp' bs L, transcriptRun (R r) sp = some ((fs, cs), sp', bs) → Q r cs L g d → Q' r cs L g d)
    (h : PSideG rt S σ0 m0 a s R C W O Q g d) :
    PSideG rt S σ0 m0 a s R' C W O Q' g d := by
  obtain ⟨h1, h2, h3, σ, hrt, h4, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, h8, h9, hW, h10,
    h11, h12, h13, hq⟩ := h
  exact ⟨h1, h2, h3, σ, hrt, h4, w, beta, zeta, sp, bytes, h5, h6, h7, fs, cs, sp', bytes', L, hR _ _ _ h8, h9, hW,
    h10, h11, h12, h13, hQ _ _ _ _ _ _ _ h8 hq⟩

end

theorem cJb_rs (s : Nat) : (cJb s).rs = c0.rs ++ [(143, 16)] := rfl
theorem cJb_aliases (s : Nat) : (cJb s).aliases = [] := rfl
theorem cJb_bounds (s : Nat) : (cJb s).bounds = alignD := rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The blocks' end test of `cH s`'s walk: the next block's address the side's blocks' end. -/
abbrev hEnd (s : Nat) : SBool :=
  .cmp .eq .W64 (addS (.lit 40) (.var 85))
    (addS (Balance.sv s 57) (mulS (addS (Balance.sv s 58) (mulS (Balance.sv s 58) (.lit 4))) (.lit 8)))

/-- **The blocks' end**, from `cH s`'s test: `b + 1` the blocks' count. -/
theorem hEnd_done (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st)
    (hend : (hEnd s).eval ((cH s).envAt k g st.data) = true) : b + 1 = (sideBlks a s).length := by
  have hv : ((cH s).envAt k g st.data).vars = g := rfl
  have hend' := cond_true hend
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Balance.sv, hv] at hend'
  exact blocks_done h hs hA.p hend'

/-- **The jobs loop's first job**: from `cH s` at the blocks' end with jobs (ghost 83 nonzero) to `cJb s`, ghost 143
the jobs' buffer, region 7 the first job; `PH s b` to `PJb s 0`. -/
theorem cJb_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) {Sy : SState}
    (hm : Match ((cH s).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cJb s).i))
    (hok : cHJChk s Sy = true)
    (h83 : (SBool.cmp .eq .W64 (.var 83) (.lit 0)).eval ((cH s).envAt k g st.data) = false)
    (hend : (hEnd s).eval ((cH s).envAt k g st.data) = true) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s 0)
      (gOf σJ0 ((cH s).envAt k g st.data)) st' := by
  simp only [cHJChk, Bool.and_eq_true] at hok
  obtain ⟨he, hcv⟩ := hok
  have hw : writesWithin Sy limO = true := by
    simp only [edgeOk2, Bool.and_eq_true] at he
    exact he.1.1.2
  set g' := gOf σJ0 ((cH s).envAt k g st.data) with hg'
  have gne : ∀ j, j ≠ 143 → g' j = g j := fun j hj =>
    sv_eval_of (fun q hq he => by simp only [σJ0, List.mem_singleton] at hq; subst hq; exact hj he.symm) _
  have g143 : g' 143 = g 82 := rfl
  have h83' : g 83 ≠ 0 := cond_ne h83
  have hP := hA.p
  have hlen := hEnd_done h hs hA hend
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hP' : PJb rt S σ0 m0 a s 0 g' st'.data := by
    refine PSideG.script (fun r sp x hr => by obtain ⟨⟨fs, cs⟩, sp', bs⟩ := x; exact jobsRun_zero hr) ?_
      (psideO_leaf h hS (by omega) hA (region0 (cH_rs0 s) (base17 hA)) hP hm hw (fun j hj => gne j (by omega))
        (jobsW_ghosts (gne 82 (by decide)) (gne 84 (by decide))) fun _ _ _ _ _ hB hLk hq =>
          blkFacts_keep hs (fun j hj => gne j (by omega)) hB.nw hLk hq)
    intro r sp fs cs sp' bs L hr hq
    obtain ⟨-, -, -, hmu, -, -, -, hF, hJ, -⟩ := hq
    dsimp only at hF hJ
    have hcs : cs = (sidesVal a r s).2 := by
      obtain ⟨sp0, bs0, hs'⟩ := sidesRun_val a r s sp
      rw [hs'] at hr
      exact (congrArg (fun x : (List (Array BusForm) × List ColumnClaim) × Sponge × List UInt8 => x.1.2)
        (Option.some.inj hr)).symm
    unfold JbFacts JbF sideJobs
    rw [← hlen]
    refine ⟨cs, by rw [List.take_zero]; simp [jobClaims], ?_, hF, hJ,
      by rw [g143, gne 82 (by decide)]; simp [off], hmu, hcs⟩
    have := hJ.1
    have : (g' 83).toNat ≠ 0 := fun he => h83' ((gne 83 (by decide)).symm.trans (BitVec.eq_of_toNat_eq he))
    omega
  -- region 7, the first job: 16 bytes of the jobs' block
  obtain ⟨-, σ1, r0, cs0, L0, hB0, -, -, hq0⟩ := PSide.parts hP
  have hJ : JobsAt st.data.dmem g (blocksRun a r0 s cs0 (b + 1)).2 := hq0.2.2.2.2.2.2.2.2.1
  have hpos : 0 < (blocksRun a r0 s cs0 (b + 1)).2.length := by
    have := hJ.1
    have : (g 83).toNat ≠ 0 := fun he => h83' (BitVec.eq_of_toNat_eq he)
    omega
  have hR := heap_region (pool := pool) (wp := wp) (T := T) (sc := sc) h hS hB0 (jobs_blk hJ hpos) (o := 0)
    (m := 16) (by have := hJ.2.1; omega) (by decide)
  have e0 : off (g 82) 0 = g 82 := by simp [off]
  rw [e0] at hR
  have hF : Fresh2 m0 st'.data (Out σ0 S pool wp T sc a m0) (cJb s) g' 7 :=
    fresh_ro (B := cJb s) (n := 8) rfl
      (fun r h2 hr => by
        show r ∈ c0.ro ++ [7]
        rcases Nat.lt_or_ge r 7 with h7 | h7
        · exact List.mem_append_left _ (c0_ro_got r h7 h2)
        · obtain rfl : r = 7 := by omega
          exact List.mem_append_right _ (List.mem_singleton_self _))
      (by rw [Cut.regions_get]; rfl) (by rw [Cut.regions_get]; rfl)
      ((gne 17 (by decide)).trans (base17 hA)) ((gne 5 (by decide)).trans (hA.fixed.regs .rdi))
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
        rw [g143]
        exact ⟨fun i hi => hk _ (hR.1 i hi), hR.2.1, hR.2.2.1, hR.2.2.2.1,
          fun hn => absurd (show 7 ∈ (cJb s).born from List.mem_singleton_self 7) hn,
          fun _ => hR.2.2.2.2.2 rfl⟩
  refine hA.next (σ := σJ0) (p := 7) (lim := limO) hm hpc he hF (fun q hq => by rw [cJb_aliases] at hq; cases hq)
    (fun q hq => ?_) (fun x hx => ?_) hP'
  · rw [cJb_bounds] at hq
    exact alignD_ok h hS (region0 (c := cJb s) rfl ((gne 17 (by decide)).trans (base17 hA))) q hq
  · rcases hx with hx | hx
    · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)
    · exact .inr hx

/-- **`cH s`'s panic is never reached**: past the last block the blocks' end test holds, as `owners[s]` has one entry
per block. -/
theorem cH_next_ok (h : BalancePre rt S σ0 T pool wp cell sc a m0) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st)
    (hc : (SBool.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89)).eval ((cH s).envAt k g st.data) = true)
    (he : (hEnd s).eval ((cH s).envAt k g st.data) = false) : False := by
  have hv : ((cH s).envAt k g st.data).vars = g := rfl
  have h1 := cond_true hc
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv] at h1
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, sp, bytes, -, -, -, fs, cs, -, -, L, -, -, -, -, -, -, -, hbf⟩ := hA.p
  obtain ⟨-, h81, -, -, h89, hbo, -⟩ := hbf
  have hlt : (sideOwners a s).length < 2 ^ 64 := h89 ▸ (g 89).isLt
  have hn : (g 81 + BitVec.ofNat 64 1).toNat = b + 1 := by
    rw [BitVec.toNat_add, h81, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide)]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hbo) hlt)
  have hlen : b + 1 = (sideBlks a s).length := by
    rw [← sideOwners_len a hs, ← hn, h1, h89]
  have hx := blocks_end h hs hA.p hlen
  exact cond_ne he (by simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Balance.sv, hv]; exact hx)

/-- **`cH s`'s walk**: the side's end (`cS s`, `PDec (s + 1)`: no
jobs, the jobs' buffer freed if any), the next block (`cBk s`, `PBk s (b + 1)`) or the jobs loop's first job
(`cJb s`, `PJb s 0`). -/
theorem cH_walk (hp : Placed code k) (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hfree : FreeSpec rt Sr) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a s b) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) ∨
      (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s (b + 1)) g st) ∨
      ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s 0) g st) st := by
  have hS : fsz ≤ S := by omega
  have go : ∀ {S0 S1 S2 S3 S4 : SState}, run code jumpTargets cutsB (cH s).i (cH s).S = some
      [⟨[(.cmp .eq .W64 (.var 84) (.lit 0), true), (.cmp .eq .W64 (.var 83) (.lit 0), true), (hEnd s, true)], S0,
          .at 5314⟩,
       ⟨[(.cmp .eq .W64 (.var 84) (.lit 0), false), (.cmp .eq .W64 (.var 83) (.lit 0), true), (hEnd s, true)], S1,
          .call "free" 5314⟩,
       ⟨[(.cmp .eq .W64 (.var 83) (.lit 0), false), (hEnd s, true)], S2, .at 5257⟩,
       ⟨[(.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89), true), (hEnd s, false)], S3, .at 5380⟩,
       ⟨[(.cmp .eq .W64 (addS (.var 81) (.lit 1)) (.var 89), false), (hEnd s, false)], S4, .at 4882⟩] →
      cHSChk s S0 = true → cHFChk s S1 = true → cHJChk s S2 = true → cHNChk s S4 = true →
      Eventually (step1 Host.exe) (fun st => AtStop st ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cS s) (PDec rt S σ0 m0 a (s + 1)) g st) ∨
        (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cBk s) (PBk rt S σ0 m0 a s (b + 1)) g st) ∨
        ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) (cJb s) (PJb rt S σ0 m0 a s 0) g st) st :=
    fun hw cS0 cF cJ cN => by
      simp only [cHFChk, Bool.and_eq_true] at cF
      simp only [cHNChk, Bool.and_eq_true] at cN
      obtain ⟨cN1, cN2⟩ := cN
      exact At2.walk hp hA hw ⟨trivial, rfl, trivial, trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨_, cS_done h hS hs hA hm hpc cS0 hc.2.1 hc.1 hc.2.2.1⟩)),
         fun st1 hl => (cS_free h hSr hfree hs hA (leafOk_callTo_conds.trans cF.1) hl rfl cF.2
          (hEnd_done h hs hA hl.2.1.2.2.1) (cond_true hl.2.1.2.1) (cond_ne hl.2.1.1)).mono
            fun _ h => .inr (.inl h),
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr ⟨_, cJb_first h hS hs hA hm hpc cJ hc.1 hc.2.1⟩))),
         fun _ ⟨_, hc, _⟩ => (cH_next_ok h hs hA hc.1 hc.2.1).elim,
         fun _ ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (cBk_of h hs (cBk_next h hS hs hA hm hpc cN1 cN2 hc.1
          hc.2.1))))), trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cH0 w_cH0_S w_cH0_F w_cH0_J w_cH0_N
  · exact go w_cH1 w_cH1_S w_cH1_F w_cH1_J w_cH1_N
  · exact go w_cH2 w_cH2_S w_cH2_F w_cH2_J w_cH2_N

end

end

end ProverAsm.Bus.X64.Balance.Decompose
