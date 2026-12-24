module

public import ProverX64V3Clmul.Ntt.Transform.ValHoRun
public import ProverX64V3Clmul.Ntt.Transform.ValHoDrain
public import ProverX64V3Clmul.Ntt.Transform.ValPM
public import ProverX64V3Clmul.Ntt.Transform.ValHoHin

/-!
# The hand-over's end: the sink's calls against the model's run

`Call.ho_model`: the model's part of the hand-over's end. At the dispatch's entry `m` the job is ready for the
window (`Call.preS`), and `m` agrees on the sink's bytes `J` and on its heap's blocks with `e0`, a memory that is
the entry's up to `Same` (the head's `Call.DoneAt` with no block handed to the sink). The claims of a tiling, in
any order, leave `dd` up to `Same`. Then `dd` is the sink's calls on the window's blocks from the entry up to
`Same` (`sinkRun`), but for bytes `G` where `m` and `e0` differ, off `J` and off the heap's blocks in `dd`; and
the blocks are the window's (`Blocks`).

The proof runs the sink's calls from `m` against the same calls from `e0` (`sinkSeq_run_rel`, each call finding
its block's `Pre` by `callPre_of_steps`), then carries `Same` from `e0` to the entry (`runClaims_congr`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit ProverAsm.Model.Ntt

@[expose] public section

namespace Call
variable (c : Call)

/-- The window's block of task `i`: its first row. -/
abbrev blkF (i : Nat) : Nat := c.a.firstRow + i * 2 ^ c.kL

/-- The blocks the claims `π` hand the sink, in order. -/
abbrev hoBs (π : List Claim) : List Nat := (π.flatMap tasksOf).map c.blkF

end Call

section
variable {c : Call}

/-- A task below `rows / 2^k` has its block's first row below `rows`. -/
theorem mul_lt_of_lt_div' {i rows k : Nat} (hi : i < rows / 2 ^ k) : i * 2 ^ k < rows := by
  have h1 : (i + 1) * 2 ^ k ≤ rows / 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ hi
  have h2 := Nat.div_mul_le_self rows (2 ^ k)
  have h3 := Nat.two_pow_pos k
  rw [Nat.succ_mul] at h1
  omega

/-- **The hand-over's model run**: from the dispatch's entry `m`, the job ready for the window and agreeing with
`e0` (the entry's memory up to `Same`) on `J` and on the heap's blocks, the claims `π` (an order of a tiling of
the window's tasks) leaving `dd` up to `Same`: `dd` is the sink's calls on the window's blocks from the entry up
to `Same`, but for bytes `G` where `m` and `e0` differ, off `J` and off `dd`'s heap; and the blocks are the
window's. -/
theorem Call.ho_model {x : HoLinW} (hx : c.HoLinOk x) {Out : BitVec 64 → Prop} (hs : SinkSeq c.j c.J c.H Out)
    (hst : c.j.Steps) {e0 m dd : DataMem} (he0 : c.j.Same e0 c.m0.dmem)
    (hm : ∀ p, c.J p ∨ ProverAsm.Statement.Commit.X64.HeapAt c.H m p → m.get? p = e0.get? p) (hready : c.preS m)
    (hfit : ∀ i < c.a.windowRows / 2 ^ c.kL, c.j.Fits c.kL (c.blkF i) (2 ^ c.kL * c.a.numNtts) m)
    (hdvd : 2 ^ c.kL ∣ c.a.firstRow) (hrows : c.a.windowRows % 2 ^ c.kL = 0)
    (hpos : 0 < c.a.windowRows / 2 ^ c.kL) {cs π : List Claim} (ht : Tiles c.T 0 (c.a.windowRows / 2 ^ c.kL) cs)
    (hp : π.Perm cs) (hdd : c.j.Same dd (runClaims c.hoEff π m)) :
    ∃ (e : DataMem) (G : BitVec 64 → Prop),
      c.j.Same e (sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.hoBs π) c.m0.dmem) ∧
      (∀ p, G p → m.get? p ≠ e0.get? p) ∧ (∀ p, G p → ¬ c.J p ∧ ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H dd p) ∧ SameOutside e dd G ∧
      Blocks c.a.firstRow c.a.windowRows c.kL (c.hoBs π) := by
  set X : Nat → List K := fun i ↦ blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.blkF i) with hX
  have hperm := tiles_tasks_perm ht hp
  -- the claims' effects and the model's run are the sink's calls on the tasks
  have hrun : ∀ d, runClaims c.hoEff π d = callRun c.j c.blkF X (π.flatMap tasksOf) d := fun d ↦
    runClaims_claimEff _ π d
  have hsink : sinkRun c.j.eff c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.hoBs π) c.m0.dmem =
      runClaims c.hoEff π c.m0.dmem := by
    rw [hrun, sinkRun_map]
    rfl
  -- each call finds its block's `Pre`
  obtain ⟨hinv, hnd, hpre⟩ := hready
  have hcp : CallPre c.j c.blkF X (π.flatMap tasksOf) m := by
    refine callPre_of_steps hst (k := c.kL) c.blkF X _ m (nodup_blocks (hperm.nodup_iff.mpr List.nodup_range))
      hinv fun i hi ↦ ?_
    have hi' : i < c.a.windowRows / 2 ^ c.kL := List.mem_range.mp (hperm.mem_iff.mp hi)
    have hlt := mul_lt_of_lt_div' hi'
    refine ⟨Nat.dvd_add hdvd (Nat.dvd_mul_left _ _), hnd _ (Nat.le_add_right _ _) (by unfold Call.blkF; omega), ?_, hpre i hi'⟩
    have hl : (X i).length = 2 ^ c.kL * c.a.numNtts := by simp [hX, blockRows]
    rw [hl]
    exact hfit i hi'
  -- the calls from `m` against the calls from `e0`
  obtain ⟨i0, is, his⟩ : ∃ i0 is, π.flatMap tasksOf = i0 :: is := by
    match h : π.flatMap tasksOf with
    | [] =>
      have := hperm.length_eq
      rw [h, List.length_range, List.length_nil] at this
      omega
    | i0 :: is => exact ⟨i0, is, rfl⟩
  rw [his] at hcp hrun
  obtain ⟨G, hGG, hGJ, d, hd, hdo⟩ := sinkSeq_run_rel hs c.blkF X i0 is (fun p ↦ m.get? p ≠ e0.get? p) m e0 hcp
    (fun p hp ↦ ⟨fun hJ ↦ hp (hm p (.inl hJ)), fun hH ↦ hp (hm p (.inr hH))⟩)
    ⟨e0, hs.refl e0, fun p hp ↦ not_not.mp hp⟩ dd (by rw [← hrun]; exact hdd)
  refine ⟨d, G, ?_, hGG, hGJ, hdo, ?_⟩
  · -- `Same` from `e0` to the entry
    rw [hsink]
    have hc : c.j.Same (runClaims c.hoEff π e0) (runClaims c.hoEff π c.m0.dmem) :=
      runClaims_congr hx.hu.congr π he0
    rw [hrun e0] at hc
    exact hx.hu.trans _ _ _ hd hc
  · exact blocks_of_tasks hperm hrows

end

/-! ## The window kept across the hand-over -/

/-- **The claims keep each byte off their footprints and blocks.** -/
theorem runClaims_get_off {eff : Claim → DataMem → DataMem} {W : Claim → BitVec 64 → Prop}
    {B : DataMem → BitVec 64 → Prop} (hc : ∀ cl d, SameOutside d (eff cl d) (fun p ↦ W cl p ∨ B (eff cl d) p))
    {q : BitVec 64} (hW : ∀ cl, ¬ W cl q) (hB : ∀ d, ¬ B d q) :
    ∀ (π : List Claim) (d : DataMem), (runClaims eff π d).get? q = d.get? q
  | [], _ => rfl
  | cl :: π, d => (runClaims_get_off hc hW hB π (eff cl d)).trans (hc cl d q fun h ↦ h.elim (hW cl) (hB _))

section
variable [Host] {c : Call}

/-- **The hand-over's dispatch keeps the window's words**, on either path. The byte is safe (`Call.ArgSafe`), so
neither the publication nor the join touches it. On `drain`'s path the claims write only their footprints (in
`J`) and their blocks (in `Fresh`), and `Same` renames only bytes of `J`, `Fresh` and the cells, none of them in
the window. On the inline path the sink's calls keep the window (`SinkSeq.keep`) while it is off the heap, which
it is at the call (`hpub`, the publication keeping `HeapOff`). -/
theorem Call.ho_winKept (h : Pre c) (hS : fsz + 8 ≤ c.S) {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hseq : SinkSeq c.j c.J c.H (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))))
    {w0 k : Nat} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData}
    {st : MachineState} {Bf : BitVec 64 → Prop} (hd : c.DoneAt bs σc lines d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hA : AtDoneK hoK k (c.kctx w0) σc lines Bf c.hoValK d0 σ' lines' st)
    (hpub : ∀ m : MachineData, SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0) →
      (∀ q, ¬ DispW hoK (c.kctx w0) d0 q → InRange (c.kctx w0).base hoK.fsz q → m.dmem.get? q = d0.dmem.get? q) →
      Kept d0.dmem m.dmem → c.hoArgs.HeapOff m.dmem)
    {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    st.data.dmem.get? q = d0.dmem.get? q := by
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hs := h.argSafe (.inl hq)
  have hrs : InRegions c.hoArgs.rs q := ⟨_, Call.win_rs, hq⟩
  obtain ⟨m, m', hv, -, hE⟩ := hA.eff
  obtain ⟨hP, hK⟩ := hs.kit hkc hd hI hStk hE.k1
  have hcell : ¬ c.cellsF q := fun ⟨i, hi, hc⟩ ↦
    hs.scr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  have hB : ∀ d, ¬ x.B d q := fun d hb ↦ hFrs q hrs (hx.hB d q hb)
  have hPq : ¬ x.P q := fun hp ↦ (hx.hP q hp).elim (hJrs q hrs) fun h' ↦ h'.elim (hFrs q hrs) hcell
  rw [hE.s3 q hP, ← hE.s1 q hP]
  rcases hv with ⟨⟨cs, π, dd, -, -, hsame, hso⟩, -, -⟩ | ⟨⟨dd, hsame, hso⟩, -, -, -⟩
  · -- `drain`'s path: the claims write their footprints and blocks
    rw [hso q ?_, hx.hu.agree _ _ hsame q (hB _) (hB _) hPq]
    · exact runClaims_get_off hx.hcf.1 (fun cl hw ↦ hJrs q hrs (hx.hWJ cl q hw)) hB π m.dmem
    · rintro (h1 | h1 | ⟨h1, -⟩)
      · rcases h1 with h1 | h1
        · exact hs.notStk hS rfl 0 h1
        · exact hs.reads (.inl (.inl (cnt_pool h1)))
      · exact hcell h1
      · exact hK (.inr (.inr (.inr h1)))
  · -- the inline path: the sink's calls keep the window's words while they are off the heap
    have hHm : ¬ ProverAsm.Statement.Commit.X64.HeapAt c.H m.dmem q := fun hH ↦ hpub m hE.s1 hE.f1 hE.k1 q hH hrs
    rw [hso q ?_, hx.hu.agree _ _ hsame q (hB _) (hB _) hPq]
    · exact ProverX64V3Clmul.Ntt.HandOver.foldl_keep (H := c.H) c.hoArgs.body
        (fun i d hd ↦ hseq.keep _ _ d q hq hd) _ _ hHm
    · rintro (h1 | ⟨h1, -⟩)
      · exact hK (h1.elim .inl fun h2 ↦ .inr (.inl h2))
      · exact hK (.inr (.inr (.inr h1)))

/-- **The window holds the same rows after the hand-over** (`Call.ho_winKept`). -/
theorem Call.ho_winAt (h : Pre c) (hS : fsz + 8 ≤ c.S) {x : HoLinW} (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hseq : SinkSeq c.j c.J c.H (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))))
    {w0 k : Nat} {σc σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData}
    {st : MachineState} {Bf : BitVec 64 → Prop} (hd : c.DoneAt bs σc lines d0)
    (hI : HeadInv hoK (c.kctx w0) σc lines d0) (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hA : AtDoneK hoK k (c.kctx w0) σc lines Bf c.hoValK d0 σ' lines' st)
    (hpub : ∀ m : MachineData, SameOutside d0.dmem m.dmem (PubSet hoK (c.kctx w0) d0) →
      (∀ q, ¬ DispW hoK (c.kctx w0) d0 q → InRange (c.kctx w0).base hoK.fsz q → m.dmem.get? q = d0.dmem.get? q) →
      Kept d0.dmem m.dmem → c.hoArgs.HeapOff m.dmem)
    {f : Nat → Nat → K} (hw : c.WinAt f d0.dmem) : c.WinAt f st.data.dmem :=
  hw.congr fun _ hq ↦ c.ho_winKept h hS hx hJrs hFrs hseq hd hI hStk hA hpub hq

end

/-! ## The fact after the hand-over -/

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across the hand-over's dispatch, the base part**: the ghosts are kept. -/
theorem BaseAt.ho_hop (h : BaseAt c 1231 g d0) (hdf : d.df = false) : BaseAt c 1417 g d :=
  ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g40 (by decide),
    fun _ h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    SegAt.none (by decide), SrcF.none (by decide)⟩

/-- **The fact after the hand-over** (`c1417`): the base part kept from `c1231` (`BaseAt.ho_hop`), and the
phase-memory part the return's, `Call.Ends`: the dispatches' facts with the blocks handed to the sink, the job's
heap, the blocks the window's, the window holding its final rows, `IN_TASK` clear. -/
theorem Call.ho_fact1417 (h1231 : fact c c.pm 1231 g d0) (hdf : d.df = false) (hE : c.Ends d) :
    fact c c.pm 1417 g d := by
  obtain ⟨⟨-, hb⟩, h, h17, h8, -⟩ := h1231
  refine ⟨⟨by decide, hb.ho_hop hdf⟩, h, h17, h8, ?_⟩
  rw [c.memAt_eq (i := 1417) (by decide)]
  exact hE

end



/-! ## The hand-over's end -/

section
variable [Host] {c : Call}

/-- **The window holds `Call.final`** if it holds the model's buffer after `transform` (`Call.s4`) on a pool of
`transform`'s threads (`Call.winAt_final_of_transform`, its side conditions on the arguments and the plan). -/
theorem Call.winAt_final_s4 (h : Pre c) (hn : 0 < c.a.numNtts) (hf : 2 ^ (c.a.N - c.a.start) ∣ c.a.firstRow)
    (hh : 2 ^ (c.a.N - c.a.start) ∣ c.a.windowRows)
    (hwin : ∀ pool : Pool, pool.threads = c.T → (c.a.firstRow = 0 ∧ c.a.windowRows = 2 ^ c.a.N) ∨
      ∃ msg n, Source.lanes c.a.msg.toArray c.a.nLanes = .lanes msg n ∧
        (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).readsLanes = true)
    (hlt : ∀ pool : Pool, pool.threads = c.T →
      2 ^ (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).logTask pool.threads ∣ c.a.firstRow ∧
      2 ^ (Plan.new pool.threads c.a.N c.a.numNtts c.a.start).logTask pool.threads ∣ c.a.windowRows)
    {pool : Pool} (hT : pool.threads = c.T) {f z : ProverAsm.Model.Ntt.Buf} {d : DataMem} (hw : c.WinAt (c.s4 pool f z) d) :
    c.WinAt c.final d :=
  c.winAt_final_of_transform h pool hT (f, z, []) hn hf hh (hwin pool hT) (hlt pool hT) hw

/-- **`Call.HoHead.pub` at memory the publication left** (off `PubSet`, and the frame off the dispatch's writes):
`PubSet` is within the call's stack and the dispatch's shared bytes. -/
theorem Call.HoHead.pubAt {Sd : Nat} {d : MachineData} (hH : c.HoHead Sd d) {w0 : Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} (hI : HeadInv hoK (c.kctx w0) σc lines d) {m : MachineData}
    (hs1 : SameOutside d.dmem m.dmem (PubSet hoK (c.kctx w0) d))
    (hf1 : ∀ q, ¬ DispW hoK (c.kctx w0) d q → InRange (c.kctx w0).base hoK.fsz q → m.dmem.get? q = d.dmem.get? q)
    (hk : Kept d.dmem m.dmem) :
    c.hoPre m.dmem ∧ c.j.Inv m.dmem ∧ AllReady c.T c.hoJob 0 c.hoReady m.dmem ∧
      JobHeap (c.hoRt d).1 c.T c.sc.tbs c.sc.off (c.hoRt d).2 c.H m.dmem ∧
      ∀ b ∈ c.H m.dmem, ∀ p, InRange b.1 b.2 p → ¬ hoK.Stk (c.kctx w0) p :=
  hH.pub w0 m.dmem (fun q hq ↦ hq.elim (fun ⟨hst, hsh⟩ ↦ hs1 q fun hp ↦ by
      rcases hp with h1 | h1 | ⟨h2, h1⟩ | h1
      · exact hsh (.inl (.inr (.inl (by rw [h1]; unfold InRange; simp))))
      · exact hst (hI.fr.frame_stk h1)
      · exact hsh (.inl (.inl ⟨h2, h1⟩))
      · exact hst (hI.fr.out_stack h1).1) fun ⟨hfr, hdw⟩ ↦ hf1 q hdw hfr) hk

/-- **The publication keeps the heap off the job's regions** (`Call.HoHead.pubAt`). -/
theorem Call.HoHead.heapOff_pub {Sd : Nat} {d : MachineData} (hH : c.HoHead Sd d) {w0 : Nat} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} (hI : HeadInv hoK (c.kctx w0) σc lines d) {m : MachineData}
    (hs1 : SameOutside d.dmem m.dmem (PubSet hoK (c.kctx w0) d))
    (hf1 : ∀ q, ¬ DispW hoK (c.kctx w0) d q → InRange (c.kctx w0).base hoK.fsz q → m.dmem.get? q = d.dmem.get? q)
    (hk : Kept d.dmem m.dmem) : c.hoArgs.HeapOff m.dmem := by
  have hp := (hH.pubAt hI hs1 hf1 hk).1
  unfold Call.hoPre at hp
  exact hp.2.2

/-- **The hand-over's dispatch is a call that dispatches** (`Call.kit_dispatchRt`): its output's bytes are none
the dispatch reads at the entry. The sink's bytes by `TransformPre`, the heap's blocks by `Call.HoHead`, the cells by
`SharedApart`; a byte of `Fresh` in the output is none of the dispatch's shared bytes (the statics, `WORKER_ID`), and
none of the pool's memory, which is mapped at the entry (`Call.FreshOff`). -/
theorem Call.ho_dispatchRt (h : Pre c) (hF : c.FreshOff) {Sd w0 k : Nat} {σc σ' : RtState}
    {lines lines' : Nat → BitVec 64 × Nat} {bs : List Nat} {d0 : MachineData} {st : MachineState}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hH : c.HoHead Sd d0) (hd : c.DoneAt bs σc lines d0) (hI : HeadInv hoK (c.kctx w0) σc lines d0)
    (hStk : c.KitStk hoK (c.kctx w0) d0)
    (hA : AtDoneK hoK k (c.kctx w0) σc lines (c.hoBf σc lines d0) Val d0 σ' lines' st) :
    DispatchRt c.rt σc σ' c.pool c.wp c.cell c.T ⟨c.sc.tbs, c.sc.off, lines⟩ [] lines' d0 st.data :=
  c.kit_dispatchRt h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hd hI hA hStk fun q hr hb ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hDRJ, -⟩ := h.pre
    obtain ⟨-, -, -, hPR0, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
    rcases hb with hJ | hheap | ⟨i, hi, hc⟩ | ⟨hfr, -, -, -, hsh⟩
    · exact hDRJ q hr hJ
    · exact (hH.heapOff q hheap).2.2 hr
    · exact (hSA.2.2.2 q hr).2.2.2 ⟨_, List.mem_append_left _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩), hc⟩
    · rcases hr with hpm | h1 | h1 | h1 | h1
      · exact hF q (hPR0.2.1.pool.2.2.2.2.2.2.2.2.2.2.2.1 q hpm) (.inr (.inr (.inl (.inl hpm)))) hfr
      · exact hsh (.inr (.inl (.inl h1)))
      · exact hsh (.inr (.inl (.inr (.inl h1))))
      · exact hsh (.inr (.inr (.inr h1)))
      · exact hsh (.inr (.inl (.inr (.inr h1))))

/-- **`Call.ho_hout_of`'s `hfin`**: not fusing rows, the window is the domain from row `0` (`Pre.win_dom`,
`firstRow + windowRows ≤ 2^N`), so `Call.winAt_final_s4`'s side conditions hold: `numNtts` positive (the lanes), the
divisibilities by `2^(N - start)` and `2^logTask` of `0` and `2^N`. -/
theorem Call.ho_fin (h : Pre c) (hnf : c.plan.fusesRows = false) :
    ∀ pool f z, pool.threads = c.T → ∀ d, c.WinAt (c.s4 pool f z) d → c.WinAt c.final d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, hsN, -, -, -, hfl, -, -, -, -, -, -, -, hnl,
    hnn, -⟩ := h.pre
  have hw := h.win_dom hnf
  have h0 : c.a.firstRow = 0 := by rw [hw] at hfl; omega
  intro pool f z hT d hwd
  refine c.winAt_final_s4 h (by omega) (by rw [h0]; exact Nat.dvd_zero _)
    (by rw [hw]; exact Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) (fun _ _ ↦ .inl ⟨h0, hw⟩)
    (fun pool' _ ↦ ⟨by rw [h0]; exact Nat.dvd_zero _, by
      rw [hw]; exact Nat.pow_dvd_pow 2 (ProverAsm.Model.Ntt.Plan.logTask_le_new pool' _ _ _ hsN)⟩) hT hwd

/-- **The hand-over's segment's end** (`Call.seg_hoK`'s `hout`): from the fact at `c1231` and the kit's end, the
fact at `c1417` (`Call.ho_fact1417`). `Call.Ends` there: the window kept from the head (`Call.ho_winAt`), where it
holds the model's buffer after `transform` (`Call.Mid` at `c1231`), so `Call.final` (`hfin`); `IN_TASK` clear (the
join's); the dispatches' facts with the window's blocks handed to the sink (`hDone`, the sink's part: named here,
its model part is `Call.ho_model`). Named: `hDone`, `Call.HoHead` at the head (as `Call.seg_hoK`'s), `hfin`'s side
conditions (`Call.winAt_final_s4`). -/
theorem Call.ho_hout_of {k Sd : Nat} {x : HoLinW} (hS : fsz + 8 ≤ c.S) (hx : c.HoLinOk x)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p)
    (hseq : SinkSeq c.j c.J c.H (InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))))
    (hfin : c.plan.fusesRows = false → ∀ pool f z, pool.threads = c.T → ∀ d, c.WinAt (c.s4 pool f z) d →
      c.WinAt c.final d)
    (hHead : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data)
    (hDone : ∀ w0 σc lines σ' lines' (d0 : MachineData) (st : MachineState), c.plan.fusesRows = false →
      c.HoHd (c.kctx w0) σc lines d0 → c.HoHead Sd d0 → HeadInv hoK (c.kctx w0) σc lines d0 → c.KitStk hoK (c.kctx w0) d0 →
      AtDoneK hoK k (c.kctx w0) σc lines (c.hoBfD d0) c.hoValK d0 σ' lines' st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs) :
    ∀ g st d, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      KitDone hoK k c.Out (c.hoBfD st.data) c.hoValK (c.hoPreD Sd x) g (g 8) c.rt c.tpX
        (fun kc σ l d1 ↦ c.HoHd kc σ l d1 ∧ d1 = st.data) d → fact c c.pm 1417 g d := by
  intro g st d hA hKD
  obtain ⟨kc, σc, lines, n, Sd', Sw, d0, σ', lines', hK, ⟨hHd, rfl⟩, hD⟩ := hKD
  have hHd' := hHd
  obtain ⟨h, ⟨w0, rfl⟩, -, hd, -, -, -⟩ := hHd
  -- the window at the head: the model's buffer after `transform`
  have hP := hA.p.2.2.2.2
  rw [c.memAt_eq (i := 1231) (by decide)] at hP
  have hnf : c.plan.fusesRows = false := (hA.p.1.2.seg.2.2.2.1 rfl).2.2.2.2.2.2.2.1
  obtain ⟨pool, f, z, hT, -, -, -, -, -, hw, -⟩ := hP.2 hnf
  have hkc : c.KitCtx (c.kctx w0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hStk : c.KitStk hoK (c.kctx w0) st.data :=
    c.kitStkK h rfl (by decide) hK.inv hkc hd rfl (by show c.S - fsz + fsz ≤ c.S; omega)
  obtain ⟨bs, hDn, hHp, hBl⟩ := hDone w0 σc lines σ' lines' st.data _ hnf hHd' (hHead g st hA) hK.inv hStk hD
  have hwd := c.ho_winAt h hS hx hJrs hFrs hseq hd hK.inv hStk hD (fun _ hs1 hf1 hk ↦ (hHead g st hA).heapOff_pub hK.inv hs1 hf1 hk) hw
  obtain ⟨m, m', -, -, hE⟩ := hD.eff
  exact c.ho_fact1417 hA.p hD.df ⟨bs, σ', lines', hDn, hHp, hBl, hfin hnf pool f z hT _ hwd, wordAt_one_of_get hE.it⟩


/-- **The hand-over's segment** with its head (`Call.ho_hin`) and its end (`Call.ho_hout_of`) discharged:
`Call.seg_hoK`'s named hypotheses, the sink's calls composing (`hcomp`), and the end's `hDone` and `hfin`. -/
theorem Call.seg_hoE {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o)
    (hdl : DrainSpecLinearizable c.rt Sd c.cell c.sc.off)
    (hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) (hSs : c.Ss + 32 ≤ Sd)
    (hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p) (hs4 : c.SlotR4)
    {x : HoLinW} (hx : c.HoLinOk x) (hg : c.HoGuard)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hF : c.FreshOff)
    (hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
      ¬ InRange (reg c.m0 .rsi) 48 q)
    (hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q)
    (hHead : ∀ g st, At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st → c.HoHead Sd st.data)
    (hSR : ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
      AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' →
      StepsRealized c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv
        c.hoArgs.Jc c.hoReady c.cellsF (c.hoRt st.data).1 (c.hoRt st.data).2 c.H st'.data)
    (hcomp : c.j.Composes c.J c.H)
    (hfin : c.plan.fusesRows = false → ∀ pool f z, pool.threads = c.T → ∀ d, c.WinAt (c.s4 pool f z) d →
      c.WinAt c.final d)
    (hDone : ∀ w0 σc lines σ' lines' (d0 : MachineData) (st : MachineState), c.plan.fusesRows = false →
      c.HoHd (c.kctx w0) σc lines d0 → c.HoHead Sd d0 → HeadInv hoK (c.kctx w0) σc lines d0 → c.KitStk hoK (c.kctx w0) d0 →
      AtDoneK hoK k (c.kctx w0) σc lines (c.hoBfD d0) c.hoValK d0 σ' lines' st →
      ∃ bs, c.DoneAt bs σ' lines' st.data ∧ c.HeapAt σ' lines' st.data ∧
        Blocks c.a.firstRow c.a.windowRows c.kL bs) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  exact c.seg_hoK hk h hc hdl hho hw hSd hSw hSs hslot hs4 hx hg hFrs hF hJA hFA hHead hSR
    (c.ho_hout_of hS hx (c.ho_rsJ h hslot) hFrs (c.ho_seq h hcomp fun p hp ↦ hFrs p ⟨_, Call.win_rs, hp⟩) hfin
      hHead hDone)

end

end

end ProverX64V3Clmul.Ntt.Transform
