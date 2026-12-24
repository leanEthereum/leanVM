module

public import ProverX64V3Clmul.Ntt.Transform.ValTpHin
public import ProverX64V3Clmul.Ntt.Transform.ValTpSeg
public import ProverX64V3Clmul.Ntt.Transform.ValGaOut
public import ProverX64V3Clmul.Ntt.Transform.Tp1160

/-!
# A gathered pass's dispatch: its head and its end

`Call.ga_hin`: what `ga_seg` takes at a gathered pass's head (`c602`), the kit's facts there (`KitIn`), from the
fact at `c602`, the pass's closure's contract (`GatheredRunSpec`), the pool's for race-free jobs
(`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`) and the stacks they need within `transform`'s.
`Call.ga_hout`: from the dispatch's end (`KitDone`) and the fact at `c602`, the fact at `c457` (`Call.ga_out`).

The pass is the one from layer `L` (ghost `80`) of `g` layers (ghost `83`), from the source `Call.gsrc L`; the
job's environment is the kit's frame's `224` (`208(%rsp)`), the pass's words at region `0`'s `328`, the window's
words' address at region `0`'s `88`. The job's invariant (`GaInv`) reads those frame bytes, which the dispatch
does not write, the window's header, the NTT's table and `transform`'s tables (`Call.TabAt`) and the message:
the safe bytes, which the dispatch does not write either.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## The pass's numbers -/

section
variable [Host] {c : Call}

/-- **A `Lanes` pass** (the first, from the message's lanes) has at least `3` layers left past it and whole
`8`-lane batches. -/
theorem Call.ga_staged {L g : Nat} (hm : (L, g) ∈ c.plan.gathered) :
    (c.gsrc L).staged = true → 3 ≤ (c.gpOf L g).logStep ∧ c.a.numNtts % 8 = 0 := by
  intro hs
  obtain ⟨-, -, hg⟩ := c.mem_gathered hm
  unfold Call.gsrc at hs
  split_ifs at hs with h1 h2
  · simp only [Plan.readsLanes, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    obtain ⟨⟨-, h8⟩, h3⟩ := h2
    have e2 : c.plan.start = c.a.start := rfl
    have e3 : c.plan.logD = c.a.N := rfl
    refine ⟨?_, h8⟩
    show 3 ≤ c.a.N - L - g
    rw [e2, e3] at h3
    subst h1
    rw [hg]
    exact h3
  · simp [GSrc.staged] at hs
  · simp [GSrc.staged] at hs

/-- A pass's step of `num_ntts` words is below `2^64`. -/
theorem Pre.ga_step (h : Pre c) {L g : Nat} : (c.gpOf L g).step * c.a.numNtts < 2 ^ 64 := by
  have h1 : (c.gpOf L g).step ≤ 2 ^ c.a.N :=
    Nat.pow_le_pow_right (by decide) (show c.a.N - L - g ≤ c.a.N by omega)
  have h3 : (c.gpOf L g).step * c.a.numNtts ≤ c.a.numNtts * 2 ^ c.a.N := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h1
  calc _ ≤ _ := h3
    _ ≤ 2 ^ 62 := h.num_dom
    _ < 2 ^ 64 := by decide

/-- A byte of the window's words is apart from the GOT slots. -/
theorem Pre.win_got (h : Pre c) {q : BitVec 64} (hq : InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q) :
    GotApart q 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, hSP, -, -, -, -, -, -, hSA, -⟩ := h.pre
  exact (h.rs_off hR hSP hSA (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (show (c.a.w, 8 * (c.a.windowRows * c.a.numNtts)) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb by
      simp [TransformArgs.regions])))) hq).2.2.1

/-- A byte of the message's words is apart from the GOT slots. -/
theorem Pre.msg_got (h : Pre c) {q : BitVec 64} (hq : InRange c.a.msgPtr (8 * c.a.msg.length) q) :
    GotApart q 1 :=
  (h.jobByte (.inr (.inl hq))).2

end

/-! ## What the head names -/

namespace Call
variable [Kraken.Labels] (c : Call)

/-- The gathered pass at the head's ghosts: from layer `L` (ghost `80`), of `g` layers (ghost `83`). -/
abbrev gaGp (g : Nat → BitVec 64) : Gathered := c.gpOf (g 80).toNat (g 83).toNat

/-- The pass's source. -/
abbrev gaSrc (g : Nat → BitVec 64) : GSrc := c.gsrc (g 80).toNat

/-- The job's environment: the kit's frame's `224`. -/
abbrev gaEnv : BitVec 64 := gaK.e (c.kctx 0)

/-- The pass's tasks: its step by the batch. -/
abbrev gaN' (g : Nat → BitVec 64) : Nat := (c.gaGp g).step / gaBatch (c.gaSrc g)

/-- **The pass's job's invariant** (`GaInv`): the environment, the pass at region `0`'s `328`, the window, the table
at RSI with its buffers `ev`, `tb`, the window's words' address at region `0`'s `88`, the stream byte `stream`. -/
abbrev gaInv (g : Nat → BitVec 64) (stream : Bool) (ev tb : BitVec 64) : DataMem → Prop :=
  GaInv (c.gaGp g) (c.gaSrc g) stream c.a.msg.toArray c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi)
    (c.tpB + BitVec.ofNat 64 88) c.a.w ev tb

/-- The job's bytes. -/
abbrev gaRs (g : Nat → BitVec 64) (ev tb : BitVec 64) : List (BitVec 64 × Nat) :=
  gaJobRs (c.gaGp g) (c.gaSrc g) c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi)
    (c.tpB + BitVec.ofNat 64 88) c.a.w ev tb

/-- The output's bytes: the window's words and worker `0`'s `SCRATCH` cell. -/
abbrev gaBf : BitVec 64 → Prop :=
  fun q ↦ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ ScratchCellByte (c.sc.tbs 0) c.sc.off q

/-- **What a gathered pass's dispatch did**: its claims' bytes (`gaEff`), no heap, no block new and kept but the
lines. -/
abbrev gaVal (g : Nat → BitVec 64) : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
    MachineData → MachineData → Prop :=
  JobVal c.T (c.gaN' g) (gaEff (c.gaGp g) ((c.gaSrc g).model c.a.msg.toArray) (gaBatch (c.gaSrc g)) c.a.w)
    (CellSame (c.sc.tbs 0) c.sc.off) c.gaBf (fun _ ↦ False) c.sc.tbs c.sc.off (fun _ ↦ []) True

/-- **`drain`'s precondition beyond `DrainPre`** at a gathered pass's site, with `Sd` bytes of stack for the claims:
the pool's race-free contract's on the job, for `TransformPre`'s table and a stream byte that streams only over
64-byte aligned words. -/
def gaPreD (Sd : Nat) (g : Nat → BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ stream ev tb, c.TabOk ev tb ∧ (stream = true → 64 ∣ c.a.w.toNat) ∧
    DrainIn c.rt Sd c.T c.sc.tbs c.sc.off (gaK.job (c.kctx 0) (c.gaN' g)) (c.gaInv g stream ev tb)
      (InRegions (c.gaRs g ev tb)) (fun _ _ ↦ True) (fun _ ↦ []) c.gaBf σ lines m

/-- **The trampoline's precondition beyond its registers and stack** at a gathered pass's site, as `gaPreD`. -/
def gaPreI (Sd : Nat) (g : Nat → BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  ∃ stream ev tb, c.TabOk ev tb ∧ (stream = true → 64 ∣ c.a.w.toNat) ∧
    TrampIn c.rt Sd c.T c.sc.tbs c.sc.off (gaK.job (c.kctx 0) (c.gaN' g)) c.cell (c.gaInv g stream ev tb)
      (InRegions (c.gaRs g ev tb)) (fun _ _ ↦ True) (fun _ ↦ []) c.gaBf σ lines m

/-- **The caller's facts at a gathered pass's head**: `transform`'s precondition, the kit's stack within
`transform`'s frame and stack, between two dispatches with the window holding the passes before the pass's
layer, the read-only bytes the dispatches read as at the entry and the message and the tables in memory. -/
def GaHd (g : Nat → BitVec 64) (kc : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) :
    Prop :=
  Pre c ∧ kc.S + fsz ≤ c.S ∧ c.DoneAt [] σc lines d ∧ c.HeapAt σc lines d ∧
    (∃ pool f z, pool.threads = c.T ∧ c.WinAt (c.gst pool (g 80).toNat f z).2.1 d.dmem) ∧ c.RoAt d.dmem ∧
    c.MsgAt d.dmem

end Call

/-! ## The frame's bytes at the head -/

section
variable [Host] {c : Call}

omit [Host] in
/-- The gathered pass's site's vtable is one of `transform`'s. -/
theorem gaK_vt : (gaK.vt, gaK.tramp) ∈ transformVtables := by decide

/-- **The head's frame bytes** from region `0`'s `88` are none a gathered pass's dispatch writes. -/
theorem ga_notDispW {w0 : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hI : HeadInv gaK (c.kctx w0) σc lines d) {o : Nat} (h1 : 88 ≤ o) (h2 : o < 632) :
    ¬ DispW gaK (c.kctx w0) d (c.tpB + BitVec.ofNat 64 o) ∧
      InRange (c.kctx w0).base gaK.fsz (c.tpB + BitVec.ofNat 64 o) := by
  have he : c.tpB + BitVec.ofNat 64 o = (c.kctx w0).base + BitVec.ofNat 64 (o + 8) :=
    (kbase_off (fun _ ↦ c.tpB) o).symm
  rw [he]
  refine ⟨notDispW_frame hI (by omega) (by show o + 8 < 640; omega) fun s hs ↦ ?_,
    inRange_of_lt _ (by show o + 8 < 640; omega)⟩
  have hsl : ∀ s ∈ gaK.slots, s.1 + s.2.1 ≤ 28 := by decide
  have := hsl s hs
  exact offSlot_of hI.fr (by show o + 8 < 640; omega) (by show s.1 + s.2.1 ≤ 640; omega) (by omega)

/-- The window's header, the table and the tables in memory as at the entry, `TransformPre`'s table's buffers. -/
theorem Call.TabAt.parts (h : Pre c) {d : DataMem} (ht : c.TabAt d) (hk : Kept c.m0.dmem d) :
    ∃ ev tb, c.TabOk ev tb ∧ NttAt d (reg c.m0 .rsi) ev tb c.a.N ∧
      (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧
      WindowAt d c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow := by
  obtain ⟨-, -, -, -, -, -, -, -, hTab, -, -, -, -, -, hwin, -⟩ := h.pre
  obtain ⟨ev, tb, hok, he⟩ := ht
  have R : ∀ r ∈ c.tabRs ev tb, Agree c.m0.dmem d r.1 r.2 :=
    fun r hr ↦ Agree.of_region fun p hp ↦ he p ⟨r, hr, hp⟩
  have aW := R (c.a.win, windowHdrBytes) List.mem_cons_self
  have aN := R (reg c.m0 .rsi, nttBytes) (by simp [nttRegions])
  have aV := R (ev, 8 * (nttEvals c.a.N).length) (by simp [nttRegions])
  have aT := R (tb, tableBytes * c.a.N) (by simp [nttRegions])
  obtain ⟨⟨hv, hk1⟩, hv2, hk2⟩ := hok.ntt
  obtain ⟨w0, w8, w16, w24, w32, wnw, wal, wm⟩ := hwin
  refine ⟨ev, tb, hok, ⟨⟨Agree.vecAt hv fun i hi ↦ aN i (by unfold nttBytes; omega), Agree.ksAt hk1 aV⟩,
      Agree.vecAt hv2 (aN.sub (by unfold nttBytes; omega)), Agree.ksAt hk2 fun i hi ↦ aT i (by
        rwa [length_nttTables', ← Nat.mul_assoc] at hi)⟩,
    fun t ht ↦ Agree.bytesAt (hTab t ht).1.1 (R _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, ht, rfl⟩)))),
    Agree.usizeAt w0 fun i hi ↦ aW i (by unfold windowHdrBytes; omega),
    (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w8,
    (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w16, (aW.sub (by unfold windowHdrBytes; omega)).usizeAt w24,
    fun i hi ↦ by
      rw [(aW.sub (o := 32) (m := windowHdrBytes - 32) (by unfold windowHdrBytes; omega)) i hi]
      exact w32 i hi,
    wnw, wal, fun i hi ↦ hk _ (wm i hi)⟩

/-- **The pass's frame words at the head**, `c602`'s: the job's environment, the pass's words and its stream byte,
the window's words' address, read by the job's invariant. -/
theorem Call.ga_env {k : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (c.heap 602) c602 (fact c c.pm 602) g st) (h17 : g 17 = c.tpB)
    (ha : c.GaAt g) {stream : Bool} (hs : (g 131).toNat % 256 = if stream then 1 else 0)
    (hws : ∀ w ∈ gpassWords (c.gaGp g) (c.gaSrc g) stream, (g (106 + w.1 / 8)).toNat = w.2)
    {d : DataMem} (hw : WindowAt d c.a.win c.a.w (c.a.windowRows * c.a.numNtts) c.a.numNtts c.a.firstRow)
    (hag : ∀ q, InRange c.tpB 632 q → d.get? q = st.data.dmem.get? q) :
    GEnvAt d c.gaEnv (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 88) c.a.w
      (c.gaGp g) (c.gaSrc g) stream := by
  obtain ⟨-, -, -, -, -, w100, w102, w103, w104, w105, -⟩ := ha
  -- a frame word of `c602` at region `0`'s `o`
  have hword : ∀ {o j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c602.words → o + 8 ≤ 632 →
      WordAt d (c.tpB + BitVec.ofNat 64 o) 8 (g j).toNat := fun hw ho ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
      simp only [List.length_map, List.length_range] at hi
      rw [List.getElem_map, List.getElem_range, add_add_ofNat, hag _ (ProverAsm.Commit.X64.inRange_add _ (by omega)),
        ← h17]
      exact hA.m.known _ hw i hi
  have usz : ∀ {o j : Nat} {v : BitVec 64}, (⟨0, o, 8, .var j⟩ : Write) ∈ c602.words → o + 8 ≤ 632 → g j = v →
      UsizeAt d (c.tpB + BitVec.ofNat 64 o) v.toNat := fun {o j v} hw ho he ↦
    ProverAsm.Bus.X64.usizeAt_of_wordAt (he ▸ hword hw ho) v.isLt
  have eE : c.gaEnv = c.tpB + BitVec.ofNat 64 216 := kbase_off (fun _ ↦ c.tpB) 216
  have eo : ∀ o, off (c.tpB + BitVec.ofNat 64 216) o = c.tpB + BitVec.ofNat 64 (216 + o) := fun o ↦ add_add_ofNat _ _ _
  rw [eE]
  refine ⟨usz (o := 216) (j := 102) (by decide) (by decide) (by rw [w102, h17]),
    eo 8 ▸ usz (o := 224) (j := 103) (by decide) (by decide) w103,
    eo 16 ▸ usz (o := 232) (j := 104) (by decide) (by decide) w104,
    eo 24 ▸ usz (o := 240) (j := 105) (by decide) (by decide) (by rw [w105, h17]),
    usz (o := 88) (j := 100) (by decide) (by decide) w100, fun x hx ↦ ?_, fun i hi ↦ ?_, hw⟩
  · -- the pass's words, at region `0`'s `328` on
    have h8 : x.1 % 8 = 0 := by
      have e : ∀ o ∈ (gpassWords (c.gaGp g) (c.gaSrc g) stream).map Prod.fst, o % 8 = 0 := by
        cases c.gaSrc g <;> simp [gpassWords]
      exact e _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hlt := gpassWords_off _ _ _ x hx
    have hmem : ∀ k < 24, (⟨0, 328 + 8 * k, 8, .var (106 + k)⟩ : Write) ∈ c602.words := by decide
    have hu := usz (o := 328 + 8 * (x.1 / 8)) (j := 106 + x.1 / 8) (v := BitVec.ofNat 64 x.2)
      (hmem _ (by omega)) (by omega) (by
        apply BitVec.eq_of_toNat_eq
        rw [hws x hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        rw [← hws x hx]; exact (g _).isLt)
    have e : c.tpB + BitVec.ofNat 64 (328 + 8 * (x.1 / 8)) = off (c.tpB + BitVec.ofNat 64 328) x.1 := by
      rw [show 8 * (x.1 / 8) = x.1 by omega]; exact (add_add_ofNat _ _ _).symm
    rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hws x hx]; exact (g _).isLt)] at hu
    exact hu
  · -- the stream byte, at region `0`'s `520`
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    have hk := hA.m.known (⟨0, 520, 1, .var 131⟩ : Write) (by decide) 0 (by decide)
    rw [show off (c.tpB + BitVec.ofNat 64 328) 192 + BitVec.ofNat 64 0 = c.tpB + BitVec.ofNat 64 (520 + 0) by
      simp only [off]; rw [BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]]
    rw [hag _ (ProverAsm.Commit.X64.inRange_add _ (by decide)), ← h17]
    refine hk.trans ?_
    simp only [List.getElem_singleton]
    congr 1
    show UInt8.ofNat ((g 131).toNat / 2 ^ (8 * 0)) = _
    rw [show 8 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, ← UInt8.ofNat_mod_size,
      show (2 : Nat) ^ 8 = 256 from rfl, hs]
    cases stream <;> rfl

end

/-! ## The head -/

section
variable [Host] {c : Call}

/-- **A gathered pass's dispatch's head**: the kit's facts (`KitIn`) at `c602`, from the fact there, under the
pass's closure's contract (`GatheredRunSpec`, `Sd` bytes of stack for the claims), the pool's for race-free jobs
(`DrainSpecRaceFree`), the futex wake's (`FutexWakeSpec`, `Sw` bytes) and the stacks within `transform`'s below its
frame. -/
theorem Call.ga_hin {k Sd Sw : Nat} (h : Pre c) (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hs : GatheredRunSpec c.rt Sd c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S)
    (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k c.m0 fsz c.Out (c.heap 602) c602 (fact c c.pm 602) g st) :
    KitIn gaK k c.Out c.gaBf (c.gaVal g) (c.gaPreD Sd g) (c.gaPreI Sd g) g (g 8) c.rt c.tpX (c.GaHd g) st.data := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, hmem⟩ := hA.p
  have hG : c.GPh (g 80).toNat st.data := by
    simpa only [Call.memAt, show (602 : Nat) = 461 ∨ (602 : Nat) = 602 from .inr rfl, or_true, ↓reduceIte] using hmem
  obtain ⟨⟨pool, f, z, hT, σc, lines, hdn, hJH, hit, hwf, hro⟩, hmsg⟩ := hG
  have ha := hb.seg.2.1 rfl
  obtain ⟨i81, stream, hm, h84, htag, -, -, -, -, -, hws, h131, hal⟩ := ha
  have hS : fsz + 8 ≤ c.S := by unfold drainFrame at hSd; omega
  have hD := hdn.choose_spec.1
  obtain ⟨w0, hw0, hlt⟩ := hD.2.2.1.2.2.1
  have hI : HeadInv gaK (c.kctx w0) σc lines st.data := h.headInv hS rfl gaK_vt hdn hit hro hw0 hlt
  have hkS : (c.kctx w0).S = c.S - fsz := rfl
  have hok := h.gpOk hm
  have hn0 := h.num_pos
  have hnw := h.win_noWrap
  have hN : gaN (c.gaGp g) ≤ 2 ^ 64 := by
    unfold NoWrap at hnw; show 8 * (c.a.windowRows * c.a.numNtts) ≤ _; omega
  have hsg : (c.gaSrc g).staged = true → 8 ∣ (c.gaGp g).numNtts ∧ 3 ≤ (c.gaGp g).logStep := fun hs' ↦
    let h' := Call.ga_staged hm hs'
    ⟨Nat.dvd_of_mod_eq_zero h'.2, h'.1⟩
  have hstep := h.ga_step (L := (g 80).toNat) (g := (g 83).toNat)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hIDP, hTI, hDt, hCxa, -⟩ := h.pre
  -- worker `0`'s `SCRATCH` cell: one of the scratches' regions, none of a safe byte's or the claims' stack's
  have hsc : ∀ p, ScratchCellByte (c.sc.tbs 0) c.sc.off p → InRegions (c.sc.regions c.T) p := fun p hc ↦
    ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr h.T_pos, List.mem_cons_self⟩, hc⟩
  have hcell := h.cell_off hS (K := gaK) rfl hdn w0
  -- `SCRATCH`'s `tls_index`: read-only, safe, apart from the GOT slots and off the window's words
  have tlsRo : ∀ q, InRange (addrOf scratchTlsIndexLabel) 16 q →
      c.ArgSafe q ∧ GotApart q 1 ∧ ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q := fun q hq ↦
    let hro' := h.argSafe_ro ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hq⟩
    ⟨hro'.1, (h.jobByte (.inr (.inr (by rw [tlsIndex_eq]; exact hq)))).2, hro'.2⟩
  -- the output's bytes: safe, off the call's stack and the shared bytes, or worker `0`'s cell
  have hbf : ∀ q, c.gaBf q → ¬ gaK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q :=
    fun q hq ↦ hq.elim (fun hw ↦ let hsf := h.argSafe (.inl hw)
      ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩) fun hc ↦ hcell 0 h.T_pos q hc
  have hBfA : ∀ q, c.gaBf q → c.ArgSafe q → ¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q → False :=
    fun _ hq hsf hnw' ↦ hq.elim hnw' fun hc ↦ hsf.scr (hsc _ hc)
  have hwcell : ∀ p, InRange c.a.w (gaN (c.gaGp g)) p → ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p :=
    fun p hp hc ↦ (h.argSafe (.inl hp)).scr (hsc p hc)
  -- `WORKER_ID`'s cell off the window
  have hwc : ∀ i < 8, ¬ InRange c.a.w (gaN (c.gaGp g)) (c.cell + BitVec.ofNat 64 i) := fun i hi hq ↦
    (h.argSafe (.inl hq)).reads (.inr (.inr (.inr (.inl (ProverAsm.Commit.X64.inRange_add _ hi)))))
  -- the read-only regions as at the entry: the table, the window's header and the tables
  obtain ⟨ev, tb, hok', hntt, htabs, hwinA⟩ := Call.TabAt.parts h hmsg.2 hdn.choose_spec.2.2.2
  have hstr : (g 131).toNat % 256 = if stream then 1 else 0 := h131
  have hfr : ∀ q, InRange c.tpB 632 q → st.data.dmem.get? q = st.data.dmem.get? q := fun _ _ ↦ rfl
  -- the job's invariant at the head
  have tlsSt : TlsIndexAt st.data.dmem (addrOf scratchTlsIndexLabel) := by
    have hro' : ∀ i < 16, st.data.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) =
        c.m0.dmem.get? (addrOf scratchTlsIndexLabel + BitVec.ofNat 64 i) := fun i hi ↦
      hro _ ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ProverAsm.Commit.X64.inRange_add _ hi⟩
    refine ⟨fun i hi ↦ by rw [hro' i hi]; exact hTI.1 i hi, hTI.2.1,
      ProverAsm.Runtime.WordAt.of_agree hTI.2.2 fun i hi ↦ ?_⟩
    have := hro' (8 + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have hInv0 : c.gaInv g stream ev tb st.data.dmem := by
    refine ⟨c.ga_env hA h17 (hb.seg.2.1 rfl) hstr hws hwinA hfr, hntt, htabs, tlsSt, ?_⟩
    show match c.gaSrc g with | .lanes m len _ => KsAt st.data.dmem m c.a.msg.toArray.toList ∧
          c.a.msg.toArray.size = len | _ => True
    unfold Call.gaSrc Call.gsrc
    split_ifs
    · exact ⟨by simpa using hmsg.1, by simp⟩
    · trivial
    · trivial
  -- a frame byte of the job's
  have frameB : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 624 → ∀ q, InRange (c.tpB + BitVec.ofNat 64 o) n q →
      ∃ o', 88 ≤ o' ∧ o' < 624 ∧ q = c.tpB + BitVec.ofNat 64 o' := fun h1 h2 q hq ↦ by
    obtain ⟨o', h3, h4, rfl⟩ := h.frameByte (by omega) hq
    exact ⟨o', by omega, by omega, rfl⟩
  have eE : c.gaEnv = c.tpB + BitVec.ofNat 64 216 := kbase_off (fun _ ↦ c.tpB) 216
  -- the job's bytes: the frame's, or safe bytes off the window's words
  have hR3 : ∀ p, InRegions (c.gaRs g ev tb) p →
      (∃ o', 88 ≤ o' ∧ o' < 624 ∧ p = c.tpB + BitVec.ofNat 64 o') ∨
        (c.ArgSafe p ∧ GotApart p 1 ∧ (¬ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) p ∨ c.gaBf p)) := by
    rintro p ⟨r, hr, hin⟩
    simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl | rfl) | hr) | hr) | rfl) | hr
    · exact .inl (frameB (o := 216) (n := 32) (by omega) (by omega) p (eE ▸ hin))
    · exact .inl (frameB (o := 328) (n := 193) (by omega) (by omega) p hin)
    · obtain ⟨s1, s2, s3, -⟩ := hok'.safe p ⟨_, List.mem_cons_self, hin⟩
      exact .inr ⟨s1, s2, .inl s3⟩
    · exact .inl (frameB (o := 88) (n := 8) (by omega) (by omega) p hin)
    · exact .inr ⟨h.argSafe (.inl hin), h.win_got hin, .inr (.inl hin)⟩
    · obtain ⟨s1, s2, s3, -⟩ := hok'.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩
      exact .inr ⟨s1, s2, .inl s3⟩
    · obtain ⟨s1, s2, s3, -⟩ := hok'.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hin⟩
      exact .inr ⟨s1, s2, .inl s3⟩
    · obtain ⟨s1, s2, s3⟩ := tlsRo p hin
      exact .inr ⟨s1, s2, .inl s3⟩
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact .inr ⟨h.argSafe (.inr hin), h.msg_got hin, .inl fun hw' ↦ h.msg_win hin hw'⟩
  -- the job's invariant in any memory that keeps the head's bytes off the call's stack and the shared bytes, and
  -- the frame's bytes the dispatch does not write
  have hInv : ∀ d : DataMem, (∀ q, (¬ gaK.Stk (c.kctx w0) q ∧ ¬ (c.kctx w0).X.Shared lines st.data.dmem q) ∨
      (InRange (c.kctx w0).base gaK.fsz q ∧ ¬ DispW gaK (c.kctx w0) st.data q) →
      d.get? q = st.data.dmem.get? q) → Kept st.data.dmem d → c.gaInv g stream ev tb d := by
    intro d hag hk
    refine GaInv.congr hInv0 (fun p hp ↦ hag p ?_) fun _ _ hm ↦ hk _ hm
    have hp' : InRegions (c.gaRs g ev tb) p := by
      obtain ⟨r, hr, hin⟩ := hp
      refine ⟨r, ?_, hin⟩
      simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      rcases hr with ((((h1 | h1 | h1 | h1) | h1) | h1) | h1) | h1
      · exact .inl (.inl (.inl (.inl (.inl h1))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl h1)))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr (.inl h1))))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr (.inr (.inl h1)))))))
      · exact .inl (.inl (.inl (.inr h1)))
      · exact .inl (.inl (.inr h1))
      · exact .inl (.inr h1)
      · exact .inr h1
    rcases hR3 p hp' with ⟨o', h1, h2, rfl⟩ | ⟨hsf, -, -⟩
    · exact .inr ⟨(ga_notDispW hI h1 (by omega)).2, (ga_notDispW hI h1 (by omega)).1⟩
    · exact .inl ⟨hsf.notStk hS rfl w0, hsf.notShared hdn w0⟩
  -- the job's bytes for `drain` and the trampoline
  have hJ : ∀ p, InRegions (c.gaRs g ev tb) p →
      (¬ gaK.Stk (c.kctx w0) p ∧ OffRt σc (c.kctx w0).X.T (c.kctx w0).X.tbs (c.kctx w0).X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < gaK.fsz ∧ p = (c.kctx w0).base + BitVec.ofNat 64 o := fun p hp ↦ by
    rcases hR3 p hp with ⟨o', h1, h2, rfl⟩ | ⟨hsf, hg, -⟩
    · exact .inr ⟨o' + 8, by omega, by show o' + 8 < 640; omega, (kbase_off (fun _ ↦ c.tpB) o').symm⟩
    · exact .inl ⟨hsf.notStk hS rfl w0, hsf.offRt hg hdn⟩
  -- the job's invariant's regions apart from the window's words
  have hap : ∀ ev' tb', c.TabOk ev' tb' → ∀ p, InRegions (gaInvR (c.gaGp g) (c.gaSrc g) c.gaEnv
      (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 88) ev' tb') p →
      ¬ InRange c.a.w (gaN (c.gaGp g)) p := by
    intro ev' tb' hok'' p ⟨r, hr, hin⟩ hw'
    have frameNo : ∀ {o n : Nat}, 88 ≤ o → o + n ≤ 624 → InRange (c.tpB + BitVec.ofNat 64 o) n p → False :=
      fun h1 h2 hq ↦ by
        obtain ⟨o', -, h4, rfl⟩ := frameB h1 h2 p hq
        exact (h.win_apart hw').1 (h.frame_scratch (ProverAsm.Commit.X64.inRange_add _ h4))
    simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl) | hr) | hr) | hr) | hr
    · exact frameNo (o := 216) (n := 32) (by omega) (by omega) (eE ▸ hin)
    · exact frameNo (o := 328) (n := 193) (by omega) (by omega) hin
    · exact (hok''.safe p ⟨_, List.mem_cons_self, hin⟩).2.2.1 hw'
    · exact frameNo (o := 88) (n := 8) (by omega) (by omega) hin
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩).2.2.1 hw'
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hin⟩).2.2.1 hw'
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      exact (tlsRo p hin).2.2 hw'
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact h.msg_win hin hw'
  -- the job's invariant's regions off worker `0`'s `SCRATCH` cell
  have hicell : ∀ ev' tb', c.TabOk ev' tb' → ∀ p, InRegions (gaInvR (c.gaGp g) (c.gaSrc g) c.gaEnv
      (c.tpB + BitVec.ofNat 64 328) c.a.win (reg c.m0 .rsi) (c.tpB + BitVec.ofNat 64 88) ev' tb') p →
      ¬ ScratchCellByte (c.sc.tbs 0) c.sc.off p := by
    intro ev' tb' hok'' p ⟨r, hr, hin⟩ hc
    have frameNo : ∀ {o n : Nat}, o + n ≤ 632 → InRange (c.tpB + BitVec.ofNat 64 o) n p → False :=
      fun h1 hq ↦ hIDP.2.1 p (hsc p hc) (h.frame_sr h1 hq)
    simp only [gaInvR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl | rfl | rfl) | hr) | hr) | hr) | hr
    · exact frameNo (o := 216) (n := 32) (by omega) (eE ▸ hin)
    · exact frameNo (o := 328) (n := 193) (by omega) hin
    · exact (hok''.safe p ⟨_, List.mem_cons_self, hin⟩).1.scr (hsc p hc)
    · exact frameNo (o := 88) (n := 8) (by omega) hin
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hin⟩).1.scr (hsc p hc)
    · exact (hok''.safe p ⟨r, List.mem_cons_of_mem _ (List.mem_append_right _ hr), hin⟩).1.scr (hsc p hc)
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_singleton] at hr
      subst hr
      exact (tlsRo p hin).1.scr (hsc p hc)
    · revert hr
      unfold Call.gaSrc Call.gsrc gaMsgR
      split_ifs <;> simp only [List.mem_singleton, List.not_mem_nil, IsEmpty.forall_iff]
      rintro rfl
      exact (h.argSafe (.inr hin)).scr (hsc p hc)
  -- the pass's numbers
  have hn : (c.gaN' g) ≤ (g 84).toNat := by rw [h84]; exact Nat.div_le_self _ _
  have hnLt : c.gaN' g < 2 ^ 64 := Nat.lt_of_le_of_lt hn (g 84).isLt
  have hSd' : Sd + drainFrame + 8 ≤ (c.kctx w0).S := by rw [hkS]; omega
  have hSi : Sd + 8 ≤ (c.kctx w0).S := by rw [hkS]; unfold drainFrame at hSd; omega
  have hu := ga_upTo (src := (c.gaSrc g).model c.a.msg.toArray) (batch := gaBatch (c.gaSrc g)) hok hN hwcell
  obtain ⟨hcf, -, -⟩ := ga_race (src := (c.gaSrc g).model c.a.msg.toArray) (batch := gaBatch (c.gaSrc g)) hok hN hwc
  refine ⟨c.kctx w0, σc, lines, c.gaN' g, Sd, Sd, Sw, ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    by unfold kbase; rw [h17]; rfl, hI, hb.b0.df, ?_, ?_, hnLt, hSd', by rw [hkS]; omega, hw, hbf, ?_,
    fun st' hA' ↦ ⟨stream, ev, tb, hok', hal,
      drainIn_of_head hI hA' hSd' (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ _ ↦ trivial⟩) hJ hcell hbf⟩,
    c.kit_cov h hS rfl (by decide) hdn hI hbf hBfA h17, c.kit_keep h hS rfl (by decide) hdn hI hbf hBfA h8⟩,
    ⟨hSi, ?_, fun st' hA' ↦ ⟨stream, ev, tb, hok', hal, trampIn_of_head hI hA' hSi
      (fun d hag hk ↦ ⟨hInv d hag hk, fun _ _ ↦ trivial⟩) hJ hcell hbf⟩, fun hn0' ↦ ?_⟩,
    h, by rw [hkS]; have := h.stack; omega, hdn, hJH, ⟨pool, f, z, hT, hwf⟩, hro, hmsg⟩
  · -- `IN_TASK`'s address: the frame's word at the kit's `16`, ghost `81`
    have hb0 : (gaK.headEnv (c.kctx w0) st.data).base 0 = (c.kctx w0).base := rfl
    have e16 : (c.kctx w0).base + BitVec.ofNat 64 16 = g 17 + BitVec.ofNat 64 8 := by
      rw [h17]; exact kbase_off (fun _ ↦ c.tpB) 8
    have h81 : WordAt st.data.dmem (g 17 + BitVec.ofNat 64 8) 8 (g 81).toNat :=
      ProverX64V3Clmul.Trace.wordAt_of_bytesAt fun i hi ↦ by
        simp only [List.length_map, List.length_range] at hi
        rw [List.getElem_map, List.getElem_range, add_add_ofNat]
        exact hA.m.known (⟨0, 8, 8, .var 81⟩ : Write) (by decide) i hi
    show (gaK.headEnv (c.kctx w0) st.data).load 0 16 8 = c.itA
    rw [ProverX64V3Clmul.Trace.eval_load (by rw [hb0, e16]; exact h81), ProverX64V3Clmul.Trace.ofNat_toNat', i81]
  · -- the count: R14 shifted by the batch's
    have hr13 : (gaK.headEnv (c.kctx w0) st.data).regs .r13 = 0#64 := hA.m.regs .r13 _ rfl
    have hr14 : (gaK.headEnv (c.kctx w0) st.data).regs .r14 = g 84 := hA.m.regs .r14 _ rfl
    have hrbx : (gaK.headEnv (c.kctx w0) st.data).regs .rbx = g 85 := hA.m.regs .rbx _ rfl
    have hbb : ((gaK.headEnv (c.kctx w0) st.data).regs .rbx).toNat % 256 =
        if (c.gaSrc g).staged then 1 else 0 := by
      rw [hrbx]
      split
      · next hs' => simp only [hs', ↓reduceIte] at htag; exact htag.1
      · next hs' => simp only [hs', Bool.false_eq_true, ↓reduceIte] at htag; exact htag.1
    have e := gaN_eval hr13 hbb (by split <;> omega)
    apply BitVec.eq_of_toNat_eq
    rw [e, hr14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnLt, h84]
    show _ = (c.gaGp g).step / (if (c.gaSrc g).staged then 8 else 1)
    split <;> rfl
  · -- `drain`'s contract
    intro m ⟨hpre, stream', ev', tb', hok2, hal', hin⟩
    have hkl := ga_keepsLive (T := c.T) (env := c.gaEnv) (pass := c.tpB + BitVec.ofNat 64 328) (win := c.a.win)
      (ntt := reg c.m0 .rsi) (basep := c.tpB + BitVec.ofNat 64 88) (ev := ev') (tb := tb') (msg := c.a.msg.toArray)
      hs hok hn0 hsg hstep hal' hN hDt hCxa
    refine (ga_drain (w0 := (c.kctx w0).X.w0) (σ := σc) (lines := lines) hd hs hok hn0 hsg hstep hal' hN hDt hCxa
      (hap ev' tb' hok2) hwc hwcell (hicell ev' tb' hok2) m ⟨hpre, hin⟩).mono fun _ hpo ↦ hpo.imp_left
      fun ⟨h1, h2, hq⟩ ↦ ⟨h1, h2, dispPost_mono (fun _ _ _ _ hv ↦ jobVal_keep hkl hv) hq⟩
  · -- the trampoline's contract
    intro m ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, stream', ev', tb', hok2, hal', hin⟩
    have hkl := ga_keepsLive (T := c.T) (env := c.gaEnv) (pass := c.tpB + BitVec.ofNat 64 328) (win := c.a.win)
      (ntt := reg c.m0 .rsi) (basep := c.tpB + BitVec.ofNat 64 88) (ev := ev') (tb := tb') (msg := c.a.msg.toArray)
      (stream := stream') hs hok hn0 hsg hstep hal' hN hDt hCxa
    exact kit_tramp (Keep := True) (Free := fun _ ↦ False) (w0 := w0) hkl hu hcf.1 hnLt
      (fun q hq ↦ ⟨fun _ hw' ↦ hq (.inl hw'.1), fun _ h ↦ h, fun h ↦ hq (.inr h)⟩) m ⟨h1, h2, h3, h4, h5, h6, h7, h8', h9, hin⟩
  · -- no task: no claim
    refine ⟨⟨[], st.data.dmem, by rw [hn0']; exact Nat.le_refl 0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩,
      ProverAsm.Runtime.jobHeap_nil, fun _ b hb' hnew ↦ ?_⟩
    rcases hnew with hnew | hl
    · exact absurd hb' hnew
    · exact .inr hl

end

/-! ## The end -/

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across a gathered pass's dispatch, the base part**: the ghosts are kept, the pass one of the plan's. -/
theorem BaseAt.ga_hop (h : BaseAt c 602 g d0) (hdf : d.df = false) : BaseAt c 457 g d := by
  obtain ⟨i81, -, hm, -⟩ := h.seg.2.1 rfl
  exact ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun _ h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    ⟨fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun _ ↦ ⟨hm, i81⟩,
      fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide)⟩, SrcF.none (by decide)⟩

end

section
variable [Host] {c : Call}

/-- **A gathered pass's segment's end**: from the kit's end (`KitDone`) and the fact at `c602`, the fact at
`c457`: the window holding the passes before the pass's end. -/
theorem Call.ga_hout {k : Nat} {PreD : (Nat → BitVec 64) → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (g : Nat → BitVec 64) (st : MachineState) (d : MachineData)
    (h602 : At2 k c.m0 fsz c.Out (c.heap 602) c602 (fact c c.pm 602) g st)
    (hK : KitDone gaK k c.Out c.gaBf (c.gaVal g) (PreD g) g (g 8) c.rt c.tpX
      (fun kc σ l d1 ↦ c.GaHd g kc σ l d1 ∧ d1 = st.data) d) : fact c c.pm 457 g d := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, -⟩ := h602.p
  obtain ⟨-, -, hm, -⟩ := hb.seg.2.1 rfl
  obtain ⟨kc, σc, lines, n, Sd, Sw, d0, σ', lines', hK, ⟨⟨h, hS, hd, hJH, ⟨pool, f, z, hT, hw⟩, hro, hmsg⟩, rfl⟩,
    hA⟩ := hK
  have hkc : c.KitCtx kc := kitCtx_of rfl hK.rtEq hK.xEq
  have hbase : kc.base = rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64 := by rw [hK.base, kbase, h17]
  have hStk := c.kitStkK h rfl (by decide) hK.inv hkc hd hbase hS
  obtain ⟨hmid, hmsg'⟩ := Call.ga_out h hm (pool := pool) rfl (Call.ga_staged hm) hkc hd hJH hw hmsg hro hK.inv hA
    trivial hStk
  refine ⟨⟨by decide, hb.ga_hop hA.df⟩, h, h17, h8, ?_⟩
  show c.memAt 457 g d
  simp only [Call.memAt, show ¬ ((457 : Nat) = 461 ∨ (457 : Nat) = 602) by decide, ↓reduceIte]
  exact ⟨⟨pool, f, z, hT, hmid⟩, hmsg'⟩

/-- **A gathered pass's segment** (`c602` to `c457`), from its head (`Call.ga_hin`) and its end (`Call.ga_hout`). -/
theorem Call.seg_ga {k Sd Sw : Nat} (hk : Placed code k) (h : Pre c) (hd : DrainSpecRaceFree c.rt Sd c.cell c.sc.off)
    (hs : GatheredRunSpec c.rt Sd c.cell c.sc.tbs c.sc.off) (hw : FutexWakeSpec Sw)
    (hSd : Sd + drainFrame + 8 + fsz ≤ c.S) (hSw : Sw + 8 + fsz ≤ c.S) :
    SegSpecSame k c.m0 c.Out c.heap (fact c c.pm) AtStop c602 c457 :=
  ga_seg gaD gaI hk (fun g st hA ↦ c.ga_hin h hd hs hw hSd hSw g st hA)
    (fun g d hf ↦ by
      obtain ⟨-, -, -, -, htag, -⟩ := hf.1.2.seg.2.1 rfl
      split at htag
      · exact .inl htag
      · exact .inr htag)
    (fun g st d hA hK ↦ c.ga_hout g st d hA hK) (fun _ _ h ↦ h) fun _ h ↦ h

end

end

end ProverX64V3Clmul.Ntt.Transform
