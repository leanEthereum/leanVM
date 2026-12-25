module

public import ProverX64V3Clmul.Ntt.Transform.Entry
public import ProverX64V3Clmul.Ntt.Transform.Walks2
public import ProverX64V3Clmul.Ntt.Transform.ValCore
public import ProverAsm.Contract.Commit.TransformJobs

/-!
# `transform`'s facts: a base part and a phase-memory part

The fact at each cut of `transform` (`fact`) is a base part (`baseF`) and a phase-memory part `PM`.

- **The base part** (`baseF`, `BaseAt`) is about the ghosts and the direction flag: `log_d` (ghost `21`)
  `N`, `num_ntts` (ghost `29`), `max_g`'s bound positive, the source's tags. The new tag at `c842` is `0`
  (`Replicas`), so `c926`, which directive 919 enters only with the tag `2`, has no base part (`False`):
  no run reaches it (`seg_withMessage`).
- **The phase-memory part** is about memory: the runtime, the window and the dispatches' state. It is a
  parameter here. `PMOk` states what the walks need of it: a walk's writes to the frame and the source
  keep it (`PMOk.frame`), along the edges `pmEdges` the plan takes (`Call.EdgeOk`) and at one cut while
  the ghosts change. It also holds after the entry walk (`PMOk.entry`).

`Call.step` is a leaf at a cut of the walks, where both cuts are `baseT` cuts with the same regions:
the machine is at the next cut with its fact, given the next cut's base part.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt (fit l2Words l3Words parLog Plan Gathered)
open ProverAsm.Contract.Commit.TransformJobs (GSrc gpassWords)

set_option Elab.async false

@[expose] public section

/-- The phase-memory parts of the facts, by cut. -/
abbrev PMem : Type := Nat → (Nat → BitVec 64) → MachineData → Prop

/-- The walks' edges, from cut to cut, where memory changes only in the frame and the source. -/
def pmEdges : List (Nat × Nat) :=
  [(66, 106), (106, 140), (140, 157), (157, 180), (157, 430), (180, 196), (427, 430), (430, 820),
    (816, 820), (820, 842), (841, 842), (842, 1160), (1158, 1160)]

/-- An edge of `pmEdges` joins two cuts. -/
theorem pmEdges_ne {i j : Nat} (h : (i, j) ∈ pmEdges) : i ≠ j := by
  simp only [pmEdges, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega

/-- The calls of `__tls_get_addr` from cut to cut: the transpose's, the gathered passes', the deep pass's
and the hand-over's dispatches' heads. -/
def tlsEdges : List (Nat × Nat) := [(196, 291), (430, 439), (842, 1022), (1160, 1231)]

/-- The bytes a walk of `transform` writes, at the ghosts `g`: the frame's `624` bytes below the return
address and the source's `32`. -/
def WalkW (g : Nat → BitVec 64) (p : BitVec 64) : Prop := InRange (g 17) 624 p ∨ InRange (g 8) 32 p

/-- **The plan takes the edge from `i` to `j`**: the four edges that skip a phase only when the plan
skips it. Past the transpose to the gathered passes (`157` to `430`) when the first gathered pass reads
the lanes; past the gathered passes (`430` to `820`) when there are none; past `replicate` (`820` to
`842`) when a gathered pass took the source (`start < deep_start`); past the deep pass (`842` to `1160`)
when there is none. Every other edge: always. -/
def Call.EdgeOk [Kraken.Labels] (c : Call) (i j : Nat) : Prop :=
  if (i, j) = (157, 430) then c.plan.readsLanes = true
  else if (i, j) = (430, 820) then ¬ c.a.start < c.plan.deepStart
  else if (i, j) = (820, 842) then c.a.start < c.plan.deepStart
  else if (i, j) = (842, 1160) then c.plan.hasDeep = false
  else True

/-- **What the walks need of the phase-memory part `PM`**: a walk's writes keep it along an edge
of `pmEdges` the plan takes (`Call.EdgeOk`), while ghosts from `20` on change, or at one cut, while ghosts
from `20` on but `80` to `86` (the gathered passes' layer, which the part at their cuts names) change. The entry
walk leaves it at `c66`, where memory is as at the entry outside the frame and every byte mapped at the
entry still mapped (`Kept`). -/
structure PMOk [Kraken.Labels] (c : Call) (PM : PMem) : Prop where
  frame : ∀ i j g g' d d', (i = j ∨ ((i, j) ∈ pmEdges ∧ c.EdgeOk i j)) →
    (∀ n, n < 20 ∨ (i = j ∧ 80 ≤ n ∧ n < 87) → g' n = g n) →
    SameOutside d.dmem d'.dmem (WalkW g) → Kept d.dmem d'.dmem → PM i g d → PM j g' d'
  entry : Pre c → ∀ g d, g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz → g 8 = reg c.m0 .r8 → c.Fr0 d →
    Kept c.m0.dmem d.dmem → PM 66 g d

/-- **What the calls of `__tls_get_addr` need of the phase-memory part `PM`** (`tlsEdges`, RSP the frame's
base): the runtime's precondition for its runtime `σ`, which owns only what the entry's did, what was not data
memory then or a worker's scratch line (a dispatch hands one back); `IN_TASK`'s `tls_index`'s offset word `0`;
and `PM` at the next cut, the ghosts below `20` kept, after any `RtPost` from `σ` that keeps the live blocks. -/
structure PMTls [Kraken.Labels] (c : Call) (PM : PMem) : Prop where
  tls : ∀ i j g d, (i, j) ∈ tlsEdges → PM i g d → rspOf d = g 17 →
    ∃ σ, RtPre c.rt (c.S - fsz) σ d ∧
      (∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p ∨ InRegions (c.sc.blocks c.T) p) ∧
      WordAt d.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 ∧
      ∀ g' σ' d', (∀ n < 20, g' n = g n) → RtPost c.rt (c.S - fsz) σ σ' (fun _ ↦ False) d d' →
        σ'.live = σ.live → PM j g' d'

/-- **What the gathered passes' loop needs of the phase-memory part `PM`**: a walk's writes keep it, the ghosts
below `20` kept, along the loop's edges: into the loop (`c439` to `c461`, ghost `80` `start`), to a pass's
dispatch (`c461` to `c602`, ghost `80` kept), to the next pass (`c457` to `c461`, ghost `80` the pass's end, ghost
`80` plus ghost `83`) and out of the loop (`c457` to `c816`, the pass's end `deep_start`). -/
structure PMLoop [Kraken.Labels] (c : Call) (PM : PMem) : Prop where
  e439 : ∀ g g' d d', (∀ n < 20, g' n = g n) → (g' 80).toNat = c.a.start →
    SameOutside d.dmem d'.dmem (WalkW g) → Kept d.dmem d'.dmem → PM 439 g d → PM 461 g' d'
  e461 : ∀ g g' d d', (∀ n < 20, g' n = g n) → g' 80 = g 80 →
    SameOutside d.dmem d'.dmem (WalkW g) → Kept d.dmem d'.dmem → PM 461 g d → PM 602 g' d'
  e457 : ∀ g g' d d', (∀ n < 20, g' n = g n) → (g' 80).toNat = (g 80).toNat + (g 83).toNat →
    SameOutside d.dmem d'.dmem (WalkW g) → Kept d.dmem d'.dmem → PM 457 g d → PM 461 g' d'
  e816 : ∀ g g' d d', (∀ n < 20, g' n = g n) → (g 80).toNat + (g 83).toNat = c.plan.deepStart →
    SameOutside d.dmem d'.dmem (WalkW g) → Kept d.dmem d'.dmem → PM 457 g d → PM 816 g' d'

/-! ## The gathered passes' loop -/

/-- The gathered pass from layer `L` of `g` layers, on the window. -/
def Call.gpOf [Kraken.Labels] (c : Call) (L g : Nat) : Gathered :=
  ⟨c.a.N, L, g, c.a.numNtts, c.a.firstRow, c.a.windowRows⟩

/-- The source of the gathered pass from layer `L`: the first pass (`start`) reads the message's lanes when the plan
reads them, else the window's first block, the transpose's; the later passes read the window's own blocks. -/
def Call.gsrc [Kraken.Labels] (c : Call) (L : Nat) : GSrc :=
  if L = c.a.start then (if c.plan.readsLanes then .lanes c.a.msgPtr c.a.msg.length c.a.nLanes else .inPlace)
  else .replicas

/-- **A layer the passes' loop reaches**: from `start` to `deep_start`, `start` or the end of one of the plan's
passes. -/
def Call.GLay [Kraken.Labels] (c : Call) (L : Nat) : Prop :=
  c.a.start ≤ L ∧ L ≤ c.plan.deepStart ∧ (L = c.a.start ∨ ∃ x ∈ c.plan.gathered, x.1 + x.2 = L)

/-- **A gathered pass's dispatch's head** (`c602`): `IN_TASK`'s address at `(%rsp)` (ghost `81`); the pass from
layer `L` (ghost `80`) of `g` layers (ghost `83`), one of the plan's, from `Call.gsrc L`; its tasks before the
batch's shift `step` (R14, ghost `84`), the batch's bit and the batch (RBX's low byte and R15, ghosts `85`, `86`);
the job's environment's four words (ghosts `102` to `105`: the pass at `320(%rsp)`, the window, the table, the
window's words' address at `80(%rsp)`), the window's words (ghost `100`), the pass's words (ghosts `106` on,
`gpassWords`) and its stream byte (ghost `131`), 64-byte aligned words when it streams. -/
def Call.GaAt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 81 = c.sc.tbs 0 + addrOf inTaskDtpoffLabel ∧ ∃ stream : Bool,
    ((g 80).toNat, (g 83).toNat) ∈ c.plan.gathered ∧
    (g 84).toNat = (c.gpOf (g 80).toNat (g 83).toNat).step ∧
    (if (c.gsrc (g 80).toNat).staged then (g 85).toNat % 256 = 1 ∧ g 86 = 8#64
      else (g 85).toNat % 256 = 0 ∧ g 86 = 1#64) ∧
    g 100 = c.a.w ∧ g 102 = g 17 + 328#64 ∧ g 103 = c.a.win ∧ g 104 = reg c.m0 .rsi ∧ g 105 = g 17 + 88#64 ∧
    (∀ w ∈ gpassWords (c.gpOf (g 80).toNat (g 83).toNat) (c.gsrc (g 80).toNat) stream,
      (g (106 + w.1 / 8)).toNat = w.2) ∧
    (g 131).toNat % 256 = (if stream then 1 else 0) ∧ (stream = true → 64 ∣ c.a.w.toNat)

/-- The bytes of a gathered pass's words: its first `192`. -/
theorem gpassWords_off (gp : Gathered) (src : GSrc) (stream : Bool) :
    ∀ x ∈ gpassWords gp src stream, x.1 + 8 ≤ 192 := by
  intro x hx
  have e : ∀ o ∈ (gpassWords gp src stream).map Prod.fst, o + 8 ≤ 192 := by
    cases src <;> simp [gpassWords]
  exact e _ (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The cuts whose base part names a segment's closure: the gathered passes' (`461`, `602`, `457`). -/
def segCuts : List Nat := [461, 602, 457]

/-- The cuts where `SegAt` states a fact: the gathered passes' (`segCuts`), the hand-over's dispatch's head
(`1231`) and the deep pass's (`1022`). -/
def segAtCuts : List Nat := segCuts ++ [1231, 1022]

/-- **The hand-over's job at its dispatch's head** (`c1231`, ghosts `140` to `146`, the words `hoEnvW` stores): the
window's words (`140`), its chunk of `num_ntts · 2^log_rows` words (`141`), the window's length in words (`142`),
the sink's environment (`143`) and vtable (`144`), `first_row` (`145`), and `log_rows` (`146`) the plan's
`log_handover_rows`; the plan does not fuse rows (else `c1160` returns), the task count (R14, ghost `31`) is the
window's rows by `2^log_rows`, and RAX (ghost `30`, `__tls_get_addr`'s result at 1230) the dispatcher's block of
thread-local storage. -/
def Call.HoAt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 140 = c.a.w ∧ (g 141).toNat = c.a.numNtts * 2 ^ (g 146).toNat ∧
    (g 142).toNat = c.a.windowRows * c.a.numNtts ∧ g 143 = c.a.sink.data ∧ g 144 = c.a.sink.vtable ∧
    (g 145).toNat = c.a.firstRow ∧ (g 146).toNat = c.plan.logHandoverRows c.T ∧ c.plan.fusesRows = false ∧
    (g 31).toNat = c.a.windowRows / 2 ^ (g 146).toNat ∧ g 30 = c.sc.tbs 0

/-- **The deep pass's job at its dispatch's head** (`c1022`, ghosts `150` to `159`, the words `dpEnvW` stores): the
window's words (`150`), the chunk of `num_ntts · 2^log_task` words (`151`, and the task's words `154`), the window's
length in words (`152`), the first task `first_row / 2^log_task` (`153`), `outer` `log_d - log_task` (`155`),
`log_task` (`156`) the plan's, the sink's environment when the plan fuses rows, else `0` (`157`), the sink's vtable
(`158`), the defer flag's byte, `1` exactly when the plan fuses rows (`159`); the task count (R14, ghost `31`) is the
window's rows by `2^log_task`, and RAX (ghost `30`, `__tls_get_addr`'s result at 1022) the dispatcher's block of
thread-local storage. -/
def Call.DpAt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 150 = c.a.w ∧ (g 151).toNat = c.a.numNtts * 2 ^ (g 156).toNat ∧
    (g 152).toNat = c.a.windowRows * c.a.numNtts ∧ (g 153).toNat = c.a.firstRow / 2 ^ (g 156).toNat ∧
    g 154 = g 151 ∧ (g 155).toNat = c.a.N - (g 156).toNat ∧ (g 156).toNat = c.plan.logTask c.T ∧
    g 157 = (if c.plan.fusesRows then c.a.sink.data else 0#64) ∧ g 158 = c.a.sink.vtable ∧
    (g 159).toNat = (if c.plan.fusesRows then 1 else 0) ∧ (g 31).toNat = c.a.windowRows / 2 ^ (g 156).toNat ∧
    g 30 = c.sc.tbs 0

/-- **The base part at the segments' cuts** (`segAtCuts`): at a gathered pass's head (`c461`) a layer the loop
reaches, below `deep_start`, `IN_TASK`'s address and the source's tag the pass's (`Call.gsrc`) (ghosts `80`, `81`,
`82`); at its dispatch's head `Call.GaAt`; at its end the pass one of the plan's; at the hand-over's dispatch's head
its job (`Call.HoAt`), at the deep pass's its job (`Call.DpAt`). -/
def SegAt [Kraken.Labels] (c : Call) (j : Nat) (g : Nat → BitVec 64) : Prop :=
  (j = 461 → c.GLay (g 80).toNat ∧ (g 80).toNat < c.plan.deepStart ∧
    g 81 = c.sc.tbs 0 + addrOf inTaskDtpoffLabel ∧ (g 82).toNat = (c.gsrc (g 80).toNat).tag) ∧
  (j = 602 → c.GaAt g) ∧
  (j = 457 → ((g 80).toNat, (g 83).toNat) ∈ c.plan.gathered ∧ g 81 = c.sc.tbs 0 + addrOf inTaskDtpoffLabel) ∧
  (j = 1231 → c.HoAt g) ∧ (j = 1022 → c.DpAt g)

/-- `SegAt` off the cuts where it states a fact. -/
theorem SegAt.none [Kraken.Labels] {c : Call} {j : Nat} {g : Nat → BitVec 64} (h : j ∉ segAtCuts) :
    SegAt c j g := by
  simp only [segAtCuts, segCuts, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h
  exact ⟨fun e ↦ absurd e h.1, fun e ↦ absurd e h.2.1, fun e ↦ absurd e h.2.2.1, fun e ↦ absurd e h.2.2.2.1,
    fun e ↦ absurd e h.2.2.2.2⟩

/-- `SegAt` reads the ghosts `17`, `30`, `31`, `80` to `86`, `100` to `131`, `140` to `146` and `150` to `159`. -/
theorem SegAt.of_low [Kraken.Labels] {c : Call} {j : Nat} {g g' : Nat → BitVec 64} (h : SegAt c j g)
    (he : ∀ n, n = 17 ∨ n = 30 ∨ n = 31 ∨ (80 ≤ n ∧ n < 87) ∨ (100 ≤ n ∧ n < 132) ∨ (140 ≤ n ∧ n < 147) ∨
      (150 ≤ n ∧ n < 160) → g' n = g n) :
    SegAt c j g' := by
  have e : ∀ n, n = 17 ∨ n = 30 ∨ n = 31 ∨ (80 ≤ n ∧ n < 87) ∨ (100 ≤ n ∧ n < 132) ∨ (140 ≤ n ∧ n < 147) ∨
      (150 ≤ n ∧ n < 160) → g' n = g n := he
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [e 80 (by decide), e 81 (by decide), e 82 (by decide)]; exact h1 hj
  · obtain ⟨i81, stream, m, s84, tag, w100, w102, w103, w104, w105, ws, s131, al⟩ := h2 hj
    unfold Call.GaAt
    rw [e 80 (by decide), e 81 (by decide), e 83 (by decide), e 84 (by decide), e 85 (by decide),
      e 86 (by decide), e 100 (by decide), e 102 (by decide), e 103 (by decide), e 104 (by decide),
      e 105 (by decide), e 131 (by decide), e 17 (by decide)]
    refine ⟨i81, stream, m, s84, tag, w100, w102, w103, w104, w105, fun w hw ↦ ?_, s131, al⟩
    have hlt : w.1 / 8 < 24 := by
      have := gpassWords_off _ _ _ w hw
      omega
    rw [e (106 + w.1 / 8) (.inr (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))))]
    exact ws w hw
  · rw [e 80 (by decide), e 81 (by decide), e 83 (by decide)]; exact h3 hj
  · have h := h4 hj
    unfold Call.HoAt at h ⊢
    rw [e 140 (by decide), e 141 (by decide), e 142 (by decide), e 143 (by decide), e 144 (by decide),
      e 145 (by decide), e 146 (by decide), e 31 (by decide), e 30 (by decide)]
    exact h
  · have h := h5 hj
    unfold Call.DpAt at h ⊢
    rw [e 150 (by decide), e 151 (by decide), e 152 (by decide), e 153 (by decide), e 154 (by decide),
      e 155 (by decide), e 156 (by decide), e 157 (by decide), e 158 (by decide), e 159 (by decide),
      e 31 (by decide), e 30 (by decide)]
    exact h

/-- **The source's words from `8` as at the entry**, at `d`: the `Lanes` source's message address and length and
its lane count (`TransformPre`'s), which the first gathered pass reads when it reads the lanes. -/
def Call.SrcAt [Kraken.Labels] (c : Call) (d : MachineData) : Prop :=
  ∀ i < 24, d.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 (8 + i)) =
    c.m0.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 (8 + i))

/-- **The base part's memory before the gathered passes**: the source's words from `8` as at the entry
(`Call.SrcAt`) while its tag is `3` (`Lanes`), at `c430` and `c439` (ghost `32`) and at a pass's head (`c461`,
ghost `82`). -/
def SrcF [Kraken.Labels] (c : Call) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (j = 430 ∨ j = 439) ∧ g 32 = 3#64 ∨ j = 461 ∧ g 82 = 3#64 → c.SrcAt d

/-- `SrcF` off its cuts. -/
theorem SrcF.none [Kraken.Labels] {c : Call} {j : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : j ≠ 430 ∧ j ≠ 439 ∧ j ≠ 461) : SrcF c j g d := by
  rintro (⟨hj | hj, -⟩ | ⟨hj, -⟩) <;> omega

/-- **The base part common to the cuts from `c66` on**: the direction flag clear, `log_d` (ghost `21`)
`N`, `num_ntts` (ghost `29`). -/
structure B0 [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  logd : (g 21).toNat = c.a.N
  num : (g 29).toNat = c.a.numNtts

/-- **The base part of the fact at cut `j`** (but `c926`): `B0`; the plan's numbers as the code computes them,
from the cut that names each on: `deep` (ghost `22`, `deepFit`), `par_log` (`23`), `L2 / num_ntts` at `c157`
(`24`), `max(par_log, log_d ∸ deep)` (`25`), `deep_start` (`26`), `max_g` (`27`); the source's tag at `c430` and `c439`
(ghost `32`) `3` when the plan reads the lanes, else `1`, `3` only with a gathered pass to run (`start < deep_start`'s
bound, ghosts `2`, `25`), which `c439` has, with the dispatcher's block of thread-local storage (ghost `30`); the tag `0`
once the gathered passes ran (`c816`, ghost `33`, a gathered pass to run: `start < deep_start`); at `c820`, `0` with a
gathered pass run, else `1`; the new tag `0` at `c842` (ghost `34`);
past `c842`, the defer flag's byte (ghost `40`) set exactly when the deep pass is deferred and the sink's vtable
(ghost `41`, the stack argument); through the
transpose (`c180` to `c427`), the plan does not read the lanes; at the transpose's dispatch's head (`c291`), its
closure's words (ghosts `62` to `69`, `78`, `79`), the thread's block of thread-local storage in RAX (ghost `30`,
the dispatcher's, `__tls_get_addr`'s result) and the task count in R14 (ghost `31`, the message's rows by the
tile's); at `c196`, the window's rows (ghost `28`) and words (`39`); at the segments' cuts `SegAt`; the source's
words before the gathered passes `SrcF`. -/
structure BaseAt [Kraken.Labels] (c : Call) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  b0 : B0 c g d
  g22 : 106 ≤ j → (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start
  g23 : 140 ≤ j → (g 23).toNat = parLog c.T c.a.N
  g24 : j = 157 → g 24 = BitVec.ofNat 64 (l2Words / c.a.numNtts)
  g25 : 157 ≤ j → (g 25).toNat = max (parLog c.T c.a.N) (c.a.N - deepFit c.a.N c.a.numNtts c.a.start)
  g26 : 157 ≤ j → (g 26).toNat = c.plan.deepStart
  g27 : 180 ≤ j → (g 27).toNat = c.plan.maxG
  t32 : (j = 430 ∨ j = 439) →
    (g 32 = 3#64 ∧ c.plan.readsLanes = true) ∨ (g 32 = 1#64 ∧ c.plan.readsLanes = false)
  t32s : (j = 430 ∨ j = 439) → g 32 = 3#64 → (g 2).toNat < (g 25).toNat
  s439 : j = 439 → (g 2).toNat < (g 25).toNat ∧ g 30 = c.sc.tbs 0
  t816 : j = 816 → g 33 = 0#64 ∧ c.a.start < c.plan.deepStart
  t820 : j = 820 → (g 33 = 0#64 ∧ c.a.start < c.plan.deepStart) ∨ (g 33 = 1#64 ∧ ¬ c.a.start < c.plan.deepStart)
  t842 : j = 842 → g 34 = 0#64
  g40 : 842 < j → (g 40).toNat % 256 =
    (if 0 < c.plan.deepStart ∧ c.plan.deepStart < c.a.N then 1 else 0) ∧ g 41 = c.a.sink.vtable
  rl : 180 ≤ j → j ≤ 427 → c.plan.readsLanes = false
  tp291 : j = 291 → (g 62).toNat = c.a.numNtts - c.a.nLanes ∧
    (g 63).toNat = ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) ∧
    (g 64 = 0#64 ∨ g 64 = 1#64) ∧ (g 65).toNat = 2 ^ (c.a.N - c.a.start) ∧ g 66 = c.a.w ∧
    (g 67).toNat = ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start)) * c.a.numNtts ∧
    (g 68).toNat = c.a.numNtts * 2 ^ (c.a.N - c.a.start) ∧ g 69 = c.a.msgPtr ∧
    (g 78).toNat = c.a.msg.length ∧ (g 79).toNat = c.a.numNtts ∧ g 30 = c.sc.tbs 0 ∧
    (g 31).toNat = 2 ^ (c.a.N - c.a.start) / ProverAsm.Model.Ntt.tileRows c.a.numNtts (2 ^ (c.a.N - c.a.start))
  g28 : j = 196 → (g 28).toNat = c.a.windowRows ∧ (g 39).toNat = c.a.windowRows * c.a.numNtts
  seg : SegAt c j g
  src : SrcF c j g d

/-- **The base part of the fact at cut `j`**: none at `c926`, which no run reaches. -/
def baseF [Kraken.Labels] (c : Call) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  j ≠ 926 ∧ BaseAt c j g d

/-- `BaseAt` reads the ghosts up to `41`, from `62` to `69`, `78` and `79`, and `SegAt`'s: `80` to `86`, `100` to
`131`, `140` to `146` and `150` to `159`. -/
theorem BaseAt.of_low [Kraken.Labels] {c : Call} {j : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : BaseAt c j g d) (he : ∀ n, n < 42 ∨ (62 ≤ n ∧ n < 70) ∨ n = 78 ∨ n = 79 ∨ (80 ≤ n ∧ n < 87) ∨
      (100 ≤ n ∧ n < 132) ∨ (140 ≤ n ∧ n < 147) ∨ (150 ≤ n ∧ n < 160) → g' n = g n) :
    BaseAt c j g' d := by
  obtain ⟨⟨h1, h2, h3⟩, h22, h23, h24, h25, h26, h27, h4, h5, h6, h7, h8, h9, h10, hrl, htp, h28, hseg, hsrc⟩ := h
  have e : ∀ n, n < 42 ∨ (62 ≤ n ∧ n < 70) ∨ n = 78 ∨ n = 79 ∨ (80 ≤ n ∧ n < 87) ∨ (100 ≤ n ∧ n < 132) ∨
      (140 ≤ n ∧ n < 147) ∨ (150 ≤ n ∧ n < 160) → g' n = g n := he
  refine ⟨⟨h1, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrl, ?_, ?_,
    hseg.of_low fun n hn ↦ e n (by omega),
    fun h ↦ hsrc (by rwa [e 32 (by decide), e 82 (by decide)] at h)⟩ <;>
    simp only [e 2 (by decide), e 21 (by decide), e 28 (by decide), e 39 (by decide), e 22 (by decide), e 23 (by decide), e 24 (by decide),
      e 25 (by decide), e 26 (by decide), e 27 (by decide), e 29 (by decide), e 30 (by decide),
      e 31 (by decide), e 32 (by decide),
      e 33 (by decide), e 34 (by decide), e 40 (by decide), e 41 (by decide), e 62 (by decide), e 63 (by decide),
      e 64 (by decide), e 65 (by decide), e 66 (by decide), e 67 (by decide), e 68 (by decide),
      e 69 (by decide), e 78 (by decide), e 79 (by decide)] <;> assumption

/-- **The fact at cut `j`**: its base part and its phase-memory part. -/
def fact [Kraken.Labels] (c : Call) (PM : PMem) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  baseF c j g d ∧ PM j g d

theorem baseF_926 [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d : MachineData} : ¬ baseF c 926 g d :=
  fun h => h.1 rfl

/-! ## Ghosts below `20` -/

theorem sv_low {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (20 ≤ q.1)) = true) {j : Nat}
    (hj : j < 20) : sv σ j = .var j := by
  unfold sv
  cases hl : σ.lookup j with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp h _ (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega

theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (20 ≤ q.1)) = true)
    (env : Env) {j : Nat} (hj : j < 20) : gOf σ env j = env.vars j := by
  simp only [gOf, sv_low h hj]
  rfl

/-- A ghost `σ` does not name keeps its value. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) (env : Env) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h]
  rfl

/-! ## A leaf at a cut -/

section
variable [Host] {k : Nat} {c : Call}

/-- The bytes a walk writes (`lim`, `LimOk`) at a `Plain` cut are `WalkW`'s. -/
theorem walkW_of_lim {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    {lim : List (Nat × Nat × Nat)} (hlim : LimOk lim) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, (A.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) : WalkW g a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rcases hlim q hq with rfl | rfl
  · rw [regions_at hAp.r0] at hb
    cases hb
    have hnw := hA.wf.noWrap 0 _ _ (regions_at hAp.r0)
    refine .inl ?_
    rw [inRange_iff (by simp only [fsz] at hnw ⊢; omega)]
    simp only at h1 h2
    omega
  · rw [regions_at hAp.r3] at hb
    cases hb
    have hnw := hA.wf.noWrap 3 _ _ (regions_at hAp.r3)
    refine .inr ?_
    show InRange (g Reg64.r8.idx) 32 a
    rw [inRange_iff hnw]
    simp only at h1 h2
    omega

/-- A cut of the walks laid out as `baseT`'s: the entry's regions and the stack argument's, the frame
dirty below the return address, the stack argument's alias, no bounds (`baseT`, and `baseT` with a call's
return directive). -/
structure BaseLike (A : Cut2) : Prop where
  rs : A.rs = entry.rs ++ [stkR]
  dirty : A.dirty = [(0, 0, 624)]
  aliases : A.aliases = stkA
  bounds : A.bounds = []

omit [Host] in
theorem baseT_like {t : Sym} {i : Nat} {r : List (Reg64 × Sym)} {w : List Write} : BaseLike (baseT t i r w) :=
  ⟨rfl, rfl, rfl, rfl⟩

omit [Host] in
theorem BaseLike.plain {A : Cut2} (h : BaseLike A) : Plain A :=
  ⟨by rw [h.rs]; rfl, by rw [h.rs]; rfl, fun q hq => by rw [h.dirty] at hq; exact List.mem_singleton.mp hq⟩

/-- **A leaf at a cut** of the walks, from a `BaseLike` cut `A` to a `BaseLike` cut `B` (the same
regions), along an edge of `pmEdges` the plan takes, under `σ` naming ghosts from `20` on: `B` with its
fact, given its base part. -/
theorem Call.stepG {PM : PMem} (hPM : PMOk c PM) {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B) {i j : Nat}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A (fact c PM i) g st)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hlim : LimOk lim) (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j)
    (hσ : σ.all (fun q => decide (20 ≤ q.1)) = true) (hE : (i, j) ∈ pmEdges) (hEk : c.EdgeOk i j)
    (hB : baseF c j (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 fsz c.Out (c.heap j) B (fact c PM j) (gOf σ (A.envAt k g st.data)) st' := by
  let E := A.envAt k g st.data
  have hp : Plain A := hAl.plain
  have hl : ∀ n < 20, gOf σ E n = g n := fun n hn => gOf_low hσ E hn
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  refine Call.next hA hp hBl.plain hBl.dirty hm hpc hok hlim h3 (fresh2_none (by rw [hBl.rs]; decide)) (fun q hq => ?_)
    (fun q hq => by rw [hBl.bounds] at hq; cases hq) ⟨hB, ?_⟩
  · rw [hBl.aliases] at hq
    simp only [stkA, List.mem_singleton] at hq
    subst hq
    have hal := hA.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rw [hAl.aliases, hAl.bounds]; rfl)
    have e0 : ∀ (B : Cut2) (g' : Nat → BitVec 64) (d : MachineData), B.rs = entry.rs ++ [stkR] →
        (B.envAt k g' d).base 0 = g' 17 ∧ (B.envAt k g' d).base 6 = g' 19 := fun B g' d h => by
      refine ⟨Env.base_eq (n := fsz + 8) ?_, Env.base_eq (n := 8) ?_⟩ <;>
        · show (B.regions g')[_]? = _
          rw [Cut.regions_get, h]
          rfl
    obtain ⟨a0, a6⟩ := e0 A g st.data hAl.rs
    obtain ⟨b0, b6⟩ := e0 B (gOf σ E) st'.data hBl.rs
    show (B.envAt k (gOf σ E) st'.data).base 0 + BitVec.ofInt 64 632 = _
    rw [b0, b6, hl 17 (by decide), hl 19 (by decide)]
    have : E.base 0 + BitVec.ofInt 64 632 = E.base 6 + BitVec.ofInt 64 0 := hal
    rwa [a0, a6] at this
  · exact hPM.frame i j g _ st.data st'.data (.inr ⟨hE, hEk⟩)
      (fun n hn => hn.elim (hl n) fun ⟨hij, _⟩ => absurd hij (pmEdges_ne hE))
      ((hm.sameOutside_within hA.wf hw).mono fun a h => walkW_of_lim hA hp hlim h)
      (hm.kept_ro hA.wf) hA.p.2

/-- **A leaf at a cut** of the walks, from a `baseT` cut to a `baseT` cut (`Call.stepG`). -/
theorem Call.step {PM : PMem} (hPM : PMOk c PM) {t t' : Sym} {i j : Nat} {rA rB : List (Reg64 × Sym)}
    {wA wB : List Write} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (c.heap i) (baseT t i rA wA) (fact c PM i) g st)
    (hm : Match ((baseT t i rA wA).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + j))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ (baseT t i rA wA) (baseT t' j rB wB) 7 S lim = true) (hlim : LimOk lim)
    (h3 : 291 < i ∨ (3, 0, 32) ∈ lim → 291 < j)
    (hσ : σ.all (fun q => decide (20 ≤ q.1)) = true) (hE : (i, j) ∈ pmEdges) (hEk : c.EdgeOk i j)
    (hB : baseF c j (gOf σ ((baseT t i rA wA).envAt k g st.data)) st'.data) :
    At2 k c.m0 fsz c.Out (c.heap j) (baseT t' j rB wB) (fact c PM j)
      (gOf σ ((baseT t i rA wA).envAt k g st.data)) st' :=
  Call.stepG hPM baseT_like baseT_like hA hm hpc hok hlim h3 hσ hE hEk hB

/-- **A ghost from `42` to `61`, from `70` to `77`, from `87` to `99`, from `132` to `139`, `147` to `149` or from `160`
on set** at a cut, the fact kept: the base part names none of them, and the phase-memory part keeps the ghosts below `20` and, at
one cut, `80` to `86`. -/
theorem Call.upd {PM : PMem} (hPM : PMOk c PM) {A : Cut2} {i j : Nat} {x : BitVec 64}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A (fact c PM i) g st)
    (hj : 42 ≤ j ∧ (j < 62 ∨ (70 ≤ j ∧ j < 78) ∨ (87 ≤ j ∧ j < 100) ∨ (132 ≤ j ∧ j < 140) ∨ (147 ≤ j ∧ j < 150) ∨
      160 ≤ j))
    (hrs : ∀ p ∈ A.rs, p.1 ≠ j) (hS : stFree (some j) A.S = true) :
    At2 k c.m0 fsz c.Out (c.heap i) A (fact c PM i) (setG g j x) st := by
  refine At2.update hA (by omega) hrs hS (fun _ => Iff.rfl)
    ⟨⟨hA.p.1.1, hA.p.1.2.of_low fun n hn => setG_ne (by omega)⟩, ?_⟩
  · exact hPM.frame i i g _ st.data st.data (.inl rfl) (fun n hn => setG_ne (by omega))
      (SameOutside.refl _ _) (fun _ h => h) hA.p.2

end

end

end ProverX64V3Clmul.Ntt.Transform
