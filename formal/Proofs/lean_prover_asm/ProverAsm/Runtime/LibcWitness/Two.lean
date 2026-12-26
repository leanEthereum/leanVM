module

public import ProverAsm.Runtime.LibcWitness.Site
public import ProverAsm.Runtime.LibcWitness.SetupRun
public import ProverAsm.Runtime.LibcWitness.Together
public import ProverAsm.Runtime.Placed

/-!
# The first dispatch after `POOL`'s setup, with two workers

`End`: what holds where the setup returns (`SetupRun.setup_returns`), with worker `1` PENDING: its thread exists, its record is live, and it has
not started. From there the site (`Site.lean`) stores the job `pairJob`, opens the dispatch and calls `drain`. `m` is the sequential view of that call.
`Plc`: a legal place of the claims' stacks (`Placed`), any one. All premises of `DrainSpecMachine` but the job's `Safe` are proved here for each such end.

The addresses: the `Pool` at `0x10000080`, the workers' array at `0x10000310`, worker `1`'s record at `0x10000350` and its block of thread-local storage
at `0x10000390`; the job's data at `0x9000`.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- The bump value at the setup proper. -/
abbrev hE : Nat := 0x10000070

/-- The runtime's state after the setup. -/
def σ2 : RtState := pool2σ (fillσ σ0 heapStart) hE

/-- Each worker's block of thread-local storage. -/
def tbE : Nat → BitVec 64 := wtls 0x10000350

abbrev pE : BitVec 64 := 0x10000080#64
abbrev wE : BitVec 64 := 0x10000310#64
/-- The late worker's record. -/
abbrev recA : BitVec 64 := 0x10000350#64

/-- **The state where the setup returns.** -/
class End where
  e : MachineData
  rsp : rspOf e = 0x40000010#64
  rbx : reg e .rbx = pE
  r12 : reg e .r12 = 0x8000000000000000#64
  r13 : reg e .r13 = 0x9000#64
  r14 : reg e .r14 = 0x9100#64
  r15 : reg e .r15 = 2#64
  df : e.df = false
  st : Stores hE e.dmem
  kept : ∀ q : BitVec 64, q.toNat < 0x40001000 → (e.dmem.get? q).isSome
  low : ∀ q : BitVec 64, q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat → ¬ InRange poolW 16 q → ¬ InRange ctrW 8 q →
    e.dmem.get? q = SetupRun.mem.get? q
  rt : RtAt (wrt 64) σ2 e.dmem

theorem rg {A n : Nat} {q : BitVec 64} (h : InRange (BitVec.ofNat 64 A) n q) (hA : A + n < 2 ^ 64) :
    A ≤ q.toNat ∧ q.toNat < A + n := rgN h hA

/-! ## What the runtime owns -/

/-- The runtime owns heap bytes, none of a block that it gave up. -/
theorem own2 {q : BitVec 64} (h : σ2.own q) : (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∧ ¬ (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∧
    ¬ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∧ ¬ (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧
    ¬ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∧ ¬ (0x10000430 ≤ q.toNat ∧ q.toNat < 0x10000490) := by
  rcases h with h | h
  · have h0 : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
      rcases h.1.1.1.1.1.1 with h | ⟨h1, h2⟩ | ⟨_, h, -⟩
      · have := rg (A := 0x10000000) (n := 16) h (by decide); omega
      · have h1 : 0x10000010 ≤ q.toNat := h1
        have h2 : q.toNat < 0x20000000 := h2
        omega
      · cases h
    exact ⟨h0, fun hq ↦ h.1.1.1.1.2.1 (rgN' (A := 0x10000080) (n := 640) (by omega) (by decide)), fun hq ↦ h.1.1.1.2.1 (rgN' (A := 0x10000310) (n := 48) (by omega) (by decide)),
      fun hq ↦ h.1.1.2.1 (rgN' (A := 0x10000350) (n := 48) (by omega) (by decide)), fun hq ↦ h.1.2.1 (rgN' (A := 0x10000390) (n := 256) (by omega) (by decide)),
      fun hq ↦ h.1.2.1 (rgN' (A := 0x10000390) (n := 256) (by omega) (by decide))⟩
  · have := (pieces_iff (v := 0x10000350) (by decide)).1 h
    omega

theorem live_eq2 : σ2.live = [(recA, 48), (wE, 48), (pE, 640)] := rfl

theorem live2 {b : BitVec 64 × Nat} (hb : b ∈ σ2.live) {q : BitVec 64} (h : InRange b.1 b.2 q) :
    (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨
      (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) := by
  rw [live_eq2] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact .inl (rg (A := 0x10000350) (n := 48) h (by decide))
  · exact .inr (.inl (rg (A := 0x10000310) (n := 48) h (by decide)))
  · exact .inr (.inr (rg (A := 0x10000080) (n := 640) h (by decide)))

/-! ## The threads' blocks -/

def lines (_ : Nat) : BitVec 64 × Nat := scratchEmpty

theorem no_line {i : Nat} {q : BitVec 64} : ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦ by
  simp [lineBlock, lines, scratchEmpty, InRange] at h

theorem tb0 : tbE 0 = BitVec.ofNat 64 0x30000000 := by decide
theorem tb1 : tbE 1 = BitVec.ofNat 64 0x10000390 := by decide

/-- A thread's block, by address. -/
theorem tb {i : Nat} (hi : i < 2) {o n : Nat} (ho : o + n ≤ 0x100) {q : BitVec 64} (h : InRange (tbE i + BitVec.ofNat 64 o) n q) :
    (i = 0 ∧ 0x30000000 + o ≤ q.toNat ∧ q.toNat < 0x30000000 + o + n) ∨ (i = 1 ∧ 0x10000390 + o ≤ q.toNat ∧ q.toNat < 0x10000390 + o + n) := by
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · rw [tb0, ← BitVec.ofNat_add] at h
    exact .inl ⟨rfl, rg h (by omega)⟩
  · rw [tb1, ← BitVec.ofNat_add] at h
    exact .inr ⟨rfl, rg h (by omega)⟩

theorem cellR {i : Nat} (hi : i < 2) {q : BitVec 64} (h : InRange (scratchCell (tbE i) 0) scratchCellBytes q) :
    (i = 0 ∧ 0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000028) ∨ (i = 1 ∧ 0x10000390 ≤ q.toNat ∧ q.toNat < 0x100003B8) := by
  have := tb hi (o := 0) (n := 40) (by decide) h
  omega

theorem idR {i : Nat} (hi : i < 2) {q : BitVec 64} (h : InRange (tbE i + addrOf workerIdDtpoffLabel) 8 q) :
    (i = 0 ∧ 0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088) ∨ (i = 1 ∧ 0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000418) := by
  rw [host_wid] at h
  have := tb hi (o := 0x80) (n := 8) (by decide) h
  omega

theorem startR {i : Nat} (h0 : 0 < i) (hi : i < 2) {l : Label × Nat} (hl : l ∈ startLocals) {q : BitVec 64} (h : InRange (tbE i + addrOf l.1) l.2 q) :
    0x10000420 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat) := by
  obtain ⟨o, h1, h2, h4, h3⟩ := host_startLocals l hl
  rw [h3] at h
  have := tb hi (o := o) (n := l.2) (by omega) h
  omega

theorem threadR {i : Nat} (hi : i < 2) {q : BitVec 64} (h : ThreadWord tbE i q) :
    (0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088) ∨ (0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000418) ∨
      (0x10000420 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat)) := by
  rcases h with h | ⟨h0, l, hl, h⟩
  · have := idR hi h; omega
  · exact .inr (.inr (startR h0 hi hl h))

/-- What a worker's start writes, by address. -/
theorem startMem2 {q : BitVec 64} (h : StartMem σ2 2 tbE q) : (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) ∨ (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨
    (0x10000420 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat)) := by
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩
  · obtain rfl : i = 1 := by omega
    exact .inr (.inl (rg (A := 0x10000350) (n := 48) h (by decide)))
  · exact .inr (.inr (startR h0 hi hl h))
  · obtain ⟨a, h1, h2, h3⟩ := host_startStatics l hl
    rw [h3] at h
    have := rg h (by omega)
    omega

theorem late2 {q : BitVec 64} (h : LateMem σ2 2 tbE q) : (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) ∨ (0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨
    (0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat)) := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · have := startMem2 h; omega
  · have := idR hi h; omega

/-- What the pool's threads may write, by address. -/
theorem free2 {q : BitVec 64} (h : LateFree σ2 wE 2 tbE q) : (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) ∨ (0x10000328 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨
    (0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat)) := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · have := late2 h; omega
  · obtain rfl : i = 1 := by omega
    have := rg (A := 0x10000328) (n := 24) h (by decide)
    omega

theorem ro2 {q : BitVec 64} (h : ThreadRo q) : 0xA068 ≤ q.toNat ∧ q.toNat < 0xB500 := by
  rcases h with h | ⟨l, hl, h⟩
  · have := host_threadReads h; omega
  · simp only [threadTlsIndexes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rw [host_currentIdx] at h; have := rg (A := 0xB340) (n := 16) h (by decide); omega
    · rw [host_hooksIdx] at h; have := rg (A := 0xB040) (n := 16) h (by decide); omega
    · rw [host_imgs.2.2.2.2.2.2.2.2.1] at h; have := rg (A := 0xB360) (n := 16) h (by decide); omega

theorem widCell_eq : widCell = BitVec.ofNat 64 0x30000080 := by
  unfold widCell; rw [host_wid]; decide

theorem widR {q : BitVec 64} (h : InRange widCell 8 q) : 0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088 := by
  rw [widCell_eq] at h
  exact rg h (by decide)

theorem statR {q : BitVec 64} (h : DispatchStatics widCell q) : (0x8000 ≤ q.toNat ∧ q.toNat < 0x8014) ∨ (0x8800 ≤ q.toNat ∧ q.toNat < 0x880C) ∨
    (0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088) := by
  rcases h with h | h | h
  · rw [host_topo] at h; exact .inl (rg (A := 0x8000) (n := 20) h (by decide))
  · rw [host_pool] at h; exact .inr (.inl (rg (A := 0x8800) (n := 12) h (by decide)))
  · exact .inr (.inr (widR h))

theorem panR {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) : 0x9800 ≤ q.toNat ∧ q.toNat < 0x9808 := by
  rw [host_panic] at h
  exact rg (A := 0x9800) (n := 8) h (by decide)

/-- A byte off the scratches, the GOT and the heap's own bytes is off the runtime. -/
theorem offRt {q : BitVec 64} (h1 : ¬ σ2.own q) (h2 : q.toNat < 0xA000 ∨ 0xA068 ≤ q.toNat)
    (h3 : ¬ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x30000028) ∧ ¬ (0x10000390 ≤ q.toNat ∧ q.toNat < 0x100003B8)) :
    OffRt σ2 2 tbE 0 lines q := by
  refine ⟨h1, fun l hl i hi h ↦ ?_, fun i hi h ↦ ?_⟩
  · have := gotAddr_bounds hl hi
    rw [inRange_iff (by have := q.isLt; omega)] at h
    omega
  · have := cellR hi (h.resolve_right no_line)
    omega

/-! ## The site's memory -/

section
variable [End]

/-- The site's memory at its opening store. -/
def sm : DataMem := put (put (put (put (put End.e.dmem 0x10000100#64 0#64) 0x10000200#64 0#64) 0x10000280#64 0x9000#64) 0x10000288#64 0x9100#64) 0x10000290#64 2#64

/-- **The site's state at its opening store**: the counter and `Pool::exited` are reset, the job is stored. -/
def o : MachineData := { End.e with regs := (End.e.regs.set64 .rcx 0#64).set64 .rdi pE, dmem := sm }

/-- **The sequential view of the call of `drain`.** -/
def m : MachineData := view o

theorem m_mem : m.dmem = put (put sm 0x10000180#64 0#64) 0x40000008#64 (sa 9).toBitVec := by
  have h1 : reg o .rbx = pE := End.rbx
  have h2 : rspOf o = 0x40000010#64 := End.rsp
  show put (put sm (reg o .rbx + 256#64) 0#64) (rspOf o - 8#64) (sa 9).toBitVec = _
  rw [h1, h2]
  rfl

theorem m_rsp : rspOf m = 0x40000008#64 := by
  show rspOf o - 8#64 = _
  rw [show rspOf o = 0x40000010#64 from End.rsp]; rfl

theorem m_rdi : reg m .rdi = pE := rfl
theorem m_rbx : reg m .rbx = pE := End.rbx
theorem m_r12 : reg m .r12 = 0x8000000000000000#64 := End.r12
theorem m_df : m.df = false := End.df

/-- What the site writes before `drain`. -/
abbrev Wr (n : Nat) : Prop := (0x10000100 ≤ n ∧ n < 0x10000108) ∨ (0x10000180 ≤ n ∧ n < 0x10000188) ∨ (0x10000200 ≤ n ∧ n < 0x10000208) ∨
  (0x10000280 ≤ n ∧ n < 0x10000298) ∨ (0x40000008 ≤ n ∧ n < 0x40000010)

theorem sm_out {q : BitVec 64} (h : ¬ ((0x10000100 ≤ q.toNat ∧ q.toNat < 0x10000108) ∨ (0x10000200 ≤ q.toNat ∧ q.toNat < 0x10000208) ∨
    (0x10000280 ≤ q.toNat ∧ q.toNat < 0x10000298))) : sm.get? q = End.e.dmem.get? q := by
  unfold sm
  rw [put_out fun h' ↦ by have := rg (A := 0x10000290) (n := 8) h' (by decide); omega,
    put_out fun h' ↦ by have := rg (A := 0x10000288) (n := 8) h' (by decide); omega,
    put_out fun h' ↦ by have := rg (A := 0x10000280) (n := 8) h' (by decide); omega,
    put_out fun h' ↦ by have := rg (A := 0x10000200) (n := 8) h' (by decide); omega,
    put_out fun h' ↦ by have := rg (A := 0x10000100) (n := 8) h' (by decide); omega]

theorem m_out {q : BitVec 64} (h : ¬ Wr q.toNat) : m.dmem.get? q = End.e.dmem.get? q := by
  rw [m_mem, put_out fun h' ↦ by have := rg (A := 0x40000008) (n := 8) h' (by decide); unfold Wr at h; omega,
    put_out fun h' ↦ by have := rg (A := 0x10000180) (n := 8) h' (by decide); unfold Wr at h; omega]
  exact sm_out (by unfold Wr at h; omega)

theorem sm_kept : Kept End.e.dmem sm := fun q h ↦ put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q h))))

theorem m_some {q : BitVec 64} (h : q.toNat < 0x40001000) : (m.dmem.get? q).isSome := by
  rw [m_mem]
  exact put_kept _ _ _ q (put_kept _ _ _ q (sm_kept q (End.kept q h)))

theorem mapped (A n : Nat) (h : A + n ≤ 0x40001000) : Mapped m.dmem (BitVec.ofNat 64 A) n := fun i hi ↦
  m_some (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)

omit [End] in
theorem ofN {A i : Nat} (h : A + i < 2 ^ 64) : (BitVec.ofNat 64 A + BitVec.ofNat 64 i).toNat = A + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- A word of the setup's end that the site does not write. -/
theorem old {A n v : Nat} (h : WordAt End.e.dmem (BitVec.ofNat 64 A) n v) (hd : ∀ i < n, ¬ Wr (A + i)) (hA : A + n < 2 ^ 64) :
    WordAt m.dmem (BitVec.ofNat 64 A) n v :=
  h.of_agree fun i hi ↦ m_out (by rw [ofN (by omega)]; exact hd i hi)

/-- A word that the setup stored. -/
theorem stw {b n v : Nat} (h : WordAt End.e.dmem (BitVec.ofNat 64 hE + BitVec.ofNat 64 b) n v) : WordAt End.e.dmem (BitVec.ofNat 64 (hE + b)) n v := by
  rwa [← BitVec.ofNat_add] at h

/-- A byte off the heap that neither the setup nor the site writes. -/
theorem low_get {q : BitVec 64} (h : q.toNat < 0x8800 ∨ (0x8810 ≤ q.toNat ∧ q.toNat < 0x9200) ∨ (0x9208 ≤ q.toNat ∧ q.toNat < 0x10000000) ∨
    (0x20000000 ≤ q.toNat ∧ q.toNat < 0x40000008)) : m.dmem.get? q = SetupRun.mem.get? q :=
  (m_out (by unfold Wr; omega)).trans (End.low q (by omega) (fun h' ↦ by have := rg (A := 0x8800) (n := 16) h' (by decide); omega)
    fun h' ↦ by have := rg (A := 0x9200) (n := 8) h' (by decide); omega)

/-- A word off the heap, as at the setup's entry. -/
theorem low_word {a : BitVec 64} {n v : Nat} (h : WordAt SetupRun.mem a n v) (hd : ∀ i < n, (a + BitVec.ofNat 64 i).toNat < 0x8800 ∨
    (0x8810 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0x9200) ∨
    (0x9208 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0x10000000) ∨
    (0x20000000 ≤ (a + BitVec.ofNat 64 i).toNat ∧ (a + BitVec.ofNat 64 i).toNat < 0x40000008)) : WordAt m.dmem a n v :=
  h.of_agree fun i hi ↦ low_get (hd i hi)

omit [End] in
theorem put_skip {d : DataMem} {A B n v : Nat} {x : BitVec 64} (h : WordAt d (BitVec.ofNat 64 A) n v) (hd : A + n ≤ B ∨ B + 8 ≤ A)
    (hA : A + n < 2 ^ 64) (hB : B + 8 < 2 ^ 64) : WordAt (put d (BitVec.ofNat 64 B) x) (BitVec.ofNat 64 A) n v :=
  h.of_agree fun i hi ↦ put_out fun h' ↦ by
    have := rg h' hB
    rw [ofN (by omega)] at this
    omega

theorem w_cnt : WordAt m.dmem 0x10000100#64 8 0 := by
  rw [m_mem]
  exact put_skip (put_skip (put_skip (put_skip (put_skip (put_skip (put_word _ _ 0#64) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem w_exited : WordAt m.dmem 0x10000200#64 8 0 := by
  rw [m_mem]
  exact put_skip (put_skip (put_skip (put_skip (put_skip (put_word _ _ 0#64) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem w_data : WordAt m.dmem 0x10000280#64 8 0x9000 := by
  rw [m_mem]
  exact put_skip (put_skip (put_skip (put_skip (put_word _ _ 0x9000#64) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem w_vtable : WordAt m.dmem 0x10000288#64 8 0x9100 := by
  rw [m_mem]
  exact put_skip (put_skip (put_skip (put_word _ _ 0x9100#64) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)

theorem w_tasks : WordAt m.dmem 0x10000290#64 8 2 := by
  rw [m_mem]
  exact put_skip (put_skip (put_word _ _ 2#64) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem w_entry : WordAt m.dmem 0x10000180#64 8 0 := by
  rw [m_mem]
  exact put_skip (put_word _ _ 0#64) (by decide) (by decide) (by decide)

theorem w_ret : WordAt m.dmem 0x40000008#64 8 (sa 9).toBitVec.toNat := by
  rw [m_mem]
  exact put_word _ _ _

theorem m_ret : retOf m = sa 9 := by
  have h := w_ret
  rw [← m_rsp] at h
  exact (retOf_word h).trans (Int64.ofBitVec_toBitVec _)

theorem w_shut : WordAt o.dmem 0x10000180#64 8 (2 ^ 64 - 1) :=
  (show WordAt End.e.dmem (BitVec.ofNat 64 0x10000180) 8 (2 ^ 64 - 1) from stw (b := 272) End.st.en).of_agree fun i hi ↦ sm_out (by rw [ofN (by omega)]; omega)

theorem w_workers : WordAt m.dmem 0x100002C0#64 8 0x10000310 := old (stw (b := 592) End.st.wk) (by decide) (by decide)
theorem w_len : WordAt m.dmem 0x100002C8#64 8 2 := old (stw (b := 600) End.st.wl) (by decide) (by decide)
theorem w_dlock : WordAt m.dmem 0x10000298#64 5 0 := old (stw (b := 552) End.st.l1) (by decide) (by decide)
theorem w_plock : WordAt m.dmem 0x100002A0#64 5 0 := old (stw (b := 560) End.st.l2) (by decide) (by decide)
theorem w_payload : WordAt m.dmem 0x100002A8#64 8 0 := old (stw (b := 568) End.st.pl) (by decide) (by decide)
theorem w_pool : WordAt m.dmem 0x8800#64 8 0x10000080 := by
  have h := End.st.po
  rw [show poolW + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x8800 by decide] at h
  exact old h (by decide) (by decide)
theorem w_poolOnce : WordAt m.dmem 0x8808#64 4 0 := by
  have h := End.st.on
  rw [show poolW + BitVec.ofNat 64 8 = BitVec.ofNat 64 0x8808 by decide] at h
  exact old h (by decide) (by decide)

/-- Both workers' `Once` words are `3`: no thread of the pool has set its handle. -/
theorem once2 {i : Nat} (hi : i < 2) : WordAt m.dmem (onceAddr wE i) 4 3 := by
  match i, hi with
  | 0, _ => exact old (stw (b := 680) End.st.o0) (by decide) (by decide)
  | 1, _ => exact old (stw (b := 704) End.st.o1) (by decide) (by decide)

theorem not_started {i : Nat} (hi : i < 2) : ¬ WordAt m.dmem (onceAddr wE i) 4 0 := fun h ↦ absurd (WordAt.eq h (once2 hi)) (by decide)

omit [End] in
/-- The pool's memory, by address, in a memory where worker `1` has not started, or has at its record. -/
theorem poolMem2 {d : DataMem} (h0 : ¬ WordAt d (onceAddr wE 0) 4 0) (h1 : WordAt d (onceAddr wE 1) 4 0 → threadOf d wE 1 = recA) {q : BitVec 64}
    (h : PoolMem pE wE 2 d q) : (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) ∨
      (WordAt d (onceAddr wE 1) 4 0 ∧ 0x10000378 ≤ q.toNat ∧ q.toNat < 0x1000037C) := by
  rcases h.2 with h | h | ⟨i, hi, hw, h⟩
  · exact .inl (rg (A := 0x10000080) (n := 640) h (by decide))
  · exact .inr (.inl (rg (A := 0x10000310) (n := 48) h (by decide)))
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact absurd hw h0
    · have e : BitVec.ofNat 64 (wordOf d (wE + BitVec.ofNat 64 (workerBytes * 1)) 8) = recA := h1 hw
      rw [e] at h
      exact .inr (.inr ⟨hw, rg (A := 0x10000378) (n := 4) h (by decide)⟩)

theorem poolMemM {q : BitVec 64} (h : PoolMem pE wE 2 m.dmem q) :
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340) :=
  (poolMem2 (not_started (by decide)) (fun h ↦ absurd h (not_started (by decide))) h).imp_right fun h ↦
    h.resolve_right fun h ↦ not_started (by decide) h.1

/-! ## The runtime, the scratches and the image at the call -/

theorem offM {q : BitVec 64} (h : σ2.own q) : m.dmem.get? q = End.e.dmem.get? q := m_out (by have := own2 h; unfold Wr; omega)

theorem rtM : RtAt (wrt 64) σ2 m.dmem :=
  rtAt_congr End.rt (fun q h ↦ offM h) (fun b hb q h ↦ m_some (by have := live2 hb h; omega)) fun l hl i hi ↦
    m_out (by have := gotAddr_bounds hl hi; unfold Wr; omega)

theorem heapM : HeapInv σ2 m.dmem 0x100004C0 := by
  obtain ⟨h, hi⟩ := rtM.1
  have hb := End.st.bu
  rw [show bumpW + BitVec.ofNat 64 0 = BitVec.ofNat 64 0x10000000 by decide] at hb
  have hb := old hb (by decide) (by decide)
  obtain rfl : h = 0x100004C0 := (WordAt.eq hi.bump hb).trans (by decide)
  exact hi

theorem lowT {A n v : Nat} (h : WordAt SetupRun.mem (BitVec.ofNat 64 A) n v) (hA : 0x20000000 ≤ A ∧ A + n ≤ 0x40000008) :
    WordAt m.dmem (BitVec.ofNat 64 A) n v :=
  low_word h fun i hi ↦ by rw [ofN (by omega)]; omega

theorem tls2 : TlsScratch σ2 2 tbE 0 lines m.dmem := by
  intro i hi
  have ci {i : Nat} (hi : i < 2) {p : BitVec 64} (h : InScratch (scratchCell (tbE i) 0) (lines i) p) := cellR hi (h.resolve_right no_line)
  refine ⟨?_, fun h ↦ absurd h (by simp [lines, scratchEmpty]), fun j hj hij p hp hq ↦ ?_, fun p hp ↦ ⟨fun h ↦ ?_, no_line⟩, rfl,
    fun p hp ↦ ⟨m_some ?_, fun h ↦ ?_, fun j hj h ↦ ?_⟩, fun p hp b hb h ↦ ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · have w := @SetupRun.word
      rw [show scratchCell (tbE 0) 0 = BitVec.ofNat 64 0x30000000 by decide]
      exact ⟨lowT (w _ 8 0 (by decide) (by decide) (by decide)) (by decide), lowT (w 0x30000008 8 0 (by decide) (by decide) (by decide)) (by decide),
        lowT (w 0x30000010 8 0x40 (by decide) (by decide) (by decide)) (by decide),
        ⟨0, lowT (w 0x30000018 8 0 (by decide) (by decide) (by decide)) (by decide), Nat.le_refl _⟩,
        ⟨0, lowT (w 0x30000020 1 0 (by decide) (by decide) (by decide)) (by decide), .inl rfl⟩, by decide, by unfold NoWrap; decide,
        fun _ h ↦ absurd h (Nat.not_lt_zero _), mapped 0x30000000 40 (by decide), by unfold NoWrap; decide⟩
    · rw [show scratchCell (tbE 1) 0 = BitVec.ofNat 64 0x10000390 by decide]
      exact ⟨old (stw (b := 800) End.st.s0) (by decide) (by decide), old (stw (b := 808) End.st.s1) (by decide) (by decide),
        old (stw (b := 816) End.st.s2) (by decide) (by decide), ⟨0, old (stw (b := 824) End.st.s3) (by decide) (by decide), Nat.le_refl _⟩,
        ⟨1, old (stw (b := 832) End.st.s4) (by decide) (by decide), .inr rfl⟩, by decide, by unfold NoWrap; decide,
        fun _ h ↦ absurd h (Nat.not_lt_zero _), mapped 0x10000390 40 (by decide), by unfold NoWrap; decide⟩
  · have := ci hi hp
    have := ci hj hq
    omega
  · have := cellR hi hp
    have := own2 h
    omega
  · have := threadR hi hp; omega
  · have := threadR hi hp
    have := own2 h
    omega
  · have := threadR hi hp
    have := cellR hj h
    omega
  · have := live2 hb h
    rcases hp with hp | hp
    · have := cellR hi hp; omega
    · have := threadR hi hp; omega

theorem image2 : ThreadImage m.dmem := by
  obtain ⟨-, i1, i2, v1, v2, -⟩ := SetupRun.worker_pre
  have h9 := host_imgs.2.2.2.2.2.2.2.2.1
  have g : ∀ {A n v : Nat}, WordAt SetupRun.mem (BitVec.ofNat 64 A) n v → 0xA000 ≤ A ∧ A + n ≤ 0xB500 → WordAt m.dmem (BitVec.ofNat 64 A) n v :=
    fun h hA ↦ low_word h fun i hi ↦ by rw [ofN (by omega)]; omega
  unfold ThreadImage
  rw [host_startVtable] at v1 ⊢
  rw [host_handleVtable] at v2 ⊢
  rw [host_currentIdx] at i1
  rw [h9] at i2
  refine ⟨fun l hl ↦ ?_, g (A := 0xB398) v1 (by decide), g (A := 0xB3E0) v2 (by decide), fun l hl ↦ ?_⟩
  · have hs : l ∈ slotSyms := List.mem_append_left _ (List.mem_append_right _ hl)
    have h := SetupRun.slot_word hs
    obtain ⟨j, hj, -, e⟩ := host_slots l hs
    rw [e] at h ⊢
    exact g h (by omega)
  · simp only [threadTlsIndexes, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rw [host_currentIdx]; exact g (A := 0xB348) i1 (by decide)
    · rw [host_hooksIdx]; exact g (A := 0xB048) (SetupRun.word 0xB048 8 0 (by decide) (by decide) (by decide)) (by decide)
    · rw [h9]; exact g (A := 0xB368) i2 (by decide)

omit [End] in
theorem startApart2 : StartApart σ2 2 tbE := by
  refine ⟨fun q hq w hw h ↦ ?_, fun w h0 hw ↦ ?_⟩
  · have := startMem2 hq
    have := idR hw h
    omega
  · obtain rfl : w = 1 := by omega
    rw [host_wid]; unfold NoWrap; decide

/-- **The threads' start memory is ready.** -/
theorem startReady2 : StartReady σ2 2 tbE m.dmem := fun _ ↦
  ⟨fun q hq ↦ m_some (by rcases hq with hq | hq; · have := startMem2 hq; omega
                         · have := ro2 hq; omega), startApart2, image2⟩

/-! ## `drain`'s call -/

/-- The job: `pairJob` with its data at `0x9000`: a word for each of its two tasks, the `Once` word at `0x9010`, the value at
`0x9018`, and at `0x9040` the closure's code. -/
def job : Job := ⟨0x9000#64, 0x9100#64, 2, 0x400000⟩

theorem scr {q : BitVec 64} (h : scratch m (512 + drainFrame) q) : 0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000008 := by
  unfold scratch at h
  rw [m_rsp] at h
  exact rg (A := 0x3FFFFD88) (n := 640) h (by decide)

theorem scr' {q : BitVec 64} (h : 0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000008) : scratch m (512 + drainFrame) q := by
  unfold scratch
  rw [m_rsp]
  exact rgN' (A := 0x3FFFFD88) (n := 640) h (by decide)

theorem scrRet {q : BitVec 64} (h : scratchRet m (512 + drainFrame) q) : 0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000010 := by
  unfold scratchRet at h
  rw [m_rsp] at h
  exact rg (A := 0x3FFFFD88) (n := 648) h (by decide)

theorem idsOk2 : WorkerIdsOk 512 2 tbE 0 widCell σ2 lines m := fun i hi q hq ↦ by
  have h1 := idR hi hq
  refine ⟨offRt (fun h ↦ by have := own2 h; omega) (by omega) (by omega), m_some (by omega), fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := scrRet h; omega
  · have := rg (A := 0x10000100) (n := 8) h (by decide); omega
  · have := widR h
    obtain rfl : i = 0 := by omega
    rfl

theorem topo2 : TopologyAt 2 m.dmem := by
  unfold TopologyAt
  rw [host_topo]
  have w := @SetupRun.word
  exact ⟨2, 0, low_word (w 0x8000 8 2 (by decide) (by decide) (by decide)) (by decide), low_word (w 0x8008 8 0 (by decide) (by decide) (by decide)) (by decide),
    low_word (w 0x8010 4 0 (by decide) (by decide) (by decide)) (by decide), rfl, by decide⟩

theorem w_wid : WordAt m.dmem widCell 8 0 := by
  rw [widCell_eq]
  exact lowT (SetupRun.word 0x30000080 8 0 (by decide) (by decide) (by decide)) (by decide)

theorem drainPre2 : DrainPre 512 2 job widCell 0 0 m := by
  refine ⟨?_, by rw [m_rsp]; decide, topo2, by rw [m_rdi]; unfold NoWrap; decide, w_cnt, ⟨by decide, w_data, w_vtable, w_tasks,
    low_word (SetupRun.word 0x9128 8 0x400000 (by decide) (by decide) (by decide)) (by decide), by unfold NoWrap; decide⟩, w_wid, by decide, m_df⟩
  unfold StackOk
  rw [m_rsp]
  exact ⟨by decide, by decide, mapped 0x3FFFFD88 648 (by decide)⟩

/-- **The late worker's record is a live block**, though the worker has not started. -/
theorem poolLive2 : PoolLive σ2 pE wE 2 m.dmem := by
  refine ⟨by rw [live_eq2]; simp [poolBytes], by rw [live_eq2]; simp [workerBytes], fun i hi h ↦ absurd h (not_started hi), fun i h0 hi ↦ ?_⟩
  obtain rfl : i = 1 := by omega
  have : σ2.thr 1 = recA := by decide
  rw [this]
  exact ⟨by rw [live_eq2]; simp [threadBytes], by decide, fun h ↦ absurd h (not_started hi)⟩

omit [End] in
theorem lateOff2 : LateOff σ2 pE wE 2 tbE widCell := fun _ q hq ↦ by
  have h := late2 hq
  refine ⟨fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_⟩
  · have := rg (A := 0x10000080) (n := 640) h' (by decide); omega
  · have := rg (A := 0x10000310) (n := 48) h' (by decide); omega
  · have := statR h'; omega
  · have := panR h'; omega

/-- **The pool is there.** -/
theorem there2 : PoolThere 512 2 tbE 0 widCell σ2 lines job wE m where
  two := by decide
  align := by rw [m_rdi]; decide
  array := ⟨w_workers, w_len⟩
  live := poolLive2
  start := startReady2
  made i h0 hi := by
    obtain rfl : i = 1 := by omega
    decide
  ids := idsOk2
  far q hq := by
    have h : ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000300) ∨ (0x10000310 ≤ q.toNat ∧ q.toNat < 0x10000340)) ∨ ((0x8000 ≤ q.toNat ∧ q.toNat < 0x9900) ∨
        (0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088)) ∨ ((0x10000350 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨
        (0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000490 ∧ (q.toNat < 0x10000428 ∨ 0x10000430 ≤ q.toNat))) ∨ (0xA068 ≤ q.toNat ∧ q.toNat < 0xB500) := by
      rcases hq with h | h | h | h | h
      · exact .inl (poolMemM h)
      · have := statR h; omega
      · have := panR h; omega
      · have := late2 h; omega
      · have := ro2 h; omega
    exact ⟨offRt (fun h ↦ by have := own2 h; omega) (by omega) (by omega), fun h ↦ by have := scrRet h; omega⟩
  apart q hq := by
    have := poolMemM hq
    exact ⟨fun h ↦ by have := statR h; omega, fun h ↦ by have := panR h; omega⟩
  late := lateOff2
  ro q hq := by
    have := ro2 hq
    exact ⟨fun h ↦ by have := poolMemM h; omega, fun h ↦ by have := late2 h; omega⟩
  vtable q hq := by
    have := rg (A := 0x9128) (n := 8) hq (by decide)
    exact ⟨fun h ↦ by have := own2 h; omega, fun i hi h ↦ by have := cellR hi (h.resolve_right no_line); omega, fun h ↦ by have := scrRet h; omega,
      fun h ↦ by have := poolMemM h; omega, fun h ↦ by have := late2 h; omega⟩

omit [End] in
theorem cellsGot2 : CellsGot 2 tbE 0 := fun i hi ↦
  ⟨fun l hl k hk h ↦ by have := cellR hi h; have := gotAddr_bounds hl hk; omega,
    fun p hp l hl k hk h ↦ by
      have := threadR hi hp
      have := gotAddr_bounds hl hk
      rw [inRange_iff (by omega)] at h
      omega⟩

/-- **The site meets `QuietOpen`** on the setup's end. -/
theorem open2 : QuietOpen Host.exe (wrt 64) 512 2 wE σ2 (fun _ ↦ False) (fun _ ↦ False) ⟨o, sa 7⟩ m (SiteJ pE m) siteμ := by
  have hsp : rspOf o = 0x40000010#64 := End.rsp
  have hs : ∀ q, InRange (rspOf o - 8#64) 8 q → 0x40000008 ≤ q.toNat ∧ q.toNat < 0x40000010 := fun q hq ↦ by
    rw [hsp] at hq
    exact rg (A := 0x40000008) (n := 8) hq (by decide)
  refine site_open (by decide) (by decide) End.rbx rfl rfl End.df (by rw [hsp]; decide) (fun i hi ↦ ?_) ⟨_, by decide, w_shut⟩ (fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩)
    (fun q hq h ↦ ?_) (by unfold NoWrap; decide)
  · refine sm_kept _ (End.kept _ ?_)
    have := hs _ (inRange_ofNat hi (by decide)); omega
  · have := hs q hq
    have := rg (A := 0x10000080) (n := 640) h (by decide); omega
  · have := hs q hq
    have := rg (A := 0x10000310) (n := 48) h (by decide); omega
  · have := rg (A := 0x10000310) (n := 48) hq (by decide)
    have := rg (A := 0x10000080) (n := 640) h (by decide); omega

/-- **The site meets `QuietWait`.** -/
theorem wait2 : QuietWait Host.exe pE (fun _ ↦ False) m (SiteJ pE m) (sa 15) (SiteI pE m) := site_wait (by decide) m_rbx m_r12 m_ret

/-- **From the setup's return to the opening store.** -/
theorem site_head : Eventually (step1 Host.exe) (fun st ↦ st = ⟨o, sa 7⟩) ⟨End.e, sa 0⟩ := by
  have nx : ∀ {s : MachineData} {k : Nat} {s' : MachineData}, step1In Host.exe (fun _ ↦ True) (fun _ ↦ True) ⟨s, sa k⟩ (fun st ↦ st = ⟨s', sa (k + 1)⟩) →
      Eventually (step1 Host.exe) (fun st ↦ st = ⟨o, sa 7⟩) ⟨s', sa (k + 1)⟩ → Eventually (step1 Host.exe) (fun st ↦ st = ⟨o, sa 7⟩) ⟨s, sa k⟩ :=
    fun h h' ↦ .step _ _ (allIn_all h) fun _ e ↦ e ▸ h'
  have km : ∀ {d : DataMem} (A : Nat), Kept End.e.dmem d → A + 8 ≤ 0x40001000 → Mapped d (BitVec.ofNat 64 A) 8 := fun A hk hA i hi ↦
    hk _ (End.kept _ (by rw [ofN (by omega)]; omega))
  let r1 := End.e.regs.set64 .rcx 0#64
  have hb : r1.get64 .rbx = pE := End.rbx
  refine nx (s' := { End.e with regs := r1 }) (movi_step (site_at (i := 0) (by decide) rfl) rfl) ?_
  refine nx (s' := { End.e with regs := r1, dmem := _ }) (store_step (site_at (i := 1) (by decide) rfl) (a := 0x10000100#64) (disp_addr hb (by decide))
    (km _ (fun _ h ↦ h) (by decide)) (by unfold NoWrap; decide) (fun _ _ ↦ trivial) rfl) ?_
  refine nx (s' := { End.e with regs := r1, dmem := _ }) (store_step (site_at (i := 2) (by decide) rfl) (a := 0x10000200#64) (disp_addr hb (by decide))
    (km _ (put_kept _ _ _) (by decide)) (by unfold NoWrap; decide) (fun _ _ ↦ trivial) rfl) ?_
  refine nx (s' := { End.e with regs := r1, dmem := _ }) (store_step (site_at (i := 3) (by decide) rfl) (a := 0x10000280#64) (disp_addr hb (by decide))
    (km _ (fun q h ↦ put_kept _ _ _ q (put_kept _ _ _ q h)) (by decide)) (by unfold NoWrap; decide) (fun _ _ ↦ trivial) rfl) ?_
  refine nx (s' := { End.e with regs := r1, dmem := _ }) (store_step (site_at (i := 4) (by decide) rfl) (a := 0x10000288#64) (disp_addr hb (by decide))
    (km _ (fun q h ↦ put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q h))) (by decide)) (by unfold NoWrap; decide) (fun _ _ ↦ trivial) rfl) ?_
  refine nx (s' := { End.e with regs := r1, dmem := _ }) (store_step (site_at (i := 5) (by decide) rfl) (a := 0x10000290#64) (disp_addr hb (by decide))
    (km _ (fun q h ↦ put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q (put_kept _ _ _ q h)))) (by decide)) (by unfold NoWrap; decide) (fun _ _ ↦ trivial) rfl) ?_
  refine nx (s' := o) (lea_step (site_at (i := 6) (by decide) rfl) (v := pE) (disp_addr hb (by decide)) ?_) (.done _ rfl)
  have e13 : r1.get64 .r13 = 0x9000#64 := End.r13
  have e14 : r1.get64 .r14 = 0x9100#64 := End.r14
  have e15 : r1.get64 .r15 = 2#64 := End.r15
  have ec : r1.get64 .rcx = 0#64 := rfl
  let ds := fun a b c d : BitVec 64 ↦ put (put (put (put (put End.e.dmem 0x10000100#64 d) 0x10000200#64 d) 0x10000280#64 a) 0x10000288#64 b) 0x10000290#64 c
  show (⟨{ End.e with regs := r1.set64 .rdi pE, dmem := ds (r1.get64 .r13) (r1.get64 .r14) (r1.get64 .r15) (r1.get64 .rcx) }, sa 7⟩ : MachineState) = _
  rw [e13, e14, e15, ec]
  rfl

end

/-! ## The claims' stacks at any legal place -/

/-- A legal place of the claims' stacks, and the memory with them. -/
class Plc [End] where
  stk : Nat → BitVec 64
  mem : DataMem
  ok : Placed 512 2 stk σ2 m mem

export Plc (stk mem)

section
variable [End] [Plc]

/-- The dispatch of `DrainSpecMachine`, with 512 bytes of stack for a claim, no slot of the site's, and no stop. -/
def D : Disp := ⟨wrt 64, 512, 2, tbE, 0, job, widCell, σ2, lines, 0, m, stk, mem, fun w ↦ tbE w + addrOf workerIdDtpoffLabel,
  WorkerIdsOk 512 2 tbE 0 widCell σ2 lines m, fun _ ↦ False, fun _ ↦ False, fun _ ↦ False⟩

theorem D_wp : D.wp = wE := by
  show BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wE
  rw [show wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8 = 0x10000310 from w_workers.2]

/-- A claim's stack is in `drain`'s own scratch stack, or above all that was mapped. -/
theorem stkR {w : Nat} (hw : w < 2) {q : BitVec 64} (h : D.Stk w q) : (0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000008) ∨ 0x40001000 ≤ q.toNat := by
  rcases (Plc.ok.new w hw q h).2 with h | ⟨h, -⟩
  · exact .inl (scr h)
  · refine .inr (Nat.le_of_not_lt fun hq ↦ ?_)
    have := m_some hq
    rw [Option.isNone_iff_eq_none.1 h] at this
    cases this

theorem loc {q : BitVec 64} (h : D.Local q) : (0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000008) ∨ 0x40001000 ≤ q.toNat ∨
    (0x30000080 ≤ q.toNat ∧ q.toNat < 0x30000088) ∨ (0x10000410 ≤ q.toNat ∧ q.toNat < 0x10000418) ∨
    (0x10000100 ≤ q.toNat ∧ q.toNat < 0x10000108) := by
  rcases h with (⟨w, hw, h⟩ | h) | (h | ⟨-, i, hi, h⟩) | h | ⟨i, h0, hi, hw, -⟩
  · have := stkR hw h; omega
  · exact .inl (scr h)
  · exact .inr (.inr (.inl (widR h)))
  · have := idR hi h; omega
  · have := rg (A := 0x10000100) (n := 8) h (by decide); omega
  · rw [D_wp] at hw
    exact absurd hw (not_started hi)

theorem mem_eq {q : BitVec 64} (h : ¬ D.Local q) : mem.get? q = m.dmem.get? q :=
  Plc.ok.same q fun w hw h' ↦ h (.inl (.inl ⟨w, hw, h'⟩))

theorem mem_some {q : BitVec 64} (h : q.toNat < 0x40001000) : (mem.get? q).isSome := by
  by_cases hs : ∃ w < 2, D.Stk w q
  · obtain ⟨w, hw, hs⟩ := hs
    exact (Plc.ok.new w hw q hs).1
  · rw [Plc.ok.same q fun w hw h' ↦ hs ⟨w, hw, h'⟩]
    exact m_some h

theorem loc_ok {q : BitVec 64} (h : D.Local q) : (mem.get? q).isSome ∧ OffRt σ2 2 tbE 0 lines q := by
  have h1 := loc h
  refine ⟨?_, offRt (fun h ↦ by have := own2 h; omega) (by omega) (by omega)⟩
  rcases h with (⟨w, hw, h⟩ | h) | h | h
  · exact (Plc.ok.new w hw q h).1
  · exact mem_some (by have := scr h; omega)
  · refine mem_some ?_
    rcases h with h | ⟨-, i, hi, h⟩
    · have := widR h; omega
    · have := idR hi h; omega
  · refine mem_some ?_
    rcases h with h | ⟨i, h0, hi, hw, -⟩
    · have := rg (A := 0x10000100) (n := 8) h (by decide); omega
    · rw [D_wp] at hw
      exact absurd hw (not_started hi)

/-- A word off the workers' own bytes, in the machine's memory. -/
theorem mem_word {a : BitVec 64} {n v : Nat} (h : WordAt m.dmem a n v) (hd : ∀ i < n, ¬ D.Local (a + BitVec.ofNat 64 i)) : WordAt mem a n v :=
  h.of_agree fun i hi ↦ mem_eq (hd i hi)

theorem rtAt2 : RtAt (wrt 64) σ2 mem :=
  rtAt_congr rtM (fun q h ↦ mem_eq fun hl ↦ by have := own2 h; have := loc hl; omega) (fun b hb q h ↦ mem_some (by have := live2 hb h; omega))
    fun l hl i hi ↦ mem_eq fun hl' ↦ by have := gotAddr_bounds hl hi; have := loc hl'; omega

theorem heapInv2 : HeapInv σ2 mem 0x100004C0 := heapM.frame fun q h ↦ mem_eq fun hl ↦ by have := own2 h; have := loc hl; omega

/-- A word off the heap, as at the setup's entry. -/
theorem low_mem {A n v : Nat} (h : WordAt SetupRun.mem (BitVec.ofNat 64 A) n v) (hA : 0x9010 ≤ A ∧ A + n ≤ 0x9200) : WordAt mem (BitVec.ofNat 64 A) n v :=
  mem_word (low_word h fun i hi ↦ by rw [ofN (by omega)]; omega) fun i hi hl ↦ by have := loc hl; rw [ofN (by omega)] at this; omega

theorem once_mem : WordAt mem 0x9010#64 4 3 := low_mem (SetupRun.word 0x9010 4 3 (by decide) (by decide) (by decide)) (by decide)
theorem code_mem : WordAt mem 0x9040#64 8 0x500000 := low_mem (SetupRun.word 0x9040 8 0x500000 (by decide) (by decide) (by decide)) (by decide)

/-- What the pool's threads use. -/
theorem barred {q : BitVec 64} (h : D.Barred q) : (0x9200 ≤ q.toNat ∧ q.toNat < 0x9300) ∨ (0xA000 ≤ q.toNat ∧ q.toNat < 0xA068) ∨
    (0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∨ (0x10000420 ≤ q.toNat ∧ q.toNat < 0x10000490) := by
  have hw := D_wp
  rcases h with h | h
  · unfold Disp.PoolBar at h
    rw [hw] at h
    rcases h with h | h | ⟨i, hi, -, h1, -⟩ | h | ⟨-, h⟩
    · have := rg (A := 0x10000080) (n := 640) h (by decide); omega
    · have := poolMemM h; omega
    · exact absurd h1 (not_started hi)
    · have := gotAddr_bounds (l := "__tls_get_addr") (by decide) (i := 0) (by decide)
      rw [show gotAddr "__tls_get_addr" + BitVec.ofNat 64 0 = gotAddr "__tls_get_addr" from BitVec.add_zero _] at this
      have h' := InRange.offset h
      obtain ⟨i, hi, rfl⟩ := h'
      have := gotAddr_bounds (l := "__tls_get_addr") (by decide) hi
      omega
    · have := startMem2 h; omega
  · exact h.elim

/-- What the pool's code reads is off the job's words and the claims' stacks. -/
theorem notFixed {q : BitVec 64} (h1 : (0x9000 ≤ q.toNat ∧ q.toNat < 0x9100) ∨ (0x3FFFFD88 ≤ q.toNat ∧ q.toNat < 0x40000008) ∨ 0x40001000 ≤ q.toNat) :
    ¬ D.Fixed q := fun h ↦ by
  rcases h with h | h | h | ⟨i, hi, h⟩ | h | h | ⟨-, h⟩ | h
  · have := statR h; omega
  · have := rg (A := 0x9128) (n := 8) h (by decide); omega
  · have := panR h; omega
  · have := idR hi h; omega
  · rw [show rspOf D.m = 0x40000008#64 from m_rsp] at h
    have := rg (A := 0x40000008) (n := 8) h (by decide); omega
  · exact h (offRt (q := q) (fun h ↦ by have := own2 h; omega) (by omega) (by omega)).2.1
  · have := ro2 h; omega
  · exact h

end

end ProverAsm.Runtime.LibcWitness.Two

end
