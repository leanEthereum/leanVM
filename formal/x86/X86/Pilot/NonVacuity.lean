module

public import X86.Pilot.Program
public import X86.Cfg.ConcVacuity
public import X86.Code.HostExists
public import X86.Cfg.EndStatement

/-!
# The assumptions are satisfiable

A host of the program (`codeHost`: `X86.Code.host0`, every instruction one byte and every data item at its address in
the binary), a toy allocator (`pool`: one block of
16 bytes at `0x10000`, live when the registry's one byte, at `0x20000`, is 1), and the traps given libc's contracts
(`codeXHost`), and `dispatch` a contract that returns with no task and aborts with some (`dispatchC`). Its `free`
returns (`pool_freeOk`), `malloc(16)` can succeed (`pool_malloc_succeeds`), and any allocation may abort (an
allocation request failed), so `Alloc.Libc` holds (`codeLibc`). A state satisfies
`ToVec.Pre` (`toVecPre`): `toVec`'s assumptions are jointly satisfiable (`nonvacuous`), and from that state every run
returns with `ToVec.Post` or aborts (`toVec_runs`).
-/

namespace X86.NonVacuity

open X86.Alloc X86.AllocModel
open X86.Code (p308Offset)

@[expose] public section

/-! ## A host of the program -/

/-- **The program laid out**: every instruction one byte, every data item at its address in the binary
(`X86.Code.host_exists`). -/
@[instance_reducible] noncomputable def codeHost : Host := X86.Code.host0

/-! ## A toy allocator -/

/-- The block. -/
abbrev blkP : BitVec 64 := 0x10000#64
/-- The registry's byte. -/
abbrev regB : BitVec 64 := 0x20000#64

/-- **A pool of one block**: 16 bytes at `blkP`, live when the byte at `regB` is 1; no stack. -/
@[instance_reducible] def pool : AllocModel where
  base := regB
  size := 1
  base_nw := by unfold NoWrap; decide
  live d p := if d.get? regB = some 1 ∧ p = blkP then some 16 else none
  live_congr h := by
    have h0 := h 0 (by decide)
    simp only [BitVec.add_zero] at h0
    funext p
    simp only [h0]
  stack := 0
  live_null _ := by
    show (if _ then _ else _) = _
    exact ite_eq_right fun h => absurd h.2 (by decide)

/-- A return that changes nothing but RAX and RSP, 8 above. -/
def ret (m : MachineData) (v : BitVec 64) (d : DataMem) : MachineData :=
  { m with regs := (m.regs.set64 .rax v).set64 .rsp (rspOf m + 8#64), dmem := d }

theorem ret_rax (m : MachineData) (v : BitVec 64) (d : DataMem) : reg (ret m v d) .rax = v := by
  simp [ret, reg, Reg64s.get64, Reg64s.set64]

theorem ret_rsp (m : MachineData) (v : BitVec 64) (d : DataMem) : rspOf (ret m v d) = rspOf m + 8#64 := by
  simp [ret, rspOf, Reg64s.get64, Reg64s.set64]

theorem ret_saved (m : MachineData) (v : BitVec 64) (d : DataMem) :
    ∀ r, calleeSaved r = true → reg (ret m v d) r = reg m r := by
  intro r hr
  cases r <;> first | rfl | exact absurd hr (by decide)

theorem get?_filter_insert (d : DataMem) (P : BitVec 64 → Bool) (k : BitVec 64) (v : UInt8) (q : BitVec 64) :
    ((d.filter fun p _ => P p).insert k v).get? q = if k = q then some v else if P q then d.get? q else none := by
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.getElem?_filter',
    beq_iff_eq]
  split
  · rfl
  · cases d[q]? <;> cases P q <;> rfl

local instance (a : BitVec 64) (n : Nat) (q : BitVec 64) : Decidable (InRange a n q) := Nat.decLt _ _

theorem inRange_one {b q : BitVec 64} : InRange b 1 q ↔ q = b := by
  unfold InRange
  constructor
  · intro h
    bv_omega
  · rintro rfl
    simp

/-- **`free` returns** in the pool: null, or the block, its bytes dropped and the registry byte 0. -/
theorem pool_freeOk : letI := pool; ∀ m, FreePre m → ∃ d, FreePost m d ∧ rspOf d = rspOf m + 8#64 := by
  letI := pool
  intro m ⟨_, hp⟩
  by_cases h0 : reg m .rdi = 0
  · refine ⟨ret m 0 m.dmem, ⟨fun _ => ⟨fun _ => rfl, fun _ _ => rfl, ret_saved m 0 _, fun _ _ h => h, rfl⟩,
      fun _ _ hne => absurd h0 hne⟩, ret_rsp m 0 _⟩
  · obtain ⟨n, hl, -⟩ := hp.resolve_left h0
    have hl' : m.dmem.get? regB = some 1 ∧ reg m .rdi = blkP := by
      by_cases hc : m.dmem.get? regB = some 1 ∧ reg m .rdi = blkP
      · exact hc
      · have : AllocModel.live m.dmem (reg m .rdi) = none := by
          show (if _ then _ else _) = _
          rw [ite_eq_right hc]
        rw [this] at hl
        exact nomatch hl
    obtain ⟨hreg, hrdi⟩ := hl'
    let d' : DataMem := (m.dmem.filter fun p _ => !decide (InRange blkP 16 p)).insert regB 0
    have hd : ∀ q, d'.get? q = if regB = q then some 0 else if InRange blkP 16 q then none else m.dmem.get? q := by
      intro q
      rw [get?_filter_insert]
      by_cases hq : InRange blkP 16 q <;> simp [hq]
    have hlive : ∀ q, AllocModel.live d' q = none := by
      intro q
      show (if _ then _ else _) = _
      rw [ite_eq_right]
      rw [hd, ite_eq_left rfl]
      exact fun h => absurd h.1 (by decide)
    refine ⟨ret m 0 d', ⟨fun h => absurd h h0, fun n hn _ => ?_⟩, ret_rsp m 0 _⟩
    have hn16 : n = 16 := by
      have : AllocModel.live m.dmem (reg m .rdi) = some 16 := by
        show (if _ then _ else _) = _
        rw [ite_eq_left ⟨hreg, hrdi⟩]
      rw [this] at hn
      exact (Option.some.inj hn).symm
    subst hn16
    rw [hrdi]
    have hnb : ∀ q, InRange blkP 16 q → regB ≠ q := by
      intro q hq he
      subst he
      exact absurd hq (by decide)
    refine ⟨fun i hi => ?_, hlive _, fun q hqp => ?_, fun q hq => ?_, ret_saved m 0 _, fun q hq hs => ?_, rfl⟩
    · have hin : InRange blkP 16 (blkP + BitVec.ofNat 64 i) := by
        unfold InRange
        bv_omega
      show d'.get? _ = none
      rw [hd, ite_eq_right (hnb _ hin), ite_eq_left hin]
    · show AllocModel.live d' q = _
      rw [hlive q]
      show none = (if _ then _ else _)
      rw [ite_eq_right]
      exact fun h => hqp h.2
    · show d'.get? q = m.dmem.get? q
      have hb : regB ≠ q := fun he => hq (.inr (.inl (inRange_one.mpr he.symm)))
      rw [hd, ite_eq_right hb, ite_eq_right fun h => hq (.inl h)]
    · show (d'.get? q).isSome
      rw [hd]
      by_cases hb : regB = q
      · rw [ite_eq_left hb]; rfl
      · rw [ite_eq_right hb, ite_eq_right hq]; exact hs

/-! ## Memory with bytes added -/

/-- `n` zero bytes from `a`, added to `d`. -/
def fill (d : DataMem) (a : BitVec 64) : Nat → DataMem
  | 0 => d
  | n + 1 => (fill d a n).insert (a + BitVec.ofNat 64 n) 0

theorem inRange_succ {a q : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) :
    InRange a (n + 1) q ↔ InRange a n q ∨ a + BitVec.ofNat 64 n = q := by
  unfold InRange
  constructor
  · intro h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact .inl h
    · right
      bv_omega
  · rintro (h | rfl)
    · omega
    · bv_omega

theorem fill_get (d : DataMem) (a q : BitVec 64) :
    ∀ n, n < 2 ^ 64 → (fill d a n).get? q = if InRange a n q then some 0 else d.get? q
  | 0, _ => by simp [fill, InRange]
  | n + 1, hn => by
    rw [fill, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?,
      fill_get d a q n (by omega)]
    by_cases he : a + BitVec.ofNat 64 n = q
    · simp [he, (inRange_succ (q := q) (a := a) (by omega)).mpr (.inr he)]
    · have : InRange a (n + 1) q ↔ InRange a n q := by
        rw [inRange_succ (by omega)]
        exact ⟨fun h => h.resolve_right he, .inl⟩
      simp only [beq_iff_eq, he, ite_false, this]

theorem fill_mapped (d : DataMem) (a : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) : Mapped (fill d a n) a n :=
  fun i hi => by
    rw [fill_get d a _ n hn, ite_eq_left (by unfold InRange; bv_omega)]
    rfl

theorem fill_keep {d : DataMem} {a q : BitVec 64} {n : Nat} (hn : n < 2 ^ 64) (h : (d.get? q).isSome) :
    ((fill d a n).get? q).isSome := by
  rw [fill_get d a q n hn]
  split
  · rfl
  · exact h

theorem Mapped.fill {d : DataMem} {b : BitVec 64} {k : Nat} (h : Mapped d b k) (a : BitVec 64) {n : Nat}
    (hn : n < 2 ^ 64) : Mapped (fill d a n) b k := fun i hi => fill_keep hn (h i hi)

/-! ## `malloc` can succeed in the pool -/

/-- `malloc(16)` with 8 bytes of stack. -/
def mState : MachineData := { regs := { rsp := 0x30100, rdi := 16 }, dmem := fill ∅ 0x30100#64 8 }

/-- Its success: the block, its registry byte 1. -/
def mOut : MachineData := ret mState blkP ((fill mState.dmem blkP 16).insert regB 1)

theorem mOut_get (q : BitVec 64) :
    mOut.dmem.get? q = if regB = q then some 1 else if InRange blkP 16 q then some 0 else mState.dmem.get? q := by
  show ((fill mState.dmem blkP 16).insert regB 1).get? q = _
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?,
    fill_get _ _ _ _ (by decide)]
  simp only [beq_iff_eq]

theorem mState_get (q : BitVec 64) : mState.dmem.get? q = if InRange 0x30100#64 8 q then some 0 else none := by
  show (fill ∅ 0x30100#64 8).get? q = _
  rw [fill_get _ _ _ _ (by decide)]
  simp

/-- **`malloc(16)` can succeed** in the pool: a state of its precondition with a successful return. -/
theorem pool_malloc_succeeds : letI := pool;
    MallocPre mState ∧ Success MallocPost mState mOut ∧ rspOf mOut = rspOf mState + 8#64 := by
  letI := pool
  have hrax : reg mOut .rax = blkP := ret_rax _ _ _
  have hrdi : (reg mState .rdi).toNat = 16 := by decide +kernel
  have hlive : ∀ q, AllocModel.live mState.dmem q = none := by
    intro q
    show (if _ then _ else _) = _
    rw [ite_eq_right]
    rw [mState_get, ite_eq_right (by decide +kernel)]
    exact fun h => nomatch h.1
  have hblk : ∀ i < 16, InRange blkP 16 (blkP + BitVec.ofNat 64 i) := fun i hi => by unfold InRange; bv_omega
  have hnreg : ∀ i < 16, regB ≠ blkP + BitVec.ofNat 64 i := fun i hi => by bv_omega
  have hwin : win mState = 0x30100#64 := by decide +kernel
  have h0 : AllocModel.stack = 0 := rfl
  refine ⟨⟨by decide +kernel, fun i hi => ?_, by unfold NoWrap; decide +kernel, by unfold Apart; decide +kernel,
    rfl⟩,
    ⟨⟨fun h => absurd (hrax.symm.trans h) (by decide), fun _ => ?_, ret_saved _ _ _, fun q h => ?_, rfl⟩,
      by rw [hrax]; decide⟩, ret_rsp _ _ _⟩
  · rw [h0] at hi
    rw [hwin, mState_get, ite_eq_left (by unfold InRange; bv_omega)]
    rfl
  · rw [hrax, hrdi]
    refine ⟨⟨by unfold NoWrap; decide, fun i hi => ?_, fun i hi => ?_, by unfold Apart; decide +kernel⟩,
      by decide, ⟨?_, fun q hq => ?_, hlive _⟩, fun q hq => ?_⟩
    · rw [mState_get, ite_eq_right (by unfold InRange; bv_omega)]
    · rw [mOut_get, ite_eq_right (hnreg i hi), ite_eq_left (hblk i hi)]
      rfl
    · show (if _ then _ else _) = _
      rw [ite_eq_left ⟨by rw [mOut_get, ite_eq_left rfl], rfl⟩]
    · rw [hlive q]
      show (if _ then _ else _) = _
      rw [ite_eq_right]
      exact fun h => hq h.2
    · have hb : regB ≠ q := fun he => hq (.inr (.inl (inRange_one.mpr he.symm)))
      rw [mOut_get, ite_eq_right hb, ite_eq_right fun h => hq (.inl h)]
  · rw [mOut_get]
    split
    · rfl
    · split
      · rfl
      · exact h

/-! ## The traps given libc's contracts -/

/-- `dispatch`'s contract in this host: with no task (RDI zero) it returns, memory, the callee-saved registers and DF
unchanged; with a task it aborts (no return). -/
def dispatchC : Contract :=
  ⟨fun _ => True, fun m m' => reg m .rdi = 0 ∧ m'.dmem = m.dmem ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df, true⟩

/-- libc's contracts at their traps, and `dispatch`'s (`dispatchC`). -/
noncomputable def codeExt : Int64 → Option Contract :=
  letI := codeHost
  letI := pool
  fun a =>
    if a = Labels.label "malloc" then some ⟨MallocPre, Success MallocPost, true⟩
    else if a = Labels.label "calloc" then some ⟨CallocPre, Success CallocPost, true⟩
    else if a = Labels.label "posix_memalign" then some ⟨PosixMemalignPre, PmSuccess, true⟩
    else if a = Labels.label "realloc" then some ⟨ReallocPre, Success ReallocPost, true⟩
    else if a = Labels.label "free" then some ⟨FreePre, FreePost, false⟩
    else if a = Labels.label X86.End.dispatchLabel then some dispatchC
    else none

section
attribute [local instance] codeHost

theorem trap_placed {l : Label} {t : List Directive} {k : Nat}
    (ht : t = [.label l, .byteArray (ByteArray.mk #[15, 11])])
    (hin : t.IsInfixAt X86.Code.prog k) : Placed [.label l, .byteArray (ByteArray.mk #[15, 11])] k :=
  ht ▸ Placed.of_labelsAt X86.Code.labels_ok hin

theorem trap_none {l : Label} {t : List Directive} {k : Nat}
    (ht : t = [.label l, .byteArray (ByteArray.mk #[15, 11])])
    (hin : t.IsInfixAt X86.Code.prog k) (m : MachineData) (post : MachineState → Prop) :
    ¬ step1 Host.exe ⟨m, Labels.label l⟩ post :=
  X86.Conc.trap_stuck (trap_placed ht hin) rfl m post

theorem trap_label {l : Label} {t : List Directive} {k : Nat}
    (ht : t = [.label l, .byteArray (ByteArray.mk #[15, 11])])
    (hin : t.IsInfixAt X86.Code.prog k) : Labels.label l = Host.addrOf k :=
  (trap_placed ht hin).label (j := 0) rfl

theorem trap_next {l : Label} {t : List Directive} {k : Nat}
    (ht : t = [.label l, .byteArray (ByteArray.mk #[15, 11])])
    (hin : t.IsInfixAt X86.Code.prog k) : Host.addrOf (k + 2) = Host.addrOf k + Int64.ofNat 0 + Int64.ofNat 2 := by
  subst ht
  rw [Host.addrOf_succ (d := .byteArray (ByteArray.mk #[15, 11])) (hin.getElem? (i := 1) rfl),
    Host.addrOf_succ (d := .label l) (hin.getElem? (i := 0) rfl)]
  rfl

/-- The traps' addresses, 2 bytes apart: `free`, `posix_memalign`, `malloc`, `realloc`, `dispatch`, `calloc`. -/
theorem labels :
    Labels.label "posix_memalign" = Host.addrOf p308Offset + Int64.ofNat 0 + Int64.ofNat 2 ∧
    Labels.label "malloc" = Host.addrOf p308Offset + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 ∧
    Labels.label "realloc" = Host.addrOf p308Offset + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 +
      Int64.ofNat 0 + Int64.ofNat 2 ∧
    Labels.label "calloc" = Host.addrOf p308Offset + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 +
      Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 ∧
    Labels.label "free" = Host.addrOf p308Offset := by
  have e0 := trap_next rfl X86.Code.p308_in
  have e1 := trap_next rfl X86.Code.p309_in
  have e2 := trap_next rfl X86.Code.p310_in
  have e3 := trap_next rfl X86.Code.p311_in
  have e4 := trap_next rfl X86.Code.p312_in
  refine ⟨?_, ?_, ?_, ?_, trap_label rfl X86.Code.p308_in⟩
  · rw [trap_label rfl X86.Code.p309_in]; exact e0
  · rw [trap_label rfl X86.Code.p310_in, ← e0]; exact e1
  · rw [trap_label rfl X86.Code.p311_in, ← e0, ← e1]; exact e2
  · rw [trap_label rfl X86.Code.p313_in, ← e0, ← e1, ← e2, ← e3]; exact e4

end

/-- **The host with libc's contracts at the traps**, and `dispatch`'s (`dispatchC`). -/
@[instance_reducible] noncomputable def codeXHost : XHost where
  toHost := codeHost
  ext := codeExt
  ext_trap a c hc m post := by
    letI := codeHost
    unfold codeExt at hc
    by_cases h1 : a = Labels.label "malloc"
    · subst h1; exact trap_none rfl X86.Code.p310_in m post
    rw [ite_eq_right h1] at hc
    by_cases h2 : a = Labels.label "calloc"
    · subst h2; exact trap_none rfl X86.Code.p313_in m post
    rw [ite_eq_right h2] at hc
    by_cases h3 : a = Labels.label "posix_memalign"
    · subst h3; exact trap_none rfl X86.Code.p309_in m post
    rw [ite_eq_right h3] at hc
    by_cases h4 : a = Labels.label "realloc"
    · subst h4; exact trap_none rfl X86.Code.p311_in m post
    rw [ite_eq_right h4] at hc
    by_cases h5 : a = Labels.label "free"
    · subst h5; exact trap_none rfl X86.Code.p308_in m post
    rw [ite_eq_right h5] at hc
    by_cases h6 : a = Labels.label X86.End.dispatchLabel
    · subst h6; exact trap_none rfl X86.Code.p312_in m post
    rw [ite_eq_right h6] at hc
    cases hc

/-- **libc's allocator** in the host, with the pool. -/
theorem codeLibc : letI := codeXHost; letI := pool; Alloc.Libc := by
  letI := codeXHost
  letI := pool
  obtain ⟨hp, hm, hr, hc, hf⟩ := labels
  have d : ∀ x y : Nat, x < 2 ^ 16 → y < 2 ^ 16 → x ≠ y →
      Host.addrOf p308Offset + Int64.ofNat x ≠ Host.addrOf p308Offset + Int64.ofNat y := by
    intro x y hx hy hxy e
    have := congrArg Int64.toBitVec e
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat'] at this
    bv_omega
  have norm : ∀ (A : Int64) (x y : Nat), A + Int64.ofNat x + Int64.ofNat y = A + Int64.ofNat (x + y) := by
    intro A x y
    rw [Int64.add_assoc, Int64.ofNat_add]
  simp only [norm] at hp hm hr hc
  refine ⟨?_, ?_, ?_, ?_, ?_, pool_freeOk⟩
  · show codeExt _ = _
    unfold codeExt
    rw [ite_eq_left rfl]
  · show codeExt _ = _
    unfold codeExt
    rw [ite_eq_right (by rw [hc, hm]; exact d _ _ (by decide) (by decide) (by decide)), ite_eq_left rfl]
  · show codeExt _ = _
    unfold codeExt
    rw [ite_eq_right (by rw [hp, hm]; exact d _ _ (by decide) (by decide) (by decide)),
      ite_eq_right (by rw [hp, hc]; exact d _ _ (by decide) (by decide) (by decide)), ite_eq_left rfl]
  · show codeExt _ = _
    unfold codeExt
    rw [ite_eq_right (by rw [hr, hm]; exact d _ _ (by decide) (by decide) (by decide)),
      ite_eq_right (by rw [hr, hc]; exact d _ _ (by decide) (by decide) (by decide)),
      ite_eq_right (by rw [hr, hp]; exact d _ _ (by decide) (by decide) (by decide)), ite_eq_left rfl]
  · show codeExt _ = _
    unfold codeExt
    have e : ∀ x, x < 2 ^ 16 → x ≠ 0 → Labels.label "free" ≠ Host.addrOf p308Offset + Int64.ofNat x :=
      fun x hx h0 => by
        rw [hf]
        have := d 0 x (by decide) hx (Ne.symm h0)
        rwa [show Host.addrOf p308Offset + Int64.ofNat 0 = Host.addrOf p308Offset from Int64.add_zero _] at this
    rw [ite_eq_right (by rw [hm]; exact e _ (by decide) (by decide)),
      ite_eq_right (by rw [hc]; exact e _ (by decide) (by decide)),
      ite_eq_right (by rw [hp]; exact e _ (by decide) (by decide)),
      ite_eq_right (by rw [hr]; exact e _ (by decide) (by decide)),
      ite_eq_left rfl]

/-! ## A state for `to_vec`, and its contract's runs -/

/-- RSP `0x30100`, `out` at `0x40000`, the slice at `0x50000`; the stack window, `out` and the slice zero. -/
def tvState : MachineData :=
  { regs := { rsp := 0x30100, rdi := 0x40000, rsi := 0x50000 },
    dmem := fill (fill (fill ∅ 0x300E0#64 40) 0x40000#64 24) 0x50000#64 32 }

theorem toVecPre : letI := pool; X86.Pilot.ToVec.Pre tvState := by
  letI := pool
  have hw : X86.Pilot.MallocKit.W 32 tvState = 0x300E0#64 := by decide +kernel
  have ho : X86.Pilot.ToVec.outOf tvState = 0x40000#64 := by decide +kernel
  have hs : X86.Pilot.ToVec.srcOf tvState = 0x50000#64 := by decide +kernel
  have h0 : AllocModel.stack = 0 := rfl
  have nw : ∀ a n, a.toNat + n ≤ 2 ^ 64 → NoWrap a n := fun _ _ h => h
  have ap : ∀ a n b k, a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat → Apart a n b k := fun _ _ _ _ h => h
  refine ⟨⟨by decide +kernel, ?_, nw _ _ (by decide +kernel), ap _ _ _ _ (by decide +kernel), rfl⟩, ?_,
    nw _ _ (by decide +kernel), ap _ _ _ _ (by decide +kernel), ap _ _ _ _ (by decide +kernel), ?_,
    nw _ _ (by decide +kernel), ap _ _ _ _ (by decide +kernel), ap _ _ _ _ (by decide +kernel),
    ap _ _ _ _ (by decide +kernel)⟩
  · rw [hw, h0]
    exact Mapped.fill (Mapped.fill (fill_mapped ∅ 0x300E0#64 (n := 40) (by decide)) _ (by decide)) _ (by decide)
  · rw [ho]
    exact Mapped.fill (fill_mapped _ 0x40000#64 (n := 24) (by decide)) _ (by decide)
  · rw [hs]
    exact fill_mapped _ 0x50000#64 (n := 32) (by decide)

/-- **The assumptions are satisfiable**: a host of the program, an allocator, libc's contracts at the traps, and a
state of `to_vec`'s precondition. -/
theorem nonvacuous :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = X86.Code.prog ∧ Alloc.Libc ∧ ∃ m, X86.Pilot.ToVec.Pre m :=
  ⟨codeXHost, pool, rfl, codeLibc, tvState, toVecPre⟩

/-- **`to_vec`'s contract in the program, from that state**: every run returns with `X86.Pilot.ToVec.Post` or aborts. -/
theorem toVec_runs : letI := codeXHost; letI := pool;
    Eventually stepA (orAbort fun st => st.pc = retOf tvState ∧ rspOf st.data = rspOf tvState + 8#64 ∧
      X86.Pilot.ToVec.Post tvState st.data) (some ⟨tvState, Host.addrOf X86.Code.F.To_vec.offset⟩) :=
  letI := codeXHost
  letI := pool
  Spec.stepA (X86.Pilot.toVec rfl codeLibc) toVecPre

end

end X86.NonVacuity
