module

public import X86.Pilot.EndGateAssume
public import X86.Cfg.EndStatementMT

/-!
# The multithreaded end statement's hypotheses hold together

In a host of the program (`NonVacuity.codeXHost`) with its allocator (`NonVacuity.pool`), every hypothesis of
`X86.EndMT.EndStatementMT` holds at once (`mt_hyps`): the assumptions (`AssumptionsMT`), the oracle's parameters
(`ConcEnv`: a 2 MiB stack, a 16-byte TLS image holding `IN_TASK`'s byte, `errno` the 8th byte below the `%fs` base),
and a machine whose only thread is at the given entry and meets the precondition (`PreMT`): `EndGate`'s state as its
registers, its memory with a thread count of 2 (`dispatch` then spawns a worker) and the `errno` byte mapped, the
registry the allocator model's, any spurious-wake-up budget. So the statement is not vacuous by its hypotheses on the
multithreaded path, for any input of at most `2^32` bytes and capacity up to `2^32` where the specification does not
answer `Error::Prove`. The `errno` byte exercises the parameter, not this binary's layout: here it is Rust's thread-id
slot, glibc's `errno` lying in `libc.so`'s TLS block (the faithful instance is `errno := ∅`, `EndStatementMT`'s doc).
`endMT_of`'s own hypotheses are witnessed by `EndMTGate.endMT_gate`, in another host and allocator model.

`args_congr`: `EndStatement`'s arguments hold of a memory that differs from theirs only at bytes `X` which are data
memory, outside the guest, the input, the image, the registry, `POOL`'s idle bytes and `IN_TASK`'s byte, and above
the null page.
-/

namespace X86.Pilot.MTGate

open X86 X86.Code X86.Conc X86.End X86.EndMT X86.NonVacuity X86.Pilot.EndGate

@[expose] public section

theorem inRange_lt {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

theorem inRange_self1 (a : BitVec 64) : InRange a 1 a := by
  unfold InRange; simp

theorem inRange_one {a p : BitVec 64} (h : InRange a 1 p) : p = a := by
  unfold InRange at h
  bv_omega

section
variable [Host] [AllocModel]

/-- **The arguments on a memory changed only at `X`.** -/
theorem args_congr {T : Target} {S : Nat} {m : MachineData} {d' : DataMem} (h : Args T S m) {X : BitVec 64 → Prop}
    (hx : ∀ p, ¬ X p → d'.get? p = m.dmem.get? p) (hxm : ∀ p, X p → (d'.get? p).isSome)
    (hxg : ∀ p, X p → ¬ InRange (reg m .rdi) T.guestBytes.length p)
    (hxi : ∀ p, X p → ¬ InRange (reg m .rdx) (reg m .rcx).toNat p)
    (hximg : T.image.All fun l ds _ => ∀ i < usizes ds, ¬ X ((Labels.label l).toBitVec + BitVec.ofNat 64 i))
    (hxr : ∀ p, X p → ¬ InRange AllocModel.base AllocModel.size p)
    (hxp : ∀ p, X p → ∀ i, poolIdleOff i → p ≠ poolAddr + BitVec.ofNat 64 i) (hxt : ∀ p, X p → p ≠ inTaskAddr m)
    (hxl : ∀ p, X p → 4096 ≤ p.toNat) :
    Args T S { m with dmem := d' } ∧ inputOf { m with dmem := d' } = inputOf m := by
  have hk : ∀ p, (m.dmem.get? p).isSome → (d'.get? p).isSome := fun p hp ↦ by
    by_cases hX : X p
    · exact hxm p hX
    · rw [hx p hX]; exact hp
  have hmap : ∀ {a : BitVec 64} {n : Nat}, Mapped m.dmem a n → Mapped d' a n := fun h i hi ↦ hk _ (h i hi)
  have hlive : AllocModel.live d' = AllocModel.live m.dmem :=
    AllocModel.live_congr fun i hi ↦ hx _ fun hX ↦ hxr _ hX (inRange_lt hi)
  refine ⟨{ h with
    guest := fun i hi ↦ by rw [hx _ fun hX ↦ hxg _ hX (inRange_lt hi)]; exact h.guest i hi
    input := hmap h.input
    out := hmap h.out
    stack := ⟨h.stack.1, h.stack.2.1, hmap h.stack.2.2⟩
    image := Loaded.of_sameOutside h.image (fun p hp ↦ hx p hp) hximg
    reg := fun p n hl ↦ by
      change AllocModel.live d' p = some n at hl
      rw [hlive] at hl
      obtain ⟨h1, h2, h3⟩ := h.reg p n hl
      exact ⟨hk _ h1, hmap h2, fun q hq hin ↦ by show AllocModel.live d' q = none; rw [hlive]; exact h3 q hq hin⟩
    nullPage := fun p hp ↦ by
      by_cases hX : X p
      · exact absurd (hxl p hX) (by omega)
      · show d'.get? p = none; rw [hx p hX]; exact h.nullPage p hp
    statics := fun a n hm ↦ by
      obtain ⟨h1, rest⟩ := h.statics a n hm
      exact ⟨hmap h1, rest⟩
    poolIdle := fun i hi ↦ by
      show d'.get? _ = _; rw [hx _ fun hX ↦ hxp _ hX i hi rfl]; exact h.poolIdle i hi
    inTask := by show d'.get? (inTaskAddr m) = _; rw [hx _ fun hX ↦ hxt _ hX rfl]; exact h.inTask
    staticsLive := fun q n hl ↦ by
      change AllocModel.live d' q = some n at hl
      rw [hlive] at hl; exact h.staticsLive q n hl }, ?_⟩
  show List.map _ _ = List.map _ _
  exact List.map_congr_left fun i hi ↦ by
    rw [hx _ fun hX ↦ hxi _ hX (inRange_lt (List.mem_range.mp hi))]

end

/-- `errno`'s byte in the gate: the 8th below the `%fs` base, `2^44 + 8`. -/
def errA : BitVec 64 := BitVec.ofNat 64 17592186044424

/-- `errno` at the 8th byte below a `%fs` base of at least 16. -/
def gateErrno (fs p : BitVec 64) : Prop := 16 ≤ fs.toNat ∧ p = fs - 8#64

/-- The gate's memory with a thread count of 2 and the `errno` byte. -/
@[irreducible] noncomputable def gateMem2 (gb input : List UInt8) (cap : Nat) : DataMem :=
  letI := codeXHost
  (((gateState gb input cap).dmem.insert numThreadsAddr 2).insert errA 0)

/-- The gate's thread: `EndGate`'s state at `entry`, running, budget `b`. -/
noncomputable def gateThread (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) : Thread :=
  ⟨EndGate.gateState gb input cap, entry, .run, b⟩

/-- The gate's machine: the gate's thread alone over the gate's memory with two threads, the allocator model's
registry. -/
noncomputable def gateMachine (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) : CState :=
  letI := pool
  ⟨gateMem2 gb input cap, fun j ↦ if j = 0 then some (gateThread gb input cap entry b) else none,
    AllocModel.live (gateMem2 gb input cap)⟩

/-- `IN_TASK`'s offset from the thread pointer in the program. -/
theorem tpoff_inTask : letI := codeXHost; (Labels.tpoff inTaskLabel).toInt = -16 := by
  show (X86.Code.tpoffs inTaskLabel).toInt = -16
  decide +kernel

/-- **The multithreaded statement's assumptions** in the gate's host. -/
theorem assumptionsMT_hold : letI := codeXHost; letI := pool; AssumptionsMT := by
  letI := codeXHost
  letI := pool
  exact ⟨Nat.zero_le _, EndGateAssume.pool_low, EndGateAssume.pool_hi, Nat.one_pos, EndGateAssume.base_lo⟩

/-- **The oracle's parameters**: a 2 MiB stack, a 16-byte TLS image, `errno` 8 bytes below the `%fs` base. -/
theorem concEnv_gate : letI := codeXHost; ConcEnv (2 ^ 21) (List.replicate 16 0) gateErrno := by
  letI := codeXHost
  refine ⟨by decide, ?_, fun fs p ⟨hf, hp⟩ ↦ ⟨?_, by simpa using hf⟩, fun fs p ⟨_, hp⟩ ↦ ?_⟩
  · rw [tpoff_inTask]; decide
  · subst hp; simp only [List.length_replicate]; unfold InRange; bv_omega
  · subst hp
    have e : (Labels.tpoff inTaskLabel).toBitVec = -16#64 := by
      have := tpoff_inTask
      exact BitVec.eq_of_toInt_eq (by rw [Int64.toInt_toBitVec] at *; simpa using this)
    rw [e]; bv_omega

section
variable (T : Target) (hT : T.image = image) (gb input : List UInt8) (cap : Nat)

theorem gate_facts (hg : gb.length ≤ 2 ^ 32) (hi : input.length ≤ 2 ^ 32) :
    letI := codeXHost; letI := pool;
    ∀ p, (InRange numThreadsAddr 1 p ∨ InRange errA 1 p) →
      ¬ InRange (reg (gateState gb input cap) .rdi) gb.length p ∧
      ¬ InRange (reg (gateState gb input cap) .rdx) (reg (gateState gb input cap) .rcx).toNat p ∧
      ¬ InRange AllocModel.base AllocModel.size p ∧ (∀ i, poolIdleOff i → p ≠ poolAddr + BitVec.ofNat 64 i) ∧
      p ≠ inTaskAddr (gateState gb input cap) ∧ 4096 ≤ p.toNat := by
  letI := codeXHost
  letI := pool
  intro p hp
  obtain ⟨p1, p2, n1, n2, ap⟩ := statics_low
  unfold Apart at ap
  have hd := data_low
  have ht := tlsA_eq
  have hrdi : reg (gateState gb input cap) .rdi = BitVec.ofNat 64 2199023255552 := rfl
  have hrdx : reg (gateState gb input cap) .rdx = BitVec.ofNat 64 4398046511104 := rfl
  have hrsi : (reg (gateState gb input cap) .rcx).toNat = input.length := toNat_ofNat_lt (by omega)
  have hbase : (AllocModel.base : BitVec 64) = 0x20000#64 := rfl
  have hsize : (AllocModel.size : Nat) = 1 := rfl
  have hit : inTaskAddr (gateState gb input cap) = BitVec.ofNat 64 tlsA := by
    show BitVec.ofNat 64 17592186044432 + (Labels.tpoff inTaskLabel).toBitVec = _
    have e : (Labels.tpoff inTaskLabel).toBitVec = -16#64 := by
      have := tpoff_inTask
      exact BitVec.eq_of_toInt_eq (by rw [Int64.toInt_toBitVec] at *; simpa using this)
    rw [e, ht]; decide
  have hdb : 131073 ≤ dataBase := by decide
  rw [hrdi, hrdx, hrsi, hbase, hsize, hit]
  rcases hp with hp | hp <;> obtain rfl := inRange_one hp <;>
    refine ⟨?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_⟩ <;> (try unfold poolIdleOff at hi) <;> (try unfold InRange) <;>
    (try unfold errA) <;> bv_omega

theorem gate_image : letI := codeXHost;
    image.All fun l ds _ => ∀ i < usizes ds,
      ¬ (InRange numThreadsAddr 1 ((Labels.label l).toBitVec + BitVec.ofNat 64 i) ∨
        InRange errA 1 ((Labels.label l).toBitVec + BitVec.ofNat 64 i)) := by
  letI := codeXHost
  refine (image_apart_statics.and image_pieces).imp fun l ds _ ⟨⟨_, an⟩, hp⟩ i hi hx ↦ ?_
  have hb := piece_bounds hp
  have hd := data_low
  obtain ⟨-, -, n1, n2, -⟩ := statics_low
  rcases hx with hx | hx
  · exact not_inRange_of_apart an (by unfold NoWrap; omega) (by unfold NoWrap; omega) hi (InRange.mono hx (by omega))
  · have e := inRange_one hx
    have : ((Labels.label l).toBitVec + BitVec.ofNat 64 i).toNat = (Labels.label l).toBitVec.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at this
    unfold errA at this
    simp only [BitVec.toNat_ofNat] at this
    omega

/-- The thread count of the gate's machine is 2. -/
theorem gate_two : letI := codeXHost;
    numThreads { gateState gb input cap with dmem := gateMem2 gb input cap } = 2 := by
  letI := codeXHost
  obtain ⟨-, -, n1, n2, -⟩ := statics_low
  have ht := tlsA_eq
  have hz : ∀ j < 8, (gateMem2 gb input cap).get? (numThreadsAddr + BitVec.ofNat 64 j) =
      some (if j = 0 then 2 else 0) := by
    intro j hj
    have a0 : errA ≠ numThreadsAddr + BitVec.ofNat 64 j := by unfold errA; bv_omega
    unfold gateMem2
    rw [EndGate.get?_insert_ne a0]
    by_cases h0 : j = 0
    · subst h0; simp only [BitVec.add_zero, ↓reduceIte]
      exact EndGate.get?_insert_self
    · have a3 : numThreadsAddr ≠ numThreadsAddr + BitVec.ofNat 64 j := by bv_omega
      rw [EndGate.get?_insert_ne a3]
      simp only [h0, ↓reduceIte]
      have a1 : ¬ InRange (BitVec.ofNat 64 tlsA) 1 (numThreadsAddr + BitVec.ofNat 64 j) := by
        unfold InRange; bv_omega
      have a2 : InRange numThreadsAddr 8 (numThreadsAddr + BitVec.ofNat 64 j) := by unfold InRange; bv_omega
      show (statW _).get? _ = _
      unfold statW
      rw [fill_get _ _ _ 1 (by decide), ite_eq_right a1, fill_get _ _ _ 8 (by decide), ite_eq_left a2]
  unfold numThreads
  show (word (gateMem2 gb input cap) numThreadsAddr).toNat = 2
  rw [word_eq fun j hj ↦ by rw [hz j hj]; rfl]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide),
    hz 4 (by decide), hz 5 (by decide), hz 6 (by decide), hz 7 (by decide), Option.getD_some]
  decide

end

/-- The 8 bytes at the gate's RSP are zero. -/
theorem gate_retByte (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 2 ^ 32) (hi : input.length ≤ 2 ^ 32)
    (hc : cap ≤ 2 ^ 32) (i : Nat) (hi8 : i < 8) : letI := codeXHost;
    (gateMem2 gb input cap).get? (BitVec.ofNat 64 1099511627784 + BitVec.ofNat 64 i) = some 0 := by
  letI := codeXHost
  obtain ⟨-, -, n1, n2, -⟩ := statics_low
  have hq : (BitVec.ofNat 64 1099511627784 + BitVec.ofNat 64 i).toNat = 1099511627784 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have a0 : errA ≠ BitVec.ofNat 64 1099511627784 + BitVec.ofNat 64 i := fun e ↦ by
    have := congrArg BitVec.toNat e
    rw [hq] at this
    unfold errA at this
    simp only [BitVec.toNat_ofNat] at this
    omega
  have a1 : numThreadsAddr ≠ BitVec.ofNat 64 1099511627784 + BitVec.ofNat 64 i := fun e ↦ by
    have := congrArg BitVec.toNat e
    omega
  unfold gateMem2
  rw [EndGate.get?_insert_ne a0, EndGate.get?_insert_ne a1]
  show (statW (imgW (mem0 gb input cap))).get? _ = _
  rw [statW_keep _ (.inr ⟨by rw [hq]; omega, by rw [hq, tlsA_eq]; omega⟩), imgW_get _ (by rw [hq]; omega)]
  unfold mem0 memB memA
  rw [writeBytes_out input _ _ _ (by omega) (by unfold InRange; bv_omega),
    writeBytes_out gb _ _ _ (by omega) (by unfold InRange; bv_omega),
    fill_get _ _ _ cap (by omega), ite_eq_right (by unfold InRange; bv_omega), fill_get _ _ _ 4194312 (by omega),
    ite_eq_left (by unfold InRange stkA; bv_omega)]

/-- The gate's return address is 0. -/
theorem gate_retOf (gb input : List UInt8) (cap : Nat) (hg : gb.length ≤ 2 ^ 32) (hi : input.length ≤ 2 ^ 32)
    (hc : cap ≤ 2 ^ 32) :
    letI := codeXHost; retOf { gateState gb input cap with dmem := gateMem2 gb input cap } = 0 := by
  letI := codeXHost
  refine (retOf_of_loadInt (x := 0#64) ?_).trans rfl
  show Mem.loadInt (gateMem2 gb input cap) (BitVec.ofNat 64 1099511627784) 8 = _
  rw [X86.Sym.loadInt_of_get? _ _ 8 (fun _ ↦ 0) (gate_retByte gb input cap hg hi hc)]
  decide

theorem dropWhile_nil {α : Type} {p : α → Bool} : ∀ l : List α, (∀ x ∈ l, p x) → l.dropWhile p = []
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.dropWhile_cons, h a List.mem_cons_self, ↓reduceIte]
    exact dropWhile_nil l fun x hx ↦ h x (List.mem_cons_of_mem a hx)

/-- No directive of the program is at address 0: the program lies from `dataBase - codeBytes` on. -/
theorem gate_ret_outside : letI := codeXHost; Host.exe.directivesAtAddress 0 = [] := by
  letI := codeXHost
  have hall : ∀ x ∈ Host.exe.withAddresses, x.addr ≠ 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [Kraken.Executable.getElem?_withAddresses_eq] at hk
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hk
    have hsb := sizeBefore_le_length ((unitLayout 0).apply prog) k
    rw [apply_length, prog_length, u_end] at hsb
    change Host.addrOf k ≠ 0
    rw [show Host.addrOf k = _ from unitHost_addrOf (h := unit_lt) k, u_data]
    have e : (Int64.ofNat dataBase - Int64.ofNat codeBytes : Int64) = Int64.ofNat (dataBase - codeBytes) := by
      decide
    have hc : 0 < dataBase - codeBytes ∧ dataBase + dataBytes < 2 ^ 32 := by decide
    rw [e]
    intro h
    have h' := congrArg (fun v : Int64 ↦ v.toBitVec.toNat) h
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat] at h'
    simp only [Nat.reducePow] at hc h' ⊢
    rw [show (0 : Int64).toBitVec.toNat = 0 from rfl] at h'
    omega
  unfold Kraken.Executable.directivesAtAddress
  rw [dropWhile_nil _ fun x hx ↦ by simpa using hall x hx]
  rfl

/-- **Every hypothesis of the multithreaded end statement holds together**, on the multithreaded path: in a host of
the program, the assumptions, the oracle's parameters, and a machine with thread 0 alone at `entry` meeting the
precondition with a thread count of 2 and a nonempty `errno`, on every such input where the specification does not
answer `Error::Prove`. -/
theorem mt_hyps (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) (entry : Int64) (b : Nat) :
    ∃ (_ : Host) (_ : AllocModel), Host.prog = prog ∧ AssumptionsMT ∧
      ∃ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno ∧
        ∃ (σ : CState) (t : Thread), Single σ t ∧ t.pc = entry ∧ t.spur = b ∧ PreMT T errno σ t ∧
          inputOf (tdata t σ.mem) = input ∧ capOf (tdata t σ.mem) = cap ∧ numThreads (tdata t σ.mem) = 2 ∧
          ∃ p, errno t.fs p := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hTs hg input hi cap hc
  have hf := gate_facts T.guestBytes input cap hg hi
  have ht := tlsA_eq
  obtain ⟨ha2, hin2⟩ := args_congr (d' := gateMem2 T.guestBytes input cap) ha
    (X := fun p ↦ InRange numThreadsAddr 1 p ∨ InRange errA 1 p)
    (fun p hp ↦ by
      have h1 : numThreadsAddr ≠ p := fun e ↦ hp (.inl (by rw [← e]; exact inRange_self1 _))
      have h2 : errA ≠ p := fun e ↦ hp (.inr (by rw [← e]; exact inRange_self1 _))
      unfold gateMem2; rw [EndGate.get?_insert_ne h2, EndGate.get?_insert_ne h1])
    (fun p hp ↦ by
      unfold gateMem2
      by_cases h2 : errA = p
      · rw [← h2, EndGate.get?_insert_self]; rfl
      · rw [EndGate.get?_insert_ne h2]
        rcases hp with hp | hp
        · rw [inRange_one hp, EndGate.get?_insert_self]; rfl
        · exact absurd (inRange_one hp).symm h2)
    (fun p hp ↦ (hf p hp).1) (fun p hp ↦ (hf p hp).2.1) (by rw [hT]; exact gate_image)
    (fun p hp ↦ (hf p hp).2.2.1) (fun p hp ↦ (hf p hp).2.2.2.1) (fun p hp ↦ (hf p hp).2.2.2.2.1)
    (fun p hp ↦ (hf p hp).2.2.2.2.2)
  have hfs : (gateThread T.guestBytes input cap entry b).fs = BitVec.ofNat 64 17592186044432 := rfl
  have hm : tdata (gateThread T.guestBytes input cap entry b) (gateMachine T.guestBytes input cap entry b).mem =
      { gateState T.guestBytes input cap with dmem := gateMem2 T.guestBytes input cap } := rfl
  have hin3 : inputOf (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = input := by rw [hm, hin2, hin]
  have hcap3 : capOf (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = cap := toNat_ofNat_lt (by omega)
  have htwo : numThreads (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = 2 := by rw [hm]; exact gate_two T.guestBytes input cap
  have herr : gateErrno (gateThread T.guestBytes input cap entry b).fs errA := by
    rw [hfs]; refine ⟨by simp, ?_⟩; unfold errA; rfl
  refine ⟨inferInstance, pool, rfl, assumptionsMT_hold, _, _, _, concEnv_gate,
    gateMachine T.guestBytes input cap entry b, gateThread T.guestBytes input cap entry b,
    ⟨rfl, rfl, fun j hj ↦ by simp [gateMachine, hj]⟩, rfl, rfl,
    ⟨⟨by rw [hm]; exact ha2, by rw [hin3, hcap3]; exact hne⟩, by rw [htwo]; decide, fun _ ↦ rfl, ?_,
      by rw [hm, gate_retOf _ _ _ hg hi hc]; exact gate_ret_outside⟩,
    hin3, hcap3, htwo, errA, herr⟩
  -- `errno` apart
  intro p ⟨_, hp⟩
  change p = BitVec.ofNat 64 17592186044432 - 8#64 at hp
  have hpe : p = errA := by rw [hp]; decide
  subst hpe
  obtain ⟨p1, p2, n1, n2, -⟩ := statics_low
  have hd := data_low
  have hdb : 131073 ≤ dataBase := by decide
  have hit : inTaskAddr (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = BitVec.ofNat 64 tlsA := by
    show BitVec.ofNat 64 17592186044432 + (Labels.tpoff inTaskLabel).toBitVec = _
    have e : (Labels.tpoff inTaskLabel).toBitVec = -16#64 := by
      have := tpoff_inTask
      exact BitVec.eq_of_toInt_eq (by rw [Int64.toInt_toBitVec] at *; simpa using this)
    rw [e, ht]; decide
  have hwin : stackWin stackBytes (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = BitVec.ofNat 64 stkA := by
    show BitVec.ofNat 64 1099511627784 - BitVec.ofNat 64 4194304 = BitVec.ofNat 64 stkA
    decide
  have hrdi : reg (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) .rdi = BitVec.ofNat 64 2199023255552 := rfl
  have hrdx : reg (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) .rdx = BitVec.ofNat 64 4398046511104 := rfl
  have hrcx : (reg (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) .rcx).toNat = input.length := toNat_ofNat_lt (by omega)
  have hr8 : outOf (tdata (gateThread T.guestBytes input cap entry b)
      (gateMachine T.guestBytes input cap entry b).mem) = BitVec.ofNat 64 8796093022208 := rfl
  have hbase : (AllocModel.base : BitVec 64) = 0x20000#64 := rfl
  have hsize : (AllocModel.size : Nat) = 1 := rfl
  have hS : stackBytes = 4194304 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a k hm ↦ ?_, fun q n hl ↦ ?_⟩
  · show ((gateMem2 T.guestBytes input cap)[errA]?).isSome
    rw [← Std.ExtHashMap.get?_eq_getElem?]; unfold gateMem2; rw [EndGate.get?_insert_self]; rfl
  · rw [hwin, hS]; unfold InRange errA; decide
  · rw [hbase, hsize]; unfold InRange errA; decide
  · rw [hr8, hcap3]; unfold InRange errA; bv_omega
  · rw [hrdi]; unfold InRange errA; bv_omega
  · rw [hrdx, hrcx]; unfold InRange errA; bv_omega
  · rw [hT]
    refine gate_image.imp fun l ds _ h hx ↦ ?_
    have hi' : (errA - (Labels.label l).toBitVec).toNat < usizes ds := hx
    have e : (Labels.label l).toBitVec + BitVec.ofNat 64 (errA - (Labels.label l).toBitVec).toNat = errA := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact h _ hi' (.inr (by rw [e]; exact inRange_self1 _))
  · simp only [staticsOf, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hm
    show ¬ InRange a k errA
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · unfold InRange errA; bv_omega
    · unfold InRange errA; bv_omega
    · rw [hit]; unfold InRange errA; rw [ht]; decide
  · exfalso
    change (if (gateMem2 T.guestBytes input cap).get? regB = some 1 ∧ q = blkP then some 16 else none) = some n at hl
    have h1 : (gateMem2 T.guestBytes input cap).get? regB = none := by
      unfold gateMem2
      rw [EndGate.get?_insert_ne (by unfold errA; decide), EndGate.get?_insert_ne (by
        intro e; have h' := n1; rw [e, show (regB).toNat = 131072 from rfl] at h'; omega)]
      exact gate_low _ _ _ (by omega) (by omega) (by omega) _ (by rw [show (regB).toNat = 131072 from rfl]; omega)
    rw [h1] at hl
    simp at hl

end

end X86.Pilot.MTGate
