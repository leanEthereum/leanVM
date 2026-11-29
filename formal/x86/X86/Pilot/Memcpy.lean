module

public import X86.Spec.Frame
public import X86.Sym
public import X86.Sym.Facts
public import X86.Sym.String
public import X86.Code.F.Memcpy
public meta import X86.Code.F.Memcpy
public meta import X86.Sym

/-!
# `memcpy`'s contract

`memcpy(dst, src, n)` (compiler_builtins, the program's own): the `n` bytes at RSI copied to RDI, which it returns in
RAX, for buffers apart. It writes nothing else but up to 32 bytes of the red zone, at RSP - 40; it reads the
return address at RSP. A caller applies the contract at its `call memcpy` (`X86.Pilot.KeccakF.spec` takes it as a
hypothesis, `X86.Pilot.Program` supplies `spec`).

Up to 64 bytes (`small_spec`), the length decides every branch: one kernel decision runs the walk for each length and
checks its writes copy the source (`copyOk`), its frame, its registers and its return (`smallOk`). From 65 to 4096
(`mid_spec`): a loop of 32-byte turns (`loop_mid`, the copied prefix its invariant), then the first and last 32 bytes
again through the red zone (`tail_mid`). Past 4096 bytes `rep movsb` copies (`rep_spec`, by `X86.Sym.rep_movsb_ok`).
-/

namespace X86.Pilot.Memcpy

@[expose] public section

/-- The destination, the source and the length. -/
def dst (m : MachineData) : BitVec 64 := reg m .rdi
def src (m : MachineData) : BitVec 64 := reg m .rsi
def len (m : MachineData) : Nat := (reg m .rdx).toNat

/-- The red zone and the return address: the 48 bytes from RSP - 40. -/
def zone (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 40

/-- The precondition: both buffers data memory, apart, not wrapping; the red zone and the return address too, apart
from both; the stack aligned and the direction flag clear, as the ABI has them at a function's entry. -/
structure Pre (m : MachineData) : Prop where
  dMap : Mapped m.dmem (dst m) (len m)
  dNw : NoWrap (dst m) (len m)
  sMap : Mapped m.dmem (src m) (len m)
  sNw : NoWrap (src m) (len m)
  ds : Apart (dst m) (len m) (src m) (len m)
  zMap : Mapped m.dmem (zone m) 48
  zNw : NoWrap (zone m) 48
  dz : Apart (dst m) (len m) (zone m) 48
  sz : Apart (src m) (len m) (zone m) 48
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false

/-- The postcondition: the destination holds the source's bytes; RAX the destination; every other byte as it was but
the red zone's 40 bytes below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  bytesOf m'.dmem (dst m) (len m) = bytesOf m.dmem (src m) (len m) ∧ reg m' .rax = dst m ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (dst m) (len m) p ∨ InRange (zone m) 40 p) ∧ Saved m m'

/-! ## Up to 64 bytes -/

open X86.Sym X86.Code.F.Memcpy

/-- The state for `n` bytes: the destination, the source and the red zone with the return address, regions 0 to 2;
the red zone 16-byte aligned. -/
def SM (n : Nat) : SState :=
  (init [n, n, 48] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .lit n), (.rsp, .ptr 2 40)]).withAlign 2 4

/-- What the walk for `n` bytes must give: one path, to the return address, with the source copied, nothing else
written but the red zone, RAX the destination, RSP 8 above, the callee-saved registers kept. -/
def smallOk (n : Nat) : Bool :=
  match run code jumps [] 0 (SM n) with
  | some lv => lv.all fun lf => lf.conds == [] && lf.stop == .ret (.load 2 40 8) && copyOk lf.S.mem 0 0 1 0 n &&
      writesBelow lf.S [(0, n), (2, 40)] && keeps (SM n) lf.S && lf.S.reg .rsp == some (.ptr 2 48) &&
      lf.S.reg .rax == some (.ptr 0 0)
  | none => false

theorem small_ok : ∀ n < 65, smallOk n = true := by decide +kernel

section
variable [Host]

omit [Host] in
theorem zone_add (m : MachineData) : zone m + BitVec.ofNat 64 40 = rspOf m := BitVec.sub_add_cancel _ _

/-- **Up to 64 bytes.** -/
theorem small_spec {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hn : len m < 65) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  have hsp : 40 ≤ (rspOf m).toNat := by
    have := hpre.zNw
    unfold NoWrap zone at this
    rcases Nat.lt_or_ge (rspOf m).toNat 40 with h | h
    · have h1 : (rspOf m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat + 2 ^ 64 - 40 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      omega
    · exact h
  have hz : (zone m).toNat = (rspOf m).toNat - 40 := by
    unfold zone; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp
  let RM : List (BitVec 64 × Nat) := [(dst m, len m), (src m, len m), (zone m, 48)]
  let EM := Env.ofMachine m RM
  have hwf : EM.WF := Env.wf_of ⟨⟨hpre.dMap, hpre.dNw⟩, ⟨hpre.sMap, hpre.sNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩
    (by simp [EM, RM, List.pairwise_cons, hpre.ds, hpre.dz, hpre.sz])
  have hm0 : Match EM (init [len m, len m, 48] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rdx, .lit (len m)),
      (.rsp, .ptr 2 40)]) m := by
    refine match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
    · show reg m .rdx = BitVec.ofNat 64 (len m)
      unfold len; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show rspOf m = zone m + BitVec.ofInt 64 40
      rw [← zone_add]; rfl
  have hm : Match EM (SM (len m)) m := hm0.withAlign (r := 2) (by
    show (zone m).toNat % 2 ^ 4 = 0
    have := hpre.al; omega)
  obtain ⟨lv, hlv⟩ := Option.isSome_iff_exists.mp (show (run code jumps [] 0 (SM (len m))).isSome by
    have h := small_ok _ hn
    unfold smallOk at h
    split at h
    · rename_i lv' hlv'; rw [hlv']; rfl
    · cases h)
  have hall : ∀ lf ∈ lv, _ := List.all_eq_true.mp (by have h := small_ok _ hn; unfold smallOk at h; rwa [hlv] at h)
  refine Eventually.mono (run_reaches hp hlv hwf (fun lf hlf => ?_) hm) fun st ⟨lf, hlf, hm', _, hpc⟩ => ?_
  · have h := hall lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1.1.2]
    trivial
  have h := hall lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, hstop⟩, hcopy⟩, hwr⟩, hkeep⟩, hrsp⟩, hrax⟩ := h
  rw [hstop] at hpc
  refine ⟨?_, (hm'.regs .rsp _ hrsp).trans ?_, ?_, (hm'.regs .rax _ hrax).trans (BitVec.add_zero _), ?_,
    hm.saved hm' hwf rfl hkeep⟩
  · simp only [Stop.Ok, Sym.eval] at hpc
    rw [hpc, load_eq rfl hpre.zMap (by decide), zone_add]
    rfl
  · show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← zone_add, BitVec.add_assoc]; rfl
  · apply List.ext_getElem (by simp [bytesOf])
    intro i h1 _
    simp only [bytesOf, List.length_map, List.length_range] at h1
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    have := hm'.copy hcopy (bd := dst m) (bs := src m) rfl (by omega) rfl h1
    simp only [Nat.zero_add] at this
    simp only [this]
    rfl
  · refine (hm'.sameOutside_below hwf hwr).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [EM, RM, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ((inRange_iff hpre.dNw).mpr ⟨h1, h2⟩)
    · simp only [EM, RM, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ((inRange_iff (hpre.zNw.mono (by omega))).mpr ⟨h1, h2⟩)

end

/-! ## From 65 to 4096 bytes: 32 bytes a turn, then the last 32 -/

/-- The loop's head and the tail. -/
def cutsM : List Nat := [61, 69]

/-- The entry for any length: the red zone and the return address, region 0, 16-byte aligned. -/
def SE : SState := (init [48] [(.rsp, .ptr 0 40)]).withAlign 0 4

sym_walk mEntry := run code jumps cutsM 0 SE

/-- A turn: 32 bytes of the source at RDI, region 0; the destination's at R8, region 1. -/
def SL : SState := init [32, 32] [] [] [] [(.reg .rdi, 0, 0), (.reg .r8, 1, 0)]

sym_walk mLoop := run code jumps cutsM 61 SL

/-- The tail: the first and the last 32 bytes of the source, then of the destination, regions 0 to 3 (at RSI, RSI +
RCX, RAX, RAX + RCX), and the red zone with the return address, region 4. -/
def STl : SState := init [32, 32, 32, 32, 48] [(.rsp, .ptr 4 40)] [] []
  [(.reg .rsi, 0, 0), (.bin .add .W64 (.reg .rsi) (.reg .rcx), 1, 0), (.reg .rax, 2, 0),
    (.bin .add .W64 (.reg .rax) (.reg .rcx), 3, 0)]

sym_walk mTail := run code jumps cutsM 69 STl

-- After `rep movsb`: the return.
sym_walk mRet := run code jumps cutsM 82 SE

theorem mLoop_copy : copyOk mLoop.S0.mem 1 0 0 0 32 = true := by decide +kernel
theorem mLoop_writes : writesBelow mLoop.S0 [(1, 32)] = true := by decide +kernel
theorem mLoop_keeps : keeps SL mLoop.S0 = true := by decide +kernel
theorem mLoop_only : writesOnly mLoop.S0 [1] = true := by decide +kernel
theorem mTail_head : copyOk mTail.S0.mem 2 0 0 0 32 = true := by decide +kernel
theorem mTail_tail : copyOk mTail.S0.mem 3 0 1 0 32 = true := by decide +kernel
theorem mTail_writes : writesBelow mTail.S0 [(2, 32), (3, 32), (4, 40)] = true := by decide +kernel
theorem mTail_keeps : keeps STl mTail.S0 = true := by decide +kernel

/-- A mask of the bits from `k` up keeps the multiple of `2 ^ k` below. -/
theorem land_mask (x k : Nat) (hx : x < 2 ^ 64) (hk : k ≤ 64) : x &&& (2 ^ 64 - 2 ^ k) = x / 2 ^ k * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) * 2 ^ k by
      rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk],
    Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : k ≤ i
  · simp only [h1, decide_true, Bool.true_and, Nat.sub_add_cancel h1]
    by_cases h2 : i < 64
    · simp [show i - k < 64 - k by omega]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
  · simp [h1]

theorem mask_ne (x : BitVec 64) (k : Nat) (hk : k ≤ 5) (hx : 65 ≤ x.toNat) :
    (x &&& BitVec.ofNat 64 (2 ^ 64 - 2 ^ k)) ≠ BitVec.ofNat 64 (2 ^ k) := fun h => by
  have hp := Nat.two_pow_pos k
  have h32 : 2 ^ k ≤ 32 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk; simpa using this
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.sub_lt (by decide) hp),
    Nat.mod_eq_of_lt (by omega), land_mask _ _ x.isLt (by omega)] at h1
  have h2 : x.toNat / 2 ^ k = 1 := Nat.eq_of_mul_eq_mul_right hp (by rw [h1, Nat.one_mul])
  have h3 := Nat.lt_mul_div_succ x.toNat hp
  rw [h2] at h3
  omega

theorem mask16 (x : BitVec 64) (hx : 65 ≤ x.toNat) : (x &&& 18446744073709551600#64) ≠ 16#64 :=
  mask_ne x 4 (by decide) hx
theorem mask8 (x : BitVec 64) (hx : 65 ≤ x.toNat) : (x &&& 18446744073709551608#64) ≠ 8#64 :=
  mask_ne x 3 (by decide) hx
theorem mask4 (x : BitVec 64) (hx : 65 ≤ x.toNat) : (x &&& 18446744073709551612#64) ≠ 4#64 :=
  mask_ne x 2 (by decide) hx
theorem mask2 (x : BitVec 64) (hx : 65 ≤ x.toNat) : (x &&& 18446744073709551614#64) ≠ 2#64 :=
  mask_ne x 1 (by decide) hx

section
variable [Host]

/-- The loop's head, `i` turns done. -/
structure Inv (k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 61)
  lt : 32 * i + 32 < len m
  rdx : reg st.data .rdx = BitVec.ofNat 64 (len m - 32 * i)
  rdi : reg st.data .rdi = src m + BitVec.ofNat 64 (32 * i)
  r8 : reg st.data .r8 = dst m + BitVec.ofNat 64 (32 * i)
  rax : reg st.data .rax = dst m
  rsi : reg st.data .rsi = src m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (len m - 32)
  rsp : rspOf st.data = rspOf m
  saved : Saved m st.data
  copied : ∀ t < 32 * i, st.data.dmem.get? (dst m + BitVec.ofNat 64 t) =
    some ((m.dmem.get? (src m + BitVec.ofNat 64 t)).getD 0)
  frame : SameOutside m.dmem st.data.dmem (InRange (dst m) (len m))

/-- The tail, `c` turns done, the last ending at most 32 bytes from the end. -/
structure AtTail (k : Nat) (m : MachineData) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  lt : 32 * c < len m
  ge : len m ≤ 32 * c + 32
  rax : reg st.data .rax = dst m
  rsi : reg st.data .rsi = src m
  rcx : reg st.data .rcx = BitVec.ofNat 64 (len m - 32)
  rsp : rspOf st.data = rspOf m
  saved : Saved m st.data
  copied : ∀ t < 32 * c, st.data.dmem.get? (dst m + BitVec.ofNat 64 t) =
    some ((m.dmem.get? (src m + BitVec.ofNat 64 t)).getD 0)
  frame : SameOutside m.dmem st.data.dmem (InRange (dst m) (len m))

omit [Host] in
theorem zone_toNat {m : MachineData} (hpre : Pre m) : (zone m).toNat = (rspOf m).toNat - 40 ∧ 40 ≤ (rspOf m).toNat := by
  have hnw := hpre.zNw
  unfold NoWrap zone at hnw
  have hsp : 40 ≤ (rspOf m).toNat := by
    rcases Nat.lt_or_ge (rspOf m).toNat 40 with h | h
    · have h1 : (rspOf m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat + 2 ^ 64 - 40 := by
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      omega
    · exact h
  refine ⟨?_, hsp⟩
  unfold zone; rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp

/-- **The entry, 65 bytes or more**: the machine reaches the loop's head with no turn done. -/
theorem entry_mid {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) :
    Eventually (step1 Host.exe) (Inv k m 0) ⟨m, Host.addrOf k⟩ := by
  have hx : (m.regs.get64 .rdx).toNat = len m := rfl
  let RE : List (BitVec 64 × Nat) := [(zone m, 48)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.zMap, hpre.zNw⟩, trivial⟩ (by simp [RE])
  have hm0 : Match (Env.ofMachine m RE) (init [48] [(.rsp, .ptr 0 40)]) m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = zone m + BitVec.ofInt 64 40
    rw [← zone_add]; rfl
  have hm : Match (Env.ofMachine m RE) SE m := hm0.withAlign (r := 0) (by
    show (zone m).toNat % 2 ^ 4 = 0
    have := hpre.al; have := zone_toNat hpre; omega)
  refine walk_then hp mEntry hwf (by walk_ret) rfl hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    rw [BitVec.and_self] at hc
    have := congrArg BitVec.toNat hc
    rw [hx, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have e : (m.regs.get64 .rdx + 18446744073709551584#64).toNat = len m - 32 := by
      rw [BitVec.toNat_add, hx, show (18446744073709551584#64 : BitVec 64).toNat = 2 ^ 64 - 32 from rfl]
      simp only [Width.bits]; omega
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_true h1
    rw [e, show (33#64 : BitVec 64).toNat = 33 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    obtain ⟨⟨h1, h2⟩, -⟩ := hc
    have e : (m.regs.get64 .rdx + 18446744073709551551#64).toNat = len m - 65 := by
      rw [BitVec.toNat_add, hx, show (18446744073709551551#64 : BitVec 64).toNat = 2 ^ 64 - 65 from rfl]
      simp only [Width.bits]; omega
    unfold BitVec.ult at h1
    have e1 := of_decide_eq_false h1
    rw [e, show (4031#64 : BitVec 64).toNat = 4031 from rfl] at e1
    have e2 : len m - 65 ≠ 4031 := fun h => h2 (BitVec.eq_of_toNat_eq (by rw [e, h]; rfl))
    omega
  · rintro st ⟨hm', hc, hpc⟩
    have hd : st.data.dmem = m.dmem := Match.dmem_eq hm' hwf rfl
    have hr64 : m.regs.get64 .rdx = BitVec.ofNat 64 (len m) := by
      apply BitVec.eq_of_toNat_eq; rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine .done _ ⟨hpc, by omega, (hm'.regs .rdx _ rfl).trans (by rw [Nat.mul_zero, Nat.sub_zero]; exact hr64),
      (hm'.regs .rdi _ rfl).trans (by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm),
      (hm'.regs .r8 _ rfl).trans (by rw [Nat.mul_zero]; exact (BitVec.add_zero _).symm),
      hm'.regs .rax _ rfl, hm'.regs .rsi _ rfl, (hm'.regs .rcx _ rfl).trans ?_,
      (hm'.regs .rsp _ rfl).trans (by show zone m + BitVec.ofInt 64 40 = rspOf m; rw [← zone_add]; rfl),
      hm.saved hm' hwf rfl (by decide +kernel), fun t ht => absurd ht (Nat.not_lt_zero _),
      SameOutside.of_eq hd _⟩
    rw [eval_add_lit]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551584).toNat = 2 ^ 64 - 32 from rfl,
      BitVec.toNat_ofNat]
    show ((m.regs.get64 .rdx).toNat + (2 ^ 64 - 32)) % 2 ^ Width.W64.bits = (len m - 32) % 2 ^ 64
    rw [hx]
    simp only [Width.bits]
    omega
  all_goals
    rintro st ⟨-, hc, -⟩
    walk_conds at hc
    first
    | exact absurd hc.1 (mask16 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask8 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask4 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask2 _ (by rw [hx]; exact h65))
    | (have := congrArg BitVec.toNat hc.1; rw [hx, show (1#64 : BitVec 64).toNat = 1 from rfl] at this; omega)

omit [Host] in
/-- `c + x` for the immediate `c = -32`, `x` at least 32. -/
theorem add_m32 (x : Nat) (h : 32 ≤ x) (h' : x < 2 ^ 64) :
    BitVec.ofNat 64 18446744073709551584 + BitVec.ofNat 64 x = BitVec.ofNat 64 (x - 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (BitVec.ofNat 64 18446744073709551584).toNat = 2 ^ 64 - 32 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **A turn**: from the loop's head with `i` turns done, the machine reaches it with `i + 1` done or the tail. -/
theorem loop_mid {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hsmall : len m ≤ 4096) (i : Nat)
    (st : MachineState)
    (hI : Inv k m i st) : Eventually (step1 Host.exe) (fun st' => Inv k m (i + 1) st' ∨ AtTail k m (i + 1) st') st := by
  have hlt := hI.lt
  have s0 := hpre.sNw
  have d0 := hpre.dNw
  have ds := hpre.ds
  unfold NoWrap at s0 d0
  unfold Apart at ds
  let RL : List (BitVec 64 × Nat) := [(src m + BitVec.ofNat 64 (32 * i), 32), (dst m + BitVec.ofNat 64 (32 * i), 32)]
  let EL := Env.ofMachine st.data RL
  have hwf : EL.WF := Env.wf_of ⟨⟨(hpre.sMap.shift (by omega)).of_kept hI.saved.2.1, hpre.sNw.shift (by omega) (by omega)⟩,
    ⟨(hpre.dMap.shift (by omega)).of_kept hI.saved.2.1, hpre.dNw.shift (by omega) (by omega)⟩, trivial⟩
    (by
      have := (hpre.ds.symm.shift hpre.sNw hpre.dNw (o := 32 * i) (m := 32) (o' := 32 * i) (m' := 32) (by omega)
        (by omega) (by decide) (by decide))
      simpa [EL, RL, List.pairwise_cons] using this)
  have hm : Match EL SL st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial
      ⟨hI.rdi.trans (BitVec.add_zero _).symm, hI.r8.trans (BitVec.add_zero _).symm, trivial⟩
  have hrdx : EL.regs .rdx = BitVec.ofNat 64 (len m - 32 * i) := hI.rdx
  have hnext : BitVec.ofNat 64 18446744073709551584 + EL.regs .rdx = BitVec.ofNat 64 (len m - 32 * (i + 1)) := by
    rw [hrdx, add_m32 _ (by omega) (by omega)]; congr 1
  have hpost : ∀ d : MachineData, Match EL mLoop.S0 d →
      Saved m d ∧ (∀ t < 32 * (i + 1), d.dmem.get? (dst m + BitVec.ofNat 64 t) =
        some ((m.dmem.get? (src m + BitVec.ofNat 64 t)).getD 0)) ∧
      SameOutside m.dmem d.dmem (InRange (dst m) (len m)) := fun d hd => by
    have hfr : SameOutside st.data.dmem d.dmem (InRange (dst m + BitVec.ofNat 64 (32 * i)) 32) :=
      hd.sameOutside_one hwf (r := 1) mLoop_only rfl
    refine ⟨hI.saved.trans (hm.saved hd hwf rfl mLoop_keeps), fun t ht => ?_, fun q hq => ?_⟩
    · by_cases hti : t < 32 * i
      · rw [hfr _ (by range_omega)]
        exact hI.copied t hti
      · obtain ⟨j, rfl⟩ : ∃ j, t = 32 * i + j := ⟨t - 32 * i, by omega⟩
        have hc := hd.copy mLoop_copy (bd := dst m + BitVec.ofNat 64 (32 * i))
          (bs := src m + BitVec.ofNat 64 (32 * i)) rfl (by decide) rfl (show j < 32 by omega)
        rw [Nat.zero_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at hc
        rw [hc]
        show some ((st.data.dmem.get? (src m + BitVec.ofNat 64 (32 * i + j))).getD 0) = _
        rw [hI.frame _ (by range_omega)]
    · rw [hfr q fun h => hq (h.widen (by omega) hpre.dNw (by omega)), hI.frame q hq]
  refine walk_then hp mLoop hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨hm', hc, hpc⟩ => ?_,
    fun st' ⟨hm', hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨hsv, hcp, hfr⟩ := hpost _ hm'
    walk_conds at hc
    rw [hnext] at hc
    obtain ⟨h1, h2⟩ := hc
    unfold BitVec.ult at h1
    have e1 := of_decide_eq_false h1
    rw [BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl] at e1
    simp only [Width.bits] at e1
    rw [Nat.mod_eq_of_lt (by omega)] at e1
    have e2 : len m - 32 * (i + 1) ≠ 32 := fun h => h2 (by rw [h])
    refine .done _ (.inl ⟨hpc, by omega, (hm'.regs .rdx _ rfl).trans ?_, (hm'.regs .rdi _ rfl).trans ?_,
      (hm'.regs .r8 _ rfl).trans ?_, (hm'.regs .rax _ rfl).trans hI.rax, (hm'.regs .rsi _ rfl).trans hI.rsi,
      (hm'.regs .rcx _ rfl).trans hI.rcx, (hm'.regs .rsp _ rfl).trans hI.rsp, hsv, hcp, hfr⟩)
    · rw [eval_lit_add]; exact hnext
    · rw [eval_lit_add, show (Sym.reg .rdi).eval EL = _ from hI.rdi, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]; congr 2
    · rw [eval_lit_add, show (Sym.reg .r8).eval EL = _ from hI.r8, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add]; congr 2
  · obtain ⟨hsv, hcp, hfr⟩ := hpost _ hm'
    have hle : len m - 32 * (i + 1) ≤ 32 := by
      rcases Nat.lt_or_ge 32 (len m - 32 * (i + 1)) with h | h
      · exfalso
        have e1 : BitVec.ult (BitVec.ofNat 64 (len m - 32 * (i + 1))) 32#64 = false := by
          unfold BitVec.ult
          rw [BitVec.toNat_ofNat, show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.mod_eq_of_lt (by omega)]
          exact decide_eq_false (by omega)
        have e2 : (BitVec.ofNat 64 (len m - 32 * (i + 1)) == 32#64) = false := by
          rw [beq_eq_false_iff_ne]
          intro h'
          have := congrArg BitVec.toNat h'
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (32#64 : BitVec 64).toNat = 32 from rfl] at this
          omega
        have h := hc.1
        simp only [SBool.eval, CmpOp.apply, low_W64, eval_lit_add] at h
        rw [show (Sym.reg Reg64.rdx).eval EL = EL.regs .rdx from rfl, hnext,
          show (Sym.lit 32).eval EL = 32#64 from rfl, e1, e2] at h
        simp at h
      · exact h
    exact .done _ (.inr ⟨hpc, by omega, by omega, (hm'.regs .rax _ rfl).trans hI.rax,
      (hm'.regs .rsi _ rfl).trans hI.rsi, (hm'.regs .rcx _ rfl).trans hI.rcx, (hm'.regs .rsp _ rfl).trans hI.rsp,
      hsv, hcp, hfr⟩)

/-- **The tail**: the first and the last 32 bytes copied through the red zone, the machine returns with the copy. -/
theorem tail_mid {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) (c : Nat)
    (st : MachineState) (hT : AtTail k m c st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st := by
  have hlt := hT.lt
  have hge := hT.ge
  have s0 := hpre.sNw
  have d0 := hpre.dNw
  have z0 := hpre.zNw
  have ds := hpre.ds
  have dz := hpre.dz
  have sz := hpre.sz
  unfold NoWrap at s0 d0 z0
  unfold Apart at ds dz sz
  have hk := hT.saved.2.1
  let n32 := BitVec.ofNat 64 (len m - 32)
  let RT : List (BitVec 64 × Nat) :=
    [(src m, 32), (src m + n32, 32), (dst m, 32), (dst m + n32, 32), (zone m, 48)]
  let ET := Env.ofMachine st.data RT
  have hwf : ET.WF := Env.wf_of ⟨⟨(hpre.sMap.mono (by omega)).of_kept hk, hpre.sNw.mono (by omega)⟩,
    ⟨(hpre.sMap.shift (by omega)).of_kept hk, hpre.sNw.shift (by omega) (by omega)⟩,
    ⟨(hpre.dMap.mono (by omega)).of_kept hk, hpre.dNw.mono (by omega)⟩,
    ⟨(hpre.dMap.shift (by omega)).of_kept hk, hpre.dNw.shift (by omega) (by omega)⟩,
    ⟨hpre.zMap.of_kept hk, hpre.zNw⟩, trivial⟩ (by
      have a01 : Apart (src m) 32 (src m + n32) 32 := by simp only [n32]; range_omega
      have a02 : Apart (src m) 32 (dst m) 32 := by range_omega
      have a03 : Apart (src m) 32 (dst m + n32) 32 := by simp only [n32]; range_omega
      have a04 : Apart (src m) 32 (zone m) 48 := by range_omega
      have a12 : Apart (src m + n32) 32 (dst m) 32 := by simp only [n32]; range_omega
      have a13 : Apart (src m + n32) 32 (dst m + n32) 32 := by simp only [n32]; range_omega
      have a14 : Apart (src m + n32) 32 (zone m) 48 := by simp only [n32]; range_omega
      have a23 : Apart (dst m) 32 (dst m + n32) 32 := by simp only [n32]; range_omega
      have a24 : Apart (dst m) 32 (zone m) 48 := by range_omega
      have a34 : Apart (dst m + n32) 32 (zone m) 48 := by simp only [n32]; range_omega
      simp [ET, RT, List.pairwise_cons, a01, a02, a03, a04, a12, a13, a14, a23, a24, a34])
  have hsum : ∀ x y : Reg64, (Sym.bin .add .W64 (.reg x) (.reg y)).eval ET = ET.regs x + ET.regs y := fun x y => by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  have hm : Match ET STl st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show rspOf st.data = zone m + BitVec.ofInt 64 40
      rw [hT.rsp, ← zone_add]; rfl
    · exact hT.rsi.trans (BitVec.add_zero _).symm
    · show (Sym.bin .add .W64 (.reg .rsi) (.reg .rcx)).eval ET = ET.base 1 + BitVec.ofInt 64 0
      rw [hsum, show ET.regs .rsi = src m from hT.rsi, show ET.regs .rcx = n32 from hT.rcx]
      exact (BitVec.add_zero _).symm
    · exact hT.rax.trans (BitVec.add_zero _).symm
    · show (Sym.bin .add .W64 (.reg .rax) (.reg .rcx)).eval ET = ET.base 3 + BitVec.ofInt 64 0
      rw [hsum, show ET.regs .rax = dst m from hT.rax, show ET.regs .rcx = n32 from hT.rcx]
      exact (BitVec.add_zero _).symm
  refine walk_then hp mTail hwf (by walk_ret) hT.pc hm ⟨fun st' ⟨hm', _, hpc⟩ => ?_, trivial⟩
  have hfr : SameOutside st.data.dmem st'.data.dmem fun q =>
      InRange (dst m) 32 q ∨ InRange (dst m + n32) 32 q ∨ InRange (zone m) 40 q :=
    (hm'.sameOutside_below hwf mTail_writes).mono fun q ⟨p, hp, b, sz', hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ((inRange_iff (by simp only [n32]; range_omega)).mpr ⟨h1, h2⟩))
      · simp only [ET, RT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩))
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Stop.Ok, Sym.eval] at hpc
    rw [hpc, load_eq rfl (hpre.zMap.of_kept hk) (by decide), zone_add,
      hT.frame.word fun t ht => by rw [← zone_add]; range_omega]
    rfl
  · refine (hm'.regs .rsp _ rfl).trans ?_
    show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
    rw [← zone_add, BitVec.add_assoc]; rfl
  · -- The bytes: the head and the tail from this walk, the middle from the loop.
    apply List.ext_getElem (by simp [bytesOf])
    intro t h1 _
    simp only [bytesOf, List.length_map, List.length_range] at h1
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    have hsrc : ∀ u < len m, st.data.dmem.get? (src m + BitVec.ofNat 64 u) = m.dmem.get? (src m + BitVec.ofNat 64 u) :=
      fun u hu => hT.frame _ (by range_omega)
    by_cases hh : t < 32
    · have hc := hm'.copy mTail_head (bd := dst m) (bs := src m) rfl (by decide) rfl hh
      simp only [Nat.zero_add] at hc
      simp only [hc, Option.getD_some]
      exact hsrc t h1 ▸ rfl
    · by_cases ht : len m - 32 ≤ t
      · obtain ⟨j, rfl⟩ : ∃ j, t = len m - 32 + j := ⟨t - (len m - 32), by omega⟩
        have hc := hm'.copy mTail_tail (bd := dst m + n32) (bs := src m + n32) rfl (by decide) rfl
          (show j < 32 by omega)
        simp only [n32] at hc
        rw [Nat.zero_add, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at hc
        simp only [hc, Option.getD_some]
        exact hsrc _ h1 ▸ rfl
      · rw [hfr _ (by simp only [n32]; range_omega), hT.copied t (by omega)]
        rfl
  · exact (hm'.regs .rax _ rfl).trans hT.rax
  · intro q hq
    rw [show st'.data.dmem.get? q = st.data.dmem.get? q from (by
      apply hfr
      rintro (h | h | h)
      · exact hq (.inl (h.mono (by omega)))
      · exact hq (.inl (h.widen (by omega) hpre.dNw (by omega)))
      · exact hq (.inr h)), hT.frame q fun h => hq (.inl h)]
  · exact hT.saved.trans (hm.saved hm' hwf rfl mTail_keeps)

/-- **From 65 to 4096 bytes.** -/
theorem mid_spec {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (h65 : 65 ≤ len m)
    (hsmall : len m ≤ 4096) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.bind (entry_mid hp hpre h65 hsmall) fun st hI => ?_
  refine Eventually.bind (Sym.loop (Q := fun st => ∃ c, AtTail k m c st)
    (fun j st => ∃ i, j = len m - 32 * i ∧ Inv k m i st)
    (fun j st ⟨i, hj, hI⟩ => Eventually.mono (loop_mid hp hpre hsmall i st hI) fun st' h =>
      h.elim (fun hI' => .inr ⟨len m - 32 * (i + 1), by have := hI.lt; omega, i + 1, rfl, hI'⟩)
        fun hT => .inl ⟨i + 1, hT⟩)
    (n := len m - 32 * 0) ⟨0, rfl, hI⟩) fun st ⟨c, hT⟩ => tail_mid hp hpre h65 hsmall c st hT

/-- **More than 4096 bytes**: `rep movsb` copies (`rep_movsb_ok`), then the return. -/
theorem rep_spec {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hbig : 4097 ≤ len m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) ⟨m, Host.addrOf k⟩ := by
  have hx : (m.regs.get64 .rdx).toNat = len m := rfl
  have h65 : 65 ≤ len m := by omega
  have s0 := hpre.sNw
  have d0 := hpre.dNw
  have z0 := hpre.zNw
  have ds := hpre.ds
  have dz := hpre.dz
  unfold NoWrap at s0 d0 z0
  unfold Apart at ds dz
  let RE : List (BitVec 64 × Nat) := [(zone m, 48)]
  have hwf : (Env.ofMachine m RE).WF := Env.wf_of ⟨⟨hpre.zMap, hpre.zNw⟩, trivial⟩ (by simp [RE])
  have hm0 : Match (Env.ofMachine m RE) (init [48] [(.rsp, .ptr 0 40)]) m := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf m = zone m + BitVec.ofInt 64 40
    rw [← zone_add]; rfl
  have hal : (zone m).toNat % 2 ^ 4 = 0 := by have := hpre.al; have := zone_toNat hpre; omega
  have hm : Match (Env.ofMachine m RE) SE m := hm0.withAlign (r := 0) hal
  have e65 : (m.regs.get64 .rdx + 18446744073709551551#64).toNat = len m - 65 := by
    rw [BitVec.toNat_add, hx, show (18446744073709551551#64 : BitVec 64).toNat = 2 ^ 64 - 65 from rfl]
    simp only [Width.bits]; omega
  refine walk_then hp mEntry hwf (by walk_ret) rfl hm ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    rw [BitVec.and_self] at hc
    have := congrArg BitVec.toNat hc
    rw [hx, show (0#64 : BitVec 64).toNat = 0 from rfl] at this
    omega
  · rintro st ⟨-, hc, -⟩
    walk_conds at hc
    have e : (m.regs.get64 .rdx + 18446744073709551584#64).toNat = len m - 32 := by
      rw [BitVec.toNat_add, hx, show (18446744073709551584#64 : BitVec 64).toNat = 2 ^ 64 - 32 from rfl]
      simp only [Width.bits]; omega
    have h1 := hc.1
    unfold BitVec.ult at h1
    have := of_decide_eq_true h1
    rw [e, show (33#64 : BitVec 64).toNat = 33 from rfl] at this
    omega
  · -- `rep movsb`.
    rintro ⟨d, pc⟩ ⟨hm', -, hpc⟩
    simp only [Stop.Ok] at hpc
    subst hpc
    have hd : d.dmem = m.dmem := Match.dmem_eq hm' hwf rfl
    have hdp : (movsbD :: code.drop 82).IsInfixAt Host.prog (k + 81) :=
      List.IsInfixAt.trans (show (movsbD :: code.drop 82).IsInfixAt code 81 from ⟨[], by rfl⟩) hp.1
        (List.cons_ne_nil _ _)
    have hrsp : rspOf d = zone m + BitVec.ofInt 64 40 := hm'.regs .rsp _ rfl
    refine Eventually.bind (rep_movsb_ok hdp (hm'.df.trans hpre.df) (s := src m) (t := dst m)
      (show d.regs.get64 .rsi = src m from hm'.regs .rsi _ rfl) (show d.regs.get64 .rdi = dst m from hm'.regs .rdi _ rfl)
      ((hm'.regs .rcx _ rfl).trans (by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl)) (by omega)
      (hd ▸ hpre.sMap) (hd ▸ hpre.dMap) hpre.sNw hpre.dNw hpre.ds.symm) fun st2 ⟨hpc2, hout⟩ => ?_
    have hk2 : Kept m.dmem st2.data.dmem := fun q hq => by
      by_cases hin : InRange (dst m) (len m) q
      · rw [inRange_iff hpre.dNw] at hin
        obtain ⟨i, hi, rfl⟩ : ∃ i, i < len m ∧ q = dst m + BitVec.ofNat 64 i :=
          ⟨q.toNat - (dst m).toNat, by omega, by
            apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
        rw [hout.copied i hi, hd]
        exact hpre.sMap i hi
      · rw [hout.frame q hin, hd]; exact hq
    have hrsp2 : rspOf st2.data = zone m + BitVec.ofInt 64 40 :=
      (hout.regs .rsp (by decide) (by decide) (by decide)).trans hrsp
    have hwf2 : (Env.ofMachine st2.data RE).WF :=
      Env.wf_of ⟨⟨hpre.zMap.of_kept hk2, hpre.zNw⟩, trivial⟩ (by simp [RE])
    have hm20 : Match (Env.ofMachine st2.data RE) (init [48] [(.rsp, .ptr 0 40)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp2, trivial⟩ trivial trivial trivial
    have hm2 : Match (Env.ofMachine st2.data RE) SE st2.data := hm20.withAlign (r := 0) hal
    refine walk_then hp mRet hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 rfl
    have hsv3 : Saved st2.data st3.data := hm2.saved hm3 hwf2 rfl (by decide +kernel)
    refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Stop.Ok, Sym.eval] at hpc3
      rw [hpc3, load_eq rfl (hpre.zMap.of_kept hk2) (by decide), zone_add,
        hout.frame.word fun t ht => by rw [← zone_add]; rw [inRange_iff hpre.dNw]; range_omega, hd]
      rfl
    · refine (hm3.regs .rsp _ rfl).trans ?_
      show zone m + BitVec.ofInt 64 48 = rspOf m + 8#64
      rw [← zone_add, BitVec.add_assoc]; rfl
    · apply List.ext_getElem (by simp [bytesOf])
      intro t h1 _
      simp only [bytesOf, List.length_map, List.length_range] at h1
      simp only [bytesOf, List.getElem_map, List.getElem_range, hd3, hout.copied t h1, hd]
    · exact (hm3.regs .rax _ rfl).trans
        ((hout.regs .rax (by decide) (by decide) (by decide)).trans (hm'.regs .rax _ rfl))
    · intro q hq
      rw [hd3, hout.frame q fun h => hq (.inl h), hd]
    · refine ⟨fun r hr => ?_, fun q hq => hd3 ▸ hk2 q hq, hsv3.2.2.trans (hout.df.trans hm'.df)⟩
      have hr' : r ≠ .rsi ∧ r ≠ .rdi ∧ r ≠ .rcx := by cases r <;> simp_all [calleeSaved]
      rw [hsv3.1 r hr, hout.regs r hr'.1 hr'.2.1 hr'.2.2]
      exact (Match.saved hm hm' hwf rfl (by decide +kernel)).1 r hr
  · rintro st ⟨-, hc, -⟩
    have h := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, eval_add_lit] at h
    rw [show Sym.eval (Env.ofMachine m RE) (.reg .rdx) = m.regs.get64 .rdx from rfl,
      show Sym.eval (Env.ofMachine m RE) (.lit 4031) = 4031#64 from rfl] at h
    have ea : BitVec.ult (m.regs.get64 .rdx + BitVec.ofNat 64 18446744073709551551) 4031#64 = false := by
      unfold BitVec.ult; rw [e65, show (4031#64 : BitVec 64).toNat = 4031 from rfl]; exact decide_eq_false (by omega)
    have eb : (m.regs.get64 .rdx + BitVec.ofNat 64 18446744073709551551 == 4031#64) = false := by
      rw [beq_eq_false_iff_ne]; intro h'
      have := congrArg BitVec.toNat h'
      rw [e65, show (4031#64 : BitVec 64).toNat = 4031 from rfl] at this
      omega
    rw [ea, eb] at h
    simp at h
  all_goals
    rintro st ⟨-, hc, -⟩
    walk_conds at hc
    first
    | exact absurd hc.1 (mask16 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask8 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask4 _ (by rw [hx]; exact h65))
    | exact absurd hc.1 (mask2 _ (by rw [hx]; exact h65))
    | (have := congrArg BitVec.toNat hc.1; rw [hx, show (1#64 : BitVec 64).toNat = 1 from rfl] at this; omega)

/-- **The contract**: placed anywhere, `memcpy` returns with the destination a copy of the source, any length. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := fun m hpre => by
  rcases Nat.lt_or_ge (len m) 65 with h | h
  · exact small_spec hp hpre h
  · rcases Nat.lt_or_ge (len m) 4097 with h' | h'
    · exact mid_spec hp hpre h (by omega)
    · exact rep_spec hp hpre h'

end

end

end X86.Pilot.Memcpy
