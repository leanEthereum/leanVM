module

public import X86.Spec.Frame
public import X86.Sym
public import X86.Sym.Facts
public import X86.Code.F.Memcpy
public meta import X86.Code.F.Memcpy
public meta import X86.Sym

/-!
# `memcpy`'s contract

`memcpy(dst, src, n)` (compiler_builtins, the program's own): the `n` bytes at RSI copied to RDI, which it returns in
RAX, for buffers apart. It writes nothing else but up to 32 bytes of the red zone, at RSP - 40; it reads the
return address at RSP. A caller applies the contract at its `call memcpy`, the program's proof of it supplying the
`Spec` (`X86.Pilot.KeccakF.spec` takes it as a hypothesis).

Up to 64 bytes (`small_spec`), the length decides every branch: one kernel decision runs the walk for each length and
checks its writes copy the source (`copyOk`), its frame, its registers and its return (`smallOk`).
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
from both; the stack aligned as the ABI has it at a function's entry; at most 4096 bytes (more go by `rep movsb`,
whose proof is to come). -/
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
  small : len m ≤ 4096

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

end

end X86.Pilot.Memcpy
