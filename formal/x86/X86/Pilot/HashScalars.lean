module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Sym.Gf2
public import X86.Code.F.Merkle_hash_to_scalars_729d8cd6
public meta import X86.Code.F.Merkle_hash_to_scalars_729d8cd6
public meta import X86.Sym

/-!
# Pilot: `merkle::hash_to_scalars::<F128>`, a digest as two scalars

`hash_to_scalars(hash)` (`crates/fiat_shamir_prover/src/merkle.rs`): the digest's two halves as two field elements,
the same 32 bytes. The binary copies them through the red zone, 16 bytes at a time; one walk (the loop of two turns
unrolls).
-/

namespace X86.Pilot.HashScalars

open X86.Sym X86.Code.F.Merkle_hash_to_scalars_729d8cd6

@[expose] public section

/-- The output (region 0), the digest (region 1), the red zone and the return address (region 2). -/
def H0 : SState := init [32, 32, 72] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rsp, .ptr 2 64)]

sym_walk hA := run code jumps [] 0 H0

theorem hA_ok : ((List.range 4).all (fun t => loadSym hA.S0.mem 0 (8 * t) 8 == .load 1 (8 * t) 8) &&
    hA.S0.reg .rsp == some (.ptr 2 72) && csOk hA.S0 &&
    writesWithin hA.S0 [(0, 0, 32), (2, 0, 64)] && hA.S0.regions == [32, 32, 72]) = true := by decide +kernel

/-- The output, the digest, the stack from 64 bytes below RSP. -/
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def hashOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def zoneOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64

/-- The precondition: the output, the digest and the stack data memory, apart, not wrapping. -/
structure Pre (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 32
  oNw : NoWrap (outOf m) 32
  hMap : Mapped m.dmem (hashOf m) 32
  hNw : NoWrap (hashOf m) 32
  zMap : Mapped m.dmem (zoneOf m) 72
  zNw : NoWrap (zoneOf m) 72
  sp : 64 ≤ (rspOf m).toNat
  oh : Apart (outOf m) 32 (hashOf m) 32
  oz : Apart (outOf m) 32 (zoneOf m) 72
  hz : Apart (hashOf m) 32 (zoneOf m) 72

/-- The postcondition: the output holds the digest's words; every other byte as it was but the red zone; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t < 4, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * t)) = word m.dmem (hashOf m + BitVec.ofNat 64 (8 * t))) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 32 p ∨ InRange (zoneOf m) 64 p) ∧ Saved m m'

/-- `MOVB $1, %dl` then `MOVL %edx, %r8d`: bit 0 of R8B is set. -/
theorem low_merge_one (x : BitVec 64) :
    low .W8 (ext .W32 (low .W32 (x.replaceLow (low .W8 (BitVec.ofNat 64 1))))) = 1#8 := by
  have h := congrArg BitVec.toNat (Gf2.low8_replaceLow x (low .W8 (BitVec.ofNat 64 1)))
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, BitVec.toNat_setWidth, Width.bits] at h ⊢
  rw [show (1#64 : BitVec 64).toNat = 1 from rfl] at h
  rw [show (1#8 : BitVec 8).toNat = 1 from rfl]
  omega

section
variable [XHostV]

/-- **The contract**: placed anywhere, `hash_to_scalars` writes the digest's 32 bytes as the two scalars. -/
theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have o0 := hpre.oNw
  have h0 := hpre.hNw
  have z0 := hpre.zNw
  have aoh := hpre.oh
  have aoz := hpre.oz
  have ahz := hpre.hz
  have hsp := hpre.sp
  unfold NoWrap at o0 h0 z0
  unfold Apart at aoh aoz ahz
  have hz : (zoneOf m).toNat = (rspOf m).toNat - 64 := by
    unfold zoneOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  let E := Env.ofMachine m [(outOf m, 32), (hashOf m, 32), (zoneOf m, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.hMap, hpre.hNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩
    (by simp [E, hpre.oh, hpre.oz, hpre.hz])
  have hm : Match E H0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      (show rspOf m = zoneOf m + BitVec.ofNat 64 64 by unfold zoneOf; rw [BitVec.sub_add_cancel]).trans
        (eval_ptr rfl 64).symm, trivial⟩ trivial trivial trivial
  have hok := hA_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨hw, hsp'⟩, hcs⟩, hww⟩, hreg⟩ := hok
  refine walk_then hp hA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_,
    fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    refine ⟨?_, ?_, fun t ht => ?_, ?_, hm'.calleeSaved hcs, hk, hm'.df⟩
    · rw [hpc', show (Sym.load 2 64 8).eval E = E.load 2 64 8 from rfl,
        load_eq (r := 2) rfl hpre.zMap (by decide)]
      unfold zoneOf
      rw [BitVec.sub_add_cancel]
      rfl
    · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp', show (Sym.ptr 2 72).eval E = zoneOf m +
        BitVec.ofNat 64 72 from eval_ptr rfl 72]
      unfold zoneOf
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    · rw [hm'.word hwf (r := 0) (o := 8 * t) (sz := 32) (by rw [hreg]; rfl) rfl (by omega), hw t ht]
      exact load_eq (r := 1) rfl hpre.hMap (by omega)
    · refine (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by dsimp only at h2; omega⟩)
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by dsimp only at h2; omega⟩)
  · -- The second turn skipped: bit 0 of R8B is set, so it is not.
    have h1 : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .rdx) (.lit 1)))
      (.lit 1)) (.lit 0))).eval E = false := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, UnOp.apply, Bool.not_eq_false', beq_iff_eq] at h1
    rw [low_merge_one] at h1
    exact absurd h1 (by decide)

end

end

end X86.Pilot.HashScalars
