module

public import X86.Pilot.ADRows0
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the rows' vector (333 to 344)

`RC`: what every point of the rows keeps (the low rounds' vectors and transcript, the frame words). The walk `w333`
past the tenth round (the per-slot check refuted by `17 ≤ vars`) and `from_elem` into the rows' header: `B344`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The slot test `nW & 0x1C000` of a power of two from `2^17` up is zero. -/
theorem slot_zero : ∀ v < 41, 17 ≤ v → (2 ^ v % 2 ^ 32) &&& 114688 = 0 := by decide +kernel

theorem slot_cond [Labels] (E : Env) {v : Nat} (h17 : 17 ≤ v) (h40 : v ≤ 40)
    (hx : E.load 0 40 8 = BitVec.ofNat 64 (2 ^ v)) {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 40 8) (.lit 114688)) (.lit 0))).eval E = b) :
    b = false := by
  rw [← h]
  have hz := slot_zero v (by omega) h17
  have hv : 2 ^ v < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [SBool.eval, Sym.eval, hx, CmpOp.apply, BinOp.apply, Bool.not_eq_false', beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]
  rw [show 114688 % 2 ^ 64 % 2 ^ 32 = 114688 by decide, hz]

/-- `x >> s` of a word. -/
theorem shr_eval (x : BitVec 64) (s : Nat) (hsc : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)).toNat = x.toNat / 2 ^ s := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [hsc]
  show (x >>> s).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The frame bytes the rows keep: the claims' word (40), the slot and the table (152, 168), `vars` (160), the
transcript (488). -/
def InFr (m : MachineData) (q : BitVec 64) : Prop :=
  (R0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 56 ∨
    (R0 m).toNat + 160 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 184 ∨
    (R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728

/-- **What every point of the rows keeps**: the low rounds' transcript and vectors, the frame words. -/
structure RC (K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  us : vecV st.data.dmem (sv m) = (rlo gS (inOf m) n 10).2.2.2.1
  lw : vecV st.data.dmem (fa m 104) = (rlo gS (inOf m) n 10).2.2.2.2
  wu : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsU m)

/-- `RC` at another point: its `Body`, the round vectors and the kept frame bytes. -/
theorem RC.keep (hpre : Pre K Kc m) {n : Nat} {st st' : MachineState} (h : RC K m n st) (hB : Body K m st')
    (hv : ∀ v ∈ hs3 m, vecV st'.data.dmem v = vecV st.data.dmem v)
    (hfr : ∀ q, InFr m q → st'.data.dmem.get? q = st.data.dmem.get? q) : RC K m n st' := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, -, -, hg, -, -, -⟩ := geo hpre
  have hso : SameOutside st.data.dmem st'.data.dmem (fun q => ¬InFr m q) := fun q hq =>
    hfr q (Classical.byContradiction hq)
  refine ⟨hB, h.nonce, fsAt_keep h.fs hso fun i hi hx => hx ?_, ?_, ?_, ?_, ?_, h.wu.keep hso fun p hp i hi hx => hx ?_⟩
  · have e := fs_nat hpre hi
    unfold InFr; rw [e]; omega
  · rw [hv _ (by simp [hs3])]; exact h.ms
  · rw [hv _ (by simp [hs3])]; exact h.cs
  · rw [hv _ (by simp [hs3])]; exact h.us
  · rw [hv _ (by simp [hs3])]; exact h.lw
  · have ho : p.1 = 160 ∨ p.1 = 40 ∨ p.1 = 152 ∨ p.1 = 168 := by
      simp only [wsU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (fa_nat hpre (o := p.1 + i) (by omega)).trans (by omega)
    unfold InFr; rw [e]; omega

/-- **The rows' vector** (344): `n` zeros of the rows, RBP `nW / 2^14`, R12 `nW`. -/
structure B344 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 344)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128]) []
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 232
  rbx : st.data.regs.get64 .rbx = fa m 488

omit [XHostV] [AllocModel] in
/-- The table's length as a word. -/
theorem nW_word (m : MachineData) : reg m .rdx = BitVec.ofNat 64 (nW m) := by
  unfold nW; simp

end

end

end X86.Pilot.ADRows
