module

public import ProverAsm.Commit.X64.RunLayers.Lone.C22
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.C22
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: from `c45`

After the source's block is copied, `w45`'s seven leaves: three panics (the block's bounds, the
split of the block at `half · n`), two returns (`half = 0`; `n = 0` on the add path) and the row
heads `c109` and `c239`. The block, the input, is untouched.
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w45 := run code (jumpTable code) cuts c45.i c45.S

@[expose] public section

/-- The block, as `c45`'s leaves compute it from its first word (ghost `34`). -/
def blk45S : Sym := .bin .add .W64 (.load 1 40 8) (.bin .mul .W64 (.var 34) (.lit 8))

theorem e45_109 : edgeOkF 18 (σMul blk45S) c45 c109 13 w45.S5 [(4, 0, 296)] = true := by decide +kernel
theorem e45_239 : edgeOkF 18 (σAdd blk45S) c45 c239 13 w45.S4 [(4, 0, 296)] = true := by decide +kernel
theorem c45_109 : (c45.dirty ++ [(4, 0, 296)]).all (covered (σMul blk45S) [] c45 c109) = true := by decide
theorem c45_239 : (c45.dirty ++ [(4, 0, 296)]).all (covered (σAdd blk45S) [] c45 c239) = true := by decide
theorem x45_2 : exitOk 48 c45.toCut w45.S2 (.var 16) [(4, 0, 296)] = true := by decide +kernel
theorem x45_3 : exitOk 48 c45.toCut w45.S3 (.var 16) [(4, 0, 296)] = true := by decide +kernel

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- The cuts `c45`'s walk reaches. -/
def After45 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c109 (P109 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **From `c45`.** -/
theorem c45_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c45 (P45 S a m0) g st) :
    Eventually (step1 Host.exe) (After45 k S a m0) st := by
  obtain ⟨⟨hb0, hG⟩, h29, h34, -, -, hrows0⟩ := hA.p
  have hR := R_of rfl h hA hG
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  let E := c45.envAt k g st.data
  have hlf := lim_frames (E := E) h hS (by show (c45.regions g)[0]? = _; rw [hR]; rfl)
    (by show (c45.regions g)[4]? = _; rw [hR]; rfl)
  have V := vals13 (B := c45.toCut) (ret := (Host.addrOf (k + c45.ret)).toBitVec) h hR hb0
  have V7 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be := V.1
  have V9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.half := V.2.1
  have V10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n := V.2.2.1
  have V40 : (Sym.load 1 40 8).eval E = a.bufPtr := V.2.2.2.2.2.1
  have eblk : blk45S.eval E = a.blk := by
    show BinOp.apply .add .W64 ((Sym.load 1 40 8).eval E) (BinOp.apply .mul .W64 (g 34)
      ((Sym.lit 8).eval E)) = a.blk
    rw [add64, mul64, V40, h34, eval_lit, ← BitVec.ofNat_mul, LoneArgs.blk, Nat.mul_comm _ 8]
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After45 k S a m0) st' := fun hw hl _ _ hm hpc hrsp =>
    (stop_fin hp hA hR hm hw hl hpc hrsp).mono fun _ h => .inl h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w45
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP345 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP355 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP345 (by simp [stopEntries]) hm hpc (by decide), trivial⟩
  · -- `half = 0`: the return
    have hc0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, and64, V9, BitVec.and_self] at hc0
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x45_2 (hlf _ (by decide))
      (Rows.of_empty (.inl (ofNat_eq_zero hhw hc0)))))
  · -- `n = 0` on the add path: the return
    have hc0 : CmpOp.apply .eq .W64 ((Sym.load 10 0 8).eval E) (BitVec.ofNat 64 0) = true := hc.1
    rw [eq64, V10] at hc0
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x45_3 (hlf _ (by decide))
      (Rows.of_empty (.inr (ofNat_eq_zero hnw hc0)))))
  · -- the add loop's head
    obtain ⟨hcn, hctw, hch, -⟩ := hc
    have hn0 : CmpOp.apply .eq .W64 ((Sym.load 10 0 8).eval E) (BitVec.ofNat 64 0) = false := hcn
    have htw0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 29) (E.vars 29))
        (BitVec.ofNat 64 0) = true := hctw
    have hh0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = false := hch
    rw [eq64, V10] at hn0
    rw [eq64, and64, BitVec.and_self] at htw0
    rw [eq64, and64, V9, BitVec.and_self] at hh0
    have hhalf : 0 < a.half := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hh0; exact absurd hh0 (by decide)
    have hn : 0 < a.n := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hn0; exact absurd hn0 (by decide)
    have htw : a.tw = 0 := tw_eq_zero (by
      rw [← h29]
      exact beq_iff_eq.mp htw0)
    refine .done _ (.inr (.inr (to_head h hS hA hR hb0 hG hm hpc e45_239 (by decide) c45_239 rfl
      rfl rfl (fun j hj => gOf_low hj (by decide)) fun hb' hsame => ?_)))
    refine ⟨⟨hb', G11_of hG fun j hj => gOf_low hj (by decide)⟩, addG_of h hhalf V7 V9 V10, htw, hn,
      0, hhalf, ⟨rfl, ?_, ?_⟩, hrows0.frame hsame⟩
    · show blk45S.eval E = _
      rw [eblk, Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 ((Sym.lit 96).eval E) (blk45S.eval E) = blk45S.eval E + 96#64
      rw [add64, BitVec.add_comm]
      rfl
  · -- the mul loop's head
    obtain ⟨hctw, hch, -⟩ := hc
    have htw0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.vars 29) (E.vars 29))
        (BitVec.ofNat 64 0) = false := hctw
    have hh0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 9 0 8).eval E)
        ((Sym.load 9 0 8).eval E)) (BitVec.ofNat 64 0) = false := hch
    rw [eq64, and64, BitVec.and_self] at htw0
    rw [eq64, and64, V9, BitVec.and_self] at hh0
    have hhalf : 0 < a.half := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hh0; exact absurd hh0 (by decide)
    have htw : a.tw ≠ 0 := fun h0 => by
      rw [show E.vars 29 = g 29 from rfl, h29, h0] at htw0
      exact absurd htw0 (by decide)
    refine .done _ (.inr (.inl (to_head h hS hA hR hb0 hG hm hpc e45_109 (by decide) c45_109 rfl
      rfl rfl (fun j hj => gOf_low hj (by decide)) fun hb' hsame => ?_)))
    refine ⟨⟨hb', G11_of hG fun j hj => gOf_low hj (by decide)⟩,
      mulG_of h hhalf V7 V9 V10 eblk h29, htw, 0, hhalf, ⟨rfl, ?_, ?_⟩, hrows0.frame hsame⟩
    · show blk45S.eval E = _
      rw [eblk, Nat.zero_mul, Nat.mul_zero]
      exact (BitVec.add_zero _).symm
    · exact ((mulG_of h hhalf V7 V9 V10 eblk h29).2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        rw [Nat.add_zero, Nat.mul_comm a.half])

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
