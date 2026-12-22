module

public import ProverAsm.Transcript.X64Tier.IntoProof.Loads
public meta import ProverAsm.Transcript.X64Tier.IntoProof.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateIntoProof

/-!
# `into_proof`: the first loop

The steps of the first loop, each from a cut to the cuts its walk reaches: `Ctx.entry_step` (the
prologue, to `c1` with no opening started).
-/

namespace ProverAsm.Transcript.X64Tier.IntoProof

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.ProverStateIntoProof

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk w1 := run code (jumpTable code) cuts c1.i c1.S
sym_walk w3 := run code (jumpTable code) cuts c3.i c3.S
sym_walk w3b := run code (jumpTable code) cuts c3b.i c3b.S
sym_walk w6 := run code (jumpTable code) cuts c6.i c6.S
sym_walk wr := run code (jumpTable code) cuts cr.i cr.S
sym_walk w8 := run code (jumpTable code) cuts c8.i c8.S

/-- RBP after the prologue: the openings' end. -/
def rbpE : Sym :=
  .bin .add .W64 (.load 1 272 8)
    (.bin .mul .W64 (.bin .add .W64 (.load 1 280 8) (.bin .mul .W64 (.load 1 280 8) (.lit 2)))
      (.lit 8))

/-- The prologue's edge to `c1`. -/
def σE : List (Nat × Sym) := [(20, .load 1 272 8), (21, rbpE), (22, .lit 0), (23, .var 15)]

theorem pushed_length (O : List (List UInt8)) : pushed O O.length = [] := by
  simp [pushed]

/-- `ps`'s proof header is in `ps`. -/
theorem hdr_in_ps {ps p : BitVec 64} (h : InRange (ps + BitVec.ofNat 64 proofOff) 24 p) :
    InRange ps psSize p := by
  unfold InRange at h ⊢
  simp only [proofOff, psSize] at h ⊢
  bv_omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {sponge : Sponge}
  {proof : List UInt8} {O : List (List UInt8)} {h : PsHeap} {m0 : MachineData}
  (hc : Ctx rt S σ0 sponge proof O h m0)

include hc

/-- **The prologue**: from the entry, the machine reaches `c1` with no opening started. -/
theorem Ctx.entry_step {k : Nat} (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 fsz (Out S σ0 h m0) (Hp S σ0 h m0) c1 (F1 rt σ0 proof O h m0) g' st')
      ⟨m0, Host.addrOf k⟩ := by
  have hA := hc.at_entry (k := k)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hwr := hm.sameOutside_within hA.wf (lim := [(0, 0, 80)]) (by decide +kernel)
  have hs : SameOutside m0.dmem st'.data.dmem (Frame m0) :=
    hwr.mono fun a ha => hc.frame_writes (c := entry) rfl g0_17 (by omega) ha
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨-, l272, l280⟩ := hc.psTail (d := m0.dmem) (fun _ _ => rfl)
  have hb1 : (entry.envAt k (g0 m0) m0).base 1 = reg m0 .rsi :=
    (base1 (c := entry.toCut) rfl).trans (g0_reg .rsi)
  have e272 : (entry.envAt k (g0 m0) m0).load 1 272 8 = h.openings.ptr := by
    rw [load_eq (v := h.openings.ptr.toNat) (by rw [hb1]; exact l272)]
    simp
  have e280 : (entry.envAt k (g0 m0) m0).load 1 280 8 = BitVec.ofNat 64 O.length :=
    load_eq (by rw [hb1]; exact l280)
  refine .done _ ⟨_, hA.next (B := c1) hm hpc (σ := σE) (p := 4) (lim := [(0, 0, 80)])
    (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq) (covered_cov (ex := []) (fun _ _ => rfl) (by decide +kernel) fun _ h => h) ?_⟩
  refine ⟨⟨g0_18 (m0 := m0), e272, (hm.df.trans rfl).trans hc.df⟩,
    hc.rd_frame (d := m0) (fun _ _ => rfl) hs, O.length, le_refl _, ?_,
    .inl ⟨rfl, rfl, σ0, h.proof, ?_⟩⟩
  · show rbpE.eval (entry.envAt k (g0 m0) m0) = _
    simp only [rbpE, Sym.eval, BinOp.apply, low_W64, ext_W64, e272, e280, hdrAt]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    omega
  · rw [pushed_length, List.append_nil]
    exact hc.heap_frame (by simp) hc.heap0 (fun p hp' => .inl (hdr_in_ps hp')) hs hk

end

end

end ProverAsm.Transcript.X64Tier.IntoProof
