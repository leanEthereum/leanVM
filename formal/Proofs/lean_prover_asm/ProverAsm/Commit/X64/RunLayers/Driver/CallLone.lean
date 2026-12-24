module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallPre
public import ProverAsm.Commit.X64.RunLayers.Contract

/-!
# `run_layers`' driver: the lone-layer closure's call

At a call of the lone-layer closure (`s2`) from a sweep of layer `L`, block `b`: its arguments `loneA` (as `loneA`'s,
`block_size_half` at `24`), and `lone_pre`, `LonePre` from the frame's words (`FrameS`, its captures `capsL`) and
`call_facts`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (LoneArgs LonePre)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The lone-layer closure's arguments at block `b` of layer `L`. -/
def loneA (a : RunLayersArgs) (m0 : MachineData) (L b : Nat) (src : BitVec 64) : LoneArgs where
  N := a.dim
  self := reg m0 .rdi
  env := fb m0 + BitVec.ofNat 64 56
  pLayer := fb m0 + BitVec.ofNat 64 16
  pGlobal := fb m0 + BitVec.ofNat 64 144
  pSub := fb m0 + BitVec.ofNat 64 256
  pNb := fb m0 + BitVec.ofNat 64 168
  pBe := fb m0 + BitVec.ofNat 64 48
  pSrc := fb m0 + BitVec.ofNat 64 128
  pHalf := fb m0 + BitVec.ofNat 64 24
  pN := fb m0 + BitVec.ofNat 64 232
  layer := L
  sub := a.sub
  nb := 2 ^ (L - a.outer)
  half := 2 ^ (a.N - L - 1)
  n := a.numNtts
  bufPtr := a.bufPtr
  bufLen := a.buf.length
  src := srcOf a src
  b := b

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData} {L : Nat}

omit [Host] in
theorem loneA_be (hL : L + 1 ≤ a.N) (b : Nat) (src : BitVec 64) :
    (loneA a m0 L b src).be = a.numNtts * 2 ^ (a.N - L) := by
  show 2 * 2 ^ (a.N - L - 1) * a.numNtts = _
  rw [Nat.mul_comm, show 2 ^ (a.N - L) = 2 * 2 ^ (a.N - L - 1) by
    rw [← Nat.pow_succ']; congr 1; omega]

omit [Host] in
theorem loneA_blk (hL : L + 1 ≤ a.N) (b : Nat) (src : BitVec 64) : (loneA a m0 L b src).blk = blkAt a L b := by
  show a.bufPtr + BitVec.ofNat 64 (8 * (b * (loneA a m0 L b src).be)) = _; rw [loneA_be hL]; rfl

/-- **The lone-layer closure's precondition** at block `b` of layer `L`. -/
theorem lone_pre (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) (hk : Kept m0.dmem d.dmem) {b : Nat} {src : BitVec 64}
    (hL : a.outer ≤ L) (h3 : L + 1 ≤ a.N) (hbl : b < 2 ^ (L - a.outer))
    (hsrc : src = 0 ∨ ∃ xs, a.src = some (src, xs)) (hF : FrameS a m0 L 1 src d.dmem) (hC : CapW a m0 capsL d.dmem)
    (hrdi : reg d .rdi = fb m0 + BitVec.ofNat 64 56) (hrsi : (reg d .rsi).toNat = b) :
    LonePre Sc (loneA a m0 L b src) d := by
  have c := call_facts h hSc hd hb hk hL (by omega) hbl hsrc (tab := ".LCPI637_0") (by decide)
  have hbe := loneA_be (m0 := m0) h3 b src
  have hblk := loneA_blk (m0 := m0) h3 b src
  obtain ⟨w16, w24, w48, w128, w136, w144, w152, w168⟩ := hF
  have ev : ∀ k, (loneA a m0 L b src).env + BitVec.ofNat 64 k = fb m0 + BitVec.ofNat 64 (56 + k) :=
    fun k => addr_add _ _ _
  unfold LonePre
  rw [hblk, hbe]
  refine ⟨c.df, c.rsp, c.stk, hrdi, hrsi, fun cl hcl => ?_, fun r hr => ?_, c.ntt, c.tabs, c.tabsA, c.got, c.dim63,
    by show L < a.dim; have := c.Ndim; omega, c.gb, c.sub, Nat.pow_lt_pow_right (by decide) (by have := c.N63; omega),
    Nat.pow_lt_pow_right (by decide) (by have := c.N63; omega), c.n, c.fits, c.len, c.mapped, c.off, ?_⟩
  · simp only [LoneArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl) | hopt
    · exact hC (o := 56) (v := .var 5) (by decide)
    · rw [ev]; exact hC (o := 64) (v := .ptr 0 16) (by decide)
    · rw [ev]; exact hC (o := 72) (v := .ptr 0 144) (by decide)
    · rw [ev]; exact hC (o := 80) (v := .ptr 0 48) (by decide)
    · rw [ev]; exact hC (o := 88) (v := .ptr 0 128) (by decide)
    · rw [ev]; exact hC (o := 96) (v := .var 4) (by decide)
    · rw [ev]; exact hC (o := 104) (v := .var 3) (by decide)
    · rw [ev]; exact hC (o := 112) (v := .ptr 0 24) (by decide)
    · rw [ev]; exact hC (o := 120) (v := .ptr 0 232) (by decide)
    · exact w16
    · exact w144
    · exact (congrArg (wordOf d.dmem · 8) (addr_add (fb m0) 144 8)).trans w152
    · exact c.w256
    · exact w168
    · rw [hbe]; exact w48
    · exact w128.trans (congrArg BitVec.toNat (srcOf_word a src).symm)
    · exact w24
    · exact c.w232
    · obtain ⟨hz, rfl⟩ : ¬src = 0 ∧ (fb m0 + BitVec.ofNat 64 128 + 8#64, BitVec.ofNat 64 a.buf.length) = cl := by
        simpa [loneA, srcOf] using hopt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact w136 hz
  · simp only [LoneArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact c.top (by simp) (by simp) (by simp)
  · show match srcOf a src with
      | none => True
      | some (p, len) => _
    unfold srcOf
    split_ifs with hz
    · trivial
    have hst : (loneA a m0 L b src).start = b * (a.numNtts * 2 ^ (a.N - L)) := by
      show b * (loneA a m0 L b src).be = _; rw [hbe]
    obtain ⟨-, hm, ho, hap⟩ := c.src hz
    exact ⟨hz, rfl, by rw [hst]; exact hm, by rw [hst]; exact ho, by rw [hst]; exact hap⟩
end

end

end ProverAsm.Commit.X64.RunLayers.Driver
