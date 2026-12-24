module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallPre
public import ProverAsm.Commit.X64.RunLayers.Contract

/-!
# `run_layers`' driver: the radix-4 closure's call

At a call of the radix-4 closure (`s1`) from a sweep of layer `L`, block `b`: its arguments `quadA` (as `quadA`'s,
`quarter` at `24`), and `quad_pre`, `QuadPre` from the frame's words (`FrameS`, its captures `capsQ`) and
`call_facts`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (QuadArgs QuadPre)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The radix-4 closure's arguments at block `b` of layer `L`. -/
def quadA (a : RunLayersArgs) (m0 : MachineData) (L b : Nat) (src : BitVec 64) : QuadArgs where
  N := a.dim
  self := reg m0 .rdi
  env := fb m0 + BitVec.ofNat 64 56
  pGlobal := fb m0 + BitVec.ofNat 64 144
  pSub := fb m0 + BitVec.ofNat 64 256
  pNb := fb m0 + BitVec.ofNat 64 168
  pLayer := fb m0 + BitVec.ofNat 64 16
  pBe := fb m0 + BitVec.ofNat 64 48
  pSrc := fb m0 + BitVec.ofNat 64 128
  pQ := fb m0 + BitVec.ofNat 64 24
  pN := fb m0 + BitVec.ofNat 64 232
  layer := L
  sub := a.sub
  nb := 2 ^ (L - a.outer)
  q := 2 ^ (a.N - L - 2)
  n := a.numNtts
  bufPtr := a.bufPtr
  bufLen := a.buf.length
  src := srcOf a src
  b := b

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData} {L : Nat}

omit [Host] in
theorem quadA_be (hL : L + 2 ≤ a.N) (b : Nat) (src : BitVec 64) :
    (quadA a m0 L b src).be = a.numNtts * 2 ^ (a.N - L) := by
  show 4 * 2 ^ (a.N - L - 2) * a.numNtts = _
  rw [Nat.mul_comm, show 2 ^ (a.N - L) = 4 * 2 ^ (a.N - L - 2) by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega]

omit [Host] in
theorem quadA_blk (hL : L + 2 ≤ a.N) (b : Nat) (src : BitVec 64) : (quadA a m0 L b src).blk = blkAt a L b := by
  show a.bufPtr + BitVec.ofNat 64 (8 * (b * (quadA a m0 L b src).be)) = _; rw [quadA_be hL]; rfl

/-- **The radix-4 closure's precondition** at block `b` of layer `L`. -/
theorem quad_pre (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) (hk : Kept m0.dmem d.dmem) {b : Nat} {src : BitVec 64}
    (hL : a.outer ≤ L) (h3 : L + 2 ≤ a.N) (hbl : b < 2 ^ (L - a.outer))
    (hsrc : src = 0 ∨ ∃ xs, a.src = some (src, xs)) (hF : FrameS a m0 L 2 src d.dmem) (hC : CapW a m0 capsQ d.dmem)
    (hrdi : reg d .rdi = fb m0 + BitVec.ofNat 64 56) (hrsi : (reg d .rsi).toNat = b) :
    QuadPre Sc (quadA a m0 L b src) d := by
  have c := call_facts h hSc hd hb hk hL (by omega) hbl hsrc (tab := ".LCPI636_0") (by decide)
  have hbe := quadA_be (m0 := m0) h3 b src
  have hblk := quadA_blk (m0 := m0) h3 b src
  obtain ⟨w16, w24, w48, w128, w136, w144, w152, w168⟩ := hF
  have ev : ∀ k, (quadA a m0 L b src).env + BitVec.ofNat 64 k = fb m0 + BitVec.ofNat 64 (56 + k) :=
    fun k => addr_add _ _ _
  unfold QuadPre
  rw [hblk, hbe]
  refine ⟨c.df, c.rsp, c.stk, hrdi, hrsi, fun cl hcl => ?_, fun r hr => ?_, c.ntt, c.tabs, c.tabsA, c.got, c.dim63,
    by show L + 1 < a.dim; have := c.Ndim; omega, c.gb, c.sub,
    Nat.pow_lt_pow_right (by decide) (by have := c.N63; omega),
    Nat.pow_lt_pow_right (by decide) (by have := c.N63; omega), c.n, c.fits, c.len, c.mapped, c.off, ?_⟩
  · simp only [QuadArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl) | hopt
    · exact hC (o := 56) (v := .ptr 0 144) (by decide)
    · rw [ev]; exact hC (o := 64) (v := .var 5) (by decide)
    · rw [ev]; exact hC (o := 72) (v := .ptr 0 16) (by decide)
    · rw [ev]; exact hC (o := 80) (v := .ptr 0 48) (by decide)
    · rw [ev]; exact hC (o := 88) (v := .var 4) (by decide)
    · rw [ev]; exact hC (o := 96) (v := .var 3) (by decide)
    · rw [ev]; exact hC (o := 104) (v := .ptr 0 128) (by decide)
    · rw [ev]; exact hC (o := 112) (v := .ptr 0 24) (by decide)
    · rw [ev]; exact hC (o := 120) (v := .ptr 0 232) (by decide)
    · exact w144
    · exact (congrArg (wordOf d.dmem · 8) (addr_add (fb m0) 144 8)).trans w152
    · exact c.w256
    · exact w168
    · exact w16
    · rw [hbe]; exact w48
    · exact w128.trans (congrArg BitVec.toNat (srcOf_word a src).symm)
    · exact w24
    · exact c.w232
    · obtain ⟨hz, rfl⟩ : ¬src = 0 ∧ (fb m0 + BitVec.ofNat 64 128 + 8#64, BitVec.ofNat 64 a.buf.length) = cl := by
        simpa [quadA, srcOf] using hopt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact w136 hz
  · simp only [QuadArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact c.top (by simp) (by simp) (by simp)
  · show match srcOf a src with
      | none => True
      | some (p, len) => _
    unfold srcOf
    split_ifs with hz
    · trivial
    have hst : (quadA a m0 L b src).start = b * (a.numNtts * 2 ^ (a.N - L)) := by
      show b * (quadA a m0 L b src).be = _; rw [hbe]
    obtain ⟨hnw, hm, ho, hap⟩ := c.src hz
    exact ⟨hz, hnw, rfl, by rw [hst]; exact hm, by rw [hst]; exact ho, by rw [hst]; exact hap⟩
end

end

end ProverAsm.Commit.X64.RunLayers.Driver
