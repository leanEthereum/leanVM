module

public import ProverAsm.Commit.X64.RunLayers.Driver.Shared
public import ProverAsm.Commit.X64.RunLayers.Oct.Contract

/-!
# `run_layers`' driver: the radix-8 closure's call

At a call of the radix-8 closure (`s0`) from a sweep of layer `L` (ghost `20`), block `b`: its arguments
`octA` (the captures at region offset `56`, `layer` at `16`, `global` at `144`, `block_elems` at `48`, `src` at
`128`, `eighth` at `24`, `num_blocks` at `168`, `sub_idx` and `num_ntts` among the stack arguments), and
`oct_pre`, `OctPre` from the frame's words (`FrameW`) and the sweep's numbers.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (OctArgs OctPre)
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The leaf `Sy` holds the region-`0` words of `ws`. -/
def wordsIn (Sy : SState) (ws : List Write) : Bool :=
  ws.all fun w => w.r != 0 || (w.n == 8 &&
    (List.range 8).all fun u => findWrite 0 (w.off + u) (Sy.mem ++ Sy.known) == some (w.v, u))

/-- A word `wordsIn` checks. -/
theorem word_of_wordsIn [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d)
    {m0 : MachineData} (h0 : E.regions[0]? = some (fb m0, 232)) {ws : List Write} (hw : wordsIn Sy ws = true)
    {o : Nat} {v : Sym} (hv : ⟨0, o, 8, v⟩ ∈ ws) (ho : o + 8 ≤ 232) :
    wordOf d.dmem (fb m0 + BitVec.ofNat 64 o) 8 = (v.eval E).toNat := by
  have := List.all_eq_true.mp hw _ hv
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_self_eq_true, true_and,
    List.all_eq_true, List.mem_range, beq_iff_eq] at this
  exact word_known hm h0 ho this

/-- The radix-8 closure's arguments at block `b` of layer `L`. -/
def octA (a : RunLayersArgs) (m0 : MachineData) (L b : Nat) (src : BitVec 64) : OctArgs where
  N := a.N
  self := reg m0 .rdi
  env := fb m0 + BitVec.ofNat 64 56
  pLayer := fb m0 + BitVec.ofNat 64 16
  pGlobal := fb m0 + BitVec.ofNat 64 144
  pSub := fb m0 + BitVec.ofNat 64 256
  pNb := fb m0 + BitVec.ofNat 64 168
  pBe := fb m0 + BitVec.ofNat 64 48
  pSrc := fb m0 + BitVec.ofNat 64 128
  pE := fb m0 + BitVec.ofNat 64 24
  pN := fb m0 + BitVec.ofNat 64 232
  layer := L
  sub := a.sub
  nb := 2 ^ (L - a.outer)
  e := 2 ^ (a.N - L - 3)
  n := a.numNtts
  bufPtr := a.bufPtr
  bufLen := a.buf.length
  src := if src = 0 then none else some (src, a.buf.length)
  b := b

/-- The frame's words at a radix-8 call: `layer`, `eighth`, `block_elems`, the captures, `src`, `global`'s, `num_blocks`. -/
def FrameO (a : RunLayersArgs) (m0 : MachineData) (L : Nat) (src : BitVec 64) (d : DataMem) : Prop :=
  let w := fun o (v : BitVec 64) => wordOf d (fb m0 + BitVec.ofNat 64 o) 8 = v.toNat
  w 16 (BitVec.ofNat 64 L) ∧ w 24 (BitVec.ofNat 64 (2 ^ (a.N - L - 3))) ∧
    w 48 (BitVec.ofNat 64 (a.numNtts * 2 ^ (a.N - L))) ∧ w 56 (reg m0 .rdi) ∧ w 64 (fb m0 + BitVec.ofNat 64 16) ∧
    w 72 (fb m0 + BitVec.ofNat 64 144) ∧ w 80 (fb m0 + BitVec.ofNat 64 48) ∧ w 88 a.bufPtr ∧
    w 96 (BitVec.ofNat 64 a.buf.length) ∧ w 104 (fb m0 + BitVec.ofNat 64 128) ∧ w 112 (fb m0 + BitVec.ofNat 64 24) ∧
    w 120 (fb m0 + BitVec.ofNat 64 232) ∧ w 128 src ∧ (src ≠ 0 → w 136 (BitVec.ofNat 64 a.buf.length)) ∧
    w 144 (fb m0 + BitVec.ofNat 64 256) ∧ w 152 (fb m0 + BitVec.ofNat 64 168) ∧
    w 168 (BitVec.ofNat 64 (2 ^ (L - a.outer)))

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- The buffer's words: as many as its rows' and below `2^61`. -/
theorem buf_len (h : RunLayersPre S a m0) :
    a.buf.length = 2 ^ (a.N - a.outer) * a.numNtts ∧ 8 * a.buf.length < 2 ^ 64 := by
  obtain ⟨-, -, -, hlen, hn, -⟩ := pre_main h
  obtain ⟨hbnw, -⟩ := buf_off h
  refine ⟨hlen, ?_⟩
  have := (stack_facts h)
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hb, hoff⟩ := buf_off h
  have := (rspOf m0).isLt
  unfold bufLen at hb hoff
  rcases hoff with h1 | h1 <;> omega

/-- The blocks of layer `L` in the buffer: `2^(L - outer)` of `num_ntts · 2^(N - L)` words. -/
theorem blocks_eq (h : RunLayersPre S a m0) {L : Nat} (ho : a.outer ≤ L) (hL : L ≤ a.N) :
    2 ^ (L - a.outer) * (a.numNtts * 2 ^ (a.N - L)) = a.buf.length := by
  rw [(buf_len h).1, Nat.mul_comm a.numNtts, ← Nat.mul_assoc, ← Nat.pow_add]
  congr 2; omega

/-- **The radix-8 closure's precondition** at block `b` of layer `L`. -/
theorem oct_pre (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) (hk : Kept m0.dmem d.dmem) {L b : Nat} {src : BitVec 64}
    (hL : a.outer ≤ L) (h3 : L + 3 ≤ a.N) (hbl : b < 2 ^ (L - a.outer))
    (hsrc : src = 0 ∨ ∃ xs, a.src = some (src, xs))
    (hF : FrameO a m0 L src d.dmem) (hrdi : reg d .rdi = fb m0 + BitVec.ofNat 64 56) (hrsi : (reg d .rsi).toNat = b) :
    OctPre Sc (octA a m0 L b src) d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, h1, -, h3', h4, ho, hfN, hN, hs⟩ := pre_main h
  obtain ⟨hlen, h8⟩ := buf_len h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  have hS : 224 ≤ S := by omega
  have hf := fb_toNat h hS
  have hrsp8 : (rspOf m0).toNat % 16 = 8 := h.2.1
  have hp3 : 2 ^ (a.N - L) = 8 * 2 ^ (a.N - L - 3) := by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  have hbe : (octA a m0 L b src).be = a.numNtts * 2 ^ (a.N - L) := by
    show 8 * 2 ^ (a.N - L - 3) * a.numNtts = _
    rw [hp3, Nat.mul_comm]
  have hn64 : a.numNtts < 2 ^ 64 := by
    have : a.numNtts ≤ a.buf.length := by rw [hlen]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hblocks := blocks_eq h hL (by omega)
  have hbb : (b + 1) * (a.numNtts * 2 ^ (a.N - L)) ≤ a.buf.length := by
    rw [← hblocks]; exact Nat.mul_le_mul_right _ hbl
  have hblk : (octA a m0 L b src).blk = a.bufPtr + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L)))) := by
    show a.bufPtr + BitVec.ofNat 64 (8 * (b * (octA a m0 L b src).be)) = _
    rw [hbe]
  have hlenB : 8 * (b * (a.numNtts * 2 ^ (a.N - L))) + 8 * (octA a m0 L b src).be ≤ bufLen a := by
    rw [hbe]; unfold bufLen; rw [Nat.add_one_mul] at hbb; omega
  have hpos : 0 < 8 * (octA a m0 L b src).be := by
    rw [hbe]; have := Nat.two_pow_pos (a.N - L); have : 0 < a.numNtts := (pre_main h).2.2.2.2.1
    exact Nat.mul_pos (by decide) (Nat.mul_pos this ‹_›)
  obtain ⟨hbt, hbm, hbo⟩ := blk_facts (Sc := Sc) h hSc hd hk (w := b * (a.numNtts * 2 ^ (a.N - L))) hpos hlenB
  rw [← hblk] at hbt hbm hbo
  have hinb : InBuf a (octA a m0 L b src).blk (8 * (octA a m0 L b src).be) := ⟨by rw [hbt]; omega, by rw [hbt]; omega⟩
  have htop := fun {o n : Nat} (h16 : 16 ≤ o) (hn : 0 < n) (hon : o + n ≤ 280) =>
    top_facts (Sc := Sc) h hS hSc hd hk h16 hn hon
  obtain ⟨w16, w24, w48, w56, w64, w72, w80, w88, w96, w104, w112, w120, w128, w136, w144, w152, w168⟩ := hF
  have a0 : wordOf d.dmem (fb m0 + BitVec.ofNat 64 232) 8 = (BitVec.ofNat 64 a.numNtts).toNat := by
    rw [← args_fb, show (runLayersArgs m0).1 = (runLayersArgs m0).1 + BitVec.ofNat 64 (8 * 0) by simp,
      arg_word h hb (by decide), h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have a3 : wordOf d.dmem (fb m0 + BitVec.ofNat 64 256) 8 = (BitVec.ofNat 64 a.sub).toNat := by
    rw [show fb m0 + BitVec.ofNat 64 256 = (runLayersArgs m0).1 + BitVec.ofNat 64 (8 * 3) by
        rw [args_fb, addr_add],
      arg_word h hb (by decide), h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := Nat.pow_lt_pow_right (a := 2) (by decide) (show a.outer < 64 by omega); omega)]
  have e8 : ∀ o, fb m0 + BitVec.ofNat 64 o + 8#64 = fb m0 + BitVec.ofNat 64 (o + 8) := fun o => by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  refine ⟨hb.1, by rw [hd, hf]; omega, stackOk_224 h hd hk hSc, hrdi, hrsi, fun c hc => ?_, fun r hr => ?_,
    ntt_call h hSc hd hb hinb, tables_call h hSc hd hb hk (by decide), tablesApart_call h (by decide) hinb,
    got_call h hSc hd hb hinb, hN, by show L + 2 < a.N; omega, ?_, by show a.sub < 2 ^ 64; exact Nat.lt_trans hs (Nat.pow_lt_pow_right (by decide) (by omega)),
    show 2 ^ (L - a.outer) < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega),
    show 2 ^ (a.N - L - 3) < 2 ^ 64 from Nat.pow_lt_pow_right (by decide) (by omega), hn64,
    by rw [hbe]; exact hbb, by show 8 * a.buf.length < 2 ^ 64; exact h8, hbm, hbo, ?_⟩
  · have ev : ∀ k, (octA a m0 L b src).env + BitVec.ofNat 64 k = fb m0 + BitVec.ofNat 64 (56 + k) :=
      fun k => addr_add _ _ _
    have gv : (octA a m0 L b src).pGlobal + BitVec.ofNat 64 8 = fb m0 + BitVec.ofNat 64 152 := addr_add _ _ _
    have sv8 : (octA a m0 L b src).pSrc + BitVec.ofNat 64 8 = fb m0 + BitVec.ofNat 64 136 := addr_add _ _ _
    have wbe : wordOf d.dmem (fb m0 + BitVec.ofNat 64 48) 8 = (BitVec.ofNat 64 (octA a m0 L b src).be).toNat := by
      rw [hbe]; exact w48
    have wsrc : wordOf d.dmem (fb m0 + BitVec.ofNat 64 128) 8 =
        (((octA a m0 L b src).src.map (fun q : BitVec 64 × Nat => q.1)).getD 0).toNat := by
      rw [w128]
      by_cases hz : src = 0
      · simp [octA, hz]
      · simp only [octA, hz, ↓reduceIte, Option.map_some, Option.getD_some]
    simp only [OctArgs.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl) | hopt
    · exact w56
    · rw [ev]; exact w64
    · rw [ev]; exact w72
    · rw [ev]; exact w80
    · rw [ev]; exact w88
    · rw [ev]; exact w96
    · rw [ev]; exact w104
    · rw [ev]; exact w112
    · rw [ev]; exact w120
    · exact w16
    · exact w144
    · rw [gv]; exact w152
    · exact a3
    · exact w168
    · exact wbe
    · exact wsrc
    · exact w24
    · exact a0
    · obtain ⟨hz, rfl⟩ : ¬src = 0 ∧ (fb m0 + BitVec.ofNat 64 128 + 8#64, BitVec.ofNat 64 a.buf.length) = c := by
        simpa [octA] using hopt
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
      exact w136 hz
  · simp only [OctArgs.cellRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (fun ⟨m, o, ap⟩ => ⟨m, o, ap hpos hinb.1 hinb.2⟩) (htop (by simp) (by simp) (by simp))
  · show a.sub * 2 ^ (L - a.outer) + b < 2 ^ L
    have h1 : (a.sub + 1) * 2 ^ (L - a.outer) ≤ 2 ^ a.outer * 2 ^ (L - a.outer) := Nat.mul_le_mul_right _ hs
    rw [← Nat.pow_add, show a.outer + (L - a.outer) = L by omega, Nat.add_one_mul] at h1
    omega
  · show match (if src = 0 then none else some (src, a.buf.length)) with
      | none => True
      | some (p, len) => _
    split_ifs with hz
    · trivial
    obtain ⟨xs, hsq⟩ := hsrc.resolve_left hz
    have hps := pre_src h
    rw [hsq] at hps
    obtain ⟨-, hp0, -, hxl, hksx, hxo, hxap⟩ := hps
    have hxnw := hksx.1
    rw [hxl] at hxnw hxo hxap
    unfold NoWrap at hxnw
    have hst : (octA a m0 L b src).start = b * (a.numNtts * 2 ^ (a.N - L)) := by
      show b * (octA a m0 L b src).be = _; rw [hbe]
    rw [hst]
    have hxt : (src + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))).toNat =
        src.toNat + 8 * (b * (a.numNtts * 2 ^ (a.N - L))) := toNat_add_ofNat _ _ (by unfold bufLen at hlenB; omega)
    rw [offStack_iff hS0] at hxo
    refine ⟨hp0, by unfold NoWrap; exact hxnw, rfl, fun i hi => hk _ ?_, ?_, ?_⟩
    · rw [addr_add, hksx.2 _ (by rw [length_flatMap_toBytes, hxl]; unfold bufLen at hlenB; omega)]; rfl
    · refine offStack_224 h hd hSc ?_
      rw [offStack_iff hS0, hxt]
      unfold bufLen at hlenB
      exact ⟨by omega, by rcases hxo.2 with h' | h' <;> [left; right] <;> omega⟩
    · unfold Apart at hxap ⊢
      rw [hxt, hbt]
      unfold bufLen at hlenB
      omega
end

end

end ProverAsm.Commit.X64.RunLayers.Driver
