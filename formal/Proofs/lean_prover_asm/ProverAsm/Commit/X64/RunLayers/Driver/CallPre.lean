module

public import ProverAsm.Commit.X64.RunLayers.Driver.Shared

/-!
# `run_layers`' driver: a closure's precondition, whatever its radix

At a call of a closure from a sweep of layer `L` and radix `2^R`, block `b` of `num_ntts · 2^(N - L)` words
(`blkAt`): the frame's words the three closures share (`FrameS`: `layer` at `16`, the slab's rows `2^(N - L - R)` at
`24`, `block_elems` at `48`, `src` at `128`, `global`'s at `144`, `num_blocks` at `168`), their captures at region
offsets `56` to `120` (`CapW`, each a word of `capVal`), and `call_facts`, every part of a closure's precondition
but its captures' words and its arguments' record (`CallFacts`). `oct_pre`, `quad_pre` and `lone_pre` instantiate it.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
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

/-- Block `b` of a sweep from layer `L`: `num_ntts · 2^(N - L)` words. -/
def blkAt (a : RunLayersArgs) (L b : Nat) : BitVec 64 :=
  a.bufPtr + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))

/-- The source a closure reads, the record's: none at `0`, else the source of the buffer's length. -/
def srcOf (a : RunLayersArgs) (src : BitVec 64) : Option (BitVec 64 × Nat) :=
  if src = 0 then none else some (src, a.buf.length)

/-- Where the closure reads: the sweep's input. -/
theorem srcOf_inP (a : RunLayersArgs) (g : Nat → BitVec 64) :
    ((srcOf a (g 21)).map (·.1)).getD a.bufPtr = inP a g := by
  unfold srcOf inP; split_ifs <;> rfl

/-- `src`'s word, the record's. -/
theorem srcOf_word (a : RunLayersArgs) (src : BitVec 64) : ((srcOf a src).map (·.1)).getD 0 = src := by
  unfold srcOf; split_ifs with hz <;> simp [hz]

/-- The frame's words at a call of a sweep from layer `L` of radix `2^R`, the captures aside: `layer`, the slab's
rows, `block_elems`, `src` (its length when there is one), `global`'s, `num_blocks`. -/
def FrameS (a : RunLayersArgs) (m0 : MachineData) (L R : Nat) (src : BitVec 64) (d : DataMem) : Prop :=
  let w := fun o (v : BitVec 64) => wordOf d (fb m0 + BitVec.ofNat 64 o) 8 = v.toNat
  w 16 (BitVec.ofNat 64 L) ∧ w 24 (BitVec.ofNat 64 (2 ^ (a.N - L - R))) ∧
    w 48 (BitVec.ofNat 64 (a.numNtts * 2 ^ (a.N - L))) ∧ w 128 src ∧
    (src ≠ 0 → w 136 (BitVec.ofNat 64 a.buf.length)) ∧ w 144 (fb m0 + BitVec.ofNat 64 256) ∧
    w 152 (fb m0 + BitVec.ofNat 64 168) ∧ w 168 (BitVec.ofNat 64 (2 ^ (L - a.outer)))

/-- A capture's value the driver stores: a frame pointer, `self` (ghost `5`), the buffer (`4`) or its length (`3`). -/
def capOk : Sym → Bool
  | .ptr 0 (.ofNat _) => true
  | .var 3 | .var 4 | .var 5 => true
  | _ => false

/-- The value of a capture `capOk` accepts. -/
def capVal (a : RunLayersArgs) (m0 : MachineData) : Sym → BitVec 64
  | .ptr _ o => fb m0 + BitVec.ofNat 64 o.toNat
  | .var 3 => BitVec.ofNat 64 a.buf.length
  | .var 4 => a.bufPtr
  | _ => reg m0 .rdi

/-- The captures `caps`' words in the frame. -/
def CapW (a : RunLayersArgs) (m0 : MachineData) (caps : List Write) (d : DataMem) : Prop :=
  ∀ {o : Nat} {v : Sym}, ⟨0, o, 8, v⟩ ∈ caps → wordOf d (fb m0 + BitVec.ofNat 64 o) 8 = (capVal a m0 v).toNat

/-- The captures are words of the frame's first `232` bytes that `capOk` accepts. -/
def capsOk (caps : List Write) : Bool :=
  caps.all fun w => w.r == 0 && w.n == 8 && decide (w.off + 8 ≤ 232) && capOk w.v

/-- A capture's value. -/
theorem capVal_eval [Kraken.Labels] {a : RunLayersArgs} {m0 : MachineData} {E : Env}
    (h0 : E.regions[0]? = some (fb m0, 232)) (v3 : E.vars 3 = BitVec.ofNat 64 a.buf.length) (v4 : E.vars 4 = a.bufPtr)
    (v5 : E.vars 5 = reg m0 .rdi) {v : Sym} (hv : capOk v = true) : v.eval E = capVal a m0 v := by
  unfold capOk at hv
  split at hv
  · exact eval_ptr h0 _
  · exact v3
  · exact v4
  · exact v5
  · cases hv

/-- **The captures' words**, from a leaf that holds them. -/
theorem capW_of [Kraken.Labels] {a : RunLayersArgs} {m0 : MachineData} {E : Env} {Sy : SState} {d : MachineData}
    (hm : Match E Sy d) (h0 : E.regions[0]? = some (fb m0, 232)) (v3 : E.vars 3 = BitVec.ofNat 64 a.buf.length)
    (v4 : E.vars 4 = a.bufPtr) (v5 : E.vars 5 = reg m0 .rdi) {ws caps : List Write}
    (hw : wordsIn Sy (ws ++ caps) = true)
    (hc : capsOk caps = true) : CapW a m0 caps d.dmem := fun {o v} hv => by
  have := List.all_eq_true.mp hc _ hv
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at this
  rw [word_of_wordsIn hm h0 hw (List.mem_append_right _ hv) this.1, capVal_eval h0 v3 v4 v5 this.2]

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- The buffer's words: as many as its rows' and below `2^61`. -/
theorem buf_len (h : RunLayersPre S a m0) :
    a.buf.length = 2 ^ (a.N - a.outer) * a.numNtts ∧ 8 * a.buf.length < 2 ^ 64 := by
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨hb, hoff⟩ := buf_off h
  refine ⟨hlen, ?_⟩
  have := (rspOf m0).isLt
  unfold bufLen at hb hoff
  rcases hoff with h1 | h1 <;> omega

/-- The blocks of layer `L` in the buffer: `2^(L - outer)` of `num_ntts · 2^(N - L)` words. -/
theorem blocks_eq (h : RunLayersPre S a m0) {L : Nat} (ho : a.outer ≤ L) (hL : L ≤ a.N) :
    2 ^ (L - a.outer) * (a.numNtts * 2 ^ (a.N - L)) = a.buf.length := by
  rw [(buf_len h).1, Nat.mul_comm a.numNtts, ← Nat.mul_assoc, ← Nat.pow_add]
  congr 2; omega

/-- **What every closure's precondition needs** at block `b` of a sweep from layer `L` (`Y` words a block), its
captures and arguments aside, with the shuffle table `tab`. -/
structure CallFacts [Kraken.Labels] (Sc : Nat) (a : RunLayersArgs) (m0 : MachineData) (L b : Nat) (src : BitVec 64)
    (tab : Label) (d : MachineData) : Prop where
  df : d.df = false
  rsp : (rspOf d).toNat % 16 = 8
  stk : StackOk d Sc
  top : ∀ {o n : Nat}, 16 ≤ o → 0 < n → o + n ≤ 280 → Mapped d.dmem (fb m0 + BitVec.ofNat 64 o) n ∧
    OffStack d Sc (fb m0 + BitVec.ofNat 64 o) n ∧
    Apart (fb m0 + BitVec.ofNat 64 o) n (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L)))
  ntt : ∃ ev tb, NttAt d.dmem (reg m0 .rdi) ev tb a.dim ∧ ∀ r ∈ nttRegions (reg m0 .rdi) ev tb a.dim,
    OffStack d Sc r.1 r.2 ∧ Apart r.1 r.2 (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L)))
  tabs : TablesAt d Sc (twiddleTables ++ [(tab, layersShuffleBytes)])
  tabsA : TablesApart (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L))) (twiddleTables ++ [(tab, layersShuffleBytes)])
  got : GotAt d Sc [(blkAt a L b, 8 * (a.numNtts * 2 ^ (a.N - L)))] ["memcpy"]
  N63 : a.N ≤ 63
  Ndim : a.N ≤ a.dim
  dim63 : a.dim ≤ 63
  gb : a.sub * 2 ^ (L - a.outer) + b < 2 ^ L
  sub : a.sub < 2 ^ 64
  n : a.numNtts < 2 ^ 64
  fits : (b + 1) * (a.numNtts * 2 ^ (a.N - L)) ≤ a.buf.length
  len : 8 * a.buf.length < 2 ^ 64
  mapped : Mapped d.dmem (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L)))
  off : OffStack d Sc (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L)))
  src : src ≠ 0 → NoWrap src (8 * a.buf.length) ∧
    Mapped d.dmem (src + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))) (8 * (a.numNtts * 2 ^ (a.N - L))) ∧
    OffStack d Sc (src + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))) (8 * (a.numNtts * 2 ^ (a.N - L))) ∧
    Apart (src + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))) (8 * (a.numNtts * 2 ^ (a.N - L)))
      (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L)))
  w232 : wordOf d.dmem (fb m0 + BitVec.ofNat 64 232) 8 = (BitVec.ofNat 64 a.numNtts).toNat
  w256 : wordOf d.dmem (fb m0 + BitVec.ofNat 64 256) 8 = (BitVec.ofNat 64 a.sub).toNat

/-- **A closure's precondition's shared part** at block `b < 2^(L - outer)` of layer `L`. -/
theorem call_facts (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d : MachineData} (hd : rspOf d = fb m0)
    (hb : Base S a m0 d) (hk : Kept m0.dmem d.dmem) {L b : Nat} {src : BitVec 64} (hL : a.outer ≤ L) (hLN : L < a.N)
    (hbl : b < 2 ^ (L - a.outer)) (hsrc : src = 0 ∨ ∃ xs, a.src = some (src, xs)) {tab : Label}
    (ht : (tab, layersShuffleBytes) ∈ runLayersTables) : CallFacts Sc a m0 L b src tab d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨-, -, -, -, -, -, h1, -, -, h4, ho, hfN, hN, hs⟩ := pre_main h
  obtain ⟨hlen, h8⟩ := buf_len h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  have hS : 224 ≤ S := by omega
  have hf := fb_toNat h hS
  have hn64 : a.numNtts < 2 ^ 64 := by
    have : a.numNtts ≤ a.buf.length := by rw [hlen]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega
  have hbb : (b + 1) * (a.numNtts * 2 ^ (a.N - L)) ≤ a.buf.length := by
    rw [← blocks_eq h hL (by omega)]; exact Nat.mul_le_mul_right _ hbl
  have hlenB : 8 * (b * (a.numNtts * 2 ^ (a.N - L))) + 8 * (a.numNtts * 2 ^ (a.N - L)) ≤ bufLen a := by
    unfold bufLen; rw [Nat.add_one_mul] at hbb; omega
  have hpos : 0 < 8 * (a.numNtts * 2 ^ (a.N - L)) :=
    Nat.mul_pos (by decide) (Nat.mul_pos (pre_main h).2.2.2.2.1 (Nat.two_pow_pos _))
  obtain ⟨hbt, hbm, hbo⟩ := blk_facts (Sc := Sc) h hSc hd hk hpos hlenB
  have hinb : InBuf a (blkAt a L b) (8 * (a.numNtts * 2 ^ (a.N - L))) :=
    ⟨by unfold blkAt; rw [hbt]; omega, by unfold blkAt; rw [hbt]; omega⟩
  refine ⟨hb.1, by rw [hd, hf]; have : (rspOf m0).toNat % 16 = 8 := h.2.1; omega, stackOk_224 h hd hk hSc,
    fun h16 hn hon => ?_, ntt_call h hSc hd hb hinb, tables_call h hSc hd hb hk ht, tablesApart_call h ht hinb,
    got_call h hSc hd hb hinb, hN, (pre_dim h).1, (pre_dim h).2, ?_,
    Nat.lt_trans hs (Nat.pow_lt_pow_right (by decide) (by omega)), hn64, hbb, h8,
    hbm, hbo, fun hz => ?_, ?_, ?_⟩
  · obtain ⟨hm, hof, hap⟩ := top_facts (Sc := Sc) h hS hSc hd hk h16 hn hon
    exact ⟨hm, hof, hap hpos hinb.1 hinb.2⟩
  · have h1 : (a.sub + 1) * 2 ^ (L - a.outer) ≤ 2 ^ a.outer * 2 ^ (L - a.outer) := Nat.mul_le_mul_right _ hs
    rw [← Nat.pow_add, show a.outer + (L - a.outer) = L by omega, Nat.add_one_mul] at h1
    omega
  · obtain ⟨xs, hsq⟩ := hsrc.resolve_left hz
    have hps := pre_src h
    rw [hsq] at hps
    obtain ⟨-, -, -, hxl, hksx, hxo, hxap⟩ := hps
    have hxnw := hksx.1
    rw [hxl] at hxnw hxo hxap
    unfold NoWrap at hxnw
    have hxt : (src + BitVec.ofNat 64 (8 * (b * (a.numNtts * 2 ^ (a.N - L))))).toNat =
        src.toNat + 8 * (b * (a.numNtts * 2 ^ (a.N - L))) := toNat_add_ofNat _ _ (by unfold bufLen at hlenB; omega)
    rw [offStack_iff hS0] at hxo
    refine ⟨by unfold NoWrap; exact hxnw, fun i hi => hk _ ?_, ?_, ?_⟩
    · rw [addr_add, hksx.2 _ (by rw [length_flatMap_toBytes, hxl]; unfold bufLen at hlenB; omega)]; rfl
    · refine offStack_224 h hd hSc ?_
      rw [offStack_iff hS0, hxt]
      unfold bufLen at hlenB
      exact ⟨by omega, by rcases hxo.2 with h' | h' <;> [left; right] <;> omega⟩
    · unfold Apart at hxap ⊢
      unfold blkAt
      rw [hxt, hbt]
      unfold bufLen at hlenB
      omega
  · rw [← args_fb, show (runLayersArgs m0).1 = (runLayersArgs m0).1 + BitVec.ofNat 64 (8 * 0) by simp,
      arg_word h hb (by decide), h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  · rw [show fb m0 + BitVec.ofNat 64 256 = (runLayersArgs m0).1 + BitVec.ofNat 64 (8 * 3) by
        rw [args_fb, addr_add],
      arg_word h hb (by decide), h4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have := Nat.pow_lt_pow_right (a := 2) (by decide) (show a.outer < 64 by omega); omega)]

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
