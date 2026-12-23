module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallOct
public import ProverAsm.Commit.X64.RunLayers.Driver.SweepOct

/-!
# `run_layers`' driver: the radix-8 sweep over every block

`c250_step`: at `c250` (`AllP 3`, block `j` in ghost `26`) the code calls the radix-8 closure on block `j`; its
contract (`OctSpec`, a hypothesis) sweeps the block (`OctPost.toSweep`) and keeps the others, so at `c254`
(`RetP`, ghost `26` now `j + 1`) the blocks below `j + 1` are swept (`Blocks.next`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (OctArgs OctPre OctPost OctSpec)
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- The radix-8 closure's label. -/
abbrev s0Label : Label :=
  "_RNCNvMNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt6layersNtNtB6_8twiddles14AdditiveNttF6410run_layerss0_0B8_"

/-- **After a call of every block's loop**: block `g 26 - 1` swept, at most the sweep's blocks. -/
def RetP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r doneA S a m0 g d ∧ 0 < (g 26).toNat ∧ (g 26).toNat ≤ 2 ^ ((g 20).toNat - a.outer) ∧ a.live = none

section
variable [Host] {k S Sc : Nat} {a : RunLayersArgs} {m0 : MachineData}

/-- The rows of a slice off the stack and apart from block `bl`, kept by a callee that writes the block and its
scratch stack below the frame's base. -/
theorem rows_keep (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {d1 d2 : MachineData} (hd : rspOf d1 = fb m0)
    {bl : BitVec 64} {len : Nat} (hs : SameOutside d1.dmem d2.dmem (fun x ↦ InRange bl len x ∨ scratch d1 Sc x))
    {p : BitVec 64} (hp : OffStack m0 S p (bufLen a)) {q l : Nat} (hq : q < 2 ^ (a.N - a.outer)) (hl : l < a.numNtts)
    (hap : ∀ i < 8, ¬InRange bl len (p + BitVec.ofNat 64 (8 * (q * a.numNtts + l)) + BitVec.ofNat 64 i)) :
    bufAt d2.dmem p a.numNtts q l = bufAt d1.dmem p a.numNtts q l := by
  obtain ⟨hS0, -⟩ := stack_facts h
  obtain ⟨-, -, -, hlen, -⟩ := pre_main h
  have hf := fb_toNat h (by omega)
  rw [offStack_iff hS0] at hp
  have hrn : (q + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul] at hrn
  unfold bufLen at hp
  refine bufAt_frame hs fun i hi hx => hx.elim (hap i hi) fun hx => ?_
  rw [scratch_iff (by rw [hd, hf]; omega), hd, hf, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **From `c250`**: the radix-8 closure on block `g 26`, to `c254`. -/
theorem c250_step (hp : Placed code k) (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) (hoct : OctSpec s0Label Sc)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c250 (AllP 3 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH c254 (RetP 3 S a m0) g' s) ∨ AtStop s) st := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨⟨hb0, hG, hfL, hLN, hrad, h21c, g22, g23, g24, g25, Inp, Old, f, hf, htgt, hinp, hblk⟩, hj, hnl⟩ := hA.p
  obtain ⟨hrsi0, hrdx0, -, hlen, hn0, -, -, -, -, -, ho, hfN, hN, hs⟩ := pre_main h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  have h3 : 3 ≤ a.N - (g 20).toNat := hrad ▸ radixLayers_le _
  set L := (g 20).toNat with hLdef
  set j := (g 26).toNat with hjdef
  have hR : c250.regions g = R8 m0 := R8_of rfl hA.fixed.base_eq hG
  let E := c250.envAt k g st.data
  have h0 : E.regions[0]? = some (fb m0, 232) := by show (c250.regions g)[0]? = _; rw [hR]; rfl
  obtain ⟨rsp, rdi, rsi⟩ := r250
  have pv : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = fb m0 + BitVec.ofNat 64 o := eval_ptr0 h0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w250 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hw := writes_of_callOk2 e250
  have hs1 := hm.sameOutside_within hA.wf hw
  have hb1 := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  have hrsp1 : rspOf st1.data = fb m0 := by
    rw [rspOf, hm.regs .rsp _ rsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]; exact BitVec.add_zero _
  have W : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ swW ++ capsO → o + 8 ≤ 232 → ∀ {x : BitVec 64},
      v.eval E = x → wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 = x.toNat := fun hv ho x hx => by
    rw [word_of_wordsIn hm h0 k250 hv ho, hx]
  have src_or : g 21 = 0 ∨ ∃ xs, a.src = some (g 21, xs) := h21c.imp id fun h => h.2
  have hF : FrameO a m0 L (g 21) st1.data.dmem :=
    ⟨W (v := .var 20) (by decide) (by decide) (ofNat_of_toNat rfl),
      W (v := .var 23) (by decide) (by decide) g23,
      W (v := .var 24) (by decide) (by decide) g24,
      W (v := .var 5) (by decide) (by decide) (hA.fixed.regs .rdi),
      W (v := .ptr 0 16) (by decide) (by decide) (pv 16),
      W (v := .ptr 0 144) (by decide) (by decide) (pv 144),
      W (v := .ptr 0 48) (by decide) (by decide) (pv 48),
      W (v := .var 4) (by decide) (by decide) ((hA.fixed.regs .rsi).trans hrsi0),
      W (v := .var 3) (by decide) (by decide) ((hA.fixed.regs .rdx).trans (ofNat_of_toNat hrdx0)),
      W (v := .ptr 0 128) (by decide) (by decide) (pv 128),
      W (v := .ptr 0 24) (by decide) (by decide) (pv 24),
      W (v := .ptr 0 232) (by decide) (by decide) (pv 232),
      W (v := .var 21) (by decide) (by decide) rfl,
      fun hz => by
        obtain ⟨xs, hsq⟩ := src_or.resolve_left hz
        have hps := pre_src h
        rw [hsq] at hps
        exact W (v := .var 8) (by decide) (by decide)
          ((hA.fixed.regs .r8).trans (ofNat_of_toNat (hps.2.2.1.trans hps.2.2.2.1))),
      W (v := .ptr 0 256) (by decide) (by decide) (pv 256),
      W (v := .ptr 0 168) (by decide) (by decide) (pv 168),
      W (v := .var 22) (by decide) (by decide) g22⟩
  have hrdi1 : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 56 := (hm.regs .rdi _ rdi).trans (pv 56)
  have hrsi1 : (reg st1.data .rsi).toNat = j := by rw [NativeRustcX64.reg, hm.regs .rsi _ rsi]; rfl
  have hPc := oct_pre h hSc hrsp1 hb1 hk1 (L := L) (b := j) (le_trans ho hfL) (by omega) hj src_or hF hrdi1 hrsi1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hgb, -⟩ := id hPc
  set oa := octA a m0 L j (g 21) with hoa
  have hY : oa.be = 2 ^ (a.N - L) * a.numNtts := by
    show 8 * 2 ^ (a.N - L - 3) * a.numNtts = _
    rw [show 2 ^ (a.N - L) = 8 * 2 ^ (a.N - L - 3) by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega]
  have hR8 : 8 * oa.e = 2 ^ (a.N - L) := by
    show 8 * 2 ^ (a.N - L - 3) = _
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
  have hjR : (j + 1) * 2 ^ (a.N - L) ≤ 2 ^ (a.N - a.outer) := by
    have := Nat.mul_le_mul_right (2 ^ (a.N - L)) hj
    rwa [← Nat.pow_add, show L - a.outer + (a.N - L) = a.N - a.outer by omega] at this
  have hrows := (buf_len h).1
  have hbbY : j * (2 ^ (a.N - L) * a.numNtts) + 2 ^ (a.N - L) * a.numNtts ≤ a.buf.length := by
    have := Nat.mul_le_mul_right a.numNtts hjR
    rw [hrows, ← Nat.mul_assoc]
    calc _ = (j + 1) * 2 ^ (a.N - L) * a.numNtts := by ring
      _ ≤ _ := this
  have hblkE : oa.blk = a.bufPtr + BitVec.ofNat 64 (8 * (j * (2 ^ (a.N - L) * a.numNtts))) := by
    show a.bufPtr + BitVec.ofNat 64 (8 * (j * oa.be)) = _; rw [hY]
  have hblkN : oa.blk.toNat = a.bufPtr.toNat + 8 * (j * (2 ^ (a.N - L) * a.numNtts)) := by
    have hYpos : 0 < 2 ^ (a.N - L) * a.numNtts := Nat.mul_pos (Nat.two_pow_pos _) hn0
    rw [hblkE]; exact toNat_add_ofNat _ _ (by unfold bufLen at hbnw; omega)
  have hbl : a.bufPtr.toNat ≤ oa.blk.toNat ∧ oa.blk.toNat + 8 * oa.be ≤ a.bufPtr.toNat + bufLen a := by
    rw [hblkN, hY]; unfold bufLen; omega
  have hin : oa.inPtr = inP a g := by
    by_cases hz : g 21 = 0
    · simp only [OctArgs.inPtr, hoa, octA, inP, hz, ↓reduceIte, Option.map_none, Option.getD_none]
    · simp only [OctArgs.inPtr, hoa, octA, inP, hz, ↓reduceIte, Option.map_some, Option.getD_some]
  have hsc : ∀ i < 8 * (2 ^ (a.N - a.outer) * a.numNtts), ¬scratch st1.data Sc (a.bufPtr + BitVec.ofNat 64 i) :=
    fun i hi hx => by
      have hf := fb_toNat h hS
      rw [scratch_iff (by rw [hrsp1, hf]; omega), hrsp1, hf, toNat_add_ofNat _ _ (by
        unfold bufLen at hbnw; rw [hrows] at hbnw; omega)] at hx
      unfold bufLen at hboff; rw [hrows] at hboff
      omega
  have hσ : ∀ q ∈ ([(26, .bin .add .W64 (.var 26) (.lit 1))] : List (Nat × Sym)), 20 ≤ q.1 := fun q hq => by
    rw [List.mem_singleton] at hq; subst hq; decide
  have hst1 : ∀ {p : BitVec 64}, OffStack m0 S p (bufLen a) → ∀ {q l : Nat}, q < 2 ^ (a.N - a.outer) →
      l < a.numNtts → bufAt st1.data.dmem p a.numNtts q l = bufAt st.data.dmem p a.numNtts q l :=
    fun {_} hp {_ _} hq hl => bufAt_keep_off h hS h0 hs1 hp hq hl
  refine clo_call (B := c254) h hS hA hG hb0 rfl hm hpc (hoct oa) hPc rfl rfl rfl hσ e250 c250c rsp hSc hbl
    (fun d2 hq => ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩) fun d2 hb2 hq hG2 => ?_
  obtain ⟨-, hso, -, -⟩ := id hq
  have hso' := hso
  rw [hblkE, hY] at hso'
  let E' := c250.envAt k g st.data
  have hl : ∀ i, i < 26 → gOf [(26, .bin .add .W64 (.var 26) (.lit 1))] E' i = g i := fun i hi =>
    gOf_below hi fun q hq => by rw [List.mem_singleton] at hq; subst hq; decide
  have hj64 : j + 1 < 2 ^ 64 := by
    have : 2 ^ (L - a.outer) ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have e26 : (gOf [(26, .bin .add .W64 (.var 26) (.lit 1))] E' 26).toNat = j + 1 := by
    show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by omega)]
  have h20 := hl 20 (by decide)
  have h21 := hl 21 (by decide)
  have h22 := hl 22 (by decide)
  have h23 := hl 23 (by decide)
  have h24 := hl 24 (by decide)
  have h25 := hl 25 (by decide)
  have hiP : inP a (gOf [(26, .bin .add .W64 (.var 26) (.lit 1))] E') = inP a g := by unfold inP; rw [h21]
  have hdA : doneA (gOf [(26, .bin .add .W64 (.var 26) (.lit 1))] E') = fun x => decide (x < j + 1) := by
    funext x; unfold doneA; rw [e26]
  refine ⟨?_, by rw [e26]; omega, by rw [e26, h20]; exact hj, hnl⟩
  unfold SwP
  rw [hdA, hiP, h20, h21, h22, h23, h24, h25]
  -- the source's rows outside block `j`, and the buffer's
  have hkeep2 : ∀ {q l : Nat}, q < 2 ^ (a.N - a.outer) → l < a.numNtts → q / 2 ^ (a.N - L) ≠ j →
      bufAt d2.dmem (inP a g) a.numNtts q l = bufAt st1.data.dmem (inP a g) a.numNtts q l := fun {q l} hq hl hne => by
    unfold inP
    split_ifs with hz
    · exact bufAt_outside hso' (by unfold bufLen at hbnw; rw [hrows] at hbnw; exact hbnw) hjR hsc hq hl hne
    · obtain ⟨xs, hsq⟩ := src_or.resolve_left hz
      have hps := pre_src h
      rw [hsq] at hps
      obtain ⟨-, -, -, hxl, -, hxo, hxap⟩ := hps
      rw [hxl] at hxo hxap
      refine rows_keep h hSc hrsp1 hso (by unfold bufLen; exact hxo) hq hl fun i hi hx => ?_
      rw [offStack_iff hS0] at hxo
      have hrn : (q + 1) * a.numNtts ≤ 2 ^ (a.N - a.outer) * a.numNtts := Nat.mul_le_mul_right _ hq
      rw [Nat.add_mul, ← hrows] at hrn
      rw [inRange_iff (by rw [hblkN, hY]; unfold bufLen at hbnw; omega), hblkN, hY, addr_add,
        toNat_add_ofNat _ _ (by omega)] at hx
      unfold Apart at hxap
      omega
  have hblk1 : Blocks st1.data.dmem a.bufPtr a.numNtts (2 ^ (a.N - a.outer)) (2 ^ (a.N - L))
      (fun x => decide (x < j)) (sweep (AdditiveNtt.standard a.N) a.N a.outer a.sub L Inp) Old :=
    fun r hr l hl => by rw [hst1 (pre_mem h).2.2.2.1 hr hl]; exact hblk r hr l hl
  have hinp1 : ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, j ≤ q / 2 ^ (a.N - L) →
      bufAt st1.data.dmem (inP a g) a.numNtts q l = Inp q l := fun q hq l hl hjq => by
    rw [hst1 (inP_off h h21c) hq hl]
    exact hinp q hq l hl (by show decide (_ < j) = false; simp; omega)
  refine ⟨hb2, hG2, hfL, hLN, hrad, h21c, g22, g23, g24, g25, Inp, Old, f, hf, htgt,
    fun q hq l hl hd => ?_, ?_⟩
  · have hqj : j + 1 ≤ q / 2 ^ (a.N - L) := by simpa using hd
    rw [hkeep2 hq hl (by omega)]
    exact hinp1 q hq l hl (by omega)
  · refine Blocks.next hblk1 (fun r hr hrj l hl => ?_) fun r hr hrj l hl =>
      bufAt_outside hso' (by unfold bufLen at hbnw; rw [hrows] at hbnw; exact hbnw) hjR hsc hr hl hrj
    have hsw := OctPost.toSweep hq (logD := a.N) (outer := a.outer) hN le_rfl (le_trans ho hfL) hrad rfl rfl hgb
      (p := r) (l := l) (by rw [hR8]; exact hrj) hl
    refine hsw.trans ?_
    show sweep (AdditiveNtt.standard a.N) a.N a.outer a.sub L (bufAt st1.data.dmem oa.inPtr a.numNtts) r l = _
    rw [hin]
    refine sweep_congr a.N a.N a.outer a.sub L le_rfl (by omega) hLN _ _ r l fun q hq' => ?_
    have hqr : q < 2 ^ (a.N - a.outer) := by
      have := lt_of_sameBlock (k := a.N - L) (a := L - a.outer) hq'
        (by rw [show a.N - L + (L - a.outer) = a.N - a.outer by omega]; exact hr)
      rwa [show a.N - L + (L - a.outer) = a.N - a.outer by omega] at this
    unfold SameBlock at hq'
    exact hinp1 q hqr l hl (hq'.trans hrj).symm.le
end

end

end ProverAsm.Commit.X64.RunLayers.Driver
