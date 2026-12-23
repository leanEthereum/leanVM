module

public import ProverAsm.Commit.X64.RunLayers.Driver.CallPre
public import ProverAsm.Commit.X64.RunLayers.Driver.Call
public import ProverAsm.Commit.X64.RunLayers.Driver.Layer

/-!
# `run_layers`' driver: every block's loop, whatever its radix

`CloOk`: a sweep's closure, its precondition from the frame's words (`FrameS`, `CapW`), its post-condition the
block swept. `sw_call`: a closure's call on a block of a sweep, one more block swept (`Swept.step`). `blk_call`: at
a call of every block's loop (`AllP R`, block `j` in ghost `26`), to `RetP R` with ghost `26` now `j + 1`.

After the call: `swept_all`, every block the model sweeps swept, the model's call the model's loop from the next
sweep's layer; `end_blk` on to the next block, `end_ret` the return, `end_head` the next head.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

/-- **After a call of every block's loop**: block `g 26 - 1` swept, at most the sweep's blocks. -/
def RetP [Kraken.Labels] (r S : Nat) (a : RunLayersArgs) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SwP r doneA S a m0 g d ∧ 0 < (g 26).toNat ∧ (g 26).toNat ≤ 2 ^ ((g 20).toNat - a.outer) ∧ a.live = none

/-- The ghosts after every block's call: block `j + 1`. -/
abbrev σBlk : List (Nat × Sym) := [(26, .bin .add .W64 (.var 26) (.lit 1))]

/-- The test `layer + r < N` of a sweep's end, `r` before `layer`. -/
theorem cond_next [Kraken.Labels] {E : Env} {L N r : Nat} (h20 : E.vars 20 = BitVec.ofNat 64 L)
    (h9 : E.vars 9 = BitVec.ofNat 64 N) (hL : L + r < 2 ^ 64) (hN : N < 2 ^ 64) {b : Bool}
    (hb : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.lit r) (.var 20)) (.var 9))).eval E = b) :
    decide (N ≤ L + r) = b := by
  have hb' : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 r) (E.vars 20)) (E.vars 9)) = b := hb
  rw [add64, h20, h9, ← BitVec.ofNat_add, ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
    Nat.mod_eq_of_lt (by omega)] at hb'
  subst hb'
  by_cases hlt : r + L < N <;> simp [hlt] <;> omega

/-- The test `layer + 1 < N` of a lone layer's end. -/
theorem cond_next1 [Kraken.Labels] {E : Env} {L N : Nat} (h20 : E.vars 20 = BitVec.ofNat 64 L)
    (h9 : E.vars 9 = BitVec.ofNat 64 N) (hL : L + 1 < 2 ^ 64) (hN : N < 2 ^ 64) {b : Bool}
    (hb : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.var 20) (.lit 1)) (.var 9))).eval E = b) :
    decide (N ≤ L + 1) = b := by
  have hb' : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 1)) (E.vars 9)) = b := hb
  rw [add64, h20, h9, ← BitVec.ofNat_add, ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
    Nat.mod_eq_of_lt (by omega)] at hb'
  subst hb'
  by_cases hlt : L + 1 < N <;> simp [hlt]; omega

/-- The test `j ≠ num_blocks` of every block's loop. -/
theorem cond_ne [Kraken.Labels] {E : Env} {i i' x y : Nat} (hx : E.vars i = BitVec.ofNat 64 x)
    (hy : E.vars i' = BitVec.ofNat 64 y) (hx64 : x < 2 ^ 64) (hy64 : y < 2 ^ 64) {b : Bool}
    (hb : (SBool.not (SBool.cmp .eq .W64 (.var i) (.var i'))).eval E = b) : decide (x = y) = !b := by
  have hb' : (!CmpOp.apply .eq .W64 (E.vars i) (E.vars i')) = b := hb
  rw [hx, hy, eq64, beq_ofNat hx64 hy64] at hb'
  subst hb'
  simp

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

/-- **A closure of a sweep of radix `2^R`** from layer `g 20`, at its label `lbl`, its captures `caps`: on block
`b`, its precondition from the frame's words; its post-condition block `b` swept, the rest kept. -/
def CloOk (S Sc : Nat) (a : RunLayersArgs) (m0 : MachineData) (R : Nat) (caps : List Write) (lbl : Label)
    (g : Nat → BitVec 64) : Prop :=
  ∃ (Pc : Nat → MachineData → Prop) (Qc : Nat → MachineData → MachineData → Prop),
    (∀ b m, Pc b m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc b m st.data) ∨ AtStop st)
        ⟨m, Kraken.Labels.label! lbl⟩) ∧
    (∀ b < 2 ^ ((g 20).toNat - a.outer), ∀ d : MachineData, rspOf d = fb m0 → Base S a m0 d →
      Kept m0.dmem d.dmem → FrameS a m0 (g 20).toNat R (g 21) d.dmem → CapW a m0 caps d.dmem →
      reg d .rdi = fb m0 + BitVec.ofNat 64 56 → (reg d .rsi).toNat = b → Pc b d) ∧
    ∀ b (d d' : MachineData), Pc b d → Qc b d d' →
      SameOutside d.dmem d'.dmem (fun p ↦ InRange (blkAt a (g 20).toNat b)
        (8 * (a.numNtts * 2 ^ (a.N - (g 20).toNat))) p ∨ scratch d Sc p) ∧ Saved d d' ∧ d'.df = false ∧
      ∀ r l, r / 2 ^ (a.N - (g 20).toNat) = b → l < a.numNtts →
        bufAt d'.dmem a.bufPtr a.numNtts r l =
          sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub (g 20).toNat (bufAt d.dmem (inP a g) a.numNtts) r l

/-- **A closure's call in a sweep** on block `b`, not yet swept, from the call's leaf of a cut whose regions are
`R8`'s and `X`: the closure (`CloOk`) sweeps block `b` and keeps the rest; after it the blocks `done` says and
`b` are swept. -/
theorem sw_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2}
    {X : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (hAR : A.regions g = R8 m0 ++ X)
    (hX : ∀ q ∈ X, ∀ i < q.2, ¬InRange a.bufPtr (bufLen a) (q.1 + BitVec.ofNat 64 i) ∧
      ((q.1 + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat - S ∨ (rspOf m0).toNat ≤ (q.1 + BitVec.ofNat 64 i).toNat))
    (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = []) {caps : List Write}
    (hcaps : capsOk caps = true) {lbl : Label} (hclo : CloOk S Sc a m0 R caps lbl g)
    {P : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) {done : (Nat → BitVec 64) → Nat → Bool}
    (hSw : SwP R done S a m0 g st.data) {b : Nat} (hbl : b < 2 ^ ((g 20).toNat - a.outer)) (hnd : done g b = false)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i)) {σ : List (Nat × Sym)} (hσ : ∀ q ∈ σ, 26 ≤ q.1)
    (hok : callOk2 σ [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σ (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56))
    (hrsi : (reg st1.data .rsi).toNat = b) (hkw : wordsIn Sy (swW ++ caps) = true)
    {done' : (Nat → BitVec 64) → Nat → Bool}
    (hd' : ∀ x, done' (gOf σ (A.envAt k g st.data)) x = (done g x || x == b))
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ d2, SwP R done' S a m0 (gOf σ (A.envAt k g st.data)) d2 → P' (gOf σ (A.envAt k g st.data)) d2)
    {Rel : (Nat → BitVec 64) → Prop} (hRel : Rel (gOf σ (A.envAt k g st.data))) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k m0 224 (Out S a m0) NoH B P' g' s ∧ Rel g') ∨ AtStop s)
      st1 := by
  have hS : 224 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  obtain ⟨Pc, Qc, hspec, hpre, hpost⟩ := hclo
  obtain ⟨hb0, hG, hfL, hLN, hrad, h21c, g22, g23, g24, g25, Inp, Old, f, hf, htgt, hinp, hblk⟩ := hSw
  obtain ⟨hrsi0, hrdx0, -, hlen, hn0, -, -, -, -, -, ho, hfN, hN, hs⟩ := pre_main h
  obtain ⟨hbnw, hboff⟩ := buf_off h
  set L := (g 20).toNat with hLdef
  let E := A.envAt k g st.data
  have h0 : E.regions[0]? = some (fb m0, 232) := by show (A.regions g)[0]? = _; rw [hAR]; rfl
  have pv : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval E = fb m0 + BitVec.ofNat 64 o := eval_ptr0 h0
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hw := writes_of_callOk2 hok
  have hs1 := hm.sameOutside_within hA.wf hw
  have hb1 := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  have hrsp1 : rspOf st1.data = fb m0 := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h0]; exact BitVec.add_zero _
  have h232 : ∀ w ∈ swW, w.off + 8 ≤ 232 := by decide
  have W : ∀ {o : Nat} {v : Sym}, (⟨0, o, 8, v⟩ : Write) ∈ swW → ∀ {x : BitVec 64},
      v.eval E = x → wordOf st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 = x.toNat := fun hv x hx => by
    rw [word_of_wordsIn hm h0 hkw (List.mem_append_left _ hv) (h232 _ hv), hx]
  have src_or : g 21 = 0 ∨ ∃ xs, a.src = some (g 21, xs) := h21c.imp id fun h => h.2
  have v3 : E.vars 3 = BitVec.ofNat 64 a.buf.length := (hA.fixed.regs .rdx).trans (ofNat_of_toNat hrdx0)
  have v4 : E.vars 4 = a.bufPtr := (hA.fixed.regs .rsi).trans hrsi0
  have hF : FrameS a m0 L R (g 21) st1.data.dmem :=
    ⟨W (v := .var 20) (by decide) (ofNat_of_toNat rfl), W (v := .var 23) (by decide) g23,
      W (v := .var 24) (by decide) g24, W (v := .var 21) (by decide) rfl,
      fun hz => by
        obtain ⟨xs, hsq⟩ := src_or.resolve_left hz
        have hps := pre_src h
        rw [hsq] at hps
        exact W (v := .var 8) (by decide)
          ((hA.fixed.regs .r8).trans (ofNat_of_toNat (hps.2.2.1.trans hps.2.2.2.1))),
      W (v := .ptr 0 256) (by decide) (pv 256), W (v := .ptr 0 168) (by decide) (pv 168),
      W (v := .var 22) (by decide) g22⟩
  have hC : CapW a m0 caps st1.data.dmem := capW_of hm h0 v3 v4 (hA.fixed.regs .rdi) hkw hcaps
  have hrdi1 : reg st1.data .rdi = fb m0 + BitVec.ofNat 64 56 := (hm.regs .rdi _ hrdi).trans (pv 56)
  have hPc := hpre b hbl st1.data hrsp1 hb1 hk1 hF hC hrdi1 hrsi
  have hrows := (buf_len h).1
  have hjR : (b + 1) * 2 ^ (a.N - L) ≤ 2 ^ (a.N - a.outer) := by
    have := Nat.mul_le_mul_right (2 ^ (a.N - L)) hbl
    rwa [← Nat.pow_add, show L - a.outer + (a.N - L) = a.N - a.outer by omega] at this
  have hbbY : b * (2 ^ (a.N - L) * a.numNtts) + 2 ^ (a.N - L) * a.numNtts ≤ a.buf.length := by
    have := Nat.mul_le_mul_right a.numNtts hjR
    rw [hrows, ← Nat.mul_assoc]
    calc _ = (b + 1) * 2 ^ (a.N - L) * a.numNtts := by ring
      _ ≤ _ := this
  have hblkE : blkAt a L b = a.bufPtr + BitVec.ofNat 64 (8 * (b * (2 ^ (a.N - L) * a.numNtts))) := by
    unfold blkAt; rw [Nat.mul_comm a.numNtts]
  have hblkN : (blkAt a L b).toNat = a.bufPtr.toNat + 8 * (b * (2 ^ (a.N - L) * a.numNtts)) := by
    have hYpos : 0 < 2 ^ (a.N - L) * a.numNtts := Nat.mul_pos (Nat.two_pow_pos _) hn0
    rw [hblkE]; exact toNat_add_ofNat _ _ (by unfold bufLen at hbnw; omega)
  have hbl' : a.bufPtr.toNat ≤ (blkAt a L b).toNat ∧
      (blkAt a L b).toNat + 8 * (a.numNtts * 2 ^ (a.N - L)) ≤ a.bufPtr.toNat + bufLen a := by
    rw [hblkN, Nat.mul_comm a.numNtts]; unfold bufLen; omega
  have hsc : ∀ i < 8 * (2 ^ (a.N - a.outer) * a.numNtts), ¬scratch st1.data Sc (a.bufPtr + BitVec.ofNat 64 i) :=
    fun i hi hx => by
      have hf := fb_toNat h hS
      rw [scratch_iff (by rw [hrsp1, hf]; omega), hrsp1, hf, toNat_add_ofNat _ _ (by
        unfold bufLen at hbnw; rw [hrows] at hbnw; omega)] at hx
      unfold bufLen at hboff; rw [hrows] at hboff
      omega
  have hσ20 : ∀ q ∈ σ, 20 ≤ q.1 := fun q hq => le_trans (by decide) (hσ q hq)
  have hst1 : ∀ {p : BitVec 64}, OffStack m0 S p (bufLen a) → ∀ {q l : Nat}, q < 2 ^ (a.N - a.outer) →
      l < a.numNtts → bufAt st1.data.dmem p a.numNtts q l = bufAt st.data.dmem p a.numNtts q l :=
    fun {_} hp {_ _} hq hl => bufAt_keep_off h hS h0 hs1 hp hq hl
  refine clo_call (B := B) h hS hA hG hb0 hAR hX hm hpc (hspec b) hPc hBrs hBal hBbd hσ20 hok hcv hrsp hSc hbl'
    (fun d2 hq => (hpost b _ _ hPc hq).imp_right fun h => ⟨h.1, h.2.1⟩) (fun d2 hb2 hq hG2 => hP' d2 ?_) hRel
  obtain ⟨hso, -, -, hsw⟩ := hpost b _ _ hPc hq
  have hso' := hso
  rw [hblkE, Nat.mul_comm a.numNtts] at hso'
  have hl : ∀ i, i < 26 → gOf σ E i = g i := fun i hi => gOf_below hi hσ
  have h20 := hl 20 (by decide)
  have h21 := hl 21 (by decide)
  have h22 := hl 22 (by decide)
  have h23 := hl 23 (by decide)
  have h24 := hl 24 (by decide)
  have h25 := hl 25 (by decide)
  have hiP : inP a (gOf σ E) = inP a g := by unfold inP; rw [h21]
  unfold SwP
  rw [hiP, h20, h21, h22, h23, h24, h25]
  -- the source's rows outside block `b`, and the buffer's
  have hkeep2 : ∀ {q l : Nat}, q < 2 ^ (a.N - a.outer) → l < a.numNtts → q / 2 ^ (a.N - L) ≠ b →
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
      rw [inRange_iff (by rw [hblkN, Nat.mul_comm a.numNtts]; unfold bufLen at hbnw; omega), hblkN,
        Nat.mul_comm a.numNtts, addr_add, toNat_add_ofNat _ _ (by omega)] at hx
      unfold Apart at hxap
      omega
  have hblk1 : Swept st1.data.dmem a.bufPtr a.numNtts (2 ^ (a.N - a.outer)) (2 ^ (a.N - L)) (done g)
      (sweep (AdditiveNtt.standard a.dim) a.N a.outer a.sub L Inp) Old :=
    fun r hr l hl => by rw [hst1 (pre_mem h).2.2.2.1 hr hl]; exact hblk r hr l hl
  have hinp1 : ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts, done g (q / 2 ^ (a.N - L)) = false →
      bufAt st1.data.dmem (inP a g) a.numNtts q l = Inp q l := fun q hq l hl hjq => by
    rw [hst1 (inP_off h h21c) hq hl]
    exact hinp q hq l hl hjq
  refine ⟨hb2, hG2, hfL, hLN, hrad, h21c, g22, g23, g24, g25, Inp, Old, f, hf, htgt,
    fun q hq l hl hd => ?_, ?_⟩
  · rw [hd', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hd
    rw [hkeep2 hq hl hd.2]
    exact hinp1 q hq l hl hd.1
  · refine (Swept.step hblk1 (b := b) (fun r hr hrj l hl => ?_) fun r hr hrj l hl =>
      bufAt_outside hso' (by unfold bufLen at hbnw; rw [hrows] at hbnw; exact hbnw) hjR hsc hr hl hrj).congr
      fun x => (hd' x).symm
    refine (hsw r l hrj hl).trans ?_
    refine sweep_congr a.dim a.N a.outer a.sub L (pre_dim h).1 (by omega) hLN _ _ r l fun q hq' => ?_
    have hqr : q < 2 ^ (a.N - a.outer) := by
      have := lt_of_sameBlock (k := a.N - L) (a := L - a.outer) hq'
        (by rw [show a.N - L + (L - a.outer) = a.N - a.outer by omega]; exact hr)
      rwa [show a.N - L + (L - a.outer) = a.N - a.outer by omega] at this
    unfold SameBlock at hq'
    exact hinp1 q hqr l hl (by rw [hq', hrj]; exact hnd)

/-- **A call of every block's loop** on block `j` (ghost `26`) of a sweep of radix `2^R`. -/
theorem blk_call (h : RunLayersPre S a m0) (hSc : Sc + 224 ≤ S) {R : Nat} {A B : Cut2} (hArs : A.rs = rs2)
    (hBrs : B.rs = rs2) (hBal : B.aliases = argAl) (hBbd : B.bounds = []) {caps : List Write}
    (hcaps : capsOk caps = true) {lbl : Label} {g : Nat → BitVec 64} (hclo : CloOk S Sc a m0 R caps lbl g)
    {st st1 : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH A (AllP R S a m0) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lbl B.i))
    (hok : callOk2 σBlk [] [] A B 3 Sy [(0, 0, 224)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)] ++ []).all (covered σBlk (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 56))
    (hrsi : Sy.reg .rsi = some (.var 26)) (hkw : wordsIn Sy (swW ++ caps) = true) :
    Eventually (step1 Host.exe) (fun s ↦
      (∃ g', At2 k m0 224 (Out S a m0) NoH B (RetP R S a m0) g' s ∧ μRet a g' < μAll a g) ∨ AtStop s) st1 := by
  obtain ⟨hSw, hj, hnl⟩ := hA.p
  have hnb : 2 ^ ((g 20).toNat - a.outer) ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by decide) (by have := hSw.2.2.2.1; have := (pre_main h).2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
  have hj64 : (g 26).toNat + 1 < 2 ^ 64 := by omega
  have e26 : (gOf σBlk (A.envAt k g st.data) 26).toNat = (g 26).toNat + 1 := by
    show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by omega)]
  have h20 : gOf σBlk (A.envAt k g st.data) 20 = g 20 := gOf_below (show 20 < 26 by decide) fun q hq => by
    rw [List.mem_singleton] at hq; subst hq; decide
  refine sw_call h hSc (X := []) ((R8_of hArs hA.fixed.base_eq hSw.2.1).trans (List.append_nil _).symm)
    (fun _ hq => by cases hq) hBrs hBal hBbd hcaps hclo hA hSw hj (by simp [doneA]) hm hpc (σ := σBlk)
    (fun q hq => by rw [List.mem_singleton] at hq; subst hq; decide) hok hcv hrsp hrdi
    (by rw [NativeRustcX64.reg, hm.regs .rsi _ hrsi]; rfl) hkw (done' := doneA)
    (fun x => by
      rw [Bool.eq_iff_iff]
      simp only [doneA, e26, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
      omega)
    (fun d2 hP => ⟨hP, by rw [e26]; omega, by rw [e26, h20]; exact hj, hnl⟩) (by
      have h22 : gOf σBlk (A.envAt k g st.data) 22 = g 22 := gOf_below (show 22 < 26 by decide) fun q hq => by
        rw [List.mem_singleton] at hq; subst hq; decide
      have hg22 : (g 22).toNat = 2 ^ ((g 20).toNat - a.outer) := by
        rw [hSw.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold μRet μAll lay
      rw [h20, h22, e26]
      omega)

/-- **Every block the model sweeps swept**: the model's call is the loop from the next sweep's layer on the
buffer. -/
theorem swept_all (h : RunLayersPre S a m0) {r : Nat} {done : (Nat → BitVec 64) → Nat → Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hP : SwP r done S a m0 g d)
    (hall : ∀ q < 2 ^ (a.N - a.outer),
      done g (q / 2 ^ (a.N - (g 20).toNat)) = liveBlock (liveM a) (a.N - (g 20).toNat) q) :
    ∃ f, a.N - ((g 20).toNat + r) ≤ f ∧ ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      target a q l = runLayersLoop (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) f ((g 20).toNat + r)
        (bufAt d.dmem a.bufPtr a.numNtts) (bufAt d.dmem a.bufPtr a.numNtts) q l := by
  obtain ⟨-, -, hfL, hLN, hrad, -, -, -, -, -, Inp, Old, f, hf, htgt, -, hblk⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, -, -⟩ := pre_main h
  refine ⟨f, hf, fun q hq l hl => ?_⟩
  rw [htgt q hq l hl]
  have h1 := radixLayers_pos (a.N - (g 20).toNat) (by omega)
  refine runLayersLoop_congr a.dim a.N a.outer a.sub (pre_dim h).1 (liveM a) a.numNtts f _ _ _ _ _ (by omega)
    (fun q' hq' j hj => ?_) q hq l hl
  have e := hblk q' hq' j hj
  rw [hall q' hq'] at e
  exact ⟨e.symm, e.symm⟩

omit [Host] in
/-- Every block's loop at its end: every block swept, as the model sweeps them without live rows. -/
theorem doneA_all {g : Nat → BitVec 64} (hj : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer)) (hnl : a.live = none)
    (hL : a.outer ≤ (g 20).toNat) (hLN : (g 20).toNat ≤ a.N) :
    ∀ q < 2 ^ (a.N - a.outer),
      doneA g (q / 2 ^ (a.N - (g 20).toNat)) = liveBlock (liveM a) (a.N - (g 20).toNat) q :=
  fun q hq => by
    have hlm : liveM a = none := by unfold liveM; rw [hnl]; rfl
    rw [hlm]
    unfold doneA liveBlock
    rw [hj, decide_eq_true_iff, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show (g 20).toNat - a.outer + (a.N - (g 20).toNat) = a.N - a.outer by omega]
    exact hq

/-- **A sweep's facts through a leaf that writes nothing.** -/
theorem swP_keep {r : Nat} {done : (Nat → BitVec 64) → Nat → Bool} {g : Nat → BitVec 64} {d d' : MachineData}
    (hP : SwP r done S a m0 g d) (hb' : Base S a m0 d') (hs : ∀ x, d'.dmem.get? x = d.dmem.get? x) :
    SwP r done S a m0 g d' := by
  have e : ∀ p n, bufAt d'.dmem p n = bufAt d.dmem p n := fun p n => funext fun q => funext fun l =>
    bufAt_frame (W := fun _ => False) (fun x _ => hs x) (fun _ _ h => h)
  obtain ⟨-, hG, hfL, hLN, hrad, h21, g22, g23, g24, g25, Inp, Old, f, hf, htgt, hinp, hblk⟩ := hP
  refine ⟨hb', hG, hfL, hLN, hrad, h21, g22, g23, g24, g25, Inp, Old, f, hf, htgt, fun q hq l hl hd => ?_,
    fun q hq l hl => ?_⟩
  · rw [e]; exact hinp q hq l hl hd
  · rw [e]; exact hblk q hq l hl

/-- **On to the layers' head**, the model's call the loop from layer `L + r` on the buffer. -/
theorem end_next (h : RunLayersPre S a m0) (hS : 224 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) (hArs : A.rs = rs2) (hG : G8 m0 g) (hb0 : Base S a m0 st.data)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + c44.i)) {r : Nat}
    (hok : edgeOkF 20 (σNext r) A c44 3 Sy [(0, 0, 224)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)]).all (covered (σNext r) [] A c44) = true)
    (hfL : a.first ≤ (g 20).toNat) (hlt : (g 20).toNat + r < a.N) {f : Nat} (hf : a.N - ((g 20).toNat + r) ≤ f)
    (hT : ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      target a q l = runLayersLoop (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) f ((g 20).toNat + r)
        (bufAt st.data.dmem a.bufPtr a.numNtts) (bufAt st.data.dmem a.bufPtr a.numNtts) q l) (hr : 0 < r) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g' st' ∧ μHead a g' < lay a g := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  have hR : A.regions g = R8 m0 := R8_of hArs hA.fixed.base_eq hG
  let E := A.envAt k g st.data
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 224, 232) := by
    show (A.regions g)[0]? = _; rw [hR]; rfl
  have hw := writes_of_edgeOkF hok
  have hb := base_step hb0 rfl rfl hA.wf hm hw fun x hx => .inr (lim0_scr h hS h0 hx)
  have hs := hm.sameOutside_within hA.wf hw
  have e20 : gOf (σNext r) E 20 = BitVec.ofNat 64 ((g 20).toNat + r) := next20 (ofNat_of_toNat rfl) (by omega)
  have e20n : (gOf (σNext r) E 20).toNat = (g 20).toNat + r := by
    rw [e20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e21 : gOf (σNext r) E 21 = 0 := by unfold σNext; split <;> rfl
  have hG' : G8 m0 (gOf (σNext r) E) := by unfold σNext; split <;> exact hG
  have hR' : c44.regions (gOf (σNext r) E) = R8 m0 := R8_of rfl hA.fixed.base_eq hG'
  refine ⟨_, hA.nextF (B := c44) hm hpc (k0 := 20) (σ := σNext r) (p := 3) (lim := [(0, 0, 224)]) hok
    (fresh2_none (by decide)) (argAl_ok hR') (fun q hq => by cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨hb, hG', by rw [e20n]; omega, by rw [e20n]; exact hlt, .inl e21, f, by rw [e20n]; exact hf,
      fun q hq l hl => ?_⟩, μHead_next (by rw [e20n]; omega) (by rw [e20n]; omega)⟩
  rw [hT q hq l hl, e20n]
  unfold inBuf
  rw [e21]
  simp only [↓reduceIte]
  refine runLayersLoop_congr a.dim a.N a.outer a.sub (pre_dim h).1 (liveM a) a.numNtts _ _ _ _ _ _ (by omega)
    (fun q' hq' j hj => ?_) q hq l hl
  have := bufAt_keep h hS h0 hs hq' hj
  exact ⟨this.symm, this.symm⟩

/-- **The return** at a sweep's end, no layer left. -/
theorem end_ret (h : RunLayersPre S a m0) (hS : 224 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) (hArs : A.rs = rs2) (hG : G8 m0 g) (hb0 : Base S a m0 st.data)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk 224 A.toCut Sy (.var 16) [(0, 0, 224)] = true) {L f : Nat} (hge : a.N ≤ L)
    (hT : ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      target a q l = runLayersLoop (AdditiveNtt.standard a.dim) a.N a.outer a.sub (liveM a) f L
        (bufAt st.data.dmem a.bufPtr a.numNtts) (bufAt st.data.dmem a.bufPtr a.numNtts) q l) : Fin S a m0 st' :=
  ret_fin h hS hA (R8_of hArs hA.fixed.base_eq hG) hb0 hm hpc hok fun q hq l hl => by
    rw [hT q hq l hl, runLayersLoop_stop _ _ _ _ _ hge]

/-- Where a call's return goes in every block's loop. -/
def AfterRet (k S : Nat) (a : RunLayersArgs) (m0 : MachineData) (B : Cut2) (r : Nat) (g0 : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st ∧ μHead a g < μRet a g0) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH B (AllP r S a m0) g st ∧ μAll a g < μRet a g0)

/-- **After a call, the next block** (`j < num_blocks`), through a leaf that writes nothing. -/
theorem end_blk {R : Nat} {A B : Cut2} (hBrs : B.rs = rs2)
    (hBal : B.aliases = argAl) (hBbd : B.bounds = []) {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RetP R S a m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOkF 20 [] A B 3 Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true) (hj : (g 26).toNat ≠ 2 ^ ((g 20).toNat - a.outer)) :
    AfterRet k S a m0 B R g st' := by
  obtain ⟨hP, hj0, hjn, hnl⟩ := hA.p
  have hw := writes_of_edgeOkF hok
  have hb := base_step (lim := []) hP.1 rfl rfl hA.wf hm hw fun x hx => (not_inLim_nil hx).elim
  have hs := hm.sameOutside_within hA.wf hw
  have hR : B.regions (gOf [] (A.envAt k g st.data)) = R8 m0 := R8_of hBrs hA.fixed.base_eq hP.2.1
  exact .inr (.inr ⟨_, hA.nextF (B := B) hm hpc (k0 := 20) (σ := []) (p := 3) (lim := []) hok
    (fresh2_none (by rw [hBrs]; decide)) (fun q hq => argAl_ok hR q (hBal ▸ hq))
    (fun q hq => by rw [hBbd] at hq; cases hq)
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv hx)) fun hx => hx.elim)
    ⟨swP_keep hP hb fun x => hs x not_inLim_nil, by show (g 26).toNat < 2 ^ ((g 20).toNat - a.outer); omega,
      hnl⟩, by
      have e : ∀ i, gOf [] (A.envAt k g st.data) i = g i := fun i => gOf_below (Nat.lt_succ_self i) fun q hq => by
        cases hq
      unfold μAll μRet lay
      rw [e, e, e]
      omega⟩)

/-- **A sweep's end, every block the model sweeps swept: the return**, no layer left after the sweep's `R`. -/
theorem sw_ret (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A : Cut2} (hArs : A.rs = rs2)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) {done : (Nat → BitVec 64) → Nat → Bool}
    (hP : SwP R done S a m0 g st.data) (hall : ∀ q < 2 ^ (a.N - a.outer),
      done g (q / 2 ^ (a.N - (g 20).toNat)) = liveBlock (liveM a) (a.N - (g 20).toNat) q)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk 224 A.toCut Sy (.var 16) [(0, 0, 224)] = true) (hge : a.N ≤ (g 20).toNat + R) : Fin S a m0 st' := by
  obtain ⟨f, -, hT⟩ := swept_all h hP hall
  exact end_ret h hS hA hArs hP.2.1 hP.1 hm hpc hok hge hT

/-- **A sweep's end, every block the model sweeps swept: the next head**, a layer left after the sweep's `R`. -/
theorem sw_head (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A : Cut2} (hArs : A.rs = rs2)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A P g st) {done : (Nat → BitVec 64) → Nat → Bool}
    (hP : SwP R done S a m0 g st.data) (hall : ∀ q < 2 ^ (a.N - a.outer),
      done g (q / 2 ^ (a.N - (g 20).toNat)) = liveBlock (liveM a) (a.N - (g 20).toNat) q)
    (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + c44.i)) (hok : edgeOkF 20 (σNext R) A c44 3 Sy [(0, 0, 224)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)]).all (covered (σNext R) [] A c44) = true) (hlt : (g 20).toNat + R < a.N)
    (hR : 0 < R) : ∃ g', At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g' st' ∧ μHead a g' < lay a g := by
  obtain ⟨f, hf, hT⟩ := swept_all h hP hall
  exact end_next h hS hA hArs hP.2.1 hP.1 hm hpc hok hcv hP.2.2.1 hlt hf hT hR

/-- **After every block's call, every block swept: the return.** -/
theorem end_retR (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A B : Cut2} (hArs : A.rs = rs2)
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RetP R S a m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk 224 A.toCut Sy (.var 16) [(0, 0, 224)] = true) (hj : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer))
    (hge : a.N ≤ (g 20).toNat + R) : AfterRet k S a m0 B R g st' := by
  obtain ⟨hP, -, -, hnl⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, -, -⟩ := pre_main h
  exact .inl (sw_ret h hS hArs hA hP (doneA_all hj hnl (by have := hP.2.2.1; omega) hP.2.2.2.1.le) hm hpc hok hge)

/-- **After every block's call, every block swept: the next head.** -/
theorem end_head (h : RunLayersPre S a m0) (hS : 224 ≤ S) {R : Nat} {A B : Cut2} (hArs : A.rs = rs2)
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RetP R S a m0) g st) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + c44.i)) (hok : edgeOkF 20 (σNext R) A c44 3 Sy [(0, 0, 224)] = true)
    (hcv : (A.dirty ++ [(0, 0, 224)]).all (covered (σNext R) [] A c44) = true)
    (hj : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer)) (hlt : (g 20).toNat + R < a.N) (hR : 0 < R) :
    AfterRet k S a m0 B R g st' := by
  obtain ⟨hP, -, -, hnl⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, -, -⟩ := pre_main h
  obtain ⟨g', hA', hμ⟩ := sw_head h hS hArs hA hP
    (doneA_all hj hnl (by have := hP.2.2.1; omega) hP.2.2.2.1.le) hm hpc hok hcv hlt hR
  exact .inr (.inl ⟨g', hA', hμ.trans_le (Nat.le_add_right _ _)⟩)

/-- The numbers a sweep's end tests: `N`, `layer`, `j`, `num_blocks`, all below `2^64`. -/
theorem end_vals (h : RunLayersPre S a m0) {R : Nat} {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 224 (Out S a m0) NoH A (RetP R S a m0) g st) :
    (A.envAt k g st.data).vars 9 = BitVec.ofNat 64 a.N ∧
      (A.envAt k g st.data).vars 20 = BitVec.ofNat 64 (g 20).toNat ∧
      (A.envAt k g st.data).vars 26 = BitVec.ofNat 64 (g 26).toNat ∧
      (A.envAt k g st.data).vars 22 = BitVec.ofNat 64 (2 ^ ((g 20).toNat - a.outer)) ∧
      2 ^ ((g 20).toNat - a.outer) < 2 ^ 64 ∧ (g 20).toNat < a.N ∧ a.N ≤ 63 := by
  obtain ⟨hP, -⟩ := hA.p
  obtain ⟨-, -, -, -, -, hr9, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  exact ⟨(hA.fixed.regs .r9).trans (ofNat_of_toNat hr9), ofNat_of_toNat rfl, ofNat_of_toNat rfl,
    hP.2.2.2.2.2.2.1, Nat.pow_lt_pow_right (by decide) (by have := hP.2.2.2.1; omega), hP.2.2.2.1, hN⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
