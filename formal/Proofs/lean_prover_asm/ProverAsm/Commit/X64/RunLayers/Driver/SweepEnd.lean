module

public import ProverAsm.Commit.X64.RunLayers.Driver.StepOct

/-!
# `run_layers`' driver: a sweep's end

`swept_all`: every block of a sweep swept, without live rows, the model's call is the model's loop from the
next sweep's layer on the buffer. From there `end_next` goes on to the layers' head and `end_ret` returns.
`swP_keep`: a sweep's facts through a leaf that writes nothing. `c254_step`: after the radix-8 closure's call,
on to the next block, the next head or the return.
-/

namespace ProverAsm.Commit.X64.RunLayers.Driver

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers

set_option Elab.async false

@[expose] public section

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

/-- **Every block swept**, without live rows: the model's call is the loop from the next sweep's layer on the
buffer. -/
theorem swept_all (h : RunLayersPre S a m0) {r : Nat} {done : (Nat → BitVec 64) → Nat → Bool}
    {g : Nat → BitVec 64} {d : MachineData} (hP : SwP r done S a m0 g d)
    (hall : ∀ x < 2 ^ ((g 20).toNat - a.outer), done g x = true) (hnl : a.live = none) :
    ∃ f, a.N - ((g 20).toNat + r) ≤ f ∧ ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
      target a q l = runLayersLoop (AdditiveNtt.standard a.N) a.N a.outer a.sub (liveM a) f ((g 20).toNat + r)
        (bufAt d.dmem a.bufPtr a.numNtts) (bufAt d.dmem a.bufPtr a.numNtts) q l := by
  obtain ⟨-, -, hfL, hLN, -, -, -, -, -, -, Inp, Old, f, hf, htgt, -, hblk⟩ := hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ho, -, -, -⟩ := pre_main h
  have hlm : liveM a = none := by unfold liveM; rw [hnl]; rfl
  refine ⟨f, hf, fun q hq l hl => ?_⟩
  rw [htgt q hq l hl, hlm, liveMask_none]
  refine runLayersLoop_congr a.N a.N a.outer a.sub le_rfl none a.numNtts f _ _ _ _ _ (by omega)
    (fun q' hq' j hj => ?_) q hq l hl
  have hd : done g (q' / 2 ^ (a.N - (g 20).toNat)) = true := by
    refine hall _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr ?_)
    rwa [← Nat.pow_add, show (g 20).toNat - a.outer + (a.N - (g 20).toNat) = a.N - a.outer by omega]
  have e := hblk q' hq' j hj
  rw [hd] at e
  simp only [↓reduceIte] at e
  exact ⟨e.symm, e.symm⟩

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
      target a q l = runLayersLoop (AdditiveNtt.standard a.N) a.N a.outer a.sub (liveM a) f ((g 20).toNat + r)
        (bufAt st.data.dmem a.bufPtr a.numNtts) (bufAt st.data.dmem a.bufPtr a.numNtts) q l) :
    ∃ g', At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g' st' := by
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
      fun q hq l hl => ?_⟩⟩
  rw [hT q hq l hl, e20n]
  unfold inBuf
  rw [e21]
  simp only [↓reduceIte]
  refine runLayersLoop_congr a.N a.N a.outer a.sub le_rfl (liveM a) a.numNtts _ _ _ _ _ _ (by omega)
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
      target a q l = runLayersLoop (AdditiveNtt.standard a.N) a.N a.outer a.sub (liveM a) f L
        (bufAt st.data.dmem a.bufPtr a.numNtts) (bufAt st.data.dmem a.bufPtr a.numNtts) q l) : Fin S a m0 st' :=
  ret_fin h hS hA (R8_of hArs hA.fixed.base_eq hG) hb0 hm hpc hok fun q hq l hl => by
    rw [hT q hq l hl, runLayersLoop_stop _ _ _ _ _ hge]

/-- Where a call's return goes in every block's loop. -/
def AfterRet (k S : Nat) (a : RunLayersArgs) (m0 : MachineData) (B : Cut2) (r : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 224 (Out S a m0) NoH c44 (Inv44 S a m0) g st) ∨
    (∃ g, At2 k m0 224 (Out S a m0) NoH B (AllP r S a m0) g st)

/-- **From `c254`**: the next block, the next head or the return. -/
theorem c254_step (hp : Placed code k) (h : RunLayersPre S a m0) (hS : 224 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 224 (Out S a m0) NoH c254 (RetP 3 S a m0) g st) :
    Eventually (step1 Host.exe) (AfterRet k S a m0 c250 3) st := by
  obtain ⟨hP, hj0, hjn, hnl⟩ := hA.p
  have hb0 := hP.1
  have hG := hP.2.1
  have hLN := hP.2.2.2.1
  have hfL := hP.2.2.1
  have g22 := hP.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, -, hr9, -, -, -, -, ho, -, hN, -⟩ := pre_main h
  let E := c254.envAt k g st.data
  have v9 : E.vars 9 = BitVec.ofNat 64 a.N := (hA.fixed.regs .r9).trans (ofNat_of_toNat hr9)
  have v20 : E.vars 20 = BitVec.ofNat 64 (g 20).toNat := ofNat_of_toNat rfl
  have v26 : E.vars 26 = BitVec.ofNat 64 (g 26).toNat := ofNat_of_toNat rfl
  have hnb : 2 ^ ((g 20).toNat - a.outer) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hne : ∀ b, (SBool.not (SBool.cmp .eq .W64 (.var 22) (.var 26))).eval E = b →
      decide (2 ^ ((g 20).toNat - a.outer) = (g 26).toNat) = !b := fun b hb =>
    cond_ne g22 v26 hnb (g 26).isLt hb
  have hall : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer) →
      ∃ f, a.N - ((g 20).toNat + 3) ≤ f ∧ ∀ q < 2 ^ (a.N - a.outer), ∀ l < a.numNtts,
        target a q l = runLayersLoop (AdditiveNtt.standard a.N) a.N a.outer a.sub (liveM a) f ((g 20).toNat + 3)
          (bufAt st.data.dmem a.bufPtr a.numNtts) (bufAt st.data.dmem a.bufPtr a.numNtts) q l := fun he =>
    swept_all h hP (fun x hx => by unfold doneA; rw [he]; simpa using hx) hnl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) w254 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next block
    have hj1 : (g 26).toNat ≠ 2 ^ ((g 20).toNat - a.outer) := fun he => by
      have := hne _ hc.1; simp [he] at this
    have hw := writes_of_edgeOkF e254a
    have hb := base_step (lim := []) hb0 rfl rfl hA.wf hm hw fun x hx => (not_inLim_nil hx).elim
    have hs := hm.sameOutside_within hA.wf hw
    refine .done _ (.inr (.inr ⟨_, hA.nextF (B := c250) hm hpc (k0 := 20) (σ := []) (p := 3) (lim := []) e254a
      (fresh2_none (by decide)) (argAl_ok (R8_of rfl hA.fixed.base_eq hG)) (fun q hq => by cases hq)
      (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) v254a hx)) fun hx => hx.elim)
      ⟨swP_keep hP hb fun x => hs x not_inLim_nil, by
        show (g 26).toNat < 2 ^ ((g 20).toNat - a.outer); omega, hnl⟩⟩))
  · -- the return
    have he : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer) := by
      have := hne _ hc.2.1
      simp only [Bool.not_false, decide_eq_true_eq] at this
      exact this.symm
    have hge := of_decide_eq_true (cond_next v20 v9 (r := 3) (by omega) (by omega) hc.1)
    obtain ⟨f, -, hT⟩ := hall he
    exact .done _ (.inl (end_ret h hS hA rfl hG hb0 hm hpc x254 hge hT))
  · -- the next head
    have he : (g 26).toNat = 2 ^ ((g 20).toNat - a.outer) := by
      have := hne _ hc.2.1
      simp only [Bool.not_false, decide_eq_true_eq] at this
      exact this.symm
    have hlt := of_decide_eq_false (cond_next v20 v9 (r := 3) (by omega) (by omega) hc.1)
    obtain ⟨f, hf, hT⟩ := hall he
    exact .done _ (.inr (.inl (end_next h hS hA rfl hG hb0 hm hpc e254b v254b hfL (by omega) hf hT)))

end

end

end ProverAsm.Commit.X64.RunLayers.Driver
