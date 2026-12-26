module

public import ProverAsm.Transcript.X64Tier.SampleVec.Post

/-!
# `sample_vec` before its loop

The facts at the cuts before the loop (`PE`, `PP`, `PM`, `PS`), the regions of the cuts, and the
edges: `edgeE` (the length check; `capacity_overflow` dead below `CallPre`'s `n < 2^58`),
`edgeP` (`n = 0`: the return; `malloc(24 n)` otherwise), `edgeM` (a null block: `handle_error`,
an allocation failure), and the entry (`at_entry`).
-/

namespace ProverAsm.Transcript.X64Tier.SampleVec

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Transcript.ProverStateSampleVec
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- No heap before the loop. -/
def NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- At the entry: the label, the direction flag, memory as at the entry outside the frame. -/
def PE [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ d.df = false ∧ SameOutside m0.dmem d.dmem (Frame m0)

/-- Past the length check: also `n` below `isize::MAX / 24`. -/
def PP [Kraken.Labels] (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ d.df = false ∧ nOf m0 < 384307168202282326 ∧ SameOutside m0.dmem d.dmem (Frame m0)

/-- After `malloc`: the block, ghost 21; the transcript's state as at the entry. -/
def PM [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt Sm N σ m0 (g 21) d ∧ FsAt d.dmem (reg m0 .rsi) sp

/-- Past `malloc`'s check: the block nonzero. -/
def PS [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Labs g ∧ Mal rt Sm N σ m0 (g 21) d ∧ g 21 ≠ 0 ∧ FsAt d.dmem (reg m0 .rsi) sp

end

public section

theorem edgeOkF_writes {k0 : Nat} {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOkF k0 σ A B p S lim = true) :
    writesWithin S lim = true := by
  simp only [edgeOkF, Bool.and_eq_true] at h
  exact h.1.1.2

theorem scratchRet_mono {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m S p := by
  unfold scratchRet InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

/-- **The runtime's precondition for a smaller stack.** -/
theorem RtPre.mono [Kraken.Labels] {rt : Runtime} {S S' : Nat} {σ : RtState} {m : MachineData}
    (h : RtPre rt S σ m) (hle : S' ≤ S) : RtPre rt S' σ m :=
  ⟨ProverX64V3Clmul.Runtime.StackOk.mono h.1 hle, h.2.1, h.2.2.1,
    fun p hp ↦ h.2.2.2.1 p (scratchRet_mono h.1.1 hle hp), h.2.2.2.2.1,
    fun l hl i hi hp ↦ h.2.2.2.2.2 l hl i hi (scratchRet_mono h.1.1 hle hp)⟩

theorem regions_base [Kraken.Labels] {c : Cut} (hrs : c.rs = baseRs) {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 120), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 240),
      (g 18, 8)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

theorem regions_loop [Kraken.Labels] {c : Cut} (hrs : c.rs = baseRs ++ [(30, 24)]) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} :
    (c.env g d ret).regions = [(g 17, 120), (g Reg64.rdi.idx, 24), (g Reg64.rsi.idx, 240),
      (g 18, 8), (g 30, 24)] := by
  simp [Cut.env, Env.ofMachine, Cut.regions, hrs, baseRs]

/-- `24 n`, as the code computes it, for `n` below `isize::MAX / 24`. -/
theorem eval_n24 [Kraken.Labels] {env : Env} (h : (env.vars 3).toNat < 384307168202282326) :
    n24S.eval env = BitVec.ofNat 64 (24 * (env.vars 3).toNat) := by
  simp only [n24S, nS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  show _ = 24 * (env.vars 3).toNat % 2 ^ 64
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [h64, show Reg64.rdx.idx = 3 from rfl]
  have := h
  omega

theorem n24_mod {n : Nat} (h : n < 384307168202282326) : 24 * n % 18446744073709551616 = 24 * n :=
  Nat.mod_eq_of_lt (by omega)

/-- Ranges that do not wrap are apart when no byte of the second lies in the first. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (ha : NoWrap a n) (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  have := b.isLt
  unfold NoWrap at ha
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  · apply h (a.toNat - b.toNat) (by omega)
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply h 0 hn'
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega

section
variable [Kraken.Labels] {rt : Runtime} {N : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- The frame's base as a number. -/
theorem frame_toNat (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) :
    (rspOf m0 - BitVec.ofNat 64 frameSize).toNat = (rspOf m0).toNat - frameSize := by
  have := (Pre.nums h).hN
  have := (rspOf m0).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [frameSize] at *
  omega

/-- A byte at `a + i`, `i < n`, of a range numerically apart from the stack is not on the
callees' stack. -/
theorem not_below (h : CallPre rt N σ sp pf os ph m0) {a : BitVec 64} {n : Nat}
    (hap : a.toNat + n ≤ (rspOf m0).toNat - N ∨ (rspOf m0).toNat + 8 ≤ a.toNat)
    (hnw : a.toNat + n ≤ 2 ^ 64) {i : Nat} (hi : i < n) :
    ¬ Below N m0 (a + BitVec.ofNat 64 i) := by
  have hnums := Pre.nums h
  have hs := Pre.stack_toNat h
  have := hnums.hN
  have := hnums.r8
  unfold Below
  rw [inRange_iff (by rw [hs]; have := hnums.r8; omega), hs, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The transcript's state is off the frame. -/
theorem ps_not_frame (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) {i : Nat}
    (hi : i < stateSize) : ¬ Frame m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hnums := Pre.nums h
  have hf := frame_toNat h hN
  have := hnums.hN
  have := hnums.r8
  have := hnums.ps
  have := hnums.psNw
  unfold Frame
  simp only [frameSize, stateSize] at *
  rw [inRange_iff (by rw [hf]; omega), hf, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The regions of the cuts before the loop are no outer memory.** -/
theorem base_out (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) {c : Cut}
    (hrs : c.rs = baseRs) {g : Nat → BitVec 64} (hlab : Labs g)
    (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0)
    (hdi : g Reg64.rdi.idx = reg m0 .rdi) (hsi : g Reg64.rsi.idx = reg m0 .rsi) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) →
      ∀ i < n, ¬ Out N σ m0 (b + BitVec.ofNat 64 i) := by
  have hnums := Pre.nums h
  have hf := frame_toNat h hN
  have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by rw [← h17, BitVec.add_sub_cancel]
  rw [hfb] at hf
  intro r b n hb i hi
  rw [Cut.regions_get, hrs] at hb
  have hs := Pre.stack_toNat h
  match r, hb with
  | 0, hb =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have := hnums.hN
    have := hnums.r8
    simp only [frameSize] at hf hN
    have hp : (g 17 + BitVec.ofNat 64 i).toNat = (g 17).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    rintro (h' | h')
    · refine (Pre.rtPre h).2.2.2.1 _ ?_ h'
      unfold scratchRet
      rw [inRange_iff (by rw [hs]; omega), hs, hp]
      omega
    · unfold Below at h'
      rw [inRange_iff (by rw [hs]; omega), hs, hp] at h'
      simp only [frameSize] at h'
      omega
  | 1, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hdi]
    rintro (h' | h')
    · exact Pre.own_out h (ProverAsm.Commit.X64.inRange_add _ hi) h'
    · exact not_below h hnums.out hnums.outNw hi h'
  | 2, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hsi]
    rintro (h' | h')
    · exact Pre.own_ps h (ProverAsm.Commit.X64.inRange_add _ (by simp only [psSize]; omega)) h'
    · exact not_below h (n := 240) (by have := hnums.ps; omega) (by have := hnums.psNw; omega) hi h'
  | 3, hb =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hlab]
    have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
    rintro (h' | h')
    · exact ((Pre.rtPre h).2.2.2.2.1.1 "malloc" hm).2.2 i hi h'
    · refine (Pre.rtPre h).2.2.2.2.2 "malloc" hm i hi ?_
      unfold scratchRet
      unfold Below at h'
      have := hnums.hN
      have := hnums.r8
      rw [inRange_iff (by rw [hs]; omega)] at h' ⊢
      rw [hs] at h' ⊢
      omega
  | _ + 4, hb => simp [baseRs] at hb

end

/-- A write in `lim0`'s range: in the frame. -/
theorem lim0_frame {m0 : MachineData} {env : Env} {g : Nat → BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (g 17, n)) (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0)
    {a : BitVec 64} (h : InLim env lim0 a) : Frame m0 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [lim0, List.mem_singleton] at hp
  subst hp
  rw [h0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by
    rw [← h17, BitVec.add_sub_cancel]
  unfold Frame InRange
  rw [hfb, BitVec.toNat_sub]
  have := a.isLt
  have := (g 17).isLt
  simp only [frameSize, Nat.add_zero] at h1 h2 ⊢
  omega

/-- A write in `limO`'s ranges: in the frame or at `out`. -/
theorem limO_frame {m0 : MachineData} {env : Env} {g : Nat → BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (g 17, n)) (h1 : env.regions[1]? = some (reg m0 .rdi, 24))
    (h17 : g 17 + BitVec.ofNat 64 frameSize = rspOf m0)
    {a : BitVec 64} (h : InLim env limO a) : Frame m0 a ∨ InRange (reg m0 .rdi) 24 a := by
  obtain ⟨p, hp, b, sz, hb, ha1, ha2⟩ := h
  simp only [limO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact .inl (lim0_frame h0 h17 ⟨_, List.mem_singleton_self _, b, sz, hb, ha1, ha2⟩)
  · rw [h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    refine .inr ?_
    unfold InRange
    rw [BitVec.toNat_sub]
    have := a.isLt
    simp only [Nat.add_zero] at ha1 ha2
    omega

section
variable [Host] {k : Nat} {rt : Runtime} {Sm N : Nat} {σ : RtState} {sp : Sponge}
  {pf : List UInt8} {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

theorem edgeE (h : CallPre rt N σ sp pf os ph m0) (hp : Placed code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 frameSize (Out N σ m0) NoH entryC (PE m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (Out N σ m0) NoH pC (PP m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hdf, hso0⟩ := hA.p
  have hvars : (entryC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hc1 : (SBool.cmp .ult .W64 (.var 3) (.lit 384307168202282326)).eval
        (entryC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, BitVec.ult] at hc1
    have hreg : (entryC.envAt k g st.data).regions = _ := regions_base (c := entryC.toCut) rfl
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wEntry.1)
    refine .done _ ⟨gOf [] (entryC.envAt k g st.data), ?_⟩
    refine hA.nextF (H' := NoH) (P' := PP m0) (B := pC) hm hpc ok_wEntry.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wEntry.2 (h.elim id False.elim)))
      ⟨hlab, by rw [hm.df]; exact hdf, ?_, hso0.trans hso |>.mono fun a h ↦ h.elim id
        (lim0_frame (by rw [hreg]; rfl) hA.fixed.base)⟩
    unfold nOf
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm]
    simpa using hc1
  · -- `capacity_overflow`: dead, as `n < 2^58 < 384307168202282326`.
    exfalso
    have hc1 : (SBool.cmp .ult .W64 (.var 3) (.lit 384307168202282326)).eval
        (entryC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, BitVec.ult] at hc1
    have hlt : ¬ (g 3).toNat < 384307168202282326 := by simpa using hc1
    have hn := Pre.nLt h
    unfold nOf at hn
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm] at hn
    exact hlt (Nat.lt_trans hn (by decide))

/-- The return: `sample_vec`'s postcondition. -/
@[expose] def Done (rt : Runtime) (N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8)
    (os : List (List UInt8)) (ph : PsHeap) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CallPost rt N σ sp pf os ph m0 st.data

/-- **Past the length check**: `n = 0` returns the empty `Vec`; otherwise `malloc(24 n)`. -/
theorem edgeP (h : CallPre rt N σ sp pf os ph m0) (hSm : Sm + frameSize ≤ N)
    (hp : Placed code k) (hmal : MallocSpec rt Sm) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) NoH pC (PP m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done rt N σ sp pf os ph m0 st' ∨
      ∃ g', At2 k m0 frameSize (Out N σ m0) NoH mC (PM rt Sm N σ sp m0) g' st' (rtRel σ.own)) st := by
  have hN : frameSize ≤ N := by omega
  obtain ⟨hlab, hdf, hnb, hso0⟩ := hA.p
  have hvars : (pC.envAt k g st.data).vars = g := rfl
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hreg : (pC.envAt k g st.data).regions = _ := regions_base (c := pC.toCut) rfl
  have hn24 : n24S.eval (pC.envAt k g st.data) = BitVec.ofNat 64 (24 * nOf m0) := by
    rw [eval_n24 (by rw [hvars, h3]; exact hnb), hvars, h3]
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  refine At2.walk hp hA wP ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `n = 0`: the dangling buffer, the return.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (pC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc1
    have hn0 : reg m0 .rdx = 0#64 := by rw [← h3, hc1]
    obtain ⟨h1, h2, h3', -⟩ := hA.exit hm hpc (lim := limO) ok_wP_ret.1
    have hw : writesWithin wP.S0 limO = true := by
      have := ok_wP_ret.1
      simp only [exitOk, Bool.and_eq_true] at this
      exact this.2
    have hso := hm.sameOutside_within hA.wf hw
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hb1 : (pC.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by
      rw [hreg, hdi]; rfl
    have hw0 := bytes_byteOf (hm.bytesAt_write (n := 8) hb1 (o := 0) (by omega) ok_wP_ret.2.1)
    have hw8 := bytes_byteOf (hm.bytesAt_write (n := 8) hb1 (o := 8) (by omega) ok_wP_ret.2.2.1)
    have hw16 := bytes_byteOf (hm.bytesAt_write (n := 8) hb1 (o := 16) (by omega) ok_wP_ret.2.2.2)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hw0
    have e16 : nS.eval (pC.envAt k g st.data) = BitVec.ofNat 64 0 := by
      show g 3 = _
      rw [h3, hn0]
    rw [e16] at hw16
    refine .done _ (.inl ⟨h1, h2, post_zero h hN hn0 (rtPost_saved h3' fun _ h => h) (by rw [hm.df]; exact hdf)
      (hso0.trans hso |>.mono fun a h ↦ h.elim .inl
        (limO_frame (by rw [hreg]; rfl) hb1 hA.fixed.base)) hw0 hw8 hw16⟩)
  · -- `n ≠ 0` and `24 n = 0`: no such `n` below `isize::MAX / 24`.
    exfalso
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).eval
        (pC.envAt k g st.data) = false := hc.1
    have hc2 : (SBool.cmp .eq .W64 (.bin .and .W64 n24S n24S) (.lit 0)).eval
        (pC.envAt k g st.data) = true := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hn24, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at hc2
    have hne : nOf m0 ≠ 0 := fun h ↦ hc1 (by
      rw [h3]; exact BitVec.eq_of_toNat_eq (by unfold nOf at h; rw [h]; rfl))
    have := congrArg BitVec.toNat hc2
    rw [BitVec.toNat_ofNat, h64, n24_mod hnb, BitVec.toNat_zero] at this
    exact hne ((Nat.mul_eq_zero.mp this).resolve_left (by decide))
  · -- `n ≠ 0`: `malloc(24 n)` through its GOT slot.
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 n24S n24S) (.lit 0)).eval
        (pC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hn24, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc1
    have hn0 : 0 < nOf m0 := Nat.pos_of_ne_zero fun h ↦ hc1 (by rw [h])
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
    have hfb : rspOf m0 - BitVec.ofNat 64 frameSize = g 17 := by
      rw [← hA.fixed.base]; exact BitVec.add_sub_cancel _ _
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 (24 * nOf m0) := by
      show st'.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ ok_wP_malloc.2.2.2.1, hn24]
    have h24 : (reg st'.data .rdi).toNat = 24 * nOf m0 := by
      rw [hrdi, BitVec.toNat_ofNat, h64, n24_mod hnb]
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 frameSize := by
      rw [show rspOf st'.data = _ from hm.regs .rsp _ ok_wP_malloc.2.2.2.2, hfb]
      show (pC.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [show (pC.envAt k g st.data).base 0 = g 17 by simp [Env.base, hreg]]
      exact BitVec.add_zero _
    have hk1 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem :=
      hA.kept.trans (hm.kept_ro hA.wf)
    have hso1 : SameOutside m0.dmem st'.data.dmem (Frame m0) :=
      hso0.trans (hm.sameOutside_within hA.wf ok_wP_malloc.2.1) |>.mono fun a h ↦ h.elim id
        (lim0_frame (by rw [hreg]; rfl) hA.fixed.base)
    have hrt : RtPre rt ((N - frameSize) + frameSize) σ m0 := by
      rw [Nat.sub_add_cancel hN]; exact Pre.rtPre h
    have hPc : RtPre rt Sm σ st'.data ∧ 0 < (reg st'.data .rdi).toNat ∧ st'.data.df = false :=
      ⟨RtPre.mono (ProverX64V3Clmul.Runtime.RtPre.of_push_rt (j := frameSize) hrt hrsp hk1 hso1)
        (by omega), by rw [h24]; omega, by rw [hm.df]; exact hdf⟩
    have hsc : ∀ a, scratch st'.data Sm a → Out N σ m0 a := fun a h' ↦
      .inr (scratch_below hrsp hSm (Pre.nums h).hN h')
    refine Eventually.mono (At2.call hA hm hpc (hmal σ) hPc rfl (σ := []) (res := [(.rax, 21)])
      (resM := []) (p := 4) (lim := lim0) (clim := []) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st'.data Sm a ∨ False ∨ (st'.data.dmem.get? a).isNone)
      ok_wP_malloc.1 fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ .inr ⟨_, h⟩
    rw [h24] at hal
    obtain ⟨⟨hsv, -, -, hso2, -⟩, -⟩ := id hal
    have hfs1 : FsAt st'.data.dmem (reg m0 .rsi) sp :=
      FsAt.keep (Pre.ps h).1 hso1 fun i hi ↦ ps_not_frame h hN hi
    have hfs2 : FsAt st2.data.dmem (reg m0 .rsi) sp := by
      refine FsAt.keep hfs1 hso2 fun i hi hx ↦ ?_
      have hnums := Pre.nums h
      rcases hx with hx | hx | hx | hx
      · exact Pre.own_ps h (ProverAsm.Commit.X64.inRange_add _ (by simp only [stateSize, psSize] at hi ⊢; omega)) hx
      · exact not_below h (n := stateSize) (by have := hnums.ps; simp only [stateSize]; omega)
          (by have := hnums.psNw; simp only [stateSize]; omega) hi (scratch_below hrsp hSm hnums.hN hx)
      · exact hx
      · have := FsAt.mapped hfs1 i hi
        rw [Option.isNone_iff_eq_none] at hx
        rw [hx] at this
        exact absurd this (by decide)
    have hg : ∀ j, j ≠ 21 → gC [] [(.rax, 21)] [] (pC.envAt k g st.data) st2.data j = g j :=
      fun j hj ↦ by simp [gC, beq_false_of_ne (Ne.symm hj), sv, Sym.eval, hvars]
    have hg21 : gC [] [(.rax, 21)] [] (pC.envAt k g st.data) st2.data 21 = reg st2.data .rax := by
      simp [gC]
    refine ⟨⟨hso2.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hb i hi hx ↦ ?_, hal.1.keep.map_rt (f := fun R a ↦
        (σ.own a ∨ scratch st'.data Sm a ∨ False ∨ (st'.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun _ h ↦ ⟨.inl h, .inl h⟩,
        hsv.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        ok_wP_malloc.2.2.1 (h.elim id False.elim)),
      (hg 18 (by decide)).trans hlab,
      by rw [hg21]; exact ⟨hn0, hnb, st'.data, st2.data, σ', hrdi, hrsp, hso1, hk1, hal,
        Kept.refl _, SameOutside.refl _ _, hdf2⟩, hfs2⟩
    · rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (hsc a h)
      · exact h.elim
      · by_cases ho : σ.own a
        · exact .inl (.inl ho)
        · refine .inr ?_
          unfold Unm
          cases hq : m0.dmem.get? a with
          | none => rfl
          | some _ =>
            have := hk1.getRt ho (by rw [hq]; rfl)
            rw [Option.isNone_iff_eq_none] at h
            rw [h] at this
            exact absurd this (by decide)
    · have hno := base_out h hN (c := pC.toCut) rfl hlab hA.fixed.base hdi hsi r b n hb i hi
      rcases hx with hx | hx | hx | hx
      · exact hno (.inl hx)
      · exact hno (hsc _ hx)
      · exact hx
      · have := hm.kept_ro hA.wf _ (hA.wf.mapped r b n hb i hi)
        rw [Option.isNone_iff_eq_none] at hx
        rw [hx] at this
        exact absurd this (by decide)

/-- **After `malloc`**: a null block is `handle_error`, an allocation failure; else the loop's
setup. -/
theorem edgeM (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out N σ m0) NoH mC (PM rt Sm N σ sp m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ProverAsm.Statement.AtAllocFailure st' ∨
      ∃ g', At2 k m0 frameSize (Out N σ m0) NoH sC (PS rt Sm N σ sp m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hmal, hfs⟩ := hA.p
  have hvars : (mC.envAt k g st.data).vars = g := rfl
  refine At2.walk hp hA wM ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ ↦ .done _ (.inl ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], hpc.1⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · have hc2 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 21) (.var 21)) (.lit 0)).eval
        (mC.envAt k g st.data) = false := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, beq_eq_false_iff_ne] at hc2
    have hreg : (mC.envAt k g st.data).regions = _ := regions_base (c := mC.toCut) rfl
    have hso := hm.sameOutside_within hA.wf (edgeOkF_writes ok_wM.1)
    have hk := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨gOf [] (mC.envAt k g st.data), ?_⟩)
    refine hA.nextF (H' := NoH) (P' := PS rt Sm N σ sp m0) (B := sC) hm hpc ok_wM.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wM.2 (h.elim id False.elim)))
      ⟨hlab, hmal.step hk hm.df hso fun a h ↦ .inl (lim0_frame (by rw [hreg]; rfl) hA.fixed.base h),
        hc2, FsAt.keep hfs hso fun i hi hx ↦
          ps_not_frame h hN hi (lim0_frame (by rw [hreg]; rfl) hA.fixed.base hx)⟩
  · exfalso
    have hc1 : ((SBool.cmp .eq .W64 (.bin .and .W64 (.var 3) (.var 3)) (.lit 0)).not).eval
        (mC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64,
      BitVec.and_self, Bool.not_eq_false', beq_iff_eq] at hc1
    have := hmal.1
    unfold nOf at this
    rw [show reg m0 .rdx = g 3 from (hA.fixed.regs .rdx).symm, hc1] at this
    exact absurd this (by decide)

omit [Host] in
/-- Byte `i` of a little-endian word `v` of `n` bytes is digit `i` of `v`. -/
theorem get?_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) {i : Nat}
    (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ i)) := by
  induction n generalizing a v i with
  | zero => omega
  | succ n ih =>
    obtain ⟨hmap, hv⟩ := h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hmap 0 (by omega))
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hb
    have hw : wordOf d a (n + 1) = b.toNat + 256 * wordOf d (a + 1#64) n := by
      unfold wordOf
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map,
        ← List.sum_map_mul_left]
      simp only [BitVec.add_zero, hb, Option.getD_some, pow_zero, mul_one]
      congr 2
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 j, pow_succ]
      ring
    have hmap' : Mapped d (a + 1#64) n := fun j hj ↦ by
      have := hmap (j + 1) (by omega)
      rwa [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc] at this
    cases i with
    | zero =>
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb, ← hv, hw, pow_zero,
        Nat.div_one]
      congr 1
      apply UInt8.toNat.inj
      simp
    | succ i =>
      have := ih ⟨hmap', rfl⟩ (i := i) (by omega)
      rw [show a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm], this, ← hv, hw, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 3
      have := b.toNat_lt
      omega

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize labs

theorem g0_low {j : Nat} (hj : j < 18) : g0 m0 j = fixedG m0 frameSize j := entryG_low hj

theorem g0_labs : Labs (g0 m0) := by
  show entryG _ _ _ _ = _
  unfold entryG
  rw [dite_eq_left ⟨by decide, by decide⟩]
  rfl

/-- **The entry**: the caller's state at `sample_vec`'s address is at the entry cut. -/
theorem at_entry (h : CallPre rt N σ sp pf os ph m0) (hN : frameSize ≤ N) :
    At2 k m0 frameSize (Out N σ m0) NoH entryC (PE m0) (g0 m0) ⟨m0, Host.addrOf k⟩ (rtRel σ.own) := by
  have hlab : Labs (g0 m0) := g0_labs
  have hnums := Pre.nums h
  obtain ⟨F, hF⟩ : ∃ F, F = rspOf m0 - BitVec.ofNat 64 frameSize := ⟨_, rfl⟩
  have hfb : g0 m0 17 = F := by rw [g0_low (by decide), hF]; rfl
  have h17 : g0 m0 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by
    rw [hfb, hF]; exact BitVec.sub_add_cancel _ _
  have hdi : g0 m0 Reg64.rdi.idx = reg m0 .rdi :=
    (g0_low (by decide)).trans (fixedG_reg m0 frameSize .rdi)
  have hsi : g0 m0 Reg64.rsi.idx = reg m0 .rsi :=
    (g0_low (by decide)).trans (fixedG_reg m0 frameSize .rsi)
  have hreg : (entryC.envAt k (g0 m0) m0).regions = [(F, 120), (reg m0 .rdi, 24),
      (reg m0 .rsi, 240), (gotAddr "malloc", 8)] := by
    rw [show (entryC.envAt k (g0 m0) m0).regions = _ from regions_base (c := entryC.toCut) rfl,
      hfb, hdi, hsi, hlab]
  have hFN : F.toNat = (rspOf m0).toNat - frameSize := by rw [hF]; exact frame_toNat h hN
  have hs := Pre.stack_toNat h
  have hr8 := hnums.r8
  have hNr := hnums.hN
  have hFnw : NoWrap F 120 := by unfold NoWrap; simp only [frameSize] at hFN hN; omega
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := (Pre.rtPre h).2.2.2.2.1.1 "malloc" hm
  have hgo := (Pre.rtPre h).2.2.2.2.2
  have hfg : Apart F 120 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) hFnw fun i hi hin ↦
      hgo "malloc" hm i hi (by
        unfold scratchRet
        rw [inRange_iff hFnw] at hin
        rw [inRange_iff (by rw [hs]; omega), hs]
        simp only [frameSize] at hFN hN
        omega)
  have hog : Apart (reg m0 .rdi) 24 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) (by unfold NoWrap; exact hnums.outNw)
      (Pre.gotOut h "malloc" hm)
  have hpg : Apart (reg m0 .rsi) 240 (gotAddr "malloc") 8 :=
    apart_of_notIn (by decide) (by decide) (by unfold NoWrap; have := hnums.psNw; omega)
      fun i hi hin ↦ Pre.gotPs h "malloc" hm i hi (InRange.mono hin (by decide))
  have hb3 : (entryC.envAt k (g0 m0) m0).base 3 = gotAddr "malloc" := by simp [Env.base, hreg]
  refine At2.toRel (At2.entry2 (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h1 h2 ↦ ?_) (fun w hw i hi ↦ ?_)
    (base_out h hN (c := entryC.toCut) rfl hlab h17 hdi hsi) ⟨hlab, Pre.df h, SameOutside.refl _ _⟩)
  · show AllOf _ (entryC.envAt k (g0 m0) m0).regions
    rw [hreg]
    refine ⟨⟨by rw [hF]; exact (ProverX64V3Clmul.Runtime.StackOk.mono (Pre.stackOk h) hN).2.2,
        hFnw⟩, ⟨Pre.outMap h, by unfold NoWrap; exact hnums.outNw⟩,
      ⟨FsAt.mapped (Pre.ps h).1, by unfold NoWrap; have := hnums.psNw; dsimp only; omega⟩,
      ⟨hgs.1.1, hgs.2.1⟩, trivial⟩
  · change (entryC.envAt k (g0 m0) m0).regions[r]? = some (b, n) at h1
    change (entryC.envAt k (g0 m0) m0).regions[r']? = some (b', n') at h2
    rw [hreg] at h1 h2
    have hro' : r ∉ [3] := hro
    have hF0 : F.toNat + 120 = (rspOf m0).toNat + 8 := by simp only [frameSize] at hFN hN; omega
    have hFN' : F.toNat + 112 = (rspOf m0).toNat := by simp only [frameSize] at hFN hN; omega
    have a01 : Apart F 120 (reg m0 .rdi) 24 := by
      unfold Apart; have := hnums.out; omega
    have a02 : Apart F 120 (reg m0 .rsi) 240 := by
      unfold Apart; have := hnums.ps; omega
    have a12 : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 240 := by
      unfold Apart; have := hnums.outPs; omega
    have hr : r < 3 := by
      have : r < 4 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h1
        cases h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
      omega
    have hr' : r' < 4 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp; omega)] at h2
      cases h2
    interval_cases r <;> interval_cases r' <;>
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at h1 h2 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first
      | exact absurd rfl hne
      | exact a01
      | exact a02
      | exact a12
      | exact hfg
      | exact hog
      | exact hpg
      | exact ProverAsm.Commit.X64.Apart.symm a01
      | exact ProverAsm.Commit.X64.Apart.symm a02
      | exact ProverAsm.Commit.X64.Apart.symm a12
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
    subst hw
    simp only at hi
    show m0.dmem.get? ((entryC.envAt k (g0 m0) m0).base 3 + BitVec.ofNat 64 (0 + i)) =
      some (byteOf (Kraken.Labels.label! "malloc").toBitVec i)
    rw [hb3, Nat.zero_add, get?_of_wordAt hgs.1 hi, byteOf, Nat.pow_mul]

end

end

end ProverAsm.Transcript.X64Tier.SampleVec
