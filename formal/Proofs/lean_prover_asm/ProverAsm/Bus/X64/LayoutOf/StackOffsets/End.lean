module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Body
import Elf.X64.Sym.Cfg.RtPost

/-!
# `stack_offsets`: the fold's end

`e_step`: the total's `log2_ceil` (`total.saturating_sub(1)`'s bit length, by `bsr`: `logOf_val`),
then `free` of the order's buffer, to `x` with the model's offsets and log-size.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts e.i e.S

/-- `total.saturating_sub(1)`, the total in ghost 34. -/
def satS : Sym := .ite (SBool.cmp .ult .W64 (.var 34) (.lit 1)).not (.bin .sub .W64 (.var 34) (.lit 1))
  (.lit 0)

/-- Its bit length: `bsr`, `127` for `0`, then `xor -64` and `+ 65`. -/
def logS : Sym :=
  .bin .add .W64 (.lit 65) (.bin .xor .W64
    (.ite (SBool.cmp .eq .W64 satS (.lit 0)) (.lit 127) (.un .bsr .W64 satS))
    (.lit 18446744073709551552))

/-- The edge from `e` to `x`, across `free`: the log-size. -/
def σEX : List (Nat × Sym) := [(37, logS)]

/-- `logS`'s value from the total `t`. -/
def logOf (t : BitVec 64) : BitVec 64 :=
  let c := if !(CmpOp.apply .ult .W64 t (BitVec.ofNat 64 1)) then BinOp.apply .sub .W64 t (BitVec.ofNat 64 1)
    else BitVec.ofNat 64 0
  BinOp.apply .add .W64 (BitVec.ofNat 64 65) (BinOp.apply .xor .W64
    (if CmpOp.apply .eq .W64 c (BitVec.ofNat 64 0) then BitVec.ofNat 64 127 else UnOp.apply .bsr .W64 c)
    (BitVec.ofNat 64 18446744073709551552))

/-- **`bsr`** of a nonzero word: its `log2`. -/
theorem bsr_log2 {x : BitVec 64} (hx : x ≠ 0#64) : (UnOp.apply .bsr .W64 x).toNat = Nat.log2 x.toNat := by
  have hle : x.clz.toNat ≤ 64 := by
    have := BitVec.clz_le (x := x)
    rw [BitVec.le_def] at this
    simpa using this
  have hne : x.clz.toNat ≠ 64 := fun h =>
    hx (BitVec.clz_eq_iff_eq_zero.mp (BitVec.eq_of_toNat_eq (by simpa using h)))
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
  have hv : (UnOp.apply .bsr .W64 x).toNat = 63 - x.clz.toNat := by
    show ((BitVec.ofNat 64 63 - (x.setWidth 64).clz).setWidth 64).toNat = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  rw [hv, eq_comm, Nat.log2_eq_iff hx0]
  exact ⟨by simpa using h1, by rw [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]; exact h2⟩

/-- `xor -64` then `+ 65` of a bit index: one more. -/
theorem xor_step : ∀ b < 64, (BinOp.apply .add .W64 (BitVec.ofNat 64 65) (BinOp.apply .xor .W64
    (BitVec.ofNat 64 b) (BitVec.ofNat 64 18446744073709551552))).toNat = b + 1 := by
  decide +kernel

/-- `127`'s case: `0`. -/
theorem xor_zero : (BinOp.apply .add .W64 (BitVec.ofNat 64 65) (BinOp.apply .xor .W64
    (BitVec.ofNat 64 127) (BitVec.ofNat 64 18446744073709551552))).toNat = 0 := by
  decide +kernel

/-- **The log-size**: `log2_ceil` of a total from `1` on. -/
theorem logOf_val {t : Nat} (h1 : 1 ≤ t) (h2 : t < 2 ^ 64) :
    (logOf (BitVec.ofNat 64 t)).toNat = LeanVM.log2Ceil t := by
  have hult : CmpOp.apply .ult .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = false := by
    rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; simp; omega
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t - 1) := by
    apply BitVec.eq_of_toNat_eq
    show (BitVec.ofNat 64 t - BitVec.ofNat 64 1).toNat = _
    have hle : BitVec.ofNat 64 1 ≤ BitVec.ofNat 64 t := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
      simp only [Nat.reducePow]
      omega
    rw [BitVec.toNat_sub_of_le hle]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold logOf
  simp only [hult, Bool.not_false, ↓reduceIte, hsub, eq64]
  unfold LeanVM.log2Ceil LeanVM.bitLength
  by_cases h0 : t - 1 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact xor_zero
  · simp only [h0, ↓reduceIte]
    have hne : BitVec.ofNat 64 (t - 1) ≠ 0#64 := fun h => h0 (by
      have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simpa using this)
    have hb : Nat.log2 (t - 1) < 64 := (Nat.log2_lt h0).mpr (by omega)
    have hbv : UnOp.apply .bsr .W64 (BitVec.ofNat 64 (t - 1)) = BitVec.ofNat 64 (Nat.log2 (t - 1)) := by
      apply BitVec.eq_of_toNat_eq
      rw [bsr_log2 hne, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    have hf : (BitVec.ofNat 64 (t - 1) == BitVec.ofNat 64 0) = false := by simpa using hne
    simp only [hf, Bool.false_eq_true, ↓reduceIte, hbv]
    exact xor_step _ hb

/-- The fold's total after a step: at least `1`. -/
theorem foldAt_pos (sizes : List Nat) {j : Nat} (hj : 0 < j) (hjn : j ≤ sizes.length) :
    0 < (foldAt sizes j).2 := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [foldAt_succ sizes (by omega)]
  dsimp only [offsetsStep]
  have := Nat.two_pow_pos (sizes.getD ((offsetsOrder sizes)[j]'(by rw [order_length]; omega)) 0)
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The fold's end**: the log-size, then `free` of the order's buffer, to `x`. -/
theorem e_step (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : StackOffsetsPre rt S σ0 sizes m0)
    (hA : At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) e (PE rt σ0 m0 sizes) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k m0 80 (Out σ0 S m0) (Hp σ0 m0) x (PX rt σ0 m0 sizes) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  obtain ⟨hdf, h27, hnpos, σ1, hrt, hlive, hnb26, hnb32, h26z, h26a, h32z, h32a, hord, hoffs,
    h34⟩ := hA.p
  obtain ⟨-, -, -, -, -, hsum, -, -⟩ := pre_parts hpre
  have hn8 := len8 hpre
  have hTle := foldAt_snd_le sizes sizes.length
  have hTpos := foldAt_pos sizes hnpos le_rfl
  have hnw32 := hnb32.2.1
  have hnw26 := hnb26.2.1
  unfold NoWrap at hnw32 hnw26
  have hap : Apart (g 32) (8 * sizes.length) (g 26) (8 * sizes.length) := by
    have := hrt.2.1.1.2.1
    unfold LiveDisjoint at this
    rw [hlive] at this
    exact (List.pairwise_cons.mp this).1 _ List.mem_cons_self
  unfold Apart at hap
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wE ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw : writesWithin wE.S0 [(0, 0, 80)] = true := by decide +kernel
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data := rtAt_leaf hpre hS hA rfl hm hw (by decide) hrt
  have hnb1 : NewBlk σ0 m0 σ1 st1.data (g 26) (8 * sizes.length) := hnb26.kept hk1
  have hnb2 : NewBlk σ0 m0 σ1 st1.data (g 32) (8 * sizes.length) := hnb32.kept hk1
  have hoffs1 : UsizesAt st1.data.dmem (g 32) (foldAt sizes sizes.length).1 :=
    heap_usizes hpre hS hA rfl hm hw (by decide) (by rw [foldAt_length]; exact hnb32) hoffs
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (e.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := e.envAt k g st.data) (b := g 17) (n := 88) rfl, base17 hA]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = g 26 := hm.regs .rdi (.var 26) rfl
  have hbufG : ∀ a, InRange (reg st1.data .rdi) (8 * sizes.length) a → σ0.own a ∨ Unm m0 a :=
    fun a h => by
      obtain ⟨i, hi, rfl⟩ := inRange_elim h
      rw [hrdi]; exact (hnb1.2.2 i hi).1
  have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hfree σ1 (8 * sizes.length))
    ⟨⟨hPc, .inr ⟨by rw [hrdi, hlive]; simp, by rw [hrdi]; exact hnb1.1,
      by rw [hrdi]; exact ⟨hnb1.2.1, fun i hi h => by
        obtain ⟨hm', ho⟩ := stack_ok hpre (callee_stack hpre hSr hrsp h).1
        rcases (hnb1.2.2 i hi).1 with h' | h'
        · exact ho h'
        · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'⟩⟩⟩, (Coarsen.df_leaf hm).trans hdf⟩ rfl
    (σ := σEX) (res := []) (resM := []) (p := 10) (lim := [(0, 0, 80)]) (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ InRange (reg st1.data .rdi) (8 * sizes.length) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hcase⟩, hdf2⟩
  have hrdi0 : reg st1.data .rdi ≠ 0 := by rw [hrdi]; exact h26z
  obtain ⟨-, hpost, hlive2⟩ := hcase.1.resolve_left fun h => hrdi0 h.1
  -- a byte of the offsets' buffer is none of what the call may change
  have hnot : ∀ i < 8 * sizes.length, ¬(σ1.own (g 32 + BitVec.ofNat 64 i) ∨
      scratch st1.data Sr (g 32 + BitVec.ofNat 64 i) ∨
      InRange (reg st1.data .rdi) (8 * sizes.length) (g 32 + BitVec.ofNat 64 i) ∨
      (st1.data.dmem.get? (g 32 + BitVec.ofNat 64 i)).isNone) := fun i hi h => by
    rcases h with h | h | h | h
    · exact (hnb2.2.2 i hi).2 h
    · obtain ⟨hm', ho⟩ := stack_ok hpre (callee_scratch hpre hSr hrsp h).2.2
      rcases (hnb2.2.2 i hi).1 with h' | h'
      · exact ho h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm'; cases hm'
    · rw [hrdi, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
      omega
    · have := hnb2.1 i hi; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  refine ⟨CallEff.of_rt_free hpost hk0 hrt1.2.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_scratch hpre hSr hrsp h).1) hbufG
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi))
      (call_apart hpre hS hSr hA (fun r hr => by interval_cases r <;> rfl) rfl (by decide)
        hrt1 hrsp (fun b n hb => by cases hb) (fun r b n hb i hi hG => ?_)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)),
    hdf2, .inr ⟨hnpos, σ2, ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.got, hpost.threads.1.trans hrt1.2.1.2.2.1, hpost.threads.2.trans hrt1.2.1.2.2.2⟩, fun a h => ?_⟩, ?_, ?_, h32z, h32a, ?_, ?_⟩⟩
  · -- the regions are not the buffer
    obtain ⟨hn0, hok⟩ := std_ok hpre hS (std_mem hA (fun r hr => by interval_cases r <;> rfl) rfl
      (regions_lt (B := e.toCut) hb) hb)
    obtain ⟨j, hj, he⟩ := inRange_elim hG
    rw [hrdi] at he
    obtain ⟨hm', ho⟩ := hok i hi
    rw [he] at hm' ho
    rcases (hnb1.2.2 j hj).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
  · rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt1.2.2 a h
    · exact hk0.isNoneRt h
    · exact hbufG a h
  · have hne : ¬((g 32, 8 * sizes.length) == (g 26, 8 * sizes.length)) := by
      simp only [beq_iff_eq, Prod.mk.injEq, and_true]
      intro h; rw [h] at hap; omega
    rw [hlive2, hrdi, hlive, List.erase_cons_tail hne, List.erase_cons_head]
    rfl
  · refine ⟨fun i hi => hpost.keepFree.getRt (fun h => hnot i hi (h.imp_right fun h => .inr (.inl h))) (hnb2.1 i hi), hnb2.2.1, fun i hi => ⟨(hnb2.2.2 i hi).1, ?_⟩⟩
    intro ho
    rcases hpost.2.2.2.2.1 _ ho with h | h | h
    · exact (hnb2.2.2 i hi).2 h
    · exact hnot i hi (.inr (.inr (.inr h)))
    · exact hnot i hi (.inr (.inr (.inl h)))
  · show UsizesAt st2.data.dmem (g 32) (stackOffsetsRs sizes).1
    rw [stackOffsetsRs_eq]
    refine UsizesAt.of_eq hoffs1 fun i hi => hpost.2.2.2.1 _ (hnot i (by rw [foldAt_length] at hi; exact hi))
  · show (logS.eval (e.envAt k g st.data)).toNat = (stackOffsetsRs sizes).2
    rw [show logS.eval (e.envAt k g st.data) = logOf (g 34) from rfl, stackOffsetsRs_eq]
    have : g 34 = BitVec.ofNat 64 (foldAt sizes sizes.length).2 :=
      BitVec.eq_of_toNat_eq (by rw [h34, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
    rw [this]
    exact logOf_val hTpos (by omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
