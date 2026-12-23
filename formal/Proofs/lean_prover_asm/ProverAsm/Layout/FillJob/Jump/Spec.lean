module

public import ProverAsm.Layout.FillJob.Jump.Facts

/-!
# `JUMP`'s block closure meets `JumpBlockSpec`, given its cuts' steps

`jumpBlock_spec_of`: the piece meets its contract (`Contract.Layout.FillJobJump.JumpBlockSpec`) given, for every
placement and job whose start satisfies `FillBlockPre`, each cut's step (`Steps`): from `node n` with its facts,
the machine reaches the piece's end with `FillBlockPost`, a stop entry, or another cut of smaller measure. The
piece's start is at `c0` (`c0_at`), the end `cE` gives `FillBlockPost` at once (`e_done`).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff keep regs FrameAt)

@[expose] public section

section
variable [Host]

/-- The heap part of the cuts: none. -/
abbrev H0 : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The piece's end: at `FillPieces.jumpTl` with `FillBlockPost`, or a stop entry. -/
def Q (k : Nat) (J : Job) (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + FillPieces.jumpTl) ∧
    FillBlockPost J.rt J.S frameSize bufOff keep regs .jump J.T J.tbs J.off J.a J.σ0 J.lines J.t J.m0 st.data) ∨
    AtStop st

/-- **Cut `n`'s step**: to the end, a stop entry, or a cut of smaller measure. -/
def StepOk (k : Nat) (J : Job) (n : Nat) : Prop :=
  ∀ g st, At2 k J.m0 8 J.Out H0 (node n) (fact J n) g st →
    Eventually (step1 Host.exe) (fun st' ↦ Q k J st' ∨ ∃ n' g',
      At2 k J.m0 8 J.Out H0 (node n') (fact J n') g' st' ∧ μ J n' g' st'.data < μ J n g st.data) st

/-- The job of a start's state. -/
def job (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (y : FillEnv) (a : FillArgs)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (t : Nat) (m0 : MachineData) : Job :=
  ⟨rt, S, T, tbs, off, y, a, σ, lines, t, m0⟩

/-- A job's start: `FillBlockPre` with some `d0`. -/
def Pre (J : Job) : Prop :=
  ∃ Fresh d0, FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0

/-- A frame word `o(%rsp)` (`o + 8 ≤ frameSize`) whose cut word holds the start's keeps its bytes. -/
theorem frame_word {k : Nat} {J : Job} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h0 : c.rs[0]? = some (17, frameSize + 8)) (hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize) {o : Nat}
    (ho : o + 8 ≤ frameSize) {v : Sym} (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ c.words)
    (hv : v.eval (c.envAt k g st.data) = BitVec.ofNat 64 (wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 8))
    {i : Nat} (hi : i < 8) :
    st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) =
      J.m0.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 (o + i)) := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hk := hA.m.known _ hw i hi
  have hb : (c.envAt k g st.data).base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have ha : Fragment.fragBase J.m0 + BitVec.ofNat 64 (o + 8 + i) = rspOf J.m0 + BitVec.ofNat 64 (o + i) := by
    unfold Fragment.fragBase
    rw [show o + 8 + i = 8 + (o + i) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have hm0 := slot_byte_w (slotAt_self hmap ho) hi
  rw [ha] at hm0
  show (c.envAt k g st.data).mem0.get? _ = _
  rw [← ha, ← hb, hk, hv, hb, ha, hm0]

/-- A dirty byte of a cut whose dirty ranges are `dirtyAll`, region 5 `TABLES`: a frame byte or one of `TABLES`'. -/
theorem dirty_cases {k : Nat} {J : Job} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (h0 : c.rs[0]? = some (17, frameSize + 8)) (h5 : c.rs[5]? = some (22, 56)) (hd : c.dirty = dirtyAll)
    (h22 : g 22 = addrOf gPowTablesLabel) (hfnw : NoWrap (Fragment.fragBase J.m0) (frameSize + 8))
    (htnw : NoWrap (addrOf gPowTablesLabel) 56) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : InFrameB J.m0 frameSize a ∨ T56 a := by
  have hr0 := Fragment.region0 hA h0 st.data
  have hr5 : (c.envAt k g st.data).regions[5]? = some (addrOf gPowTablesLabel, 56) := by
    show (c.regions g)[5]? = _
    rw [Cut.regions_get, h5, Option.map_some, h22]
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  simp only [dirtyAll, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    left
    unfold InFrameB
    unfold NoWrap at hfnw
    rw [inRange_iff hfnw]
    simp only [frameSize] at h1 h2 ⊢
    omega
  · rw [hr5, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    unfold T56
    unfold NoWrap at htnw
    rw [inRange_iff htnw]
    simp only at h1 h2
    omega

end

end

section
variable [Host]

/-- A start ghost of a frame word `o(%rsp)` is the word the start holds there. -/
theorem startG_word (y : FillEnv) (m0 : MachineData) {x : Nat} (hx : 200 ≤ x) :
    startG y m0 x = BitVec.ofNat 64 (wordOf m0.dmem (rspOf m0 + BitVec.ofNat 64 (8 * (x - 200))) 8) := by
  simp only [startG, show ¬ x < 18 by omega, hx, ↓reduceIte]

/-- **At the end, `FillBlockPost`**. -/
theorem e_done {k : Nat} {J : Job} {Fresh : BitVec 64 → Prop} {d0 : DataMem}
    (hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t J.m0)
    (hS8 : 8 ≤ J.S) {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 cE (EAt J) g st) :
    Q k J st := by
  obtain ⟨⟨⟨σ, hrt⟩, hdf, hkg⟩, hbuf⟩ := hA.p
  have hstk := hJ.2.2.2.2.1
  have hnw : NoWrap (rspOf J.m0) frameSize := hJ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hJ.2.2.2.2.2.2.2.2.2.2.2.1
  have hinv := hJ.2.1
  have hfnw := frame_noWrap hstk hS8 hnw
  have htnw : NoWrap (addrOf gPowTablesLabel) 56 := hinv.2.2.2.2.2.2.2.2.1.1.2.1
  have h22 : g 22 = addrOf gPowTablesLabel := hkg 22 (by decide)
  have h103 : g 103 = reg J.m0 .rbx := hkg 103 (by decide)
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hrsp : rspOf st.data = rspOf J.m0 := by
    rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) rfl]
    show (cE.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hr0]
    exact BitVec.sub_add_cancel _ _
  have hvar : ∀ x ∈ keepG, 200 ≤ x → (Sym.var x).eval (cE.envAt k g st.data) =
      BitVec.ofNat 64 (wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 (8 * (x - 200))) 8) :=
    fun x hx h2 => (hkg x hx).trans (startG_word J.y J.m0 h2)
  have hfr := hJ.1
  refine .inl ⟨hA.pc, post_of hJ hS8 (W := InFrameB J.m0 frameSize) (Hp := T56) ?_ (fun _ h => h)
    (fun _ h => h) hA.kept hrsp hdf hrt ?_ ?_ ?_⟩
  · refine hA.frame.mono fun a h => ?_
    rcases h with h | h | h | h
    · exact (dirty_cases hA rfl rfl rfl h22 hfnw htnw h).elim .inl fun h => .inr (.inl h)
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · refine (bufB_iff ?_).mpr hbuf
    unfold NoWrap at hnw ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := bufOff) (by decide),
      Nat.mod_eq_of_lt (by simp only [bufOff, frameSize] at hnw ⊢; omega)]
    simp only [bufOff, frameSize, show ProverAsm.Model.Witness.Tables.TableKind.jump.nCommittedColumns = 14 from rfl]
      at hnw ⊢
    omega
  · intro o ho i hi
    have fw := fun (o : Nat) (ho : o + 8 ≤ frameSize) (v : Sym) (hw : (⟨0, o + 8, 8, v⟩ : Write) ∈ cE.words)
      (hv : v.eval (cE.envAt k g st.data) = BitVec.ofNat 64 (wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 o) 8))
      (i : Nat) (hi : i < 8) => frame_word hA rfl hmap ho hw hv hi
    simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fw 16 (by decide) (.var 202) (by decide) (hvar 202 (by decide) (by decide)) i hi
    · exact fw 24 (by decide) (.var 203) (by decide) (hvar 203 (by decide) (by decide)) i hi
    · exact fw 32 (by decide) (.var 204) (by decide) (hvar 204 (by decide) (by decide)) i hi
    · exact fw 80 (by decide) (.var 210) (by decide) (hvar 210 (by decide) (by decide)) i hi
    · exact fw 104 (by decide) (.var 213) (by decide) (hvar 213 (by decide) (by decide)) i hi
    · exact fw 112 (by decide) (.var 214) (by decide) (hvar 214 (by decide) (by decide)) i hi
    · exact fw 120 (by decide) (.var 215) (by decide) (hvar 215 (by decide) (by decide)) i hi
    · exact fw 128 (by decide) (.var 216) (by decide) (hvar 216 (by decide) (by decide)) i hi
    · exact fw 136 (by decide) (.var 217) (by decide) (hvar 217 (by decide) (by decide)) i hi
    · refine fw 152 (by decide) (.ptr 1 0) (by decide) ?_ i hi
      have h18 : g 18 = J.y.clo := hkg 18 (by decide)
      have hw : wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 152) 8 = J.y.clo.toNat := hfr.2.2.2.2.2.2.2.2.2.2.1.2
      show (cE.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
      rw [hw, BitVec.ofNat_toNat, BitVec.setWidth_eq, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        ← h18]
      rfl
    · exact fw 168 (by decide) (.var 221) (by decide) (hvar 221 (by decide) (by decide)) i hi
    · exact fw 176 (by decide) (.var 222) (by decide) (hvar 222 (by decide) (by decide)) i hi
    · exact fw 184 (by decide) (.var 223) (by decide) (hvar 223 (by decide) (by decide)) i hi
    · exact fw 192 (by decide) (.var 224) (by decide) (hvar 224 (by decide) (by decide)) i hi
    · exact fw 208 (by decide) (.var 226) (by decide) (hvar 226 (by decide) (by decide)) i hi
    · rcases (show i < 8 ∨ 8 ≤ i by omega) with h8 | h8
      · refine fw 240 (by decide) (.lit 27) (by decide) ?_ i h8
        have hw : wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 240) 8 = 27 := hfr.2.2.2.2.2.2.2.2.2.2.2.1.2
        rw [hw]
        rfl
      · have := fw 248 (by decide) (.lit 0) (by decide) ?_ (i - 8) (by omega)
        · rwa [show 248 + (i - 8) = 240 + i by omega] at this
        · have hw : wordOf J.m0.dmem (rspOf J.m0 + BitVec.ofNat 64 248) 8 = 0 := hfr.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hw]
          rfl
  · intro r hr
    simp only [regs, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    exact (hA.m.regs .rbx (.var 103) rfl).trans h103

/-- **`JUMP`'s block closure meets its contract**, given each cut's step below the end (`node 56`). -/
theorem jumpBlock_spec_of {rt : Runtime} {S : Nat} (hS8 : 8 ≤ S)
    (hsteps : ∀ k, Placed code k → ∀ J : Job, J.rt = rt → J.S = S → Pre J → ∀ n < 56, StepOk k J n) :
    ProverAsm.Contract.Layout.FillJobJump.JumpBlockSpec rt S := by
  intro k hp T tbs off y a Fresh d0 σ lines t m0 hpre
  let J := job rt S T tbs off y a σ lines t m0
  have hJ : FillBlockPre J.rt J.S frameSize bufOff .jump FrameAt J.T J.tbs J.off J.y J.a Fresh d0 J.σ0 J.lines J.t
      J.m0 := hpre
  have hP : Common J (startG y m0) m0 :=
    ⟨⟨σ, BlockRtAt.of_pre hpre⟩, hpre.2.2.2.2.2.1, fun _ _ => rfl⟩
  have hA := c0_at hpre hS8 (k := k) (H := H0) hP
  refine Cfg.spec2 node (fun _ => H0) (fact J) (μ J) (Q := Q k J) (fun n g st hA => ?_) (j := 0) hA
  by_cases hn : n < 56
  · exact hsteps k hp J rfl rfl ⟨Fresh, d0, hpre⟩ n hn g st hA
  · have h0 : ¬ n = 0 := by omega
    have h1 : ¬ n = 1 := by omega
    have h8 : ¬ n < 8 := by omega
    have h53 : ¬ n < 53 := by omega
    have h53' : ¬ n = 53 := by omega
    have h54 : ¬ n = 54 := by omega
    have h55 : ¬ n = 55 := by omega
    have hE : node n = cE := by simp only [node, h0, h1, h8, h53, h53', h54, h55, ↓reduceIte]
    have hF : fact J n = EAt J := by simp only [fact, h0, h1, h8, h53, h53', h54, h55, ↓reduceIte]
    rw [hE, hF] at hA
    exact Eventually.done _ (.inl (e_done hJ hS8 hA))

end

end ProverAsm.Layout.FillJob.Jump
