module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head32

/-!
# `fold_group::<32>`'s head: a slot's columns (x86-64)

`stepL2`: from slot `i`'s first load (`AtLoad i`), the walk `wL2` turns its 64 words into its 8
columns at the frame's `1712 + 512 i`, and returns to the slot loop's head for the next slot
(`AtHead (i + 1)`), or leaves the loop after the fourth with the 32 columns stored (`AtPast`).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.H32

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.FoldGroup
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- Past the slot loop: the invariant with the 32 columns. -/
def AtPast [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop :=
  Inv S ws cs n slots start out m0 32 st ∧ st.pc = Host.addrOf (k + 144)

end

public section

/-- The loop's condition, another slot, holds but after the fourth. -/
theorem nextS_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 4)
    (h : env.regs .r14 = BitVec.ofNat 64 i) :
    nextS.eval env = decide (i + 1 ≠ 4) := by
  simp only [nextS, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

variable [Host] {k S S' : Nat}

/-- **A slot's columns** (`wL2`): from slot `i`'s first load, its 8 columns stored, the loop's head
for the second slot or past the loop. -/
theorem stepL2 (hp : Placed C k) (hdk : DfKept) (hS : frame 32 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64} {m0 : MachineData}
    {i : Nat} {st : MachineState} (h : AtLoad k S ws cs n slots start out m0 i st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (i + 1 < 4 ∧ AtHead k S ws cs n slots start out m0 (i + 1) st') ∨
        (i = 3 ∧ AtPast k S ws cs n slots start out m0 st')) st := by
  obtain ⟨hL, hpc, hrdi, hfits⟩ := h
  have hpre' := hL.pre
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre'
  obtain ⟨hlen, htop24, hnw, hsl, hr9, hout⟩ := hargs
  obtain ⟨hS32, -, hrspS, hbase, hfrM⟩ := frame_facts hS hL.pre
  have hi := hL.lt
  have hil : i < slots.length := by have : slots.length = 4 := hlen; omega
  set cp := reg m0 .rsi with hcp
  set ix := idx slots n start i with hix
  have hcsN : cp.toNat + 8 * cs.length ≤ 2 ^ 64 := hks.1
  obtain ⟨W, hWdef⟩ : ∃ W, W = cp + BitVec.ofNat 64 (8 * ix) := ⟨_, rfl⟩
  have hWN : W.toNat = cp.toNat + 8 * ix := by rw [hWdef]; exact addN (by omega)
  set C2 := base m0 + BitVec.ofNat 64 (1712 + 512 * i) with hC2
  have hBx : ∀ x < 3824, (base m0 + BitVec.ofNat 64 x).toNat = (base m0).toNat + x :=
    fun x hx ↦ addN (by omega)
  have hC2N : C2.toNat = (base m0).toNat + 1712 + 512 * i := by rw [hC2, addN (by omega)]; omega
  -- `committed`'s bytes: data, off the frame and as at the entry
  have hWd : ∀ j < 512, DataFp 32 (reg m0 .rdi) nib cp cs.length (W + BitVec.ofNat 64 j) :=
    fun j hj ↦ .inr (.inr (.inl (by
      rw [hWdef, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_off (by omega) (by omega))))
  have hWoff : ∀ j < 512, ¬ ((base m0).toNat - S' ≤ (W + BitVec.ofNat 64 j).toNat ∧
      (W + BitVec.ofNat 64 j).toNat < (base m0).toNat + 3824) := fun j hj ↦
    read_off hst htop24 hS32 (hrd _ (.inl (hWd j hj))).1 fun h ↦ hargD _ (.inl h) (hWd j hj)
  have hWsame : ∀ j < 512, st.data.dmem.get? (W + BitVec.ofNat 64 j) =
      m0.dmem.get? (W + BitVec.ofNat 64 j) := fun j hj ↦
    hL.same _ fun hc ↦ (hrd _ (.inl (hWd j hj))).1 (scratchRet_of_scratch' hc)
  have hwords : ∀ s < 64, ∀ c < 8, st.data.dmem.get? (W + BitVec.ofNat 64 (8 * s + c)) =
      some (((cs.toArray.getD (ix + s) 0).lane >>> (8 * c).toUInt64).toUInt8) := fun s hs c hc ↦ by
    rw [hWsame _ (by omega), hWdef]
    exact ks_window hks hfits hs hc
  -- the walk
  let env : Env := { Env.ofMachine st.data [(base m0, 200), (W, 512), (C2, 512)] with
    roRegions := [1] }
  have hBN : NoWrap (base m0) 200 := by unfold NoWrap; omega
  have hfr : ∀ x, x < 3824 → (st.data.dmem.get? (base m0 + BitVec.ofNat 64 x)).isSome :=
    fun x hx ↦ hL.mapped _ (hfrM x hx)
  have hWM : Mapped st.data.dmem W 512 := fun j hj ↦ by
    have := hwords (j / 8) (by omega) (j % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (j / 8) + j % 8 = j by omega] at this
    rw [this]
    rfl
  have hC2M : Mapped st.data.dmem C2 512 := fun j hj ↦ by
    have := hfr (1712 + 512 * i + j) (by omega)
    rwa [hC2, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun j hj ↦ hfr j (by omega), hBN⟩,
      ⟨hWM, show NoWrap W 512 by unfold NoWrap; omega⟩,
      ⟨hC2M, show NoWrap C2 512 by unfold NoWrap; omega⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' : q' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hq1 : q ≠ 1 := by
      rintro rfl
      simp [env] at hq
    rcases (show q = 0 ∨ q = 2 by omega) with rfl | rfl <;>
      rcases (show q' = 0 ∨ q' = 1 ∨ q' = 2 by omega) with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hne
      | (simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at h1 h2
         obtain ⟨rfl, rfl⟩ := h1
         obtain ⟨rfl, rfl⟩ := h2
         first
         | (unfold Apart; omega)
         | exact apart_of_outside (by decide) (by decide) (by omega) fun j hj h ↦
             hWoff j hj (by omega))
  have hm : Match env sL2 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = base m0 + BitVec.ofInt 64 8
      rw [hL.rsp]
      rfl
    · show reg st.data .rax = C2 + BitVec.ofInt 64 480
      rw [hL.rax, hC2, show BitVec.ofInt 64 480 = BitVec.ofNat 64 480 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
      omega
    · show reg st.data .rbp + reg st.data .rdi * 8#64 = W + BitVec.ofInt 64 0
      rw [hL.rbp, hrdi, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hWdef,
        show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hb0 : env.base 0 = base m0 := rfl
  obtain ⟨hcols, hrsp1, hwr, hrax1, hr141, hkeep1⟩ := wL2_body
  -- memory after the walk
  have hst1 : ∀ {st1 : MachineState}, Match env wL2.S0 st1.data →
      (∀ c < 8, ∀ q < 64, st1.data.dmem.get? (base m0 + BitVec.ofNat 64 (1712 + 64 * (8 * i + c) + q)) =
        some (colsOf 32 cs.toArray n slots start (8 * i + c) q)) ∧
      (∀ a, ¬ ((base m0).toNat + 40 ≤ a.toNat ∧ a.toNat < (base m0).toNat + 200) →
        ¬ (C2.toNat ≤ a.toNat ∧ a.toNat < C2.toNat + 512) →
        st1.data.dmem.get? a = st.data.dmem.get? a) := by
    intro st1 hm1
    refine ⟨fun c hc q hq ↦ ?_, fun a h1 h2 ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ ?_⟩
    · have := cols_of_colsOk hm1 (r := 2) (o := 0) (w := 1) (b := C2) (sz := 512) rfl (by decide)
        hcols (x := fun s ↦ cs.toArray.getD (ix + s) 0) (fun s hs c hc ↦ hwords s hs c hc) hc hq
      rw [show C2 + BitVec.ofNat 64 (0 + 64 * c + q) =
          base m0 + BitVec.ofNat 64 (1712 + 64 * (8 * i + c) + q) by
        rw [hC2, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega] at this
      rw [this, colsOf_slot hil (by omega) hc hq]
      rfl
    · rcases hwr w hw with ⟨hr, hn⟩ | ⟨hr, ho, hn⟩ <;> rw [hr] at hb <;> cases hb <;> omega
  refine (walk_df hp hdk wL2 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) hpc hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have hr14E : env.regs .r14 = BitVec.ofNat 64 i := hL.r14
  rcases hlf with rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh <;>
    simp only [CondsOk, AllOf, and_true] at hc <;>
    obtain ⟨hcolsN, hso⟩ := hst1 hm1 <;>
    have hc' := hc <;> rw [show (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 4)).not =
      nextS from rfl, nextS_eval hi hr14E] at hc'
  all_goals
    have hrsp' : rspOf st1.data = base m0 + 8#64 := (rsp_ptr8 hm1 hrsp1).trans (by rw [hb0])
    have hreg : ∀ r ∈ [Reg64.rbx, .rsi, .rbp, .r12, .r13, .r15], reg st1.data r = reg st.data r :=
      fun r hr ↦ Match.reg_kept hm1 hkeep1 hr
    have hinv : ∀ c', c' = 8 * (i + 1) → Inv S ws cs n slots start out m0 c' st1 := by
      rintro c' rfl
      have hfx : ∀ x, x + 8 ≤ 40 ∨ (3760 ≤ x ∧ x + 8 ≤ 3808) → ∀ j < 8,
          st1.data.dmem.get? (base m0 + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
            st.data.dmem.get? (base m0 + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x hx j hj ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have := hBx (x + j) (by omega)
        exact hso _ (by omega) (by omega)
      refine ⟨hL.pre, hrsp', (hreg .rbp (by simp)).trans hL.rbp, (hreg .r12 (by simp)).trans hL.r12,
        (hreg .r13 (by simp)).trans hL.r13, (hreg .rbx (by simp)).trans hL.rbx,
        hL.fp.of_agree fun j hj ↦ ?_, fun q hq ↦ (hL.pushes q hq).of_agree fun j hj ↦ ?_,
        fun j hj q hq ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ hm1.kept_ro hwf a (hL.mapped a ha),
        hdf1.trans hL.df⟩
      · have := hfx 16 (by omega) j hj
        rwa [show base m0 + BitVec.ofNat 64 16 = base m0 + 16#64 from rfl] at this
      · have hq8 : 3760 ≤ q.2 ∧ q.2 + 8 ≤ 3808 := by
          simp only [pushWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact hfx q.2 (.inr hq8) j hj
      · by_cases hj8 : j < 8 * i
        · have := hBx (1712 + 64 * j + q) (by omega)
          rw [hso _ (by omega) (by omega)]
          exact hL.cols j hj8 q hq
        · have := hcolsN (j - 8 * i) (by omega) q hq
          rwa [show 8 * i + (j - 8 * i) = j by omega] at this
      · rw [KeccakGkr.scratch_iff hrspS] at ha
        rw [hso a (by omega) (by omega)]
        exact hL.same a (by rw [KeccakGkr.scratch_iff hrspS]; exact ha)
  · -- the next slot
    have hn : i + 1 ≠ 4 := of_decide_eq_true hc'
    refine .inl ⟨by omega, ⟨hinv _ rfl, by omega, ?_, ?_, (hreg .r15 (by simp)).trans hL.r15,
      (hreg .rsi (by simp)).trans hL.rsi⟩, hpc1⟩
    · refine (hm1.regs .rax _ hrax1).trans ?_
      show C2 + BitVec.ofInt 64 992 = _
      rw [hC2, show BitVec.ofInt 64 992 = BitVec.ofNat 64 992 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add, show 1712 + 512 * i + 992 = 2192 + 512 * (i + 1) by omega]
    · refine (hm1.regs .r14 _ hr141).trans ?_
      show env.regs .r14 + BitVec.ofNat 64 1 = _
      rw [hr14E, ← BitVec.ofNat_add]
  · -- past the loop
    have hi3 : i = 3 := by have := of_decide_eq_false hc'; omega
    subst hi3
    exact .inr ⟨rfl, hinv 32 rfl, hpc1⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.H32
