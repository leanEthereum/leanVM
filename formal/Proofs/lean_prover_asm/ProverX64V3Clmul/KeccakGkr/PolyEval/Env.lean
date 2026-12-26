module

public import ProverX64V3Clmul.KeccakGkr.PolyEval.Outer
public meta import ProverX64V3Clmul.KeccakGkr.PolyEval.Outer
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt
public import Elf.X64.Got

/-!
# `PolyEval::new`'s environments

The blocks of `Outer` run in `fEnv m0 d` (or `oEnv`, with `out`): the machine state `d`, region 0 the
stack from `frameBytes` below the entry `m0`'s RSP through its return address, regions 1 to 4 the
GOT slots of `gotSyms`, region 5 `out`. `fEnv_wf` and `match_fS` (`match_eS`, `match_oS`) give
the executor's hypotheses from the precondition and the GOT slots' bytes at `d`.
-/

namespace ProverX64V3Clmul.KeccakGkr.PolyEval

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.Powers

@[expose] public section

/-- The stack budget the precondition gives. -/
abbrev Tb (S : Nat) : Nat := S + frameBytes + powersFrame

/-- The frame's RSP: the pushes' 48 bytes and the 6536 bytes of locals below the entry's. -/
def spOf (m0 : MachineData) : BitVec 64 := rspOf m0 - 6584#64

/-- Region 0's base. -/
def stkBase (m0 : MachineData) : BitVec 64 := rspOf m0 - 6592#64

/-- The regions. -/
def regsOf [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(stkBase m0, stackBytes), (gotAddr "malloc", 8), (gotAddr "memset", 8), (gotAddr "memmove", 8),
    (gotAddr "free", 8)]

/-- The environment of `d` with `m0`'s regions. -/
abbrev fEnv [Kraken.Labels] (m0 d : MachineData) (ret : BitVec 64 := 0) : Env :=
  Env.ofMachine d (regsOf m0) (fun _ ↦ 0) ret

/-- With `out` region 5. -/
abbrev oEnv [Kraken.Labels] (m0 d : MachineData) : Env :=
  Env.ofMachine d (regsOf m0 ++ [(reg m0 .rdi, 24)])

/-- The GOT slots of `gotSyms` hold their functions in `d`. -/
def GotBytes [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ l ∈ gotSyms, ∀ i < 8, d.get? (gotAddr l + BitVec.ofNat 64 i) =
    some (byteOf (Kraken.Labels.label! l).toBitVec i)

end

public section

/-- Regions pairwise apart, each mapped and not wrapping: a well-formed environment. -/
theorem wf_of_pairwise [Kraken.Labels] {d : MachineData} {regs : List (BitVec 64 × Nat)}
    (hnm : ∀ e ∈ regs, NoWrap e.1 e.2 ∧ Mapped d.dmem e.1 e.2)
    (hp : regs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {ret : BitVec 64} :
    (Env.ofMachine d regs (fun _ ↦ 0) ret).WF where
  noWrap r b n h := (hnm _ (List.mem_of_getElem? h)).1
  mapped r b n h := (hnm _ (List.mem_of_getElem? h)).2
  disjoint r r' b b' n n' hne h h' := by
    simp only [Env.ofMachine_regions] at h h'
    obtain ⟨hr, e⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hr', e'⟩ := List.getElem?_eq_some_iff.mp h'
    have hpw := List.pairwise_iff_getElem.mp hp
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := hpw r r' hr hr' hlt
      rw [e, e'] at this
      exact this
    · have := hpw r' r hr' hr hlt
      rw [e, e'] at this
      unfold Apart at this
      dsimp only at this
      omega

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {s : ProverAsm.FieldE.F192} {m0 d : MachineData}

theorem PolyEvalPre.T (P : PolyEvalPre rt S σ s m0) : Tb S ≤ (rspOf m0).toNat := P.rt.1.1
theorem PolyEvalPre.top (P : PolyEvalPre rt S σ s m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := P.rt.1.2.1

theorem stkBase_toNat (P : PolyEvalPre rt S σ s m0) :
    (stkBase m0).toNat = (rspOf m0).toNat - 6592 := by
  have := P.T
  unfold Tb frameBytes powersFrame at this
  exact toNat_sub_of_le (by omega)

theorem spOf_toNat (P : PolyEvalPre rt S σ s m0) : (spOf m0).toNat = (rspOf m0).toNat - 6584 := by
  have := P.T
  unfold Tb frameBytes powersFrame at this
  exact toNat_sub_of_le (by omega)

/-- A GOT slot is apart from the precondition's stack. -/
theorem PolyEvalPre.got_apart (P : PolyEvalPre rt S σ s m0) {l : Label} (hl : l ∈ gotSyms) :
    NoWrap (gotAddr l) 8 ∧ Apart (gotAddr l) 8 (rspOf m0 - BitVec.ofNat 64 (Tb S)) (Tb S + 8) :=
  ⟨(P.got.1 l hl).2.1, (P.got.1 l hl).2.2.1⟩

/-- The regions: each does not wrap and is mapped where the stack and the GOT slots are. -/
theorem regs_ok (P : PolyEvalPre rt S σ s m0) 
    (hk : KeptOff (fun p ↦ σ.own p ∨ False) m0.dmem d.dmem) :
    ∀ e ∈ regsOf m0, NoWrap e.1 e.2 ∧ Mapped d.dmem e.1 e.2 := by
  have hT := P.T
  have htop := P.top
  have hsb := stkBase_toNat P
  unfold Tb frameBytes powersFrame at hT
  have hstk : (rspOf m0 - BitVec.ofNat 64 (Tb S)).toNat = (rspOf m0).toNat - Tb S :=
    toNat_sub_of_le P.T
  have ga := fun l (hl : l ∈ gotSyms) ↦ P.got_apart hl
  intro e he
  simp only [regsOf, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by unfold NoWrap stackBytes; dsimp only; omega, fun i hi ↦ ?_⟩
    have hi' : i + (Tb S - 6592) < Tb S + 8 := by
      unfold stackBytes at hi; unfold Tb frameBytes powersFrame; omega
    rw [show stkBase m0 + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 (Tb S) + BitVec.ofNat 64 (i + (Tb S - 6592)) by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_of_lt (by rw [hsb]; unfold stackBytes at hi; omega),
          toNat_add_of_lt (by rw [hstk]; unfold Tb frameBytes powersFrame; unfold stackBytes at hi; omega), hstk, hsb]
        unfold Tb frameBytes powersFrame
        omega]
    exact hk _ (fun h ↦ h.elim (P.rt.2.2.2.1 _ (inRange_lt hi')) id) (P.rt.1.2.2 _ hi')
  all_goals exact ⟨(ga _ (by decide)).1, fun i hi ↦ hk _ (fun h ↦ h.elim
    ((P.rt.2.2.2.2.1.1 _ (by decide)).2.2 i hi) id) (GotAt.mapped P.got (by decide) i hi)⟩

/-- The regions are pairwise apart. -/
theorem regs_pairwise (P : PolyEvalPre rt S σ s m0) :
    (regsOf m0).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := by
  have hT := P.T
  have hsb := stkBase_toNat P
  unfold Tb frameBytes powersFrame at hT
  have hstk : (rspOf m0 - BitVec.ofNat 64 (Tb S)).toNat = (rspOf m0).toNat - Tb S :=
    toNat_sub_of_le P.T
  have ga := fun l (hl : l ∈ gotSyms) ↦ P.got_apart hl
  have gp := P.got.2
  have hs : ∀ l ∈ gotSyms, Apart (stkBase m0) stackBytes (gotAddr l) 8 := fun l hl ↦ by
    have := (ga l hl).2
    unfold Apart at this ⊢
    rw [hstk] at this
    rw [hsb]
    unfold stackBytes
    unfold Tb frameBytes powersFrame at this
    omega
  simp only [gotSyms] at gp hs
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, regsOf] at gp hs ⊢
  exact ⟨⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩, ⟨gp.1.1, gp.1.2.1, gp.1.2.2⟩, ⟨gp.2.1.1, gp.2.1.2⟩,
    gp.2.2.1, fun _ h ↦ h.elim⟩

/-- **The environment is well formed** where the stack and the GOT slots are still mapped. -/
theorem fEnv_wf (P : PolyEvalPre rt S σ s m0) 
    (hk : KeptOff (fun p ↦ σ.own p ∨ False) m0.dmem d.dmem) {ret : BitVec 64} :
    (fEnv m0 d ret).WF :=
  wf_of_pairwise (regs_ok P hk) (regs_pairwise P)

/-- The GOT slots' bytes at the entry. -/
theorem PolyEvalPre.gotBytes (P : PolyEvalPre rt S σ s m0) : GotBytes m0.dmem :=
  fun _ hl _ hi ↦ GotAt.byte P.got hl hi

omit [Kraken.Labels] in
theorem base_eval {rsp : BitVec 64} {o : Nat} (ho : o ≤ 6592) :
    rsp - 6592#64 + BitVec.ofInt 64 (o : Int) = rsp - BitVec.ofNat 64 (6592 - o) := by
  rw [show BitVec.ofInt 64 (o : Int) = BitVec.ofNat 64 o from by simp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- **The executor's state `baseS o` describes `d`** where RSP is `o` above region 0's base. -/
theorem match_baseS {o : Nat} (ho : o ≤ 6592) (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 (6592 - o))
    (hg : GotBytes d.dmem) {ret : BitVec 64} : Match (fEnv m0 d ret) (baseS o [] []) d := by
  have hb := match_ofMachine (m := d) (regions := regsOf m0) (vars := fun _ ↦ 0) (ret := ret)
    (sregions := [stackBytes, 8, 8, 8, 8]) (known := [(.rsp, .ptr 0 o)]) (labels := [])
    (bounds := []) (aliases := [(.label "malloc@GOTPCREL", 1, 0), (.label "memset@GOTPCREL", 2, 0),
      (.label "memmove@GOTPCREL", 3, 0), (.label "free@GOTPCREL", 4, 0)])
    ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
    ⟨by
      show d.regs.get64 .rsp = stkBase m0 + BitVec.ofInt 64 (o : Int)
      rw [stkBase, base_eval ho]
      exact hr, trivial⟩
    trivial trivial
    ⟨by simp [Sym.eval, regsOf, gotAddr, gotLabel], by simp [Sym.eval, regsOf, gotAddr, gotLabel],
      by simp [Sym.eval, regsOf, gotAddr, gotLabel], by simp [Sym.eval, regsOf, gotAddr, gotLabel],
      trivial⟩
  have hk : ∀ (l : Label) (r : Nat), l ∈ gotSyms → (regsOf m0)[r]? = some (gotAddr l, 8) →
      ∀ i < 8, (fEnv m0 d ret).mem0.get? ((fEnv m0 d ret).base r + BitVec.ofNat 64 (0 + i)) =
        some (byteOf ((Sym.label l).eval (fEnv m0 d ret)) i) := fun l r hl hr i hi ↦ by
    rw [Env.base_eq hr, Nat.zero_add]
    exact hg l hl i hi
  exact (((hb.withKnownBytes (hk "malloc" 1 (by decide) rfl)).withKnownBytes
    (hk "memset" 2 (by decide) rfl)).withKnownBytes (hk "memmove" 3 (by decide) rfl)).withKnownBytes
    (hk "free" 4 (by decide) rfl)


omit [Kraken.Labels] in
/-- Ranges that do not wrap are apart when no byte of the second is in the first. -/
theorem apart_of_notIn {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n')
    (ha : NoWrap a n) (h : ∀ i < n', ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b n' := by
  have hb := b.isLt
  unfold NoWrap at ha
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hab | hab
  · apply h (a.toNat - b.toNat) (by omega)
    rw [Runtime.inRange_iff ha, toNat_add_of_lt (by omega)]
    omega
  · apply h 0 hn'
    rw [Runtime.inRange_iff ha, toNat_add_of_lt (by omega)]
    omega

omit [Kraken.Labels] in
/-- Bytes apart from the precondition's stack are apart from the stack region. -/
theorem apart_stack_nat {R A T : Nat} (hT : T ≤ R) (h6 : 6592 ≤ T)
    (h : R - T + (T + 8) ≤ A ∨ A + 24 ≤ R - T) : R - 6592 + 6600 ≤ A ∨ A + 24 ≤ R - 6592 := by
  rcases h with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- **The environment with `out`** is well formed where the stack and the GOT slots are mapped. -/
theorem oEnv_wf (P : PolyEvalPre rt S σ s m0) 
    (hk : KeptOff (fun p ↦ σ.own p ∨ False) m0.dmem d.dmem) : (oEnv m0 d).WF := by
  have hT := P.T
  have hsb := stkBase_toNat P
  have hstk : (rspOf m0 - BitVec.ofNat 64 (Tb S)).toNat = (rspOf m0).toNat - Tb S :=
    toNat_sub_of_le P.T
  have hst : Apart (stkBase m0) stackBytes (reg m0 .rdi) 24 := by
    have := P.out.2.2.1
    unfold Apart at this ⊢
    rw [hstk] at this
    rw [hsb]
    exact apart_stack_nat P.T (by unfold Tb frameBytes powersFrame; omega) this
  have hg : ∀ l ∈ gotSyms, Apart (gotAddr l) 8 (reg m0 .rdi) 24 := fun l hl ↦ by
    have hl' : l ∈ runtimeSyms := by
      simp only [gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp [runtimeSyms]
    have := apart_of_notIn (by decide) (by decide) P.out.2.1 (P.outGot l hl')
    unfold Apart at this ⊢
    omega
  refine wf_of_pairwise (fun e he ↦ ?_) (List.pairwise_append.mpr ⟨regs_pairwise P,
    List.pairwise_singleton _ _, fun a ha b hb ↦ ?_⟩)
  · rcases List.mem_append.mp he with h | h
    · exact regs_ok P hk e h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨P.out.2.1, fun i hi ↦ hk _ (fun h ↦ h.elim (P.out.2.2.2 i hi) id) (P.out.1 i hi)⟩
  · rw [List.mem_singleton] at hb
    subst hb
    simp only [regsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hst
    all_goals exact hg _ (by decide)

/-- **The executor's state `oS`** describes `d` in the frame, `out` at offset 152. -/
theorem match_oS (hr : rspOf d = rspOf m0 - BitVec.ofNat 64 6584) (hg : GotBytes d.dmem)
    (hout : KeccakF.WordAt d.dmem (stkBase m0 + BitVec.ofNat 64 152) (reg m0 .rdi)) :
    Match (oEnv m0 d) oS d := by
  have hb := match_ofMachine (m := d) (regions := regsOf m0 ++ [(reg m0 .rdi, 24)])
    (vars := fun _ ↦ 0) (ret := 0)
    (sregions := [stackBytes, 8, 8, 8, 8, 24]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
    (bounds := []) (aliases := [(.label "malloc@GOTPCREL", 1, 0), (.label "memset@GOTPCREL", 2, 0),
      (.label "memmove@GOTPCREL", 3, 0), (.label "free@GOTPCREL", 4, 0), (.load 0 152 8, 5, 0)])
    (by simp only [regsOf, List.cons_append, List.nil_append]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩)
    ⟨by
      show d.regs.get64 .rsp = stkBase m0 + BitVec.ofInt 64 ((8 : Nat) : Int)
      rw [stkBase, base_eval (by decide)]
      exact hr, trivial⟩
    trivial trivial
    ⟨by simp [Sym.eval, regsOf, gotAddr, gotLabel], by simp [Sym.eval, regsOf, gotAddr, gotLabel],
      by simp [Sym.eval, regsOf, gotAddr, gotLabel], by simp [Sym.eval, regsOf, gotAddr, gotLabel],
      by
        show (oEnv m0 d).load 0 152 8 = reg m0 .rdi + BitVec.ofInt 64 0
        rw [KeccakF.load_of_wordAt hout]
        simp,
      trivial⟩
  have hk : ∀ (l : Label) (r : Nat), l ∈ gotSyms →
      (regsOf m0 ++ [(reg m0 .rdi, 24)])[r]? = some (gotAddr l, 8) →
      ∀ i < 8, (oEnv m0 d).mem0.get? ((oEnv m0 d).base r + BitVec.ofNat 64 (0 + i)) =
        some (byteOf ((Sym.label l).eval (oEnv m0 d)) i) := fun l r hl hr i hi ↦ by
    rw [Env.base_eq hr, Nat.zero_add]
    exact hg l hl i hi
  exact (((hb.withKnownBytes (hk "malloc" 1 (by decide) rfl)).withKnownBytes
    (hk "memset" 2 (by decide) rfl)).withKnownBytes (hk "memmove" 3 (by decide) rfl)).withKnownBytes
    (hk "free" 4 (by decide) rfl)

end

end ProverX64V3Clmul.KeccakGkr.PolyEval
