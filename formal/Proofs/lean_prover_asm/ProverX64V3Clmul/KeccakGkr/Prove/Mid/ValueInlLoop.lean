module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlEntry

/-!
# `AtInstance::value`'s dispatch: the inline path's loops (x86-64)

All `tasksM c` tasks `i`, each its `512` steps `t` from `512 i`, as the trampoline's loops
(`VTrampLoop`) on the claim `[0, tasksM c)`. The accumulator after the steps below `t` is
`accT c t` (`accT_succ`; `accT_all`: after all of them, `accM c`).

- `L1847`, `L1863`, `L1869`, `L1526`: the ghosts at a task's start, a step's start, a step past its
  bound checks, the end;
- `edge1830`: into the tasks; `edge1847`: a task's start to its first step (every task has `512`);
  `edge1863`: a step's bound checks (a panic, or past them: `eq[t]` and `sums[t][0]` as regions
  `12`, `13`, `fresh1869`); `edge1869`: a step (`VTramp.acc_σBodyOf` with the limbs it loads,
  `VTramp.limbs_of`), to the next step, the next task or the end;
- `loops`: from the accumulator ready to the end, or a panic.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open VTramp (eval_add eval_mul eval_sub eval_var eval_lit cond_ult cond_eq cond_not toNat_ofNat_lt
  ofNat_inj accOfIx gOf_keep' gOf_given')

@[expose] public section

/-- **The accumulator after the steps below `t`**. -/
def accT (c : Call) (t : Nat) : F192Unreduced := fold uxor uzero ((List.range t).map (stepV c))

variable [Kraken.Labels]

/-- At task `i`'s start (RBP), R14 `24 · 512 · i`, the accumulator after the steps below `512 i`. -/
def L1847 (c : Call) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  i < tasksM c ∧ g 171 = BitVec.ofNat 64 i ∧ g 170 = BitVec.ofNat 64 (24 * 512 * i) ∧
    g 160 = 1#64 ∧ accOfIx accI g = accT c (i * 512)

/-- At task `i`'s step `t` (RDI): RBP the next task, R10 the steps left, R13 `24 t`. -/
def L1863 (c : Call) (i t : Nat) (g : Nat → BitVec 64) : Prop :=
  i < tasksM c ∧ i * 512 ≤ t ∧ t < (i + 1) * 512 ∧ g 171 = BitVec.ofNat 64 (i + 1) ∧
    g 170 = BitVec.ofNat 64 (24 * 512 * i) ∧ g 172 = BitVec.ofNat 64 t ∧
    g 173 = BitVec.ofNat 64 ((i + 1) * 512 - t) ∧ g 174 = BitVec.ofNat 64 (24 * t) ∧
    g 160 = 1#64 ∧ accOfIx accI g = accT c t

/-- Past step `t`'s bound checks: `t` below both lengths, regions `12`, `13` `eq[t]`, `sums[t]`. -/
def L1869 (c : Call) (g0 : Nat → BitVec 64) (i t : Nat) (g : Nat → BitVec 64) : Prop :=
  L1863 c i t g ∧ t < (eqM c).size ∧ t < nM c ∧ g 175 = g0 52 + BitVec.ofNat 64 (24 * t) ∧
    g 176 = g0 82 + BitVec.ofNat 64 (48 * t)

/-- At the end: the accumulator after all the steps. -/
def L1526 (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 160 = 1#64 ∧ accOfIx accI g = accT c (tasksM c * 512)

end

/-! ## The model -/

public section

theorem accT_succ (c : Call) (t : Nat) : accT c (t + 1) = uxor (accT c t) (stepV c t) := by
  unfold accT
  rw [List.range_succ, List.map_append, fold_append]
  rfl

/-- **After all the steps**, the seam's accumulator. -/
theorem accT_all [Host] {c : Call} (he : Entry c) : accT c (tasksM c * 512) = accM c := by
  rw [accM, ← chunkM_eq he, ← valueSteps_eq, accT, fold, List.foldl_map]
  rfl

end

/-- An edge that gives no accumulator ghost keeps the accumulator. -/
theorem accI_keep [Host] {σ : List (Nat × Sym)} {env : Env}
    (hσ : σ.all (fun q ↦ !accI.contains q.1) = true) :
    accOfIx accI (gOf σ env) = accOfIx accI env.vars := by
  unfold accOfIx
  refine ofQ_congr fun j hj ↦ gOf_keep' fun q hq h ↦ ?_
  have := List.all_eq_true.mp hσ q hq
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [accI]

/-! ## Numbers -/

public section

variable [Host] {k : Nat} {x : VI}

theorem steps_lt (hx : x.Ok k) {i : Nat} (hi : i ≤ tasksM x.c) : 24 * 512 * i < 2 ^ 64 := by
  have h1 := nM_lt hx.he
  have h2 : tasksM x.c * 512 ≤ nM x.c := by rw [tasksM_eq hx.he]; exact Nat.div_mul_le_self _ _
  have : i * 512 ≤ nM x.c := le_trans (Nat.mul_le_mul_right _ hi) h2
  omega

omit [Host] in
theorem tasksM_pos [Host] {c : Call} (he : Entry c) : 0 < tasksM c := by
  rw [tasksM_eq he]; have := nM_ge he; omega

theorem tasks_le (hx : x.Ok k) : tasksM x.c * 512 ≤ nM x.c := by
  rw [tasksM_eq hx.he]; exact Nat.div_mul_le_self _ _

omit [Host] in
/-- `24 · 512`, as the code computes it from the chunk. -/
theorem eval_times24 [Kraken.Labels] {env : Env} (h : env.vars 122 = 512#64) :
    (times24 (.var 122)).eval env = BitVec.ofNat 64 (24 * 512) := by
  simp only [times24, eval_add, eval_mul, eval_var, eval_lit, h]
  decide

/-- The ghosts the loops read, from `c1394`'s. -/
theorem g122 (hx : x.Ok k) : x.g 122 = 512#64 := hx.hB.chunk
theorem g123 (hx : x.Ok k) : x.g 123 = BitVec.ofNat 64 (tasksM x.c) := hx.hB.tasks
theorem g53 (hx : x.Ok k) : x.g 53 = BitVec.ofNat 64 (eqM x.c).size := hx.hB.k.eqLen.1
theorem g83 (hx : x.Ok k) : x.g 83 = BitVec.ofNat 64 (nM x.c) := hx.hB.ai.sumsLen.2.1

/-! ## Into the tasks -/

/-- **Into the tasks** (`.LBB220_313` to `.LBB220_315`): task `0`. -/
theorem edge1830 (hp : Placed WitnessProve.code k) (hx : x.Ok k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1830 (PI x L1830) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1847 (PI x (L1847 x.c 0)) g' st') st := by
  obtain ⟨-, -, -, -, -, -, h160, hacc⟩ := hA.p
  refine At2.walk hp hA w1830 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_,
    nextI hx (exA := []) (List.append_nil _).symm rfl rfl rfl hA hm hpc ok_w1830.1 ok_w1830.2
      (by decide) ⟨tasksM_pos hx.he, ?_, ?_, ?_, ?_⟩⟩, trivial⟩
  · rw [gOf_given' (rfl : σTasksI.lookup 171 = _)]; rfl
  · rw [gOf_given' (rfl : σTasksI.lookup 170 = _)]; rfl
  · rw [gOf_keep' (by decide)]; exact h160
  · rw [accI_keep (by decide), show accOfIx accI (c1830.envAt k g st.data).vars = accOfIx accI g
      from rfl, hacc]
    rfl

/-! ## A task's start -/

/-- **A task's start** (`.LBB220_315`): its first step (each task has `512`). -/
theorem edge1847 (hp : Placed WitnessProve.code k) (hx : x.Ok k) {i : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1847 (PI x (L1847 x.c i)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1863 (PI x (L1863 x.c i (i * 512))) g' st') st := by
  obtain ⟨hg, -, -, -, -, -, hil, h171, h170, h160, hacc⟩ := hA.p
  have hle := tasks_le hx
  have hnl := nM_lt hx.he
  have h122 : (c1847.envAt k g st.data).vars 122 = 512#64 := (hg 122 (by decide)).trans (g122 hx)
  have e171 : (c1847.envAt k g st.data).vars 171 = BitVec.ofNat 64 i := h171
  have hi1 : (i + 1) * 512 < 2 ^ 64 := by
    have : (i + 1) * 512 ≤ tasksM x.c * 512 := Nat.mul_le_mul_right _ hil
    omega
  have hst : i * 512 < (i + 1) * 512 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self i) (by decide)
  have e1 : (Sym.bin .add .W64 (.var 171) (.lit 1)).eval (c1847.envAt k g st.data) =
      BitVec.ofNat 64 (i + 1) := by
    rw [eval_add, eval_var, eval_lit, e171, ← BitVec.ofNat_add]
  have hult : (SBool.cmp .ult .W64 (.bin .mul .W64 (.var 171) (.var 122))
      (.bin .mul .W64 (.bin .add .W64 (.var 171) (.lit 1)) (.var 122))).eval
      (c1847.envAt k g st.data) = true := by
    have hlt : (BitVec.ofNat 64 i * 512#64).toNat < (BitVec.ofNat 64 (i + 1) * 512#64).toNat := by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, toNat_ofNat_lt (Nat.lt_trans hst hi1), toNat_ofNat_lt hi1]
      exact hst
    rw [cond_ult]
    apply decide_eq_true
    rw [eval_mul, eval_mul, e1]
    simp only [eval_var]
    rwa [e171, h122]
  refine At2.walk hp hA w1847 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ absurd hc.2.1 (by simp only [cond_not, hult]; decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd hc.2.1 (by simp only [cond_not, hult]; decide),
      fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, nextI hx (exA := []) (List.append_nil _).symm rfl rfl rfl
        hA hm hpc ok_w1847_inner.1 ok_w1847_inner.2 (by decide)
        ⟨hil, le_refl _, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩, trivial⟩
  · rw [gOf_given' (rfl : σInnerI.lookup 171 = _)]; exact e1
  · rw [gOf_keep' (by decide)]; exact h170
  · rw [gOf_given' (rfl : σInnerI.lookup 172 = _), eval_mul]
    simp only [eval_var]
    rw [e171, h122, BitVec.ofNat_mul]
  · rw [gOf_given' (rfl : σInnerI.lookup 173 = _), eval_var, h122,
      show (i + 1) * 512 - i * 512 = 512 by rw [Nat.succ_mul]; omega]
  · rw [gOf_given' (rfl : σInnerI.lookup 174 = _), eval_var]
    show g 170 = _
    rw [h170]
    congr 1
    ring
  · rw [gOf_keep' (by decide)]; exact h160
  · rw [accI_keep (by decide)]; exact hacc

/-! ## `eq[t]` and `sums[t]` -/

/-- `eq[t]`'s bytes are a block of the run's (`blk1239`'s). -/
theorem eq_block (hx : x.Ok k) {t : Nat} (ht : t < (eqM x.c).size) {i : Nat} (hi : i < 24) :
    ∃ b ∈ blk1239 x.c x.g, InRange b.1 b.2 (x.g 52 + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 i) := by
  have := hx.hB.k.eqLen.2.1
  refine ⟨(x.g 52, 24 * (x.g 51).toNat), by simp [blk1239, keptBl], ?_⟩
  rw [add_add]
  exact inRange_of_lt _ (by omega)

/-- `sums[t]`'s first element's bytes are a block of the run's (`blk1239`'s). -/
theorem sums_block (hx : x.Ok k) {t : Nat} (ht : t < nM x.c) {i : Nat} (hi : i < 24) :
    ∃ b ∈ blk1239 x.c x.g, InRange b.1 b.2 (x.g 82 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 i) := by
  have hin : InRange (x.g 82) (48 * nM x.c) (x.g 82 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 i) := by
    rw [add_add]; exact inRange_of_lt _ (by omega)
  obtain ⟨b, hb, hin'⟩ := capBl_byte (size := 48) hx.hB.ai.sumsLen.2.2 (le_refl _) hin
  exact ⟨b, by simp [blk1239, hb], hin'⟩

/-- **A byte of a block of `blk1239`**: none of the inline path's writes, outer memory or unmapped at
the entry, data memory at the head, not the accumulator, not `IN_TASK`. -/
theorem blk_facts (hx : x.Ok k) {b : Region} (hb : b ∈ blk1239 x.c x.g) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) :
    ¬x.W q ∧ (Out x.c q ∨ Unm x.c.m0 q) ∧ (x.d0.dmem.get? q).isSome ∧ ¬InRange x.slot 56 q ∧
      q ≠ x.c.X.it := by
  have hb' : b ∈ x.bl := List.mem_cons_of_mem _ hb
  have hns := hx.he.block_not_stack hx.hr hb' hin
  have hnS := (hx.hr.blOff b hb' q hin).1
  have hdj := (List.pairwise_cons.mp hx.hB.run.2.2).1
  have hsl : ¬InRange x.slot 56 q := fun h ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart
    (hdj b hb) hx.bufNw (hx.hr.blockNw hb') hin (hx.slot_in' h)
  have hit : q ≠ x.c.X.it := fun h ↦ hnS (shared_it h)
  refine ⟨fun h ↦ ?_, hx.hr.block_out hb' hin, (hx.hr.block_off hb' hin).2, hsl, hit⟩
  rcases h with h | h | h
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
    exact hns (hx.he.frame_stack (by omega))
  · exact hsl h
  · exact hit h

/-- **An element's bytes at a cut** are as at the inline path's head. -/
theorem elem_same {L : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (hx : x.Ok k) (hP : PI x L g d) {b : Region} (hb : b ∈ blk1239 x.c x.g) {q : BitVec 64}
    (hin : InRange b.1 b.2 q) : d.dmem.get? q = x.s1.data.dmem.get? q :=
  hP.2.2.2.2.1 q (blk_facts hx hb hin).1

/-- `eq[t]` does not wrap around. -/
theorem eq_noWrap (hx : x.Ok k) {t : Nat} (ht : t < (eqM x.c).size) :
    NoWrap (x.g 52 + BitVec.ofNat 64 (24 * t)) 24 := by
  have h : NoWrap (x.g 52) (24 * (eqM x.c).size) := hx.vinv.noWrap.2.2.2.2.2.2.2.2.1
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- `sums[t]`'s first element does not wrap around. -/
theorem sums_noWrap (hx : x.Ok k) {t : Nat} (ht : t < nM x.c) :
    NoWrap (x.g 82 + BitVec.ofNat 64 (48 * t)) 24 := by
  have h : NoWrap (x.g 82) (48 * nM x.c) := hx.vinv.noWrap.2.2.2.2.2.2.2.2.2.1
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`eq[t]` and `sums[t]`, the regions `c1869` adds** (`12`, `13`, born, read-only). -/
theorem fresh1869 (hx : x.Ok k) {g' : Nat → BitVec 64} (hg' : ∀ j < 150, g' j = x.g j)
    (h152 : g' 152 = x.slot) {t : Nat} (hte : t < (eqM x.c).size) (hts : t < nM x.c)
    (h175 : g' 175 = x.g 52 + BitVec.ofNat 64 (24 * t))
    (h176 : g' 176 = x.g 82 + BitVec.ofNat 64 (48 * t)) {d : MachineData}
    (hk : Kept x.d0.dmem d.dmem) : Fresh2 x.c.m0 d (Out x.c) c1869 g' 12 := by
  have hreg : c1869.regions g' = topoR x.c ++
      [(x.slot, 56), (x.c.X.it, 1), (g' 175, 24), (g' 176, 24)] := by
    rw [regsI hx (ex := [(175, 24), (176, 24)]) rfl hg', h152]
    simp
  -- an element's region: a block's bytes
  have key : ∀ {a : BitVec 64}, NoWrap a 24 →
      (∀ i < 24, ∃ b ∈ blk1239 x.c x.g, InRange b.1 b.2 (a + BitVec.ofNat 64 i)) →
      Mapped d.dmem a 24 ∧ NoWrap a 24 ∧
      (∀ r2 b2 n2, r2 ≠ 12 → r2 ≠ 13 → (c1869.regions g')[r2]? = some (b2, n2) →
        Apart a 24 b2 n2) ∧
      ∀ i < 24, Out x.c (a + BitVec.ofNat 64 i) ∨ x.c.m0.dmem.get? (a + BitVec.ofNat 64 i) = none := by
    intro a hnw hbl
    have F := fun i (hi : i < 24) ↦ let ⟨_, hb, hin⟩ := hbl i hi; blk_facts hx hb hin
    refine ⟨fun i hi ↦ hk _ (F i hi).2.2.1, hnw, fun r2 b2 n2 h12 h13 hb2 ↦ ?_,
      fun i hi ↦ (F i hi).2.1.imp_right Option.isNone_iff_eq_none.mp⟩
    rw [hreg] at hb2
    rcases topoR_get hb2 with ⟨-, hb2⟩ | ⟨h10, hb2⟩
    · exact apart_topo hx.he hb2 (by decide) fun i hi ↦ (F i hi).2.1
    obtain ⟨j, rfl⟩ : ∃ j, r2 = 10 + j := ⟨r2 - 10, by omega⟩
    rw [Nat.add_sub_cancel_left] at hb2
    match j, hb2 with
    | 0, hb2 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦ by
        obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
        exact (F j hj).2.2.2.1 (e ▸ inRange_of_lt _ hi)
    | 1, hb2 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      exact apart_of_bytes (by decide) (by decide) fun i hi hin ↦ by
        obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
        obtain rfl : i = 0 := by omega
        exact (F j hj).2.2.2.2 (e.symm.trans (ProverX64V3Clmul.Trace.add_ofNat_zero _))
    | 2, _ => exact absurd rfl h12
    | 3, _ => exact absurd rfl h13
    | _ + 4, hb2 => simp at hb2
  intro r hr b n hb
  have hb' := hb
  rw [hreg] at hb'
  rcases topoR_get hb' with ⟨hr', -⟩ | ⟨-, hb'⟩
  · omega
  obtain ⟨j, rfl⟩ : ∃ j, r = 10 + j := ⟨r - 10, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb'
  have hro : ∀ r2, r2 ≠ 12 → r2 ≠ 13 → r2 ∉ c1869.ro ∨ True := fun _ _ _ ↦ .inr trivial
  clear hro
  match j, hb' with
  | 0, _ => omega
  | 1, _ => omega
  | 2, hb' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h175]
    obtain ⟨m, nw, ap, bo⟩ := key (eq_noWrap hx hte) fun i hi ↦ eq_block hx hte hi
    refine ⟨m, nw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun h ↦ absurd (by decide) h, fun _ ↦ bo⟩
    have h13 : r2 ≠ 13 := fun h ↦ by subst h; exact hro.elim (absurd (by decide)) (absurd (by decide))
    exact ap r2 b2 n2 hne h13 hb2
  | 3, hb' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h176]
    obtain ⟨m, nw, ap, bo⟩ := key (sums_noWrap hx hts) fun i hi ↦ sums_block hx hts hi
    refine ⟨m, nw, fun r2 b2 n2 hne hb2 hro ↦ ?_, fun h ↦ absurd (by decide) h, fun _ ↦ bo⟩
    have h12 : r2 ≠ 12 := fun h ↦ by subst h; exact hro.elim (absurd (by decide)) (absurd (by decide))
    exact ap r2 b2 n2 h12 hne hb2
  | _ + 4, hb' => simp at hb'

/-! ## A step's bound checks -/

/-- A cut's `L1863` across an edge from `175` on. -/
theorem L1863.keep {c : Call} {i t : Nat} {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q ↦ decide (175 ≤ q.1)) = true) {env : Env} (h : L1863 c i t env.vars) :
    L1863 c i t (gOf σ env) := by
  have e : ∀ j < 175, gOf σ env j = env.vars j := fun j hj ↦ gOf_keep' fun q hq h ↦ by
    have := List.all_eq_true.mp hσ q hq
    simp only [decide_eq_true_eq] at this
    omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1, h2, h3, (e 171 (by decide)).trans h4, (e 170 (by decide)).trans h5,
    (e 172 (by decide)).trans h6, (e 173 (by decide)).trans h7, (e 174 (by decide)).trans h8,
    (e 160 (by decide)).trans h9, ?_⟩
  rw [← h10]
  unfold accOfIx
  refine ofQ_congr fun j hj ↦ e _ ?_
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **A step's bound checks** (`.LBB220_317`): a panic, or past them to `c1869`. -/
theorem edge1863 (hp : Placed WitnessProve.code k) (hx : x.Ok k) {i t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1863 (PI x (L1863 x.c i t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1869 (PI x (L1869 x.c x.g i t)) g' st') st := by
  have hP := hA.p
  obtain ⟨hg, h150, h152, hk1, -, -, hL⟩ := hP
  obtain ⟨hil, hti, hti1, -, -, h172, -, h174, -, -⟩ := hL
  set env := c1863.envAt k g st.data with henv
  obtain ⟨h0, h10, h11⟩ := regs0_10_11 hx (B := c1863) (ex := []) rfl hg h152 (k := k) (d := st.data)
  have hnl := nM_lt hx.he
  have hle := tasks_le hx
  have htl : t < 2 ^ 64 := by
    have : t < tasksM x.c * 512 := lt_of_lt_of_le hti1 (Nat.mul_le_mul_right _ hil)
    omega
  have hel : (eqM x.c).size < 2 ^ 64 := by
    have h : NoWrap (x.g 52) (24 * (eqM x.c).size) := hx.vinv.noWrap.2.2.2.2.2.2.2.2.1
    unfold NoWrap at h; omega
  refine At2.walk hp hA w1863 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm ok_w1863.2.2.1 (by decide) hpc).mono
        fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm ok_w1863.2.2.2 (by decide) hpc).mono
        fun _ h ↦ .inl h,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨gOf σElemI env, ?_⟩), trivial⟩
  -- past the checks: `t` below both lengths
  have hts : t < nM x.c := by
    have := hc.1
    simp only [cond_not, cond_ult, eval_var, Bool.not_eq_false'] at this
    have h' := of_decide_eq_true this
    change (g 172).toNat < (g 83).toNat at h'
    rwa [h172, hg 83 (by decide), g83 hx, toNat_ofNat_lt htl, toNat_ofNat_lt (by omega)] at h'
  have hte : t < (eqM x.c).size := by
    have := hc.2.1
    simp only [cond_not, cond_ult, eval_var, Bool.not_eq_false'] at this
    have h' := of_decide_eq_true this
    change (g 172).toNat < (g 53).toNat at h'
    rwa [h172, hg 53 (by decide), g53 hx, toNat_ofNat_lt htl, toNat_ofNat_lt hel] at h'
  have hσ : σElemI.all (fun q ↦ decide (153 ≤ q.1)) = true := by decide
  have hg' : ∀ j < 150, gOf σElemI env j = x.g j := fun j hj ↦
    (gOf_low hσ (j := j) (by omega)).trans (hg j hj)
  have h152' : gOf σElemI env 152 = x.slot := (gOf_low hσ (j := 152) (by omega)).trans h152
  have h175 : gOf σElemI env 175 = x.g 52 + BitVec.ofNat 64 (24 * t) := by
    rw [gOf_given' (rfl : σElemI.lookup 175 = _), eqI, eval_add, eval_var, eval_var]
    change g 52 + g 174 = _
    rw [hg 52 (by decide), h174]
  have h176 : gOf σElemI env 176 = x.g 82 + BitVec.ofNat 64 (48 * t) := by
    rw [gOf_given' (rfl : σElemI.lookup 176 = _), sumsI, eval_add, eval_mul, eval_var, eval_var,
      eval_lit]
    change g 82 + g 174 * _ = _
    rw [hg 82 (by decide), h174, ← BitVec.ofNat_mul, show 24 * t * 2 = 48 * t by ring]
  have hreg' : (c1869.envAt k (gOf σElemI env) st'.data).regions = topoR x.c ++
      [(x.slot, 56), (x.c.X.it, 1)] ++ [(gOf σElemI env 175, 24), (gOf σElemI env 176, 24)] := by
    rw [show (c1869.envAt k (gOf σElemI env) st'.data).regions = c1869.regions (gOf σElemI env)
      from rfl, regsI hx (ex := [(175, 24), (176, 24)]) rfl hg', h152']
    rfl
  obtain ⟨h0', h10', h11'⟩ := regs0_10_11 hx (B := c1869) (ex := [(175, 24), (176, 24)]) rfl hg' h152'
    (k := k) (d := st'.data)
  have hb : ∀ r, (c1869.envAt k (gOf σElemI env) st'.data).base r =
      (((topoR x.c ++ [(x.slot, 56), (x.c.X.it, 1)] ++
        [(gOf σElemI env 175, 24), (gOf σElemI env 176, 24)])[r]?).map (·.1)).getD 0 :=
    fun r ↦ by unfold Env.base; rw [hreg']
  refine hA.nextF (H' := NoH) (P' := PI x (L1869 x.c x.g i t)) (B := c1869) hm hpc ok_w1863.1
    (fresh1869 hx hg' h152' hte hts h175 h176 (fun q hq ↦ hm.kept_ro hA.wf q (hk1 q (hx.hk1 q hq))))
    (fun q hq ↦ ?_)
    (fun q hq ↦ by
      rw [show c1869.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
      subst hq; exact align0 hx.he h0')
    (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_w1863.2.1 (h.elim id False.elim)))
    (PI.step rfl hA.p h0 h10 h11 (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (VTramp.writes_of_edgeOkF ok_w1863.1)) hm.df hσ
      ⟨L1863.keep (by decide) hA.p.2.2.2.2.2.2, hte, hts, h175, h176⟩)
  simp only [c1869, inlCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact slotI_eval (hg' 131 (by decide)) ((gOf_low hσ (j := 150) (by omega)).trans h150) h10'
  · exact it_eval h11' ((hg' 112 (by decide)).trans hx.g112)
  · show eqI.eval _ = _
    rw [hb, eqI, eval_add, eval_var, eval_var, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    change gOf σElemI env 52 + gOf σElemI env 174 = _
    rw [hg' 52 (by decide), gOf_keep' (j := 174) (by decide)]
    change x.g 52 + g 174 = _
    rw [h174, ← h175]
    rfl
  · show sumsI.eval _ = _
    rw [hb, sumsI, eval_add, eval_mul, eval_var, eval_var, eval_lit,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    change gOf σElemI env 82 + gOf σElemI env 174 * _ = _
    rw [hg' 82 (by decide), gOf_keep' (j := 174) (by decide)]
    change x.g 82 + g 174 * _ = _
    rw [h174, ← BitVec.ofNat_mul, show 24 * t * 2 = 48 * t by ring, ← h176]
    rfl

/-! ## A step -/

omit [Host] in
theorem succ_lt_of_sub_ne {a t : Nat} (h1 : t < a) (h2 : ¬ a - t = 1) : t + 1 < a := by omega
omit [Host] in
theorem succ_eq_of_sub_eq {a t : Nat} (h1 : t < a) (h2 : a - t = 1) : t + 1 = a := by omega

/-- **A step** (directive `1869`): `eq[t] · sums[t][0]` XORed into the accumulator, then the next
step, the next task or the end. -/
theorem edge1869 (hp : Placed WitnessProve.code k) (hx : x.Ok k) {i t : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1869 (PI x (L1869 x.c x.g i t)) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1863 (PI x (L1863 x.c i (t + 1))) g' st' ∨
      At2 k x.c.m0 2008 (Out x.c) NoH c1847 (PI x (L1847 x.c (i + 1))) g' st' ∨
      At2 k x.c.m0 2008 (Out x.c) NoH c1526 (PI x (L1526 x.c)) g' st') st := by
  have hP := hA.p
  obtain ⟨hg, -, h152, -, -, -, ⟨hil, hti, hti1, h171, h170, h172, h173, h174, h160, hacc⟩, hte, hts,
    h175, h176⟩ := hP
  set env := c1869.envAt k g st.data with henv
  have hreg : env.regions = topoR x.c ++ [(x.slot, 56), (x.c.X.it, 1)] ++
      [(g 175, 24), (g 176, 24)] := by
    rw [show env.regions = c1869.regions g from rfl, regsI hx (ex := [(175, 24), (176, 24)]) rfl hg,
      h152]
    rfl
  have h12 : env.base 12 = x.g 52 + BitVec.ofNat 64 (24 * t) := by
    rw [Env.base_eq (show env.regions[12]? = some (g 175, 24) by rw [hreg]; rfl), h175]
  have h13 : env.base 13 = x.g 82 + BitVec.ofNat 64 (48 * t) := by
    rw [Env.base_eq (show env.regions[13]? = some (g 176, 24) by rw [hreg]; rfl), h176]
  have hle := tasks_le hx
  have hnl := nM_lt hx.he
  have hi1 : (i + 1) * 512 ≤ tasksM x.c * 512 := Nat.mul_le_mul_right _ hil
  have hA1 : (i + 1) * 512 < 2 ^ 64 := by omega
  -- The product of the limbs the step loads: `eq[t]` and `sums[t][0]`.
  have hprod : VTramp.prodOf env 12 13 = stepV x.c t := by
    have hE : VTramp.limbsOf env 12 = (vM x.c).eqv t :=
      VTramp.limbs_of h12 (fun j hj ↦ by
        obtain ⟨b, hb, hin⟩ := eq_block hx hte hj
        exact elem_same hx hA.p hb hin) (hx.vinv.eq t hte)
    have hS : VTramp.limbsOf env 13 = (vM x.c).sumv t :=
      VTramp.limbs_of h13 (fun j hj ↦ by
        obtain ⟨b, hb, hin⟩ := sums_block hx hts hj
        exact elem_same hx hA.p hb hin) (hx.vinv.sums t hts)
    rw [VTramp.prodOf, hE, hS]
    rfl
  have hacc' : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σBodyI, σ.lookup q.1 = some q.2) →
      accOfIx accI (gOf σ env) = accT x.c (t + 1) := fun {σ} h ↦ by
    rw [VTramp.acc_σBodyOf env h, show accOfIx accI env.vars = accOfIx accI g from rfl, hacc,
      hprod, accT_succ]
  have hr9 : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 173) (.lit 1)) (.lit 0)).eval env =
      decide ((i + 1) * 512 - t = 1) := by
    rw [cond_eq, eval_sub, eval_var, eval_lit, eval_lit]
    change (g 173 - _ == _) = _
    rw [h173, VTramp.ofNat_sub_one (Nat.sub_pos_of_lt hti1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hA1)]
    by_cases h : (i + 1) * 512 - t = 1
    · rw [h]; rfl
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (by have := ofNat_inj (by omega) (by decide) he; omega)
  have hlast : (SBool.cmp .eq .W64 (.var 171) (.var 123)).eval env =
      decide (i + 1 = tasksM x.c) := by
    rw [cond_eq, eval_var, eval_var]
    change (g 171 == g 123) = _
    rw [h171, hg 123 (by decide), g123 hx]
    by_cases h : i + 1 = tasksM x.c
    · rw [h]; simp
    · rw [decide_eq_false h]
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ h (ofNat_inj (by omega) (by omega) he)
  have h170' : r14N.eval env = BitVec.ofNat 64 (24 * 512 * (i + 1)) := by
    rw [r14N, eval_add, eval_times24 ((hg 122 (by decide)).trans (g122 hx)), eval_var,
      show env.vars 170 = g 170 from rfl, h170, ← BitVec.ofNat_add]
    congr 1
    ring
  refine At2.walk hp hA w1869 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
    fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The next step.
    have hc1 := hc.1
    change SBool.eval env _ = _ at hc1
    have hL : ¬ (i + 1) * 512 - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_true', decide_eq_false_iff_not] using hc1
    have ha : i * 512 ≤ t + 1 := Nat.le_succ_of_le hti
    have hb : t + 1 < (i + 1) * 512 := succ_lt_of_sub_ne hti1 hL
    refine .done _ ⟨_, .inl (nextI hx (exA := [(175, 24), (176, 24)]) rfl rfl rfl rfl hA hm hpc
      ok_w1869_step.1 ok_w1869_step.2 (by decide) ⟨hil, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_,
        hacc' (by decide)⟩)⟩
    · rw [gOf_keep' (by decide)]; exact h171
    · rw [gOf_keep' (by decide)]; exact h170
    · rw [gOf_given' (rfl : σStepI.lookup 172 = _), eval_add, eval_var, eval_lit]
      change g 172 + _ = _
      rw [h172, ← BitVec.ofNat_add]
    · rw [gOf_given' (rfl : σStepI.lookup 173 = _), eval_sub, eval_var, eval_lit]
      change g 173 - _ = _
      rw [h173, VTramp.ofNat_sub_one (Nat.sub_pos_of_lt hti1)
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hA1)]
      congr 1
    · rw [gOf_given' (rfl : σStepI.lookup 174 = _), eval_add, eval_var, eval_lit]
      change _ + g 174 = _
      rw [h174, ← BitVec.ofNat_add]
      congr 1
      ring
    · rw [gOf_keep' (by decide)]; exact h160
  · -- The last task's last step: the end.
    have hc1 := hc.1
    have hc2 := hc.2.1
    change SBool.eval env _ = _ at hc1 hc2
    have hl : i + 1 = tasksM x.c := by simpa only [hlast, decide_eq_true_eq] using hc1
    have hL : (i + 1) * 512 - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_false', decide_eq_true_eq] using hc2
    refine .done _ ⟨_, .inr (.inr (nextI hx (exA := [(175, 24), (176, 24)]) rfl rfl rfl rfl hA hm
      hpc ok_w1869_end.1 ok_w1869_end.2 (by decide)
      ⟨by rw [gOf_keep' (by decide)]; exact h160, ?_⟩))⟩
    rw [hacc' (by decide), ← hl, succ_eq_of_sub_eq hti1 hL]
  · -- A task's last step: the next task.
    have hc1 := hc.1
    have hc2 := hc.2.1
    change SBool.eval env _ = _ at hc1 hc2
    have hl : ¬ i + 1 = tasksM x.c := by simpa only [hlast, decide_eq_false_iff_not] using hc1
    have hL : (i + 1) * 512 - t = 1 := by
      simpa only [cond_not, hr9, Bool.not_eq_false', decide_eq_true_eq] using hc2
    have hi2 : i + 1 < tasksM x.c := Nat.lt_of_le_of_ne hil hl
    refine .done _ ⟨_, .inr (.inl (nextI hx (exA := [(175, 24), (176, 24)]) rfl rfl rfl rfl hA hm
      hpc ok_w1869_next.1 ok_w1869_next.2 (by decide) ⟨hi2, ?_, ?_, ?_, ?_⟩))⟩
    · rw [gOf_keep' (by decide)]; exact h171
    · rw [gOf_given' (rfl : σNextI.lookup 170 = _)]; exact h170'
    · rw [gOf_keep' (by decide)]; exact h160
    · rw [hacc' (by decide), succ_eq_of_sub_eq hti1 hL]

/-! ## The loops -/

/-- **A task's steps**: from step `t` of task `i`, to the next task, the end or a panic. -/
theorem steps (hp : Placed WitnessProve.code k) (hx : x.Ok k) : ∀ n {i t : Nat}
    {g : Nat → BitVec 64} {st : MachineState}, (i + 1) * 512 - t = n →
    At2 k x.c.m0 2008 (Out x.c) NoH c1863 (PI x (L1863 x.c i t)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1847 (PI x (L1847 x.c (i + 1))) g' st' ∨
      At2 k x.c.m0 2008 (Out x.c) NoH c1526 (PI x (L1526 x.c)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i t g st hn hA
    have hlt := hA.p.2.2.2.2.2.2.2.2.1
    refine Eventually.bind (edge1863 hp hx hA) fun st1 h1 ↦
      h1.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, hB⟩ ↦ ?_
    refine Eventually.bind (edge1869 hp hx hB) fun st2 ⟨_, h2⟩ ↦ ?_
    rcases h2 with h2 | h2 | h2
    · exact ih ((i + 1) * 512 - (t + 1)) (by omega) rfl h2
    · exact .done _ (.inr ⟨_, .inl h2⟩)
    · exact .done _ (.inr ⟨_, .inr h2⟩)

/-- **The tasks**: from task `i`'s start to the end or a panic. -/
theorem tasks (hp : Placed WitnessProve.code k) (hx : x.Ok k) : ∀ n {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}, tasksM x.c - i = n →
    At2 k x.c.m0 2008 (Out x.c) NoH c1847 (PI x (L1847 x.c i)) g st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1526 (PI x (L1526 x.c)) g' st') st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i g st hn hA
    have hil := hA.p.2.2.2.2.2.2.1
    refine Eventually.bind (edge1847 hp hx hA) fun st1 ⟨_, h1⟩ ↦ ?_
    refine Eventually.bind (steps hp hx _ rfl h1) fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨_, h2 | h2⟩
    · exact .done _ (.inl h2)
    · exact ih (tasksM x.c - (i + 1)) (by omega) rfl h2
    · exact .done _ (.inr ⟨_, h2⟩)

/-- **The loops**: from the accumulator ready to the end or a panic. -/
theorem loops (hp : Placed WitnessProve.code k) (hx : x.Ok k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.c.m0 2008 (Out x.c) NoH c1830 (PI x L1830) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1526 (PI x (L1526 x.c)) g' st') st :=
  (edge1830 hp hx hA).bind fun _ ⟨_, h⟩ ↦ tasks hp hx _ rfl h

end

end ProverX64V3Clmul.KeccakGkr.Prove
