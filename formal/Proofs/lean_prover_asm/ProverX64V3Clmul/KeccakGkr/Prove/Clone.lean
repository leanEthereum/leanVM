module

public import ProverX64V3Clmul.KeccakGkr.Prove.Copies
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s weights' clone and the `mu` table's `malloc` (x86-64)

From the point written (`c144`) to the `mu` table's `malloc` (`c199`): `output.weights.clone()`
(`malloc` returning at `c156`, `memcpy` at `c163`, nothing for no weight), the third division
`24 / depth` (`c181` to `c182`), `first_claim`'s two assertions (the point's length, `1600`
weights; stops otherwise) and `malloc(384)`.

- `wBl`, `clBl`: the clone's block (none for no weight), and the run's blocks with it;
- `P156`, `P170`, `P181`, `P182`, `P199`: the facts at the cuts;
- `weights_vec`: the output's weights at the entry, read bytes;
- `c144_step`, `c156_step`, `c163_step`, `c170_step`, `c181_step`, `c182_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (ElemsAt SliceAt F192At NatAt)

@[expose] public section

variable [Kraken.Labels]

/-- The weights' clone's block (ghost `43`): none for no weight. -/
def wBl (c : Call) (g : Nat → BitVec 64) : List Region :=
  if c.output.weights.length = 0 then [] else [(g 43, 24 * c.output.weights.length)]

/-- The run's blocks with the clone. -/
def clBl (c : Call) (g : Nat → BitVec 64) : List Region := wBl c g ++ ptBl c g

/-- The values from the point on: the point, then the clone. -/
def vs170 (c : Call) (g : Nat → BitVec 64) : List (Nat × List LeanVM.Parameters.E) :=
  [((g 38).toNat, pointM c), ((g 43).toNat, c.output.weights)]

/-- **After the clone's `malloc`** (`c156`): the weights' length and buffer (ghosts `44`, `45`),
at least one weight; the clone (`43`) null, or a block of the run. -/
structure P156 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  g44 : g 44 = BitVec.ofNat 64 c.output.weights.length
  g45 : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 45).toNat c.output.weights
  ne : c.output.weights.length ≠ 0
  res : (g 43 = 0 ∧ PV c (ptBl c g) [((g 38).toNat, pointM c)] g d) ∨
    (g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0 ∧
      PV c ((g 43, 24 * c.output.weights.length) :: ptBl c g) [((g 38).toNat, pointM c)] g d)

/-- **The weights cloned** (`c163`, `c170`): the clone's pointer nonzero and `8`-aligned
(`malloc`'s, or the empty `Vec`'s dangling `8`). -/
def P170 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG c g ∧ g 44 = BitVec.ofNat 64 c.output.weights.length ∧ (g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0) ∧
    PV c (clBl c g) (vs170 c g) g d

/-- **Before the third division** (`c181`): `depth` at most `12`, AX `24` (ghost `59`), the
quotient's ghost `46`. -/
def P181 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P170 c g d ∧ c.w.shape.depth ≤ 12 ∧ g 46 = BitVec.ofNat 64 (24 / c.w.shape.depth) ∧
    g 59 = 24#64

/-- **After it** (`c182`). -/
def P182 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P170 c g d ∧ g 46 = BitVec.ofNat 64 (24 / c.w.shape.depth)

/-- **After the `mu` table's `malloc`** (`c199`): `1600` weights; the table (ghost `47`) null, or
a block of the run of `384` bytes. -/
structure P199 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  pg : PG c g
  w1600 : c.output.weights.length = 1600
  al43 : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0
  res : (g 47 = 0 ∧ PV c (clBl c g) (vs170 c g) g d) ∨
    (g 47 ≠ 0 ∧ (g 47).toNat % 8 = 0 ∧ PV c ((g 47, 384) :: clBl c g) (vs170 c g) g d)

end

/-! ## Facts -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The third division, `divb %cl`. -/
theorem code_181 : WitnessProve.code[181]? = some (divbDir .rcx) := by heavy_decide

/-- **The output's weights** at the entry: their buffer at `R9 + 32`, their length at `R9 + 40`,
read bytes. -/
theorem weights_vec (he : Entry c) : ∃ wptr : Nat,
    NatAt c.Rd c.m0.dmem (reg c.m0 .r9 + BitVec.ofNat 64 32) 8 wptr ∧
    NatAt c.Rd c.m0.dmem (reg c.m0 .r9 + BitVec.ofNat 64 40) 8 c.output.weights.length ∧
    SliceAt 24 8 (F192At c.Rd) c.m0.dmem wptr c.output.weights ∧
    c.output.weights.length < 2 ^ 63 := by
  obtain ⟨wcap, wptr, -, hp, hl, hle, hcap, hsl⟩ := he.output.2.1
  simp only [ProverAsm.Statement.at', add_add_ofNat] at hp hl
  exact ⟨wptr, hp, hl, hsl, by omega⟩

/-- `PV` with other ghosts: the same at `30`, `31`, `35` to `37`. -/
theorem PV.regh {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g g' : Nat → BitVec 64} {d : MachineData} (h : PV c bl vs g d)
    (hk : ∀ i ∈ [30, 31, 35, 36, 37], g' i = g i) : PV c bl vs g' d := h.congr hk

omit [Kraken.Labels] in
/-- `PG` with other ghosts, the same at `38` to `41`. -/
theorem PG.regh {g g' : Nat → BitVec 64} (h : PG c g) (hk : ∀ i ∈ [38, 39, 40, 41], g' i = g i) :
    PG c g' := by
  have h38 := hk 38 (by simp); have h39 := hk 39 (by simp)
  have h40 := hk 40 (by simp); have h41 := hk 41 (by simp)
  exact ⟨h39.trans h.g39, h40.trans h.g40, by rw [h41]; exact h.inst, by rw [h38]; exact h.ne,
    by rw [h38]; exact h.al⟩

omit [Kraken.Labels] in
theorem segBl_regh {g g' : Nat → BitVec 64} (hk : ∀ i ∈ [35, 36], g' i = g i) :
    segBl c g' = segBl c g := segBl_congr (hk 35 (by simp)) (hk 36 (by simp))

omit [Kraken.Labels] in
theorem ptBl_regh {g g' : Nat → BitVec 64} (hk : ∀ i ∈ [35, 36, 38], g' i = g i) :
    ptBl c g' = ptBl c g := by
  unfold ptBl
  rw [hk 38 (by simp), segBl_regh fun i hi ↦ hk i (by simp at hi ⊢; omega)]

/-- `PV` at a state with the same memory and direction flag. -/
theorem PV.of_dmem (he : Entry c) {bl : List Region} {vs : List (Nat × List LeanVM.Parameters.E)}
    {g : Nat → BitVec 64} {d d' : MachineData} (h : PV c bl vs g d)
    (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    PV c bl vs g d' :=
  h.write he hsg (by rw [hd]; exact fun _ h ↦ h) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd])
    (fun _ h ↦ h.elim) hdf

theorem ne1600_cond {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 x (.lit 1600))).eval env = !decide (a = 1600) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, hx, low_W64]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha] at this
    exact this
  · intro h; subst h; rfl

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : Call}

/-- The output claim's region (`4`) of a cut over the entry's regions, and its words there. -/
theorem out_load (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hE : OnEntry A) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : Sponge} {σc : RtState} (hrun : RunAt c lines bl sp σc st.data)
    {o v : Nat} (hv : NatAt c.Rd c.m0.dmem (reg c.m0 .r9 + BitVec.ofNat 64 o) 8 v) :
    (Sym.load 4 o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 v := by
  have h4 : (A.envAt k g st.data).regions[4]? = some (reg c.m0 .r9, 96) := by
    rw [regions_onEntry hA hE]; rfl
  exact load_of_wordAt (by rw [Env.base_eq h4]) (wordAt_of_natAt (natAt_rd he hrun hv))

/-- **From `c144`**: no weight, at `c170`; or the clone's `malloc`, at `c156`. -/
theorem c144_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c144 (P143 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k c.m0 2008 (Out c) NoH c156 (P156 c) g' st' (rtRel (RelC c))) ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, hV⟩ := hA.p
  obtain ⟨wptr, hwp, hwl, hwsl, hw63⟩ := weights_vec he
  obtain ⟨lines0, σ0, hrun0⟩ := hV.pk.run
  let env := c144.envAt k g st.data
  have hl40 : (Sym.load 4 40 8).eval env = BitVec.ofNat 64 c.output.weights.length :=
    out_load he hA ⟨rfl, rfl⟩ hrun0 hwl
  have hl32 : (Sym.load 4 32 8).eval env = BitVec.ofNat 64 wptr :=
    out_load he hA ⟨rfl, rfl⟩ hrun0 hwp
  have hsg : ∀ b ∈ segBl c g, b ∈ ptBl c g := fun b hb ↦ List.mem_cons_of_mem _ hb
  have hwptr : wptr < 2 ^ 64 := Nat.lt_of_lt_of_le hwp.1 (by norm_num)
  obtain ⟨wz, r1, rd1, wW⟩ := w144_ok
  refine At2.walk hp hA w144 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no weight
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .load 4 40 8) hl40 (by omega)] at h0
    simp only [decide_eq_true_eq] at h0
    refine .done _ (.inr ⟨_, edge_step (B := c170) he hA rfl hm hpc wz e170a e170a_cov
      (by decide) rfl (by decide) rfl rfl fun hk hs hdf ↦ ?_⟩)
    have hV' := hV.write he hsg hk hs (fun p hp ↦ hp) hdf
    set g' := gOf [(43, .lit 8), (44, .load 4 40 8)] env
    have hk' : ∀ i, i ≠ 43 → i ≠ 44 → g' i = g i := fun i h1 h2 ↦ gOf_keep fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Ne.symm h1
      · exact Ne.symm h2
    have hkg : ∀ i ∈ [30, 31, 35, 36, 37], g' i = g i := fun i hi ↦ hk' i
      (by simp at hi; omega) (by simp at hi; omega)
    have hpb : ptBl c g' = ptBl c g := ptBl_regh fun i hi ↦ hk' i
      (by simp at hi; omega) (by simp at hi; omega)
    have h43 : g' 43 = BitVec.ofNat 64 8 := rfl
    have h44 : g' 44 = BitVec.ofNat 64 c.output.weights.length := hl40
    have hwb : wBl c g' = [] := by unfold wBl; simp [h0]
    refine ⟨hG.regh fun i hi ↦ hk' i (by simp at hi; omega) (by simp at hi; omega), h44,
      ⟨by rw [h43]; decide, by rw [h43]; rfl⟩, ?_⟩
    rw [clBl, hwb, List.nil_append, hpb]
    have hw0 : c.output.weights = [] := List.eq_nil_of_length_eq_zero h0
    refine ⟨(hV'.regh hkg).pk, hV'.pos, fun v hv ↦ ?_, fun q ⟨v, hv, i, hi, hq⟩ ↦ ?_⟩
    · simp only [vs170, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [hk' 38 (by decide) (by decide)]
        exact hV'.vals _ List.mem_cons_self
      · rw [hw0]
        exact ⟨by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact (g' 43).isLt.le,
          fun i hi ↦ absurd hi (by simp)⟩
    · simp only [vs170, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · rw [hk' 38 (by decide) (by decide)] at hq
        exact hV'.inBl q ⟨_, List.mem_cons_self, i, hi, hq⟩
      · simp only [hw0, List.length_nil, Nat.mul_zero] at hi
        omega
  · -- the clone's `malloc`
    have h0 := hc.1
    simp only at h0
    rw [zero_cond (x := .load 4 40 8) hl40 (by omega)] at h0
    simp only [decide_eq_false_iff_not] at h0
    have hrdi : (reg st1.data .rdi).toNat = 24 * c.output.weights.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rd1, times24_eval hl40,
        toNat_ofNat_lt (by have := hwsl.2.2.1; omega)]
    refine (malloc_step (B := c156) he hmal hA rfl ⟨rfl, rfl⟩ hV hsg hm hpc wW r1 e156 e156_cov
      rfl (by decide) rfl rfl (by decide) (by rw [hrdi]; omega) fun d hdf _ _ hres ↦ ?_).mono
      fun _ h ↦ .inl ⟨_, h⟩
    set g' := gC σ156 [(.rax, 43)] [] env d
    have hk' : ∀ i, i ≠ 43 → i ≠ 44 → i ≠ 45 → g' i = g i := fun i h1 h2 h3 ↦
      gC_keep (fun q hq ↦ by
        simp only [σ156, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Ne.symm h2
        · exact Ne.symm h3) (fun q hq ↦ by
          simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm h1) fun q hq ↦ by cases hq
    have hpb : ptBl c g' = ptBl c g := ptBl_regh fun i hi ↦ hk' i
      (by simp at hi; omega) (by simp at hi; omega) (by simp at hi; omega)
    have h38 := hk' 38 (by decide) (by decide) (by decide)
    refine ⟨hG.regh fun i hi ↦ hk' i (by simp at hi; omega) (by simp at hi; omega)
        (by simp at hi; omega), hl40, by
          rw [show g' 45 = BitVec.ofNat 64 wptr from hl32, toNat_ofNat_lt hwptr]; exact hwsl,
      h0, ?_⟩
    rw [hpb, h38]
    rw [hrdi] at hres
    exact hres


/-- **From `c156`**: a null clone stops; otherwise the `memcpy` of the weights, at `c163`. -/
theorem c156_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmc : MemcpySpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c156 (P156 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c163 (P170 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r0, r1, c2, c3, c4, cW⟩ := w156_ok
  refine At2.walk hp hA w156 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  let env := c156.envAt k g st.data
  have hne : g 43 ≠ 0 := by
    have h0 := hc.1
    simp only at h0
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0)).eval env =
        decide ((g 43).toNat = 0) := by
      rw [zero_cond (x := .var 43) (a := (g 43).toNat)
        (by show g 43 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 43).isLt]
    rw [hz] at h0
    simp only [decide_eq_false_iff_not] at h0
    exact fun h ↦ h0 (by rw [h]; rfl)
  obtain ⟨-, hal, hV⟩ : g 43 ≠ 0 ∧ (g 43).toNat % 8 = 0 ∧
      PV c ((g 43, 24 * c.output.weights.length) :: ptBl c g) [((g 38).toNat, pointM c)] g
        st.data := by
    rcases hP.res with ⟨h0, -⟩ | h
    · exact absurd h0 hne
    · exact h
  have hG := hP.pg
  have hw63 := (weights_vec he).choose_spec.2.2.2
  have hwne := hP.ne
  have hwsl := hP.g45
  have hb0 := region0 hA (A := c156) rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hsg : ∀ b ∈ segBl c g, b ∈ (g 43, 24 * c.output.weights.length) :: ptBl c g :=
    fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hV1 := hV.write he hsg (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf cW)
    (fun p hp ↦ lim0_stack he hb0 hp) hm.df
  obtain ⟨lines, σc, hrun1⟩ := hV1.pk.run
  have hwn : 24 * c.output.weights.length < 2 ^ 64 := by have := hwsl.2.2.1; omega
  have rdi : reg st1.data .rdi = g 43 := hm.regs .rdi _ c2
  have rsi : reg st1.data .rsi = g 45 := hm.regs .rsi _ c3
  have hn : (reg st1.data .rdx).toNat = 24 * c.output.weights.length := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ c4, times24_eval (env := env) (x := .var 44) hP.g44,
      toNat_ofNat_lt hwn]
  have hbl : (g 43, 24 * c.output.weights.length) ∈
      (g 43, 24 * c.output.weights.length) :: ptBl c g := List.mem_cons_self
  have hnwB := hrun1.blockNw hbl
  unfold NoWrap at hnwB
  simp only at hnwB
  have hdst : ∀ p, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat p →
      InRange (g 43) (24 * c.output.weights.length) p := fun p hp ↦ by
    rw [rdi, hn] at hp; exact hp
  -- the weights' bytes: read bytes
  have hsrc : ∀ i < 24 * c.output.weights.length,
      (st1.data.dmem.get? (g 45 + BitVec.ofNat 64 i)).isSome ∧
        (∀ b ∈ (g 43, 24 * c.output.weights.length) :: ptBl c g,
          ¬InRange b.1 b.2 (g 45 + BitVec.ofNat 64 i)) ∧
        st1.data.dmem.get? (g 45 + BitVec.ofNat 64 i) =
          c.m0.dmem.get? (g 45 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hb := sliceE_byte hwsl hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    obtain ⟨h1, h2⟩ := hrun1.rdByte he hb.2 hb.1
    exact ⟨h1, h2, hrun1.rd_get he hb.2 hb.1⟩
  -- the point's bytes: in its block, apart from the clone's
  have hpt : ∀ p, ValByte [((g 38).toNat, pointM c)] p →
      InRange (g 38) (24 * ptLen c) p := fun p ⟨v, hv, i, hi, hq⟩ ↦ by
    rw [List.mem_singleton] at hv
    subst hv hq
    rw [pointM_length he] at hi
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact inRange_of_lt _ hi
  have hptB : (g 38, 24 * ptLen c) ∈ ptBl c g := List.mem_cons_self
  refine (memcpy_step (B := c163) he hmc hA rfl hV hsg hm hpc cW r1
      (List.mem_singleton_self _) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) e163 e163_cov rfl (by decide) rfl rfl ?_
      (fun p hp ↦ .inr ⟨⟨_, hbl, hdst p hp⟩,
        fun b hb ↦ hrun1.headApart hV1.pk.disj (List.mem_cons_of_mem _ hb) (hdst p hp),
        fun hv ↦ hrun1.headApart hV1.pk.disj hptB (hdst p hp) (hpt p hv)⟩)
      (fun d hVd hcopy hsame ↦ ⟨hG, hP.g44, ⟨hne, hal⟩, ?_⟩)).mono fun _ h ↦ .inr ⟨_, h⟩
  · -- the precondition
    refine memcpyPre_mk (hrun1.rtPre he hr1).1 (fun i hi ↦ ?_) (fun i hi ↦ ?_) ?_ ?_
      (by rw [hn]; omega) (fun i hi hin ↦ ?_) (fun i hi hin ↦ ?_)
    · exact (hrun1.block_off hbl (hdst _ (inRange_of_lt _ hi))).2
    · rw [rsi]; rw [hn] at hi; exact (hsrc i hi).1
    · rw [rdi, hn]; unfold NoWrap; omega
    · rw [rsi, hn]
      have := hwsl.2.2.1
      unfold NoWrap; omega
    · rw [rsi] at hin; rw [hn] at hi
      exact (hsrc i hi).2.1 _ hbl (hdst _ hin)
    · exact hrun1.stackByte he (retByte he hr1 hi) _ hbl (hdst _ hin)
  · -- `P170`: the clone holds the weights
    have hwb : wBl c g = [(g 43, 24 * c.output.weights.length)] := by
      unfold wBl; simp [hP.ne]
    rw [clBl, hwb, List.singleton_append]
    refine ⟨hVd.pk, hVd.pos, fun v hv ↦ ?_, fun q hq ↦ ?_⟩
    · simp only [vs170, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hVd.vals _ List.mem_cons_self
      · refine elemsE_copy hwsl.2.2 (by omega)
          fun i hi ↦ ?_
        have := hcopy i (by rw [hn]; exact hi)
        rw [rdi, rsi, (hsrc i hi).2.2] at this
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact this
    · obtain ⟨v, hv, i, hi, rfl⟩ := hq
      simp only [vs170, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact hVd.inBl _ ⟨_, List.mem_cons_self, i, hi, rfl⟩
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
        exact ⟨_, hbl, inRange_of_lt _ hi⟩

/-- **From `c163`**: to `c170`. -/
theorem c163_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c163 (P170 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hG, h44, h43, hV⟩ := hA.p
  refine At2.walk hp hA w163 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, edge_step (B := c170) he hA rfl hm hpc w163_ok e170b e170b_cov
    (fun q hq ↦ by cases hq) rfl (by decide) rfl rfl fun hk hs hdf ↦
      ⟨hG, h44, h43, hV.write he (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb))
        hk hs (fun p hp ↦ hp) hdf⟩⟩


/-- `P170` with other ghosts, the same at `30`, `31`, `35` to `41`, `43`, `44`. -/
theorem P170.regh {g g' : Nat → BitVec 64} {d : MachineData} (h : P170 c g d)
    (hk : ∀ i ∈ [30, 31, 35, 36, 37, 38, 39, 40, 41, 43, 44], g' i = g i) : P170 c g' d := by
  obtain ⟨hG, h44, h43, hV⟩ := h
  have hcl : clBl c g' = clBl c g := by
    unfold clBl wBl
    rw [ptBl_regh fun i hi ↦ hk i (by simp at hi ⊢; omega), hk 43 (by simp)]
  have hvs : vs170 c g' = vs170 c g := by
    unfold vs170; rw [hk 38 (by simp), hk 43 (by simp)]
  refine ⟨hG.regh fun i hi ↦ hk i (by simp at hi ⊢; omega), (hk 44 (by simp)).trans h44,
    by rw [hk 43 (by simp)]; exact h43, ?_⟩
  rw [hcl, hvs]
  exact hV.regh fun i hi ↦ hk i (by simp at hi ⊢; omega)

/-- The `mu` table's `malloc` from a cut with `P170`, the weights `1600`: at `c199`. -/
theorem mu_malloc (he : Entry c) (hmal : MallocSpec c.rt c.S) {A : Cut2}
    {PA : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH A PA g st (rtRel (RelC c))) (hA0 : A.rs[0]? = some (17, 2016))
    (hE : OnEntry A) (hP : P170 c g st.data) (hw : c.output.weights.length = 1600) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" 199))
    (hW : writesWithin S lim0 = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (hrdi : S.reg .rdi = some (.lit 384))
    (hok : callOk2 [] [(.rax, 47)] [] A c199 8 S lim0 [cstk] [] = true)
    (hcv : (A.dirty ++ lim0 ++ [cstk]).all (covered [] (exOf [(.rax, 47)] []) A c199) = true) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g' st' (rtRel (RelC c))) st1 := by
  obtain ⟨hG, h44, h43, hV⟩ := hP
  have hn : (reg st1.data .rdi).toNat = 384 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; rfl
  refine (malloc_step (B := c199) he hmal hA hA0 hE hV
      (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) hm hpc hW hrsp hok hcv rfl
      (by decide) rfl rfl (by decide) (by rw [hn]; omega) fun d _ _ _ hres ↦ ?_).mono
    fun _ h ↦ ⟨_, h⟩
  set g' := gC [] [(.rax, 47)] [] (A.envAt k g st.data) d
  have hk' : ∀ i, i ≠ 47 → g' i = g i := fun i h1 ↦
    gC_keep (fun q hq ↦ by cases hq) (fun q hq ↦ by
      simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm h1) fun q hq ↦ by cases hq
  have hcl : clBl c g' = clBl c g := by
    unfold clBl wBl
    rw [ptBl_regh fun i hi ↦ hk' i (by simp at hi; omega), hk' 43 (by decide)]
  have hvs : vs170 c g' = vs170 c g := by
    unfold vs170; rw [hk' 38 (by decide), hk' 43 (by decide)]
  refine ⟨hG.regh fun i hi ↦ hk' i (by simp at hi; omega), hw,
    by rw [hk' 43 (by decide)]; exact h43, ?_⟩
  rw [hcl, hvs]
  rw [hn] at hres
  exact hres

/-- **From `c170`**: the third division (`depth` at most `12`), the `mu` table's `malloc`, or a
stop (an assertion of `first_claim`). -/
theorem c170_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c170 (P170 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ g', At2 k c.m0 2008 (Out c) NoH c181 (P181 c) g' st' (rtRel (RelC c))) ∨
        ∃ g', At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨hG, h44, h43, hV⟩ := hP
  obtain ⟨hd0, hd24, hdvd⟩ := depth_facts he
  have hw63 := (weights_vec he).choose_spec.2.2.2
  obtain ⟨w0, r1, r2, r3, rd3, wW3⟩ := w170_ok
  let env := c170.envAt k g st.data
  have h30 : g 30 = BitVec.ofNat 64 c.w.shape.depth := hV.pk.g30
  have hle : (SBool.or (.cmp .ult .W64 (.var 30) (.lit 12))
      (.cmp .eq .W64 (.var 30) (.lit 12))).eval env = decide (c.w.shape.depth ≤ 12) :=
    le_cond h30 (by omega) (by decide)
  have h44e : (Sym.var 44).eval env = BitVec.ofNat 64 c.output.weights.length := h44
  refine At2.walk hp hA w170 ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r2 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the third division
    have h1 := hc.1
    simp only at h1
    rw [hle, decide_eq_true_eq] at h1
    refine .done _ (.inr (.inl ⟨_, edge_step (B := c181) he hA rfl hm hpc w0 e181 e181_cov
      (fun q hq ↦ by
        simp only [σ181, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide) rfl (by decide) rfl rfl fun hk hs hdf ↦ ?_⟩))
    set g' := gOf (σ181 (regOf w170.S0 .rax)) env
    have hk' : ∀ i, i ≠ 59 → i ≠ 46 → g' i = g i := fun i h1 h2 ↦ gOf_keep fun q hq ↦ by
      simp only [σ181, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Ne.symm h1
      · exact Ne.symm h2
    refine ⟨P170.regh ⟨hG, h44, h43, hV.write he
        (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) hk hs (fun p hp ↦ hp)
        hdf⟩ fun i hi ↦ hk' i (by simp at hi; omega) (by simp at hi; omega), h1,
      quotS_eval h30 hdvd hd0, isZ24_eval w170_z⟩
  · -- the `mu` table's `malloc`
    have h1 := hc.1
    simp only at h1
    rw [ne1600_cond h44e (by omega)] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    exact (mu_malloc he hmal hA rfl ⟨rfl, rfl⟩ hA.p h1 hm hpc wW3 r3 rd3 e199a e199a_cov).mono
      fun _ h ↦ .inr (.inr h)

/-- **The third division**, to `c182`. -/
theorem c181_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c181 (P181 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c182 (P182 c) g st' (rtRel (RelC c))) st := by
  obtain ⟨⟨hG, h44, h43, hV⟩, -, h46, h59⟩ := hA.p
  exact div_step (j := 46) (r := .rcx) hp he code_181 rfl rfl (Nat.le_refl _) rfl rfl rfl e182
    e182_cov hA hV.pk.g30 h46 (by rw [hA.m.regs .rax (.var 59) rfl]; exact h59)
    fun d hd hdf ↦ ⟨⟨hG, h44, h43, hV.of_dmem he
      (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) hd hdf⟩, h46⟩

/-- **From `c182`**: the `mu` table's `malloc`, or a stop. -/
theorem c182_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c182 (P182 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c199 (P199 c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨hP, -⟩ := hA.p
  have hw63 := (weights_vec he).choose_spec.2.2.2
  obtain ⟨r0, r1, r2, rd2, wW2⟩ := w182_ok
  have h44e : (Sym.var 44).eval (c182.envAt k g st.data) =
      BitVec.ofNat 64 c.output.weights.length := hP.2.1
  refine At2.walk hp hA w182 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r1 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  have h1 := hc.1
  simp only at h1
  rw [ne1600_cond h44e (by omega)] at h1
  simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
  exact (mu_malloc he hmal hA rfl ⟨rfl, rfl⟩ hP h1 hm hpc wW2 r2 rd2 e199b e199b_cov).mono
    fun _ h ↦ .inr h

end

end ProverX64V3Clmul.KeccakGkr.Prove
