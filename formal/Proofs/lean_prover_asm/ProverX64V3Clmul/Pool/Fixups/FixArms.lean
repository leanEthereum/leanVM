module

public import ProverX64V3Clmul.Pool.Fixups.Count
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public import ProverX64V3Clmul.Pool.Fixups.Panic

/-!
# A fixup's arms and count (x86-64)

From the jump table's arm for a fixup's table to the fixup's end:

- `FSame m st0 st`: `st` keeps `st0`'s memory but the frame below region offset `64` (the
  delta's `u32` and the three counts' addresses), RSP, the frame mapped and the direction flag;
- `AtCnt`: at the count's update (`L32`, directive `277`), RDI the count's address, the delta in
  the frame's `u32` at region offset `20`, the registers `segKeep` and R8 as at the fixup's head;
- `cnt_step`: from `AtCnt`, the count's update (`cnt_spec`) to `FixPost`, the fixup done;
- `arm24_spec`, `armSet_spec`, `armK_spec`: from an arm, `AtCnt` with the count `CountAt` names.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02
open ProverAsm.Runtime (EnvIn walk_thenIn WordAt AtStop wordOf rmw32 get?_rmw32 wordOf_congr)
open ProverAsm.Model.Segments (Fixup)

@[expose] public section

/-- The frame's byte at region offset `o`. -/
abbrev fr (m : MachineData) (o : Nat) : BitVec 64 := stackBelow m 208 + BitVec.ofNat 64 o

/-- The registers a fixup keeps. -/
def segKeep : List Reg64 := [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r12, .r13]

/-- `st` keeps `st0`'s memory but the frame below region offset `64`, RSP at the frame's offset
`8`, the frame mapped, and the direction flag. -/
structure FSame (m st0 st : MachineData) : Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = st0.dmem.get? q
  hi : ∀ j, 64 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df

/-- At the count's update: RDI the count's address `a`, the delta `δ` in the frame's `u32` at
region offset `20`, `segKeep` and R8 as in `st0`. -/
structure AtCnt (m st0 : MachineData) (a : BitVec 64) (δ : Nat) (st : MachineData) : Prop where
  same : FSame m st0 st
  rdi : reg st .rdi = a
  delta : WordAt st.dmem (fr m 20) 4 δ
  regs : ∀ r ∈ segKeep, reg st r = reg st0 r
  r8 : reg st .r8 = reg st0 .r8

/-- A fixup done from `st0`: memory outside the frame `rmw32 a δ` of `st0`'s, the frame from
region offset `64`, RSP, the frame mapped, the direction flag and `segKeep` as in `st0`, R8 12 past
`st0`'s. -/
structure FixPost (m st0 : MachineData) (a : BitVec 64) (δ : Nat) (st : MachineData) : Prop where
  out : ∀ q, ¬ InFrame m q → st.dmem.get? q = (rmw32 a δ st0.dmem).get? q
  hi : ∀ j, 64 ≤ j → j < 216 → st.dmem.get? (fr m j) = st0.dmem.get? (fr m j)
  rsp : rspOf st = stackBelow m 200
  frame : Mapped st.dmem (stackBelow m 208) 216
  df : st.df = st0.df
  regs : ∀ r ∈ segKeep, reg st r = reg st0 r
  r8 : reg st .r8 = reg st0 .r8 + 12#64

/-- At an arm, for the fixup `f` from its head `st0`: `dispKeep` as in `st0`, RDX `st0`'s R9, R8
`st0`'s, RDI the count's place, R14 the row's chunk, R15 the row, the delta in the frame. -/
structure AtArm (m st0 : MachineData) (f : Fixup) (δ : Nat) (st : MachineData) : Prop where
  same : FSame m st0 st
  regs : ∀ r ∈ dispKeep, reg st r = reg st0 r
  rdx : reg st .rdx = reg st0 .r9
  r8 : reg st .r8 = reg st0 .r8
  rdi : reg st .rdi = BitVec.ofNat 64 f.field
  r14 : reg st .r14 = BitVec.ofNat 64 (f.row / 2 ^ 14)
  r15 : reg st .r15 = BitVec.ofNat 64 f.row
  delta : WordAt st.dmem (fr m 20) 4 δ
  rowLt : f.row < 2 ^ 32

/-- A chunk's entry's buffer and length: 16 bytes, `24·c + 8` past the chunks' buffer `cp`. -/
abbrev entAddr (cp : BitVec 64) (c : Nat) : BitVec 64 := cp + BitVec.ofNat 64 (24 * c + 8)

end

public section

theorem FSame.refl {m st : MachineData} (hrsp : rspOf st = stackBelow m 200)
    (hf : Mapped st.dmem (stackBelow m 208) 216) : FSame m st st :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, hrsp, hf, rfl⟩

theorem FSame.trans {m a b c : MachineData} (h1 : FSame m a b) (h2 : FSame m b c) :
    FSame m a c :=
  ⟨fun q hq ↦ (h2.out q hq).trans (h1.out q hq),
    fun j h1' h2' ↦ (h2.hi j h1' h2').trans (h1.hi j h1' h2'), h2.rsp, h2.frame,
    h2.df.trans h1.df⟩

/-- A frame byte is in the frame. -/
theorem inFrame_fr {m : MachineData} {j : Nat} (hj : j < 216) : InFrame m (fr m j) :=
  inRange_self_add hj (by decide)

/-- A range apart from the frame holds no frame byte. -/
theorem not_inFrame_of_apart {m : MachineData} (hnf : NoWrap (stackBelow m 208) 216)
    {a : BitVec 64} {n : Nat} (haw : NoWrap a n) (hap : Apart (stackBelow m 208) 216 a n)
    {i : Nat} (hi : i < n) : ¬ InFrame m (a + BitVec.ofNat 64 i) := by
  unfold InFrame
  unfold NoWrap at haw hnf
  unfold Apart at hap
  rw [inRange_iff hnf, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte is not in a range apart from the frame. -/
theorem not_inRange_fr {m : MachineData} (hnf : NoWrap (stackBelow m 208) 216)
    {a : BitVec 64} {n : Nat} (haw : NoWrap a n) (hap : Apart (stackBelow m 208) 216 a n)
    {j : Nat} (hj : j < 216) : ¬ InRange a n (fr m j) := by
  unfold NoWrap at haw hnf
  unfold Apart at hap
  rw [inRange_iff haw, toNat_add_ofNat _ _ (by omega)]
  omega

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

/-- **The count's update ends the fixup** (`cnt_spec`): from `AtCnt`, `FixPost`, at `L33` when R8
reaches the fixups' end `e` (the frame's word at region offset `152`), else at `L12`. -/
theorem cnt_step (hp : Placed code k) {m st0 : MachineData} {st : MachineState}
    (hnf : NoWrap (stackBelow m 208) 216) (hfr : FrameIn Rd Wr m)
    (hpc : st.pc = Host.addrOf (k + 277)) {a : BitVec 64}
    {δ e : Nat}
    (hrw : ∀ i < 4, Rd (a + BitVec.ofNat 64 i) ∧ Wr (a + BitVec.ofNat 64 i))
    (h : AtCnt m st0 a δ st.data) (he : WordAt st0.dmem (fr m 152) 8 e)
    (ha : Mapped st0.dmem a 4) (haw : NoWrap a 4) (hap : Apart (stackBelow m 208) 216 a 4) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ FixPost m st0 a δ st'.data ∧
      st'.pc = if reg st0 .r8 + 12#64 = BitVec.ofNat 64 e then Host.addrOf (k + 284)
        else Host.addrOf (k + 94)) st := by
  have hs := h.same
  have hnc : ∀ q, InFrame m q → ¬ InRange a 4 q := fun q hq hin ↦ by
    unfold InFrame at hq
    unfold NoWrap at haw hnf
    unfold Apart at hap
    rw [inRange_iff hnf] at hq
    rw [inRange_iff haw] at hin
    omega
  have hout : ∀ i < 4, ¬ InFrame m (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ not_inFrame_of_apart hnf haw hap hi
  have he' : WordAt st.data.dmem (fr m 152) 8 e :=
    he.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact hs.hi _ (by omega) (by omega)
  have ha' : Mapped st.data.dmem a 4 := fun i hi ↦ by
    rw [hs.out _ (hout i hi)]
    exact ha i hi
  refine (cnt_spec hp hpc hs.rsp hs.frame hnf hfr hrw h.rdi h.delta he' ha' haw hap).monoR
    fun st' ⟨hmem, hr8, hrsp, hk, hdf, hpc'⟩ ↦ ⟨⟨fun q hq ↦ ?_, fun j hj1 hj2 ↦ ?_,
      hrsp.trans hs.rsp, fun i hi ↦ ?_, hdf.trans hs.df, fun r hr ↦ ?_, ?_⟩, ?_⟩
  · have hw : wordOf st.data.dmem a 4 = wordOf st0.dmem a 4 :=
      wordOf_congr fun i hi ↦ hs.out _ (hout i hi)
    rw [hmem, get?_rmw32, get?_rmw32, hw]
    split
    · rfl
    · exact hs.out q hq
  · rw [hmem, get?_rmw32, ite_eq_right (hnc _ (inFrame_fr hj2))]
    exact hs.hi j hj1 hj2
  · rw [hmem, get?_rmw32, ite_eq_right (hnc _ (inFrame_fr hi))]
    exact hs.frame i hi
  · have hr' : r ∈ cntKept := by
      simp only [segKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [cntKept]
    exact (hk r hr').trans (h.regs r hr)
  · rw [hr8, h.r8]
  · rw [hpc', h.r8]


omit [Host] in
/-- The alias of an arm's chunk entry: `cp + 8·(3c)` is 8 below the entry's buffer. -/
theorem ent_alias (cp : BitVec 64) (c : Nat) :
    cp + (BitVec.ofNat 64 c + BitVec.ofNat 64 c * 2#64) * 8#64 =
      entAddr cp c + BitVec.ofInt 64 (-8) := by
  rw [show BitVec.ofInt 64 (-8) = -8#64 from rfl, entAddr, BitVec.ofNat_add,
    show BitVec.ofNat 64 (24 * c) = 24#64 * BitVec.ofNat 64 c by
      rw [BitVec.ofNat_mul]]
  generalize BitVec.ofNat 64 c = x
  bv_omega

omit [Host] in
theorem ofNat_mod64 (x : Nat) : BitVec.ofNat 64 (x % 2 ^ 64) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- The frame's word a leaf wrote. -/
theorem frame_wordAt_write {env : Env} {S : SState} {st : MachineData} (hm : Match env S st)
    {m : MachineData} (h0 : env.regions[0]? = some (stackBelow m 208, 216)) {off : Nat}
    (hoff : off + 8 ≤ 216) {v : Sym} (hw : ∀ i < 8, findWrite 0 (off + i) S.mem = some (v, i))
    {x : Nat} (hv : v.eval env = BitVec.ofNat 64 x) :
    WordAt st.dmem (fr m off) 8 (x % 2 ^ 64) :=
  wordAt_of_write hm h0 hoff hw (by rw [hv, ofNat_mod64]) (Nat.mod_lt _ (by decide))
    (by decide)

/-- **A three-count row's arm** (`Xor`, `Mul`, `Deref`, `Jump`), from directive `j`, its chunks'
buffer the frame's word at code offset `o`, then the pick (`L23`): the count's address
`dp + 24·row + 8 + 4·field` in RDI at `L32`. -/
theorem arm24_spec (hp : Placed code k) {j o oN : Nat} {lv : List Leaf}
    (hrun : run code (jumpTable code) cuts j (armS o) = some lv)
    (hok : Shaped (arm24Good oN) (some lv) = true)
    {m st0 : MachineData} {f : Fixup} {δ : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    (h : AtArm m st0 f δ st.data) {cp : BitVec 64}
    (hcp : WordAt st.data.dmem (fr m (o + 8)) 8 cp.toNat)
    (hent : Mapped st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      NoWrap (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      Apart (stackBelow m 208) 216 (entAddr cp (f.row / 2 ^ 14)) 16)
    (hentR : ∀ q < 16, Rd (entAddr cp (f.row / 2 ^ 14) + BitVec.ofNat 64 q))
    {dp : Nat} (hdp : WordAt st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 8 dp)
    (hfield : f.field < 3) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
      AtCnt m st0 (BitVec.ofNat 64 (dp + 24 * (f.row % 2 ^ 14) + (8 + 4 * f.field))) δ
        st'.data)) st := by
  have hs := h.same
  let env := fenv m st.data [(entAddr cp (f.row / 2 ^ 14), 16)] [1]
  have hwf : env.WFRo := fenv_wf hs.frame hnf (by simpa using hent) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hfr hentR
  have hb1 : env.base 1 = entAddr cp (f.row / 2 ^ 14) := fenv_base (r := 0) rfl
  have hcpv : (Sym.load 0 (o + 8) 8).eval env = cp := by
    rw [frame_word hcp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env (armS o) st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨fenv_rsp hs.rsp, trivial⟩ trivial trivial
      ⟨by
        show (entAt (.load 0 (o + 8) 8) tri).eval env = env.base 1 + _
        rw [entAt, eval_mkAdd64, eval_mkBin, hcpv]
        simp only [tri, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .r14 = _ from h.r14, hb1]
        exact ent_alias cp _, trivial⟩
  have hdpe : env.load 1 0 8 = BitVec.ofNat 64 dp := load0_eval (by rw [hb1]; exact hdp)
  have hrow : env.regs .r15 = BitVec.ofNat 64 f.row := h.r15
  have h24 := eval_base24 hrow h.rowLt hdpe
  refine walk_good hp hrun (by simpa [Shaped] using hok) hwf hpc hm hs.frame hnf hfr hin
    (fun _ h ↦ .inl h) fun lf _ hg st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  change Match env lf.S st1.data at hm1
  simp only [arm24Good, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨hstop, -⟩, hlok⟩, hr9⟩, hmem⟩ := hg
  rw [hstop] at hpc1
  obtain ⟨hrsp1, hf1, hout1, hfr1, hk1, hdf1⟩ := leaf_std hwf hm1 hnf hs.frame (by decide) hlok
  -- The three counts' addresses in the frame.
  have h0 : env.regions[0]? = some (stackBelow m 208, 216) := rfl
  have hw : ∀ q < 3, WordAt st1.data.dmem (fr m (40 + 8 * q)) 8
      ((dp + 24 * (f.row % 2 ^ 14) + (8 + 4 * q)) % 2 ^ 64) := fun q hq ↦ by
    interval_cases q
    · exact frame_wordAt_write hm1 h0 (by decide) (fun i hi ↦ by
        rw [hmem]; interval_cases i <;> rfl) (by
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h24]
          rw [BitVec.add_comm, ← BitVec.ofNat_add])
    · exact frame_wordAt_write hm1 h0 (by decide) (fun i hi ↦ by
        rw [hmem]; interval_cases i <;> rfl) (by
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h24]
          rw [← BitVec.ofNat_add])
    · exact frame_wordAt_write hm1 h0 (by decide) (fun i hi ↦ by
        rw [hmem]; interval_cases i <;> rfl) (by
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h24]
          rw [← BitVec.ofNat_add])
  -- The pick.
  have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 f.field :=
    (hk1 .rdi (by simp [arm24Keep])).trans h.rdi
  let env2 := fenv m st1.data [] []
  have hwf2 : env2.WFRo := fenv_wf hf1 hnf (by simp) (.inl (by simp))
  have hm2 : Match env2 pickS st1.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨fenv_rsp hrsp1, trivial⟩ trivial
      ⟨by
        change (reg st1.data .rdi).toNat < 3
        rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hfield, trivial⟩ trivial
  have hpk := wPick_ok
  rw [wPick] at hpk
  refine walk_good hp wPick (by simpa [Shaped] using hpk) hwf2 hpc1 hm2 hf1 hnf hfr (fenv_in0 hfr)
    (fun _ h ↦ .inl h) fun lf _ hg st2 ⟨hm2', _, hpc2⟩ ↦ ?_
  change Match env2 lf.S st2.data at hm2'
  simp only [pickGood, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨⟨⟨⟨⟨hstop2, hlok2⟩, hrbx2⟩, hr92⟩, hrdi2⟩, -⟩ := hg
  rw [hstop2] at hpc2
  refine .done _ (.inr ⟨hpc2, ?_⟩)
  obtain ⟨hrsp2, hf2, hout2, hfr2, hk2, hdf2⟩ := leaf_std hwf2 hm2' hnf hf1 (by decide) hlok2
  have hkept : ∀ r ∈ dispKeep, r ∈ arm24Keep → r ∈ pickKeep →
      reg st2.data r = reg st0 r := fun r h0 h1 h2 ↦
    ((hk2 r h2).trans (hk1 r h1)).trans (h.regs r h0)
  refine ⟨⟨fun q hq ↦ ((hout2 q hq).trans (hout1 q hq)).trans (hs.out q hq),
    fun j hj1 hj2 ↦ ((hfr2 j hj2 (.inr (by omega))).trans (hfr1 j hj2 (.inr hj1))).trans
      (hs.hi j hj1 hj2), hrsp2, hf2, (hdf2.trans hdf1).trans hs.df⟩, ?_, ?_, fun r hr ↦ ?_, ?_⟩
  · -- RDI: the picked word.
    refine (hm2'.regs .rdi _ hrdi2).trans ?_
    simp only [Sym.eval]
    change env2.load 0 (40 + (BinOp.apply .mul .W64 (reg st1.data .rdi) 8#64).toNat) 8 = _
    rw [hrdi1]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show f.field * 8 = 8 * f.field by omega]
    exact (frame_word (hw f.field hfield)).trans
      (ofNat_mod64 _)
  · exact h.delta.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact (hfr2 _ (by omega) (.inr (by omega))).trans (hfr1 _ (by omega) (.inl (by omega)))
  · simp only [segKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · -- RBX: through R9.
      refine (hm2'.regs .rbx _ hrbx2).trans ?_
      refine (hm1.regs .r9 _ hr9).trans ?_
      exact h.regs .rbx (by simp [dispKeep])
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · -- R9: through RDX.
      refine (hm2'.regs .r9 _ hr92).trans ?_
      exact (hk1 .rdx (by simp [arm24Keep])).trans h.rdx
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
    · exact hkept _ (by simp [dispKeep]) (by simp [arm24Keep]) (by simp [pickKeep])
  · exact ((hk2 .r8 (by simp [pickKeep])).trans (hk1 .r8 (by simp [arm24Keep]))).trans h.r8


/-- The registers both one-count arms keep. -/
def armKeep1 : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r12, .r13]

/-- **A one-count arm** (`Set`, `Keccak`), a walk from directive `j` whose good leaves are at `L32`
with RDI the address `A`, R9 RDX, writing nothing and keeping `armKeep1`. -/
theorem arm1_spec (hp : Placed code k) {j : Nat} {S : SState} {lv : List Leaf}
    (hrun : run code (jumpTable code) cuts j S = some lv) {good : Leaf → Bool}
    (hok : Shaped good (some lv) = true) {keep : List Reg64} {A : Sym}
    (hgood : ∀ lf, good lf = true → lf.stop = .at 277 ∧ LeafOk lf.S 0 0 keep = true ∧
      lf.S.reg .r9 = some (.reg .rdx) ∧ lf.S.reg .rdi = some A)
    (hkeep : ∀ r ∈ armKeep1, r ∈ keep)
    {m st0 : MachineData} {f : Fixup} {δ : Nat} {st : MachineState}
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} (hwf : (fenv m st.data rs ro).WFRo)
    (hin : EnvIn Rd Wr (fenv m st.data rs ro))
    (hm : Match (fenv m st.data rs ro) S st.data)
    (hpc : st.pc = Host.addrOf (k + j)) (hnf : NoWrap (stackBelow m 208) 216)
    (hfr : FrameIn Rd Wr m)
    (h : AtArm m st0 f δ st.data) {a : BitVec 64} (ha : A.eval (fenv m st.data rs ro) = a) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
      AtCnt m st0 a δ st'.data)) st := by
  have hs := h.same
  refine walk_good hp hrun (by simpa [Shaped] using hok) hwf hpc hm hs.frame hnf hfr hin
    (fun _ h ↦ .inl h) fun lf _ hg st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  obtain ⟨hstop, hlok, hr9, hrdi⟩ := hgood lf hg
  rw [hstop] at hpc1
  obtain ⟨hrsp1, hf1, hout1, hfr1, hk1, hdf1⟩ := leaf_std hwf hm1 hnf hs.frame (by decide) hlok
  have hk : ∀ r ∈ armKeep1, reg st1.data r = reg st.data r := fun r hr ↦ hk1 r (hkeep r hr)
  refine .done _ (.inr ⟨hpc1, ⟨⟨fun q hq ↦ (hout1 q hq).trans (hs.out q hq),
    fun j hj1 hj2 ↦ (hfr1 j hj2 (.inr (by omega))).trans (hs.hi j hj1 hj2), hrsp1, hf1,
    hdf1.trans hs.df⟩, (hm1.regs .rdi _ hrdi).trans ha,
    h.delta.of_agree fun i hi ↦ (by
      rw [ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
      exact hfr1 _ (by omega) (.inr (by omega))), fun r hr ↦ ?_,
    (hk .r8 (by simp [armKeep1])).trans h.r8⟩⟩)
  simp only [segKeep, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hm1.regs .r9 _ hr9).trans h.rdx
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))
  · exact (hk _ (by simp [armKeep1])).trans (h.regs _ (by simp [dispKeep]))

/-- **`Set`'s arm** (directive `193`): its chunks' buffer R9's at the fixup's head, the count's
address `dp + 16·row + 8` in RDI at `L32`. -/
theorem armSet_spec (hp : Placed code k) {m st0 : MachineData} {f : Fixup} {δ : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 193))
    (hnf : NoWrap (stackBelow m 208) 216) (hfr : FrameIn Rd Wr m)
    (h : AtArm m st0 f δ st.data) {cp : BitVec 64}
    (hcp : reg st0 .r9 = cp)
    (hent : Mapped st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      NoWrap (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      Apart (stackBelow m 208) 216 (entAddr cp (f.row / 2 ^ 14)) 16)
    (hentR : ∀ q < 16, Rd (entAddr cp (f.row / 2 ^ 14) + BitVec.ofNat 64 q))
    {dp : Nat} (hdp : WordAt st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 8 dp) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
      AtCnt m st0 (BitVec.ofNat 64 (dp + 16 * (f.row % 2 ^ 14) + 8)) δ st'.data)) st := by
  have hs := h.same
  let env := fenv m st.data [(entAddr cp (f.row / 2 ^ 14), 16)] [1]
  have hwf : env.WFRo := fenv_wf hs.frame hnf (by simpa using hent) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hfr hentR
  have hb1 : env.base 1 = entAddr cp (f.row / 2 ^ 14) := fenv_base (r := 0) rfl
  have hm : Match env arm2S st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨fenv_rsp hs.rsp, trivial⟩ trivial trivial
      ⟨by
        show (entAt (.reg .rdx) tri).eval env = env.base 1 + _
        rw [entAt, eval_mkAdd64, eval_mkBin]
        simp only [tri, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .rdx = cp from h.rdx.trans hcp, show env.regs .r14 = _ from h.r14, hb1]
        exact ent_alias cp _, trivial⟩
  have hdpe : env.load 1 0 8 = BitVec.ofNat 64 dp := load0_eval (by rw [hb1]; exact hdp)
  have hok := wArm2_ok
  rw [wArm2] at hok
  exact arm1_spec hp wArm2 hok (keep := armSetKeep) (A := setAddr)
    (fun lf hg ↦ by
      simp only [armSetGood, Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2⟩)
    (fun r hr ↦ by simp only [armKeep1, List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                     simp [armSetKeep])
    hwf hin hm hpc hnf hfr h (eval_setAddr h.r15 h.rowLt hdpe)

/-- **`Keccak`'s arm** (directive `256`): its chunks' buffer the frame's word at code offset `104`,
the count's address `dp + 176·row + 32 + 4·field` in RDI at `L32`. -/
theorem armK_spec (hp : Placed code k) {m st0 : MachineData} {f : Fixup} {δ : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 256))
    (hnf : NoWrap (stackBelow m 208) 216) (hfr : FrameIn Rd Wr m)
    (h : AtArm m st0 f δ st.data) {cp : BitVec 64}
    (hcp : WordAt st.data.dmem (fr m 112) 8 cp.toNat)
    (hent : Mapped st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      NoWrap (entAddr cp (f.row / 2 ^ 14)) 16 ∧
      Apart (stackBelow m 208) 216 (entAddr cp (f.row / 2 ^ 14)) 16)
    (hentR : ∀ q < 16, Rd (entAddr cp (f.row / 2 ^ 14) + BitVec.ofNat 64 q))
    {dp : Nat} (hdp : WordAt st.data.dmem (entAddr cp (f.row / 2 ^ 14)) 8 dp) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 277) ∧
      AtCnt m st0 (BitVec.ofNat 64 (dp + 176 * (f.row % 2 ^ 14) + (32 + 4 * f.field))) δ
        st'.data)) st := by
  have hs := h.same
  let env := fenv m st.data [(entAddr cp (f.row / 2 ^ 14), 16)] [1]
  have hwf : env.WFRo := fenv_wf hs.frame hnf (by simpa using hent) (.inl (by simp))
  have hin : EnvIn Rd Wr env := fenv_in1 hfr hentR
  have hb1 : env.base 1 = entAddr cp (f.row / 2 ^ 14) := fenv_base (r := 0) rfl
  have hcpv : (Sym.load 0 (104 + 8) 8).eval env = cp := by
    rw [frame_word hcp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm : Match env (armS 104) st.data :=
    match_ofMachine_ro (ro := [1]) ⟨rfl, rfl, trivial⟩ ⟨fenv_rsp hs.rsp, trivial⟩ trivial trivial
      ⟨by
        show (entAt (.load 0 (104 + 8) 8) tri).eval env = env.base 1 + _
        rw [entAt, eval_mkAdd64, eval_mkBin, hcpv]
        simp only [tri, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .r14 = _ from h.r14, hb1]
        exact ent_alias cp _, trivial⟩
  have hdpe : env.load 1 0 8 = BitVec.ofNat 64 dp := load0_eval (by rw [hb1]; exact hdp)
  have hok := wArm5_ok
  rw [wArm5] at hok
  exact arm1_spec hp wArm5 hok (keep := armKKeep) (A := kAddr)
    (fun lf hg ↦ by
      simp only [armKGood, Bool.and_eq_true, beq_iff_eq] at hg
      exact ⟨hg.1.1.1.1, hg.1.1.1.2, hg.1.1.2, hg.1.2⟩)
    (fun r hr ↦ by simp only [armKeep1, List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                     simp [armKKeep])
    hwf hin hm hpc hnf hfr h (eval_kAddr h.r15 h.rowLt hdpe h.rdi)

end

end ProverX64V3Clmul.Pool.Fixups
