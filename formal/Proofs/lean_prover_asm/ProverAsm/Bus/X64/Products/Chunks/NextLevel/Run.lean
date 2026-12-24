module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Walks
public import ProverAsm.Bus.X64.Products.Chunks.FoldScalar.Step
public import ProverAsm.Model.Gkr.Products.Levels

/-!
# `next_level`'s trampoline: a claim's context, its frame, its prologue and epilogue (x86-64)

- `Hyp`: what `NextLevelJobSpec`'s precondition gives at the entry, the trampoline's stack `S`
  holding its frame (`12368` bytes) and the calls of `products_into` (`Spi`) and `memcpy` (`Sm`).
- `vals`: task `t`'s values, the products of the four-tuples of its chunk's slice of the level;
  each task's fill its chunk (`fits`).
- The frame from `fb m`: in the claim's stack (`fr_scratch`), apart from the job's bytes
  (`fr_apart`); an environment of the frame and read-only regions is well formed (`frame_wf`).
- `prologue` (`wE`) to the task loop's head at the claim's start (`LoopAt`); `epilogue` (`wR`)
  from `L20` (`EpiAt`); `to_stop`: a panic's block reaches its stop entry.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Model.Gkr
open ProverAsm.Witness.X64.Lanes (Tpl Tpl.match_of Tpl.wf_of)
open ProverAsm.Bus.X64.Products.FoldScalarTramp (JF apart_of_bytes word_J scratchRet_iff scratch_iff
  allOf_forall load_word load_ptr)
open ProverX64V3Clmul.Calib (stackBelow_toNat)
open ProverX64V3Clmul.Pool.GPowers (wordAt_of_bytesAt)

@[expose] public section

/-- The frame's base: `12368` below the entry's RSP, the return slot of the trampoline's calls. -/
def fb (m : MachineData) : BitVec 64 := stackBelow m 12368

/-- Task `t`'s values: the products of the four-tuples of its chunk's slice of the level. -/
def vals (cur : List E) (y : ChunksView) (t : Nat) : List E :=
  (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA
    (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))))).toList

/-- The claim's hypotheses at the trampoline's entry. -/
structure Hyp [Kraken.Labels] (rt : Runtime) (σ : RtState) (T : Nat) (tbs : Nat → BitVec 64)
    (dtp : Nat) (lines : Nat → BitVec 64 × Nat) (S Spi Sm : Nat) (y : ChunksView)
    (a h cp : BitVec 64) (cur : List E) (inputs : BitVec 64 → Prop) (cl : Claim) (m : MachineData) :
    Prop where
  st : StackOk m S
  hSpi : Spi + 12376 ≤ S
  hSm : Sm + 12376 ≤ S
  rdi : reg m .rdi = y.data
  rsi : (reg m .rsi).toNat = cl.start
  rdx : (reg m .rdx).toNat = cl.stop
  lt : cl.start < cl.stop
  le : cl.stop ≤ y.tasks
  inv : y.Inv m.dmem
  J : ∀ p, scratchRet m S p → ¬ JF y inputs p
  df : m.df = false
  chain : y.chain = [(y.w0, a.toNat), (a, h.toNat), (h, cp.toNat), (off h 8, cur.length)]
  nwh : NoWrap h 16
  w512 : y.width = 512
  dst8 : y.dst.toNat % 8 = 0
  len4 : 4 * y.len ≤ cur.length
  cur63 : 24 * cur.length < 2 ^ 63
  ro : RodataIn m.dmem
  reads : Reads inputs (fun d ↦ EsAt d cp cur) m.dmem
  ap : ∀ q, inputs q ∨ RodataBytes q → ¬ y.Dst q
  inro : ∀ q, inputs q → ¬ RodataBytes q
  rtat : RtAt rt σ m.dmem
  offrt : ∀ q, JF y inputs q ∨ scratchRet m S q → OffRt σ T tbs dtp lines q

/-- The six saved registers in their frame words. -/
def Saves (m : MachineData) (d : DataMem) : Prop :=
  ∀ j ∈ saveOffs, WordAt d (fb m + BitVec.ofNat 64 j.1) 8 (reg m j.2).toNat

/-- The task loop's head (`L2`) at task `t` of the claim `cl` from `m`. -/
structure LoopAt [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim)
    (m : MachineData) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + label_2Offset)
  sp : rspOf st.data = fb m + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = BitVec.ofNat 64 t
  rbx : reg st.data .rbx = y.w0
  sv : Saves m st.data.dmem
  stop : WordAt st.data.dmem (fb m + BitVec.ofNat 64 8) 8 cl.stop
  done : y.Done vs m.dmem cl (scratch m S) t st.data.dmem
  df : st.data.df = false
  ht : cl.start ≤ t ∧ t < cl.stop

/-- At the epilogue (`L20`), every task done. -/
structure EpiAt [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim)
    (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + label_20Offset)
  sp : rspOf st.data = fb m + BitVec.ofNat 64 8
  sv : Saves m st.data.dmem
  done : y.Done vs m.dmem cl (scratch m S) cl.stop st.data.dmem
  df : st.data.df = false

/-- After task `t`: the next task's head, or the epilogue after the last. -/
def Next [Host] (k S : Nat) (y : ChunksView) (vs : Nat → List E) (cl : Claim) (m : MachineData)
    (t : Nat) (st : MachineState) : Prop :=
  (t + 1 < cl.stop ∧ LoopAt k S y vs cl m (t + 1) st) ∨ (t + 1 = cl.stop ∧ EpiAt k S y vs cl m st)

end

public section

/-! ## The values -/

/-- **Each task's values fill its chunk**: the slice's `4 n` scalars, twice halved. -/
theorem fits {y : ChunksView} {cur : List E} (hl : 4 * y.len ≤ cur.length) : y.Fits (vals cur y) := by
  intro t
  have hle := ChunksView.chunk_snd_le y t
  rw [vals, Array.length_toList, size_mulPairsA, size_mulPairsA, Array.size_extract,
    List.size_toArray]
  rcases Nat.eq_zero_or_pos (y.chunk t).2 with h0 | h0
  · rw [h0]; omega
  · omega

/-! ## The environments -/

section
variable {t : Tpl} {d : MachineData} {rs : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
  {ret : BitVec 64}

theorem tenv_regs (r : Reg64) : (t.env d rs vars ret).regs r = reg d r := rfl

theorem tenv_mem0 : (t.env d rs vars ret).mem0 = d.dmem := rfl

theorem tenv_vars (j : Nat) : (t.env d rs vars ret).vars j = vars j := rfl

theorem tenv_ret : (t.env d rs vars ret).ret = ret := rfl

theorem tenv_base0 {b : BitVec 64} {n : Nat} : (t.env d ((b, n) :: rs) vars ret).base 0 = b := rfl

theorem tenv_base1 {b b' : BitVec 64} {n n' : Nat} :
    (t.env d ((b, n) :: (b', n') :: rs) vars ret).base 1 = b' := rfl

/-- **An environment of the frame and read-only regions is well formed**: the frame mapped and not
wrapping around, each other region mapped, not wrapping around and apart from the frame. -/
theorem frame_wf {fbv : BitVec 64} (hro : ∀ r, r ≠ 0 → r < rs.length + 1 → r ∈ t.ro)
    (hfr : Mapped d.dmem fbv 12376) (hnw : NoWrap fbv 12376)
    (hrest : ∀ e ∈ rs, Mapped d.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart fbv 12376 e.1 e.2) :
    (t.env d ((fbv, 12376) :: rs) vars ret).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hr hne hb hb' ↦ ?_)
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨hfr, hnw⟩
    · exact ⟨(hrest e he).1, (hrest e he).2.1⟩
  · have hlt : r < rs.length + 1 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      simpa using this
    have h0 : r = 0 := Classical.byContradiction fun h ↦ hr (hro r h hlt)
    subst h0
    rw [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Ne.symm hne)
    rw [List.getElem?_cons_succ] at hb'
    exact (hrest _ (List.mem_of_getElem? hb')).2.2

end

/-- `ofInt` of a small literal is `ofNat`. -/
theorem ofInt_lit (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by
  rw [BitVec.ofInt_natCast]

/-! ## The frame -/

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

theorem Hyp.S12376 (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) : 12376 ≤ S := by
  have := hx.hSm; omega

theorem Hyp.fb_toNat (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    (fb m).toNat = (rspOf m).toNat - 12368 := by
  have := hx.st.1; have := hx.S12376
  exact stackBelow_toNat (by omega)

theorem Hyp.fb_nw (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    NoWrap (fb m) 12376 := by
  unfold NoWrap; rw [hx.fb_toNat]; have := hx.st.1; have := hx.st.2.1; have := hx.S12376; omega

theorem Hyp.fb_mapped (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    Mapped m.dmem (fb m) 12376 := fun i hi ↦ by
  have := hx.st.1; have := hx.S12376
  have hm := hx.st.2.2 (S - 12368 + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 12368 + i) =
    fb m + BitVec.ofNat 64 i by unfold fb stackBelow; bv_omega] at hm

/-- The frame's bytes below the entry's RSP are the claim's stack. -/
theorem Hyp.fr_scratch (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {q : BitVec 64}
    (h1 : (fb m).toNat ≤ q.toNat) (h2 : q.toNat < (fb m).toNat + 12368) : scratch m S q := by
  rw [scratch_iff hx.st]; rw [hx.fb_toNat] at h1 h2; have := hx.st.1; have := hx.S12376; omega

/-- The frame's bytes and the return address are the claim's stack and return address. -/
theorem Hyp.fr_scratchRet (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {q : BitVec 64} (h1 : (fb m).toNat ≤ q.toNat) (h2 : q.toNat < (fb m).toNat + 12376) :
    scratchRet m S q := by
  rw [scratchRet_iff hx.st]; rw [hx.fb_toNat] at h1 h2; have := hx.st.1; have := hx.S12376; omega

/-- **The job's bytes are apart from the frame.** -/
theorem Hyp.fr_apart (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {x : BitVec 64}
    {n : Nat} (hnw : NoWrap x n) (hn : 0 < n) (hj : ∀ i < n, JF y inputs (x + BitVec.ofNat 64 i)) :
    Apart (fb m) 12376 x n := by
  refine Or.symm (apart_of_bytes hnw hx.fb_nw hn (by decide) fun i hi hin ↦ hx.J _ ?_ (hj i hi))
  have hfn := hx.fb_nw
  unfold NoWrap at hfn
  rw [ProverX64V3Clmul.Runtime.inRange_iff hfn] at hin
  exact hx.fr_scratchRet hin.1 hin.2

theorem Hyp.mem (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {w : BitVec 64 × Nat}
    (hw : w ∈ [(y.data, y.w0.toNat), (off y.w0 8, y.v.toNat), (y.v, y.dst.toNat), (off y.v 8, y.width),
      (off y.v 16, y.len), (y.w0, a.toNat), (a, h.toNat), (h, cp.toNat), (off h 8, cur.length)]) :
    w ∈ y.words := by
  rw [ChunksView.words, hx.chain]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
  tauto

/-- A word's bytes are off the claim's stack. -/
theorem Hyp.word_off (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m)
    {w : BitVec 64 × Nat} (hw : w ∈ y.words) {i : Nat} (hi : i < 8) :
    ¬ scratch m S (w.1 + BitVec.ofNat 64 i) := fun hs ↦
  hx.J _ (by unfold scratchRet; unfold scratch at hs; unfold InRange at hs ⊢; omega) (word_J hw hi)

end

/-! ## The prologue, the epilogue, the panics -/

variable [Host] {k : Nat}

section
variable {rt : Runtime} {σ : RtState} {T : Nat} {tbs : Nat → BitVec 64} {dtp : Nat}
  {lines : Nat → BitVec 64 × Nat} {S Spi Sm : Nat} {y : ChunksView} {a h cp : BitVec 64}
  {cur : List E} {inputs : BitVec 64 → Prop} {cl : Claim} {m : MachineData}

/-- **The prologue**: from the entry, the six pushes, the probe, `stop` at the frame's `8`, `w0` in
RBX, the claim's start in R14, at the task loop's head. -/
theorem prologue (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) :
    Eventually (step1 Host.exe) (fun st ↦ LoopAt k S y (vals cur y) cl m cl.start st)
      ⟨m, Host.addrOf (k + 0)⟩ := by
  have hmem : (y.data, y.w0.toNat) ∈ y.words := hx.mem (by simp)
  have hw0 := hx.inv.1 _ hmem
  have hfn := hx.fb_toNat
  have := hx.st.1; have := hx.st.2.1; have := hx.S12376
  let env := eT.env m [(fb m, 12376), (y.data, 8)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := frame_wf (by intro r h0 hr; simp [eT] at hr ⊢; omega) hx.fb_mapped hx.fb_nw
    (fun e he ↦ by
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨hw0.1.1, hw0.2.1, hx.fr_apart hw0.2.1 (by show 0 < 8; decide) fun i hi ↦ word_J hmem hi⟩)
  have hm : Match env eT.S m := by
    refine Tpl.match_of ⟨rfl, rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [eT] at hp)
      (fun p hp ↦ by simp [eT] at hp) (fun p hp ↦ by simp [eT] at hp) (fun w hw ↦ by simp [eT] at hw)
      (fun p hp ↦ by simp [eT] at hp)
    simp only [eT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show rspOf m = fb m + BitVec.ofInt 64 ((12368 : Nat) : Int)
      rw [ofInt_lit _]
      unfold fb stackBelow
      exact (BitVec.sub_add_cancel _ _).symm
    · show reg m .rdi = y.data + BitVec.ofInt 64 0
      rw [hx.rdi]
      exact (BitVec.add_zero _).symm
  refine walk_then hp wE hwf ⟨trivial, trivial, trivial⟩ rfl hm
    ⟨fun st ⟨_, hc, _⟩ ↦ ?_, fun st ⟨hm1, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  · have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at hc1
    change (!(reg m .rsi).ult (reg m .rdx)) = true at hc1
    exfalso
    have hlt : BitVec.ult (reg m .rsi) (reg m .rdx) = true := by
      rw [BitVec.ult, decide_eq_true_iff, hx.rsi, hx.rdx]; exact hx.lt
    rw [hlt] at hc1
    exact absurd hc1 (by decide)
  obtain ⟨Lrbx, Lr14, Lrsp, Lwi, Lstop, Lsv⟩ := wE_S1
  have hb0 : env.regions[0]? = some (fb m, 12376) := rfl
  have hk : Kept m.dmem st.data.dmem := hm1.kept_ro hwf
  have hso : SameOutside m.dmem st.data.dmem (scratch m S) := fun q hq ↦ by
    refine hm1.sameOutside_within hwf Lwi q fun ⟨pp, hpp, b, sz, hb, h1, h2⟩ ↦ hq ?_
    simp only [List.mem_singleton] at hpp
    subst hpp
    rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hx.fr_scratch (by simp only at h1; omega) (by simp only at h2; omega)
  have hword : ∀ (o : Nat) (v : Sym), o + 8 ≤ 12376 →
      (∀ i < 8, findWrite 0 (o + i) wE.S1.mem = some (v, i)) →
      WordAt st.data.dmem (fb m + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
    fun o v ho hw ↦ wordAt_of_bytesAt (hm1.bytesAt_write hb0 ho hw)
  refine ⟨hpc, ?_, ?_, ?_, fun j hj ↦ ?_, ?_, ⟨fun q hq ↦ (hso q hq).trans
      ((ChunksView.Done.start m.dmem cl _).1 q hq), hk⟩, hm1.df.trans hx.df, le_rfl, hx.lt⟩
  · refine (show reg st.data .rsp = _ from hm1.regs .rsp _ Lrsp).trans ?_
    show fb m + BitVec.ofInt 64 ((8 : Nat) : Int) = _
    rw [ofInt_lit _]
  · refine (hm1.regs .r14 _ Lr14).trans ?_
    show reg m .rsi = _
    rw [← hx.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine (hm1.regs .rbx _ Lrbx).trans ?_
    exact load_ptr (by rw [show env.base 1 = y.data from rfl, BitVec.add_zero]) hw0.1
  · have := hword j.1 (.reg j.2) (by
      simp only [saveOffs, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (Lsv j hj)
    exact this
  · have := hword 8 (.reg .rdx) (by decide) Lstop
    rwa [show (Sym.reg .rdx).eval env = reg m .rdx from rfl, hx.rdx] at this

/-- **The epilogue**: from `L20`, the frame's pops and `ret`: back at the entry's return address,
the callee-saved registers the entry's, memory unchanged. -/
theorem epilogue (hp : Placed code k)
    (hx : Hyp rt σ T tbs dtp lines S Spi Sm y a h cp cur inputs cl m) {st : MachineState}
    (he : EpiAt k S y (vals cur y) cl m st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧ Saved m st'.data ∧ st'.data.df = false) st := by
  have hfn := hx.fb_toNat
  have := hx.st.1; have := hx.st.2.1; have := hx.S12376
  let env := nT.env st.data [(fb m, 12376)] (fun _ ↦ 0) 0
  have hwf : env.WFRo := frame_wf (by intro r h0 hr; simp at hr; omega)
    (fun i hi ↦ he.done.2 _ (hx.fb_mapped i hi)) hx.fb_nw (by simp)
  have hm : Match env nT.S st.data := by
    refine Tpl.match_of ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [nT] at hp)
      (fun p hp ↦ by simp [nT] at hp) (fun p hp ↦ by simp [nT] at hp) (fun w hw ↦ by simp [nT] at hw)
      (fun p hp ↦ by simp [nT] at hp)
    simp only [nT, List.mem_singleton] at hp
    subst hp
    show rspOf st.data = fb m + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [ofInt_lit _]
    exact he.sp
  have hpc : st.pc = Host.addrOf (k + label_20Offset) := he.pc
  refine walk_then hp wR hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' ⟨hm1, _, hpc1⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨Lrsp, Lsv, Lmem⟩ := wR_S0
  have hd : st'.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf Lmem
  -- The entry's return address, off the claim's stack and the destination.
  have hret : ∀ j < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ by
    have hsr : scratchRet m S (rspOf m + BitVec.ofNat 64 j) := by
      rw [scratchRet_iff hx.st, toNat_add_ofNat _ _ (by omega)]; omega
    refine he.done.get? (fits hx.len4) hx.inv.2.2.1 (fun hs ↦ ?_) fun hD ↦ hx.J _ hsr (.inl (.inl hD))
    rw [scratch_iff hx.st, toNat_add_ofNat _ _ (by omega)] at hs
    omega
  have hfr : ∀ j, fb m + BitVec.ofNat 64 (12368 + j) = rspOf m + BitVec.ofNat 64 j := fun j ↦ by
    unfold fb stackBelow; rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  refine ⟨?_, ?_, hd, ⟨fun r hr ↦ ?_, fun q hq ↦ ?_⟩, hm1.df.trans he.df⟩
  · simp only [Stop.Ok] at hpc1
    rw [hpc1]
    have hget : ∀ j < 8, m.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
        some ((m.dmem.get? (rspOf m + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
      have := hx.st.2.2 (S + j) (by omega)
      rw [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + j) = rspOf m + BitVec.ofNat 64 j by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
      revert this
      cases m.dmem.get? (rspOf m + BitVec.ofNat 64 j) <;> simp
    rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    show Int64.ofBitVec (env.load 0 12368 8) = _
    unfold Env.load
    congr 3
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [tenv_base0, tenv_mem0, hfr, hret j hj]
  · refine (show reg st'.data .rsp = _ from hm1.regs .rsp _ Lrsp).trans ?_
    show fb m + BitVec.ofInt 64 ((12376 : Nat) : Int) = _
    rw [ofInt_lit _, show (12376 : Nat) = 12368 + 8 from rfl, hfr]
  · have hj : ∃ j ∈ saveOffs, j.2 = r := by
      cases r <;> simp [calleeSaved] at hr <;> simp [saveOffs]
    obtain ⟨j, hj, rfl⟩ := hj
    refine (hm1.regs _ _ (Lsv j hj)).trans ?_
    exact load_ptr (by rw [tenv_base0]) (he.sv j hj)
  · rw [hd]; exact he.done.2 q hq

/-- **A panic's block**: from it, RSP at the frame's `8`, the machine reaches its stop entry. -/
theorem to_stop (hp : Placed code k) {j i : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] j nT.S = some [⟨[], S', .call l i⟩]) (hl : l ∈ stopEntries)
    {fbv : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + j))
    (hsp : rspOf st.data = fbv + BitVec.ofNat 64 8) (hmap : Mapped st.data.dmem fbv 12376)
    (hnw : NoWrap fbv 12376) : Eventually (step1 Host.exe) AtStop st := by
  let env := nT.env st.data [(fbv, 12376)] (fun _ ↦ 0) (Host.addrOf (k + i)).toBitVec
  have hwf : env.WFRo := frame_wf (by intro r h0 hr; simp at hr; omega) hmap hnw (by simp)
  have hm : Match env nT.S st.data := by
    refine Tpl.match_of ⟨rfl, trivial⟩ (fun p hp ↦ ?_) (fun p hp ↦ by simp [nT] at hp)
      (fun p hp ↦ by simp [nT] at hp) (fun p hp ↦ by simp [nT] at hp) (fun w hw ↦ by simp [nT] at hw)
      (fun p hp ↦ by simp [nT] at hp)
    simp only [nT, List.mem_singleton] at hp
    subst hp
    show rspOf st.data = fbv + BitVec.ofInt 64 ((8 : Nat) : Int)
    rw [ofInt_lit _]
    exact hsp
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm
    ⟨fun st' ⟨_, _, hpc'⟩ ↦ .done _ ⟨l, hl, hpc'.1⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Products.NextLevelTramp
