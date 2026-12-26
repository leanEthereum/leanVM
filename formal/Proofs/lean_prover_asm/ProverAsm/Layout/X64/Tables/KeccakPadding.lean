module

public import ProverAsm.Layout.X64.Tables.KeccakWalks
public import ProverAsm.Layout.X64.Tables.Padding
public import ProverAsm.Contract.Commit.Layout

/-!
# `KeccakTable::padding`

`KeccakTable::padding` allocates the row (`calloc(1096, 1)`), builds the zero state's permutation on its stack from
`.LCPI418_*` and writes its output words to the row through `OUTPUT_WINDOWS`, then fills `out`. Its frame is the 512
bytes below the entry's RSP (`F`). The proof runs its four walks (`KeccakWalks`) in turn:

- `stageA`: the prologue to `calloc`'s call (`wA`);
- `stageB`: `calloc`'s result tested (`wB`), on to `handle_error` if it is null;
- `stageC`: the loop (`wC`), the tables read-only and known, to the stores to `out`: the buffer holds the row
  (`wC_row`);
- `stageD`: `out` filled and the return (`wD`).

`keccakPadding_spec` chains them around `calloc`'s contract; `paddingSpec` joins it to `callocPadding_spec`, giving
`PaddingSpec`.
-/

namespace ProverAsm.Layout.X64.Tables.Keccak

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverX64V3Clmul.Calib ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Statement.Build.X64
open NativeRustcX64.Sym.Cfg (allOf_of_forall)
open ProverX64V3Clmul.Witness.TablePadding (code)

@[expose] public section

/-- The state at `calloc`'s call (`wA`'s leaf), from the entry `m`: RSP at the frame's base `F`, RBX and R14 saved at
`F + 496` and `F + 504`, memory otherwise the entry's but for the return address at `F`. -/
structure AfterA [Host] (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "calloc"
  ret : retOf st.data = Host.addrOf (k + 8)
  rsp : rspOf st.data = stackBelow m 512
  kept : Kept m.dmem st.data.dmem
  same : SameOutside m.dmem st.data.dmem (InRange (stackBelow m 512) 512)
  rdi : reg st.data .rdi = 1096#64
  rsi : reg st.data .rsi = 1#64
  r14 : reg st.data .r14 = reg m .rdi
  saved : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st.data.regs.get64 q = m.regs.get64 q
  rbx : BytesAt st.data.dmem (stackBelow m 512 + BitVec.ofNat 64 496) ((List.range 8).map (Sym.byteOf (m.regs.get64 .rbx)))
  r14s : BytesAt st.data.dmem (stackBelow m 512 + BitVec.ofNat 64 504) ((List.range 8).map (Sym.byteOf (m.regs.get64 .r14)))
  df : st.data.df = m.df

/-- The state past `calloc`'s test (`wB`'s leaf at `10`), from `calloc`'s return `d`: the result nonzero, registers
and memory `d`'s. -/
structure AfterB [Host] (k : Nat) (d : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 10)
  rax : d.regs.get64 .rax ≠ 0
  regs : ∀ q ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 q = d.regs.get64 q
  rsp : rspOf st.data = rspOf d
  mem : ∀ a, st.data.dmem.get? a = d.dmem.get? a
  df : st.data.df = d.df

/-- The state at the stores to `out` (`wC`'s leaf at `85`), from the loop's start `d`, the frame at `F`, the buffer
at `p`: RBX the buffer, memory `d`'s but for the frame's `[8, 496)` and the buffer, which holds the row. -/
structure AfterC [Host] (k : Nat) (d : MachineData) (F p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 85)
  rsp : rspOf st.data = F + 8#64
  rbx : st.data.regs.get64 .rbx = p
  regs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 q = d.regs.get64 q
  kept : Kept d.dmem st.data.dmem
  same : SameOutside d.dmem st.data.dmem (fun a ↦ InRange (F + 8#64) 488 a ∨ InRange p 1096 a)
  row : BytesAt st.data.dmem p padBytes
  df : st.data.df = d.df

/-- The state at the return (`wD`'s leaf), from the entry `m0` and the stores' start `d`, `out` at `o`: back at the
entry's return address, RSP past it, RBX and R14 restored to `vb` and `vr`, `out` filled, memory `d`'s elsewhere. -/
structure AfterD [Host] (m0 d : MachineData) (o vb vr : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  rax : st.data.regs.get64 .rax = o
  rbx : st.data.regs.get64 .rbx = vb
  r14 : st.data.regs.get64 .r14 = vr
  regs : ∀ q ∈ [Reg64.rbp, .r12, .r13, .r15], st.data.regs.get64 q = d.regs.get64 q
  kept : Kept d.dmem st.data.dmem
  same : SameOutside d.dmem st.data.dmem (InRange o 24)
  w0 : UsizeAt st.data.dmem o 137
  w8 : UsizeAt st.data.dmem (o + 8#64) (d.regs.get64 .rbx).toNat
  w16 : UsizeAt st.data.dmem (o + 16#64) 137
  df : st.data.df = d.df

/-- The loop's regions: the frame, the buffer, the tables. -/
abbrev loopRegions [Kraken.Labels] (F p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(F, 520), (p, 1096)] ++ ProverAsm.Statement.tableRegions padTabs

/-- The loop's environment at `d`, the tables read-only. -/
abbrev loopEnv [Kraken.Labels] (d : MachineData) (F p : BitVec 64) : Env :=
  { Env.ofMachine d (loopRegions F p) with roRegions := (List.range padTabs.length).map (· + 2) }

end

public section

/-- A little-endian sum of `n` digits below `256` is below `256 ^ n`. -/
theorem digits_lt (f : Nat → Nat) (hf : ∀ j, f j < 256) :
    ∀ n, ((List.range n).map fun j ↦ f j * 256 ^ j).sum < 256 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Nat.pow_succ]
    have h1 : f n * 256 ^ n ≤ 255 * 256 ^ n := Nat.mul_le_mul_right _ (by have := hf n; omega)
    have := digits_lt f hf n
    generalize 256 ^ n = X at *
    generalize f n * X = Y at *
    omega

/-- **A table's known words are its bytes.** -/
theorem knownWords_ok [Kraken.Labels] {env : Env} {r : Nat} {bs : List UInt8}
    (hb : BytesAt env.mem0 (env.base r) bs) :
    ∀ w ∈ knownWords r bs, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
  intro w hw i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
  rw [List.mem_range] at hj
  simp only at hi ⊢
  have hlt : 8 * j + i < bs.length := by
    have := Nat.div_mul_le_self bs.length 8
    omega
  rw [hb _ hlt]
  have hlen : ((bs.drop (8 * j)).take 8).length = 8 := by simp; omega
  have hf : ∀ t, (((bs.drop (8 * j)).take 8).getD t 0).toNat < 256 := fun t ↦ UInt8.toNat_lt _
  have hL : leNat ((bs.drop (8 * j)).take 8) < 2 ^ 64 := by
    unfold leNat
    rw [hlen]
    exact digits_lt _ hf 8
  rw [byteOf_mod]
  simp only [Sym.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]
  rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  unfold leNat
  rw [hlen, digit_sum _ hf 8 i hi]
  simp [List.getD, List.getElem?_drop, hi, hlt]

/-- Two ranges that do not wrap around and share no byte are apart. -/
theorem apart_of_inRange {a b : BitVec 64} {n n' : Nat} (ha : NoWrap a n) (hb : NoWrap b n') (hn : 0 < n)
    (hn' : 0 < n') (h : ∀ q, InRange a n q → ¬ InRange b n' q) : Apart a n b n' := by
  unfold NoWrap at ha hb
  unfold Apart
  by_contra hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · exact h b (by rw [Sym.inRange_iff ha]; omega) (by rw [Sym.inRange_iff hb]; omega)
  · exact h a (by rw [Sym.inRange_iff ha]; omega) (by rw [Sym.inRange_iff hb]; omega)

/-- The tables' regions, by index. -/
theorem tableRegions_get [Kraken.Labels] {ts : List (Label × List UInt8)} {i : Nat} {b : BitVec 64} {n : Nat}
    (h : (ProverAsm.Statement.tableRegions ts)[i]? = some (b, n)) :
    ∃ t ∈ ts, b = (Kraken.label! t.1).toBitVec ∧ n = t.2.length := by
  unfold ProverAsm.Statement.tableRegions at h
  rw [List.getElem?_map] at h
  cases ht : ts[i]? <;> simp only [ht, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
    Prod.mk.injEq] at h
  exact ⟨_, List.mem_of_getElem? ht, h.1.symm, h.2.symm⟩

theorem regionsOk_tables [Kraken.Labels] :
    ∀ ts : List (Label × List UInt8), RegionsOk (ts.map (·.2.length)) (ProverAsm.Statement.tableRegions ts)
  | [] => trivial
  | _ :: ts => ⟨rfl, regionsOk_tables ts⟩

/-- The loop's region `i + 2` is table `i`. -/
theorem loop_base [Kraken.Labels] {d : MachineData} {F p : BitVec 64} {i : Nat} {t : Label × List UInt8}
    (h : padTabs[i]? = some t) : (loopEnv d F p).base (i + 2) = (Kraken.label! t.1).toBitVec := by
  simp [Env.base, loopRegions, ProverAsm.Statement.tableRegions, h]

/-- `KECCAK`'s padding row has `137` words. -/
theorem padding_size : (ProverAsm.Model.Witness.Tables.TableKind.keccak).padding.size = 137 := by
  simp only [ProverAsm.Model.Witness.Tables.TableKind.padding, Array.size_ofFn]
  rfl

/-- `KECCAK`'s padding row has `1096` bytes. -/
theorem padBytes_length : padBytes.length = 1096 := by
  rw [padBytes, ProverAsm.Contract.Commit.length_flatMap_toBytes, Array.length_toList, padding_size]

/-- `KeccakTable::padding`'s tables are not empty. -/
theorem padTabs_pos : ∀ t ∈ padTabs, 0 < t.2.length := by
  intro t ht
  simp only [padTabs, keccakPaddingTables, keccakWindowsTables, List.take, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wordWindowsBytes, LeanVM.Protocol.KeccakHash.wordBytes, LeanVM.Protocol.Verifier.keccakOutputWords]

variable [Host] {k : Nat}

/-- **The prologue**: from the entry, with `S ≥ 512` bytes of stack, `out` mapped off it and `calloc`'s GOT slot, the
machine reaches `calloc`'s call (`AfterA`). -/
theorem stageA (hp : Placed code k) {m : MachineData} {S : Nat} (hst : StackOk m S) (hS : 512 ≤ S)
    (hom : Mapped m.dmem (reg m .rdi) 24) (honw : NoWrap (reg m .rdi) 24)
    (hoap : Apart (reg m .rdi) 24 (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (hgot : GotAt m S [(reg m .rdi, 24)] ["calloc"]) {R : MachineState → Prop}
    (cont : ∀ st, AfterA k m st → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  let env := gotEnv 512 m (Host.addrOf (k + 8)).toBitVec
  obtain ⟨hwf, hm⟩ := gotEntry_ok (F := 512) hst hS hom honw hoap hgot (Host.addrOf (k + 8)).toBitVec
  obtain ⟨hmem, hrsp, hrdi, hrsi, hr14, hkr⟩ := wA_ok
  have hS0 := hst.1
  have hr := (rspOf m).isLt
  have hF : (stackBelow m 512).toNat = (rspOf m).toNat - 512 := stackBelow_toNat (by omega)
  have hb0 : env.regions[0]? = some (stackBelow m 512, 520) := rfl
  refine walk_then (st := ⟨m, Host.addrOf k⟩) hp wA hwf.toWFRo ⟨rfl, trivial⟩ rfl hm
    ⟨fun st hl ↦ cont st ?_, trivial⟩
  obtain ⟨hm1, -, hpc⟩ := hl
  have hreg : ∀ (q : Reg64) (v : Sym), wA.S0.reg q = some v → st.data.regs.get64 q = v.eval env :=
    fun q v h ↦ hm1.regs q v h
  refine ⟨hpc.1, hpc.2, ?_, hm1.kept hwf, ?_, hreg _ _ hrdi, hreg _ _ hrsi,
    (hreg _ _ hr14).trans (BitVec.add_zero _), fun q hq ↦ hreg _ _ (hkr q hq), ?_, ?_, hm1.df⟩
  · exact (hreg _ _ hrsp).trans (BitVec.add_zero _)
  · intro q hq
    refine hm1.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only [stackBelow] at h1 h2 ⊢ <;>
      bv_omega
  · refine hm1.bytesAt_write (o := 496) (n := 8) (v := .reg .rbx) hb0 (by decide) fun i hi ↦ ?_
    rw [hmem]
    exact findWrite_skip (by simp only; omega) (findWrite_head hi)
  · refine hm1.bytesAt_write (o := 504) (n := 8) (v := .reg .r14) hb0 (by decide) fun i hi ↦ ?_
    rw [hmem]
    exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega) (findWrite_head hi))

/-- **`calloc`'s result tested**: from its return, 8 bytes into the frame at `F`, the machine reaches the loop's
start (`AfterB`) or `handle_error`. -/
theorem stageB (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 8)) {F : BitVec 64}
    (hF : rspOf st.data = F + 8#64) (hmap : Mapped st.data.dmem F 520) (hnw : NoWrap F 520)
    {R : MachineState → Prop} (stop : ∀ st', AtStop st' → R st')
    (cont : ∀ st', AfterB k st.data st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let env := Env.ofMachine st.data [(F, 520)] (fun _ ↦ 0) (Host.addrOf (k + 105)).toBitVec
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env backK st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hF, trivial⟩ trivial trivial trivial
  obtain ⟨hmem, hrsp, hkr⟩ := wB_ok
  refine walk_then hp wB hwf.toWFRo ⟨rfl, trivial, trivial⟩ hpc hm
    ⟨fun st' hl ↦ .done _ (stop _ ⟨handleError, handleError_stop, hl.2.2.1⟩), fun st' hl ↦ cont st' ?_, trivial⟩
  obtain ⟨hm1, ⟨hc, -⟩, hpc1⟩ := hl
  refine ⟨hpc1, fun h0 ↦ ?_, fun q hq ↦ hm1.regs _ _ (hkr q hq), (hm1.regs _ _ hrsp).trans hF.symm,
    fun a ↦ hm1.get?_mem0 hwf (fun ⟨w, hw, _⟩ ↦ by rw [hmem] at hw; exact List.not_mem_nil hw), hm1.df⟩
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, env, Env.ofMachine, h0] at hc

/-- **The loop**: from its start, the buffer at `p` (RAX) of zeros, the frame at `F` and the tables at their labels,
apart, the machine reaches the stores to `out` with the row in the buffer (`AfterC`). -/
theorem stageC (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 10)) {F p : BitVec 64}
    (hF : rspOf st.data = F + 8#64) (hrax : st.data.regs.get64 .rax = p) (hmapF : Mapped st.data.dmem F 520)
    (hnwF : NoWrap F 520) (hmapP : Mapped st.data.dmem p 1096) (hnwP : NoWrap p 1096) (hFP : Apart F 520 p 1096)
    (htab : ∀ t ∈ padTabs, BytesAt st.data.dmem (Kraken.label! t.1).toBitVec t.2 ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧ Apart F 520 (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart p 1096 (Kraken.label! t.1).toBitVec t.2.length)
    (halign : ∀ t ∈ keccakPaddingTables, (Kraken.label! t.1).toBitVec.toNat % 32 = 0)
    (hzero : BytesAt st.data.dmem p (List.replicate 1096 0)) {R : MachineState → Prop}
    (cont : ∀ st', AfterC k st.data F p st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let env := loopEnv st.data F p
  have hreg : ∀ r b n, (loopRegions F p)[r]? = some (b, n) →
      (r = 0 ∧ b = F ∧ n = 520) ∨ (r = 1 ∧ b = p ∧ n = 1096) ∨
        (2 ≤ r ∧ ∃ t ∈ padTabs, b = (Kraken.label! t.1).toBitVec ∧ n = t.2.length) := by
    intro r b n h
    match r, h with
    | 0, h => simp at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | 1, h => simp at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    | r + 2, h => exact .inr (.inr ⟨by omega, tableRegions_get (by simpa using h)⟩)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (allOf_of_forall fun e he ↦ ?_) fun r r' b b' n n' hro hne h h' ↦ ?_
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hmapF, hnwF⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hmapP, hnwP⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      obtain ⟨hb, hnw, -⟩ := htab t ht
      exact ⟨fun i hi ↦ by rw [Env.ofMachine_mem0, hb i hi]; rfl, hnw⟩
    · have hr : r < 2 := by
        by_contra hr
        have hl : r < (loopRegions F p).length := (List.getElem?_eq_some_iff.mp h).1
        have hlen : (loopRegions F p).length = 2 + padTabs.length := by
          simp [loopRegions, ProverAsm.Statement.tableRegions]; omega
        simp only [env, List.mem_map, List.mem_range] at hro
        exact hro ⟨r - 2, by omega, by omega⟩
      rcases hreg r b n h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨h2, -⟩
      · rcases hreg r' b' n' h' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, t, ht, rfl, rfl⟩
        · exact absurd rfl hne
        · exact hFP
        · exact (htab t ht).2.2.1
      · rcases hreg r' b' n' h' with ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, t, ht, rfl, rfl⟩
        · unfold Apart at hFP ⊢; omega
        · exact absurd rfl hne
        · exact (htab t ht).2.2.2
      · omega
  have hm0 := match_ofMachine_ro (m := st.data) (regions := loopRegions F p) (vars := fun _ ↦ 0) (ret := 0)
    (ro := (List.range padTabs.length).map (· + 2)) (sregions := [520, 1096] ++ padTabs.map (·.2.length))
    (known := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]) (labels := padTabs.zipIdx.map fun (t, i) ↦ (t.1, i + 2))
    (bounds := (List.range keccakPaddingTables.length).map fun i ↦ alignFact (i + 2) 32) (aliases := [])
    (show RegionsOk (520 :: 1096 :: padTabs.map (·.2.length)) ((F, 520) :: (p, 1096) :: _) from
      ⟨rfl, rfl, regionsOk_tables padTabs⟩) ⟨hF, hrax.trans (BitVec.add_zero _).symm, trivial⟩
    (allOf_of_forall fun x hx ↦ ?_) (allOf_of_forall fun x hx ↦ ?_) trivial
  rotate_left
  · obtain ⟨⟨t, i⟩, hti, rfl⟩ := List.mem_map.mp hx
    exact loop_base (List.mk_mem_zipIdx_iff_getElem?.mp hti)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range] at hi
    obtain ⟨t, ht⟩ : ∃ t, keccakPaddingTables[i]? = some t := ⟨_, List.getElem?_eq_getElem hi⟩
    have hb := loop_base (d := st.data) (F := F) (p := p)
      (show padTabs[i]? = some t by rw [padTabs, List.getElem?_append_left hi, ht])
    have ha := halign t (List.mem_of_getElem? ht)
    have hb' : env.base (i + 2) + BitVec.ofInt 64 0 = (Kraken.label! t.1).toBitVec := by
      rw [show env.base (i + 2) = _ from hb]; simp
    show ((Sym.bin .and .W64 (.ptr (i + 2) 0) (.lit 31)).eval env).toNat < 1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb', BitVec.toNat_and]
    rw [show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hk : ∀ w ∈ loopK.known, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
    intro w hw
    obtain ⟨⟨t, i⟩, hti, hw⟩ := List.mem_flatMap.mp hw
    have hti := List.mk_mem_zipIdx_iff_getElem?.mp hti
    refine knownWords_ok ?_ w hw
    rw [loop_base hti]
    exact (htab t (List.mem_of_getElem? hti)).1
  have hm : Match env loopK st.data := { hm0 with known := hk }
  obtain ⟨hrsp, hrbx, hkr, hws⟩ := wC_ok
  refine walk_then hp wC hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' hl ↦ cont st' ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hl
  have hb0 : env.regions[0]? = some (F, 520) := rfl
  have hb1 : env.regions[1]? = some (p, 1096) := rfl
  have hreg1 : ∀ (q : Reg64) (v : Sym), wC.S0.reg q = some v → st'.data.regs.get64 q = v.eval env :=
    fun q v h ↦ hm1.regs q v h
  refine ⟨hpc1, (hreg1 _ _ hrsp).trans rfl, (hreg1 _ _ hrbx).trans (BitVec.add_zero _), fun q hq ↦ hreg1 _ _ (hkr q hq),
    hm1.kept_ro hwf, fun a ha ↦ hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ ha ?_, fun i hi ↦ ?_,
    hm1.df⟩
  · rcases hws w hw with ⟨hr, h8, hn⟩ | ⟨hr, hn⟩ <;> rw [hr] at hbs
    · cases hbs
      unfold NoWrap at hnwF
      refine .inl ?_
      unfold InRange
      bv_omega
    · cases hbs
      unfold NoWrap at hnwP
      refine .inr ?_
      unfold InRange
      bv_omega
  · have hlen := padBytes_length
    have hr := wC_row i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hr
    rw [hm1.mem 1 p 1096 hb1 i (by omega)]
    unfold memByte
    split
    · next v t hf =>
      rw [hf] at hr
      cases v <;> simp only [litByte?, reduceCtorEq, Option.some.injEq] at hr
      rw [← hr]
      rfl
    · next hf =>
      rw [hf] at hr
      simp only [litByte?, Option.some.injEq] at hr
      rw [← hr]
      have := hzero i (by rw [List.length_replicate]; omega)
      rw [List.getElem_replicate] at this
      exact this

/-- **`out` filled and the return**: from the stores' start, the frame the 512 bytes below the entry `m0`'s RSP,
`out` at `o` (R14) apart from it, the entry's return address and the saved RBX and R14 in place, the machine returns
(`AfterD`). -/
theorem stageD (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 512) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 85)) {o vb vr : BitVec 64} (hF : rspOf st.data = stackBelow m0 512 + 8#64)
    (hr14 : st.data.regs.get64 .r14 = o) (hmapF : Mapped st.data.dmem (stackBelow m0 512) 520)
    (hmapO : Mapped st.data.dmem o 24) (hnwO : NoWrap o 24) (hFO : Apart (stackBelow m0 512) 520 o 24)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) = m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hrbx : BytesAt st.data.dmem (stackBelow m0 512 + BitVec.ofNat 64 496) ((List.range 8).map (Sym.byteOf vb)))
    (hr14s : BytesAt st.data.dmem (stackBelow m0 512 + BitVec.ofNat 64 504) ((List.range 8).map (Sym.byteOf vr)))
    {R : MachineState → Prop} (cont : ∀ st', AfterD m0 st.data o vb vr st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  let env := frameEnv m0 st.data 512 [(o, 24)]
  have hwf : env.WF := Env.wf_of ⟨⟨hmapF, frame_noWrap hst⟩, ⟨hmapO, hnwO⟩, trivial⟩ (List.pairwise_pair.mpr hFO)
  have hm : Match env outK st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF, hr14.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hmem, hrsp, hrax, hrb, hr4, hkr⟩ := wD_ok
  refine walk_then hp wD hwf.toWFRo ⟨trivial, trivial⟩ hpc hm ⟨fun st' hl ↦ cont st' ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hl
  have hb1 : env.regions[1]? = some (o, 24) := rfl
  have hw : ∀ off (v : Sym), off + 8 ≤ 24 → (∀ i < 8, findWrite 1 (off + i) wD.S0.mem = some (v, i)) →
      UsizeAt st'.data.dmem (o + BitVec.ofNat 64 off) (v.eval env).toNat :=
    fun off v ho h ↦ ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi ↦ by
      have := hm1.bytesAt_write hb1 ho h i (by simpa using hi)
      simpa only [List.getElem_map, List.getElem_range] using this
  refine ⟨?_, (hm1.regs _ _ hrsp).trans (frame_rsp 512 8), (hm1.regs _ _ hrax).trans (BitVec.add_zero _),
    (hm1.regs _ _ hrb).trans (KeccakF.load_of_wordAt hrbx), (hm1.regs _ _ hr4).trans (KeccakF.load_of_wordAt hr14s),
    fun q hq ↦ hm1.regs _ _ (hkr q hq), hm1.kept hwf, fun q hq ↦ ?_, ?_, ?_, ?_, hm1.df⟩
  · rw [hpc1]
    exact load_ret hst hret
  · refine hm1.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl <;> cases hbs <;> unfold InRange <;> simp only at h1 h2 <;> bv_omega
  · have := hw 0 (.lit 137) (by decide) fun i hi ↦ by
      rw [hmem]
      exact findWrite_skip (by simp only; omega) (findWrite_skip (by simp only; omega) (findWrite_head hi))
    rwa [BitVec.add_zero] at this
  · exact hw 8 (.reg .rbx) (by decide) fun i hi ↦ by
      rw [hmem]
      exact findWrite_skip (by simp only; omega) (findWrite_head hi)
  · exact hw 16 (.lit 137) (by decide) fun i hi ↦ by
      rw [hmem]
      exact findWrite_head hi

omit [Host] in
/-- `KeccakTable::padding`'s tables have `32`-byte alignment. -/
theorem keccakPadding_align : ∀ t ∈ keccakPaddingTables, ProverAsm.Statement.tableAlign t.1 = 32 := by decide

/-- **`KeccakTable::padding`'s run**: from `Table::padding`'s precondition with `S` bytes of stack, `Sc + 512` of
them `calloc`'s and the frame's, the function returns with `PadPost` of the row's bytes or reaches `handle_error`. -/
theorem keccakPadding_run (hp : Placed code k) {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc)
    (hS : Sc + 512 ≤ S) (σ : RtState) :
    SpecOrStop (Host.addrOf k) (PaddingPre rt S σ .keccak) (PadPost rt Sc 512 σ 137 padBytes) := by
  intro m hpre
  obtain ⟨hrt, -, hdf, hom, hreg, htabs⟩ := hpre
  obtain ⟨htabs, hnown⟩ := htabs rfl
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := hreg.1 _ List.mem_cons_self
  dsimp only at hnw hap hown
  obtain ⟨hgot, -⟩ := ProverAsm.Bus.X64.gotAt_of_regions (syms := ["calloc"]) hrt hreg (by decide)
  have hst := hrt.1
  have hS0 := hst.1
  have hr := (rspOf m).isLt
  have hrtop := hst.2.1
  have hFn : (stackBelow m 512).toNat = (rspOf m).toNat - 512 := stackBelow_toNat (by omega)
  have hrS : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold NoWrap at hnw
  -- The frame's bytes and the return address: on the stack, mapped, none of the runtime's.
  have hstk : ∀ q, InRange (stackBelow m 512) 520 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦
    Commit.X64.Finish.stack_ok hrt (by unfold InRange at hq; unfold scratchRet InRange; unfold stackBelow at hq; bv_omega)
  have hFO : Apart (stackBelow m 512) 520 (reg m .rdi) 24 := by
    unfold Apart at hap ⊢; rw [hFn]; rw [hrS] at hap; omega
  have htab : ∀ t ∈ padTabs, ProverAsm.Statement.TableAt m S t := fun t ht ↦ htabs t (by
    simp only [padTabs, List.mem_append] at ht ⊢
    exact ht.imp id fun h ↦ List.mem_of_mem_take h)
  refine stageA hp hst (by omega) hom hnw hap hgot fun st hA ↦ ?_
  have hpre1 : RtPre rt Sc σ st.data :=
    RtPre.of_push (j := 512) (RtPre.mono hrt (by omega)) hA.rsp hA.kept hA.same
  have hN : (reg st.data .rdi).toNat * (reg st.data .rsi).toNat = 1096 := by rw [hA.rdi, hA.rsi]; rfl
  refine Eventually.bind (Spec.apply (hcal σ) hA.pc ⟨hpre1, by rw [hN]; decide, hA.df.trans hdf⟩)
    fun st2 ⟨hpc2, hrsp2, hcp, hdf2⟩ ↦ ?_
  obtain ⟨σ', ⟨hrtp, halloc⟩, hzero⟩ := id hcp
  rw [hN] at halloc hzero
  have hsv2 := hrtp.1
  have hkp : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → (st2.data.dmem.get? q).isSome := fun q hq ho ↦
    hsv2.2 q (fun h ↦ h.elim ho False.elim) (hA.kept q hq)
  -- A byte of `m` that is mapped and none of the runtime's, off `calloc`'s scratch stack, keeps its value there.
  have hcal2 : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratch st.data Sc q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q hm ho hs ↦ hrtp.2.2.2.1 q fun h ↦ by
    rcases h with h | h | h | h
    · exact ho h
    · exact hs h
    · exact h
    · exact not_isNone_of_isSome (hA.kept q hm) h
  have hframe2 : ∀ q, InRange (stackBelow m 512) 520 q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ hcal2 q (hstk q hq).1 (hstk q hq).2 fun hs ↦ by
      unfold scratch InRange at hs; unfold InRange at hq; rw [hA.rsp] at hs; unfold stackBelow at hs hq; bv_omega
  have hmapF2 : Mapped st2.data.dmem (stackBelow m 512) 520 := fun i hi ↦
    hkp _ (hstk _ (inRange_add (by omega) hi)).1 (hstk _ (inRange_add (by omega) hi)).2
  refine stageB hp (hpc2.trans hA.ret) (F := stackBelow m 512) (by rw [hrsp2, hA.rsp]) hmapF2
    (by unfold NoWrap; omega) (fun st' h ↦ .inr h) fun st3 hB ↦ ?_
  rcases halloc with ⟨h0, -⟩ | ⟨-, hand, -, -⟩
  · exact absurd h0 hB.rax
  set F := stackBelow m 512 with hFdef
  set p := reg st2.data .rax with hpdef
  have hB2 : ∀ q, st3.data.dmem.get? q = st2.data.dmem.get? q := hB.mem
  -- What the run so far keeps: a byte of `m` mapped, none of the runtime's, off the stack.
  have hkeep3 : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange F 512 q → ¬ scratch st.data Sc q →
      st3.data.dmem.get? q = m.dmem.get? q := fun q hm ho h1 h2 ↦ by rw [hB2, hcal2 q hm ho h2, hA.same q h1]
  have hoffstk : ∀ q, ¬ scratchRet m S q → ¬ InRange F 512 q ∧ ¬ scratch st.data Sc q := by
    intro q hq
    refine ⟨fun h ↦ hq ?_, fun h ↦ hq ?_⟩
    · unfold InRange at h; unfold scratchRet InRange; rw [hFdef] at h; unfold stackBelow at h; bv_omega
    · unfold scratch InRange at h; rw [hA.rsp] at h; unfold scratchRet InRange; unfold stackBelow at h; bv_omega
  -- The buffer holds none of the caller's bytes.
  have hnotblk : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ InRange p 1096 q :=
    fun q hm ho hb ↦ handed_not_mine hA.kept hand hb hm ho
  have hnwP : NoWrap p 1096 := hand.2.1
  have hFP : Apart F 520 p 1096 := apart_of_inRange (by unfold NoWrap; omega) hnwP (by omega) (by omega)
    fun q hq ↦ hnotblk q (hstk q hq).1 (hstk q hq).2
  have hsub : ∀ t ∈ padTabs, t ∈ keccakPaddingTables ++ keccakWindowsTables := fun t ht ↦ by
    simp only [padTabs, List.mem_append] at ht ⊢
    exact ht.imp id fun h ↦ List.mem_of_mem_take h
  have htab3 : ∀ t ∈ padTabs, BytesAt st3.data.dmem (Kraken.label! t.1).toBitVec t.2 ∧
      NoWrap (Kraken.label! t.1).toBitVec t.2.length ∧ Apart F 520 (Kraken.label! t.1).toBitVec t.2.length ∧
      Apart p 1096 (Kraken.label! t.1).toBitVec t.2.length := by
    intro t ht
    obtain ⟨⟨hb, -⟩, hmap, hnwt, hapt⟩ := htab t ht
    have hno : ∀ i < t.2.length, ¬ σ.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
      hnown _ (List.mem_map_of_mem (hsub t ht))
    unfold NoWrap at hnwt
    unfold Apart ProverAsm.Statement.stackOf at hapt
    rw [hrS] at hapt
    have hoff : ∀ i < t.2.length, ¬ scratchRet m S ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
      fun i hi h ↦ by unfold scratchRet InRange at h; bv_omega
    refine ⟨fun i hi ↦ ?_, hnwt, by unfold Apart; rw [hFn]; omega,
      apart_of_inRange hnwP hnwt (by omega) (padTabs_pos t ht) fun q hq hq' ↦ ?_⟩
    · rw [hkeep3 _ (hmap i hi) (hno i hi) (hoffstk _ (hoff i hi)).1 (hoffstk _ (hoff i hi)).2]
      exact hb i hi
    · have he : (Kraken.label! t.1).toBitVec + BitVec.ofNat 64 (q - (Kraken.label! t.1).toBitVec).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      exact hnotblk q (he ▸ hmap _ hq') (he ▸ hno _ hq') hq
  have hzero3 : BytesAt st3.data.dmem p (List.replicate 1096 0) := fun i hi ↦ by
    rw [hB2]; exact (hzero hB.rax).2 i hi
  refine stageC hp hB.pc (F := F) (p := p) ((hB.rsp).trans (by rw [hrsp2, hA.rsp]))
    (hB.regs .rax (by simp)) (fun i hi ↦ by rw [hB2]; exact hmapF2 i hi) (by unfold NoWrap; omega)
    (fun i hi ↦ by rw [hB2]; exact hand.1 i hi) hnwP hFP htab3
    (fun t ht ↦ by have := (htab t (by simp only [padTabs, List.mem_append]; exact .inl ht)).1.2
                   rwa [keccakPadding_align t ht] at this) hzero3 fun st4 hC ↦ ?_
  -- The stores' start: the frame's bytes outside the loop's writes are as at `calloc`'s call.
  have hC3 : ∀ q, InRange F 520 q → ¬ InRange (F + 8#64) 488 q → st4.data.dmem.get? q = st3.data.dmem.get? q :=
    fun q hq h1 ↦ hC.same q fun h ↦ h.elim h1 fun h ↦ hnotblk q (hstk q hq).1 (hstk q hq).2 h
  have hsaved : ∀ o v, 496 ≤ o → o + 8 ≤ 520 →
      BytesAt st.data.dmem (F + BitVec.ofNat 64 o) ((List.range 8).map (Sym.byteOf v)) →
      BytesAt st4.data.dmem (F + BitVec.ofNat 64 o) ((List.range 8).map (Sym.byteOf v)) := by
    intro o v h1 h2 hb i hi
    simp only [List.length_map, List.length_range] at hi
    have hq : InRange F 520 (F + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      unfold InRange; rw [hFdef]; unfold stackBelow; bv_omega
    rw [hC3 _ hq (by unfold InRange; rw [hFdef]; unfold stackBelow; bv_omega), hB2, hframe2 _ hq]
    exact hb i (by simpa using hi)
  refine stageD hp (StackOk.mono hst (by omega)) hC.pc (o := reg m .rdi) (vb := m.regs.get64 .rbx)
    (vr := m.regs.get64 .r14) hC.rsp
    ((hC.regs .r14 (by simp)).trans ((hB.regs .r14 (by simp)).trans ((hsv2.1 .r14 rfl).trans hA.r14)))
    (fun i hi ↦ hC.kept _ (by rw [hB2]; exact hmapF2 i hi))
    (fun i hi ↦ hC.kept _ (by rw [hB2]; exact hkp _ (hom i hi) (hown i hi))) hnw hFO
    (fun j hj ↦ ?_) (hsaved 496 _ (by omega) (by omega) hA.rbx) (hsaved 504 _ (by omega) (by omega) hA.r14s)
    fun st5 hD ↦ .done _ (.inl ⟨hD.pc, hD.rsp, ?_⟩)
  · have hq : InRange F 520 (rspOf m + BitVec.ofNat 64 j) := by
      unfold InRange; rw [hFdef]; unfold stackBelow; bv_omega
    rw [hC3 _ hq (by unfold InRange; rw [hFdef]; unfold stackBelow; bv_omega)]
    refine hkeep3 _ (hstk _ hq).1 (hstk _ hq).2 (by unfold InRange; rw [hFdef]; unfold stackBelow; bv_omega) ?_
    unfold scratch InRange; rw [hA.rsp]; unfold stackBelow; bv_omega
  -- `PadPost`: the call between `st` and `st2`, then the loop's and the stores' writes.
  have hlen := padBytes_length
  refine ⟨st.data, st2.data, hA.rdi, hA.rsi, hA.rsp, hA.kept, hA.same, hcp, hdf2, hB.rax,
    fun q h ↦ hD.kept _ (hC.kept _ (by rw [hB2]; exact h)), fun q hq ↦ ?_, hD.w0, ?_, hD.w16, hD.rax,
    hD.df.trans (hC.df.trans hB.df), fun q hq ↦ ?_, fun hap' i hi ↦ ?_⟩
  · rw [hD.same q fun h ↦ hq (.inl h), hC.same q fun h ↦ h.elim (fun h ↦ hq (.inr (.inl ?_))) fun h ↦ hq (.inr (.inr h)),
      hB2]
    unfold InRange at h ⊢; rw [hFdef] at h; unfold stackBelow at h; bv_omega
  · have := hD.w8
    rwa [hC.rbx] at this
  · simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hD.rbx
      | exact hD.r14
      | exact (hD.regs _ (by simp)).trans ((hC.regs _ (by simp)).trans ((hB.regs _ (by simp)).trans
          ((hsv2.1 _ rfl).trans (hA.saved _ (by simp)))))
  · rw [hD.same _ fun h ↦ hap' _ h (inRange_of_noWrap hnwP (by omega))]
    exact hC.row i hi

/-- **`KeccakTable::padding` meets `Table::padding`'s contract** with `S` bytes of stack, `Sc + 512` of them
`calloc`'s and the frame's. -/
theorem keccakPadding_spec (hp : Placed code k) {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc)
    (hS : Sc + 512 ≤ S) (σ : RtState) :
    SpecOrStop (Host.addrOf k) (PaddingPre rt S σ .keccak) (PaddingPost rt S σ .keccak) := by
  intro m hpre
  refine (keccakPadding_run hp hcal hS σ m hpre).mono fun st h ↦
    h.imp (fun h ↦ ⟨h.1, h.2.1, paddingPost_of hpre hS (by rw [padding_size]; decide)
      (by rw [padding_size]; decide) (by rw [padding_size]; exact h.2.2)⟩) id

end

end ProverAsm.Layout.X64.Tables.Keccak

namespace ProverAsm.Layout.X64.Tables

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverX64V3Clmul.Witness ProverX64V3Clmul.Calib
open ProverAsm.Statement.Build.X64

public section

/-- **`Table::padding`'s contract** for every table, the five functions placed, with `S` bytes of stack, `Sc + 512`
of them `calloc`'s and the frame's. -/
theorem paddingSpec [Host] {k1 k2 k3 k4 k5 : Nat} (h1 : Placed TablePadding3.code k1)
    (h2 : Placed TablePadding4.code k2) (h3 : Placed TablePadding2.code k3) (h4 : Placed TablePadding5.code k4)
    (h5 : Placed TablePadding.code k5) {rt : Runtime} {S Sc : Nat} (hcal : CallocSpec rt Sc) (hS : Sc + 512 ≤ S) :
    PaddingSpec rt S := by
  intro v kind hv σ
  by_cases hk : kind = .keccak
  · subst hk
    simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons,
      List.zip_nil_left, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, reduceCtorEq, and_false,
      false_or, and_true] at hv
    subst hv
    rw [show keccakVtable.padding = TablePadding.entryLabel from rfl, h5.label TablePadding.entry_at,
      (by decide +kernel : TablePadding.entryOffset = 0), Nat.add_zero]
    exact Keccak.keccakPadding_spec h5 hcal hS σ
  · exact callocPadding_spec h1 h2 h3 h4 hcal (by omega) v kind hv hk σ

end

#guard_axioms paddingSpec

end ProverAsm.Layout.X64.Tables
