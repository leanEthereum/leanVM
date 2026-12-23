module

public import ProverX64V3Clmul.Mle.EvalPar.Exec
public import ProverX64V3Clmul.Mle.EvalPar.Jump
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Mle.EqTabSer.Proof
public import ProverX64V3Clmul.Mle.FillDbl.LevelStep
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Model.Bus.Balance.ShareEquiv
public import ProverAsm.Contract.Commit.MleEvalJump
import ProverAsm.Heavy
public import ProverAsm.Mle.Eval

/-!
# `mle_eval_par`'s entry (x86-64)

The entry's walk (`wEntry`, region 0 the frame of `312` bytes from `F - 8` to the entry's return
address, region 1 the result's 24 bytes at RDI): the six pushes and the locals, the assert
`len ≤ 2^n` (else `panic`, a stop), then

- a whole table below `PAR_THRESHOLD`: the pops and the tail jump to `mle_eval`, which meets
  `MleEvalParPost` from there (`MleEvalSpec`, `mleEvalPre_of_par`, `MleEvalParPost.of_jump`);
- an empty table: zero at the result, the pops and `ret` (`mleValue [] point = 0`);
- else the `low_vars` asserts (`3 ≤ n`, `2^low_vars` divides `len`, else `panic`), and the call of
  `packed_eq` on the point's first `low_vars` coordinates into the frame (`AtPacked`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
  ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Contract.Commit.MleEvalPar ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Calib (frame_noWrap frame_add load_ret stackBelow_toNat)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of Mapped.sub)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Runtime (retOf_congr addr_of_sub')

@[expose] public section

/-- The frame's base, `F - 8`: `304` below the entry's RSP. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 304

/-- The end of a run of `mle_eval_par` from `m0`: back with `MleEvalParPost`, or at a stop. -/
def Goal [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (table : List K) (point : List E) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    MleEvalParPost rt S σ T pool wp cell sc table point m0 st.data) ∨ AtStop st

/-- **At the call of `packed_eq`**: RSP the frame's base, the low table's place `F + 152` in RDI, the
point in RSI and at `F + 32`, `low_vars = min(n, 10)` in RDX and at `F + 64`, the table in RBX,
its length in R12, `n` in R14, the result in R15; the pushes and the return address in place;
memory the entry's but the frame below RSP; and what the asserts established: the table not
empty, at most `2^n` words, a multiple of `2^low_vars` words, and `3 ≤ n`. -/
structure AtPacked [Host] (k : Nat) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear9packed_eq"
  ret : retOf st.data = Host.addrOf (k + 46)
  rsp : rspOf st.data = fb m0
  rdi : reg st.data .rdi = fb m0 + BitVec.ofInt 64 160
  rsi : reg st.data .rsi = reg m0 .rcx
  rdx : reg st.data .rdx = BitVec.ofNat 64 (min (reg m0 .r8).toNat 10)
  rbx : reg st.data .rbx = reg m0 .rsi
  r12 : reg st.data .r12 = reg m0 .rdx
  r14 : reg st.data .r14 = reg m0 .r8
  r15 : reg st.data .r15 = reg m0 .rdi
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  df : st.data.df = m0.df
  point : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 (reg m0 .rcx).toNat
  lv : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (min (reg m0 .r8).toNat 10)
  push : ∀ j < 6, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (256 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat
  same : SameOutside m0.dmem st.data.dmem (InRange (fb m0) 304)
  kept : Kept m0.dmem st.data.dmem
  len_ne : (reg m0 .rdx).toNat ≠ 0
  len_le : (reg m0 .rdx).toNat ≤ 2 ^ (reg m0 .r8).toNat
  n3 : 3 ≤ (reg m0 .r8).toNat
  dvd : (reg m0 .rdx).toNat % 2 ^ min (reg m0 .r8).toNat 10 = 0
  /-- Not a whole table below `PAR_THRESHOLD`. -/
  big : ¬ ((reg m0 .rdx).toNat < 4096 ∧ (reg m0 .rdx).toNat = 2 ^ (reg m0 .r8).toNat)

end

/-! ## Values -/

public section

/-- The multilinear of the empty table is zero. -/
theorem mleValue_nil (point : List E) : mleValue [] point = 0 := by
  unfold mleValue mleK
  refine ProverAsm.Model.Bus.Balance.mleA_zero point _ fun i hi ↦ ?_
  simp only [Array.getElem_map, Array.getElem_ofFn, List.getD_nil]
  exact ProverAsm.Model.Bus.Balance.ofK_zero

theorem toBytes_zero : E.toBytes 0 = List.replicate 24 0 := by decide

/-- **`mleValue` is the model's padded table's multilinear** (`ProverAsm.Mle.padTable`), the value
`mle_site_mleK` gives. -/
theorem mleValue_eq_padTable (table : List K) (point : List E) :
    mleValue table point = mleK (ProverAsm.Mle.padTable table.toArray point.length) point := by
  unfold mleValue ProverAsm.Mle.padTable
  congr 2
  funext i
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `1 << n` for `n < 64`. -/
theorem shl_one_toNat {x : BitVec 64} (hx : x.toNat < 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat := by
  have h : ∀ n < 64, (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)).toNat = 2 ^ n := by
    decide +kernel
  have hx' : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hx']
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h _ hx

/-- `bzhi x y = 0`, `y < 256`: `x` is a multiple of `2^y`. -/
theorem bzhi_zero {x y : BitVec 64} (hy : y.toNat < 64) (h : BinOp.apply .bzhi .W64 x y = 0) :
    x.toNat % 2 ^ y.toNat = 0 := by
  have h' := congrArg BitVec.toNat h
  simp only [BinOp.apply, ext_W64, low, Width.bits, BitVec.toNat_setWidth] at h'
  rw [Nat.mod_eq_of_lt (a := y.toNat) (by omega), Nat.mod_eq_of_lt x.isLt] at h'
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)] at h'

end

/-! ## The entry -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E}
  {m : MachineData}

/-- **A walk to a call of a stop entry** ends at the stop. -/
theorem stop_of_walk (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env stopS st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ (h.2.2.call_stop fun st hpc ↦ ⟨l, hl, hpc⟩)), trivial⟩

omit [Host] in
/-- `setcc` of two conditions into two registers' low bytes, `and` of the bytes, tested for zero: both
did not hold. -/
theorem setcc_and_eq (x y : BitVec 64) (a b : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 x (if a then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 y (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) = !(a && b) := by
  have hm : ∀ (x : BitVec 64) (v : BitVec 8), (x.replaceLow v).setWidth 8 = v := fun x v ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.replaceLow, BitVec.drop, BitVec.getLsbD_setWidth, show i < 64 by omega, decide_true,
      Bool.true_and]
    have e : ∀ n (y : BitVec n) (z : BitVec 8), y.append z = y ++ z := fun _ _ _ ↦ rfl
    rw [e, BitVec.getLsbD_append]
    simp [hi]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, hm]
  cases a <;> cases b <;> decide

/-- **The empty table's return**: memory changed only on the stack and in the result's 24 bytes,
which hold zero, the callee-saved registers and the mapped memory kept: `MleEvalParPost`, with no
dispatch (the runtime's state, the pool and `IN_TASK` the entry's). -/
theorem post_empty (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m)
    (hnil : table = []) {m' : MachineData} (hsv : Saved m m') (hdf : m'.df = false)
    (hso : SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ InRange (reg m .rdi) 24 q))
    (hzero : ∀ i < 24, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some 0) :
    MleEvalParPost rt S σ T pool wp cell sc table point m m' := by
  obtain ⟨-, -, hrt, hpr, -, -, -, -, -, -, -, -, -, hrg, hsp, -, hsa, hss, -, -, hin, -⟩ := hpre
  obtain ⟨hstk, hinv, hla, hno, hgot, hgoff⟩ := hrt
  have hscr : ∀ q, scratch m S q → scratchRet m S q := fun _ h ↦ scratchRet_of_scratch h
  -- The result's region: first of the regions.
  have hrdiR := hrg.1 (reg m .rdi, 24) (by simp [mleRegions])
  have hrdiIn : ∀ q, InRange (reg m .rdi) 24 q → InRegions (mleRegions m table.length point.length ++
      [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++
      (tableRegions oodTables ++ vtableRegions (dispatchVtables (mleEvalVtables ++ fillEqVtables)))) q :=
    fun q hq ↦ ⟨(reg m .rdi, 24), by simp [mleRegions], hq⟩
  have hown : ∀ q, InRange (reg m .rdi) 24 q → ¬ σ.own q := fun q hq ho ↦ by
    have := hrdiR.2.1 (q - reg m .rdi).toNat hq
    rw [off, addr_of_sub'] at this
    exact this ho
  -- What changed is none of the runtime's bytes, none of its GOT slots.
  have hfr : ∀ q, σ.own q → m'.dmem.get? q = m.dmem.get? q := fun q ho ↦
    hso q fun h ↦ h.elim (fun hs ↦ hno q (hscr q hs) ho) fun hr ↦ hown q hr ho
  have hgs : GotSlots σ m'.dmem := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgot hso
    fun l hl i hi h ↦ h.elim (fun hs ↦ hgoff l hl i hi (hscr _ hs)) fun hr ↦ hrdiR.2.2 l hl i hi hr
  have hrt' : RtAt rt σ m'.dmem :=
    ⟨rt.inv_frame σ _ _ hinv hfr, ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hsv.2, hgs⟩
  -- The bytes the pool reads are off the stack and apart from the result.
  have hag : ∀ q, PoolReads pool wp T cell sc.tbs sc.off m.dmem q → (m.dmem.get? q).isSome →
      m'.dmem.get? q = m.dmem.get? q := fun q hq _ ↦ hso q fun h ↦ by
    have hq' : DispatchReads pool wp T cell m.dmem q ∨
        ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q := by
      rcases hq with h | h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inl h))))
      · exact .inl (.inr (.inr (.inr (.inr h))))
      · exact .inr h
    rcases hq' with hq | ⟨i, hi, hq⟩
    · obtain ⟨h1, -, -, h4⟩ := hsa.2.2.2 q hq
      rcases h with hs | hr
      · exact h1 (hscr q hs)
      · exact h4 (by
          obtain ⟨r, hr', hq'⟩ := hrdiIn q hr
          exact ⟨r, List.mem_append_right _ hr', hq'⟩)
    · have hmem : (scratchCell (sc.tbs i) sc.off, scratchCellBytes) ∈ sc.regions T :=
        List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩
      rcases h with hs | hr
      · exact Fragment.not_scratchRet_of_offStack hstk (hss _ hmem) hq (hscr q hs)
      · exact hsp q ⟨_, hmem, hq⟩ (hrdiIn q hr)
  -- `IN_TASK`'s byte is apart from the result and off the stack.
  have hitR := hrg.1 (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) (by simp)
  have hpw := hrg.2
  simp only [mleRegions, List.cons_append, List.pairwise_cons] at hpw
  have hap : Apart (reg m .rdi) 24 (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 := hpw.1 (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) (by simp)
  have hit : WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := hin.of_agree fun i hi ↦ hso _ fun h ↦ by
    have hq : InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 (sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) :=
      inRange_of_lt hi
    rcases h with hs | hr
    · exact Fragment.not_scratchRet_of_offStack hstk hitR.1 hq (hscr _ hs)
    · exact ProverAsm.Runtime.not_both_of_apart hap hrdiR.1.1 hitR.1.1 hr hq
  refine ⟨σ, ⟨sc.lines, DispatchRt.of_agree hrt' hpr hsv.2 hag rfl fun q h ↦ .inl h, hsv, hdf,
    fun q hq ↦ hso q fun h ↦ hq ?_⟩, hit, ?_⟩
  · rcases h with hs | hr
    · refine .inl ⟨.inl hs, fun ⟨b, hb, hnb, hl, _⟩ ↦ ?_⟩
      rcases hnb with hn | ⟨i, hi, rfl⟩
      · exact hn hb
      · exact hl i hi rfl
    · exact .inr (.inl hr)
  · subst hnil
    rw [mleValue_nil, toBytes_zero]
    intro i hi
    simp only [List.length_replicate] at hi
    rw [hzero i hi, List.getElem_replicate]

/-- **`mle_eval_par`'s entry**: the asserts stop, the empty table returns zero, a whole table below
`PAR_THRESHOLD` meets the contract through `mle_eval` (`MleEvalSpec`), and the rest reaches the call
of `packed_eq` (`AtPacked`), from where `cont` goes on. -/
theorem entry {tb : BitVec 64} {off : Nat} (hp : Placed code k)
    (hEval : MleEvalSpec rt S cell tb off) (hS : 304 ≤ S) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m)
    (cont : ∀ st, AtPacked k m st →
      Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m) st) :
    Eventually (step1 Host.exe) (Goal rt S σ T pool wp cell sc table point m)
      ⟨m, Kraken.label! mleEvalParLabel⟩ := by
  rw [show mleEvalParLabel = entryLabel from rfl, hp.label entry_at, show entryOffset = 0 from rfl]
  have hpre0 := hpre
  obtain ⟨hdf0, -, hrt, -, -, hlen, -, hpl, hle, hmap, -, -, -, hrg, -, -, -, -, -, -, -⟩ := hpre
  have hst := hrt.1
  have hS0 := hst.1
  have hR8 := hst.2.1
  have hsmap := hst.2.2
  -- The frame: the `304` bytes below RSP and the return address, on the stack.
  have hS1 : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := toNat_sub_of hS0
  have hfbN0 : (rspOf m - BitVec.ofNat 64 304).toNat = (rspOf m).toNat - 304 := toNat_sub_of (by omega)
  have hfbN : (fb m).toNat = (rspOf m).toNat - 304 := hfbN0
  have hst304 : StackOk m 304 := ⟨by omega, hR8, Mapped.sub hsmap (by omega) (by omega) (by omega)⟩
  have hfnw : NoWrap (fb m) 312 := frame_noWrap hst304
  have hfmap : Mapped m.dmem (fb m) 312 := hst304.2.2
  have hfin : ∀ q {o n : Nat}, (fb m).toNat + o ≤ q.toNat → q.toNat < (fb m).toNat + o + n →
      o + n ≤ 304 → scratch m S q := fun q o n h1 h2 h3 ↦ by
    unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hS1]
    omega
  have hfsR : ∀ q, InRange (fb m) 312 q → scratchRet m S q := fun q hq ↦ by
    unfold NoWrap at hfnw
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw] at hq
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hS1]
    omega
  -- The result's 24 bytes, off the stack.
  have hrdiR := hrg.1 (reg m .rdi, 24) (by simp [mleRegions])
  have hrnw : NoWrap (reg m .rdi) 24 := hrdiR.1.1
  have hap : Apart (fb m) 312 (reg m .rdi) 24 := EqTabSer.apart_of_out (by decide) (by decide) hfnw
    fun j hj hin ↦ Fragment.not_scratchRet_of_offStack hst hrdiR.1 (inRange_of_lt hj) (hfsR _ hin)
  set env : Env := Env.ofMachine m [(fb m, 312), (reg m .rdi, 24)] (fun _ ↦ 0)
    (Host.addrOf (k + 46)).toBitVec with henv
  have hwf : env.WF := Env.wf_of ⟨⟨hfmap, hfnw⟩, ⟨hmap, hrnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm0 : Match env entryS m :=
    match_ofMachine (m := m) (regions := [(fb m, 312), (reg m .rdi, 24)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 46)).toBitVec) (sregions := [312, 24])
      (known := [(.rsp, .ptr 0 304), (.rdi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      ⟨rfl, rfl, trivial⟩
      ⟨by
        show reg m .rsp = (rspOf m - BitVec.ofNat 64 304) + BitVec.ofInt 64 304
        rw [show BitVec.ofInt 64 304 = BitVec.ofNat 64 304 from rfl, BitVec.sub_add_cancel]
        rfl,
       by
        show reg m .rdi = reg m .rdi + BitVec.ofInt 64 0
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
      trivial trivial trivial
  -- A write of the frame below `304` is on the stack.
  have hwr0 : ∀ q (w : Write) (b : BitVec 64) (sz : Nat), env.regions[w.r]? = some (b, sz) →
      w.r = 0 → w.off + w.n ≤ 304 → b.toNat + w.off ≤ q.toNat → q.toNat < b.toNat + w.off + w.n →
      scratch m S q := fun q w b sz hb hr hn h1 h2 ↦ by
    rw [hr] at hb
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact hfin q h1 h2 hn
  have hstop : ∀ {S' : SState} (st : MachineState), Match env S' st.data →
      S'.reg .rsp = some (.ptr 0 8) →
      Mapped st.data.dmem (reg st.data .rsp - 8#64) 8 ∧ NoWrap (reg st.data .rsp - 8#64) 8 :=
    fun st hm h ↦ by
      have he : reg st.data .rsp - 8#64 = fb m := by
        show st.data.regs.get64 .rsp - 8#64 = fb m
        rw [hm.regs _ _ h]
        show fb m + BitVec.ofInt 64 8 - 8#64 = fb m
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
      rw [he]
      unfold NoWrap at hfnw
      exact ⟨EqTabSer.Mapped.of_kept (Mapped.sub hfmap le_rfl (by omega) (by omega)) (hm.kept hwf),
        by unfold NoWrap; omega⟩
  refine walk_then hp wEntry hwf.toWFRo (by simp [AllOf, Stop.RetOk, env]) rfl hm0
    ⟨fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_, fun st h ↦ ?_,
      trivial⟩
  · -- `len > 2^n`: `panic`.
    obtain ⟨hm, -, hpc⟩ := h
    have := hstop st hm entry_stops.1
    exact stop_of_walk hp wStop476 (by simp [stopEntries]) hpc this.1 this.2 fun st h ↦ .inr h
  · -- The empty table: zero at the result, `ret`.
    obtain ⟨hm, hc, hpc⟩ := h
    obtain ⟨hsp, hkeep, hwr, hfind⟩ := entry_ret
    simp only [CondsOk, AllOf] at hc
    have c1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rdx) (reg m .rdx))
      (BitVec.ofNat 64 0) = true at c1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at c1
    have hnil : table = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, c1]; rfl)
    have hsv : Saved m st.data := hm0.saved hm hwf rfl hkeep
    refine .done _ (.inl ⟨?_, ?_, post_empty hpre0 hnil hsv (hm.df.trans hdf0) ?_ ?_⟩)
    · rw [hpc]
      exact load_ret (rest := [(reg m .rdi, 24)]) hst304 fun _ _ ↦ rfl
    · show st.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hsp]
      show fb m + BitVec.ofInt 64 312 = rspOf m + 8#64
      rw [show BitVec.ofInt 64 312 = BitVec.ofNat 64 (304 + 8) from rfl]
      exact frame_add 304 8
    · intro q hq
      refine hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq ?_
      rcases hwr w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
      · exact .inl (hwr0 q w b sz hb hr hn h1 h2)
      · rw [hr] at hb
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold NoWrap at hrnw
        exact .inr ((ProverX64V3Clmul.Runtime.inRange_iff hrnw).mpr ⟨by omega, by omega⟩)
    · intro i hi
      rw [hm.mem 1 (reg m .rdi) 24 rfl i hi]
      simp only [memByte, hfind i hi]
      simp [Sym.eval, Sym.byteOf]
  · -- `n ≤ 2`: `panic`.
    obtain ⟨hm, -, hpc⟩ := h
    have := hstop st hm entry_stops.2.1
    exact stop_of_walk hp wStop481 (by simp [stopEntries]) hpc this.1 this.2 fun st h ↦ .inr h
  · -- `2^low_vars` does not divide `len`: `panic`.
    obtain ⟨hm, -, hpc⟩ := h
    have := hstop st hm entry_stops.2.2
    exact stop_of_walk hp wStop481 (by simp [stopEntries]) hpc this.1 this.2 fun st h ↦ .inr h
  · -- The call of `packed_eq`.
    obtain ⟨hm, hc, hpc⟩ := h
    obtain ⟨hsp, hdi, hsi, hdx, hbx, h12, h14, h15, hkeep, hwr, hpt, hlv, hpush⟩ := entry_packed
    have hlt : (reg m .r8).toNat < 64 := by rw [hpl]; omega
    have hlvE : lvS.eval env = BitVec.ofNat 64 (min (reg m .r8).toNat 10) := by
      show (if CmpOp.apply .ult .W64 (reg m .r8) (BitVec.ofNat 64 10) then reg m .r8
        else BitVec.ofNat 64 10) = _
      have hc : CmpOp.apply .ult .W64 (reg m .r8) (BitVec.ofNat 64 10) =
          decide ((reg m .r8).toNat < 10) := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
        rfl
      rw [hc]
      by_cases h : (reg m .r8).toNat < 10
      · simp only [h, decide_true, ↓reduceIte]
        rw [Nat.min_eq_left (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.min_eq_right (by omega)]
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    change (!CmpOp.apply .eq .W64 (BinOp.apply .bzhi .W64 (reg m .rdx) (lvS.eval env))
      (BitVec.ofNat 64 0)) = false at c1
    change (CmpOp.apply .ult .W64 (reg m .r8) (BitVec.ofNat 64 2) ||
      CmpOp.apply .eq .W64 (reg m .r8) (BitVec.ofNat 64 2)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rdx) (reg m .rdx))
      (BitVec.ofNat 64 0) = false at c3
    change ((!CmpOp.apply .ult .W64 (reg m .rdx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m .r8))) &&
      !CmpOp.apply .eq .W64 (reg m .rdx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m .r8))) =
        false at c5
    rw [hlvE] at c1
    simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at c1
    have hlv10 : (BitVec.ofNat 64 (min (reg m .r8).toNat 10)).toNat = min (reg m .r8).toNat 10 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hdvd := bzhi_zero (by rw [hlv10]; omega) c1
    rw [hlv10] at hdvd
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at c2
    have hn2 : (reg m .r8).toNat ≠ 2 := fun h ↦ c2.2 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hn2' : ¬ (reg m .r8).toNat < 2 := c2.1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_eq_false_iff_ne,
      ne_eq] at c3
    have hne : (reg m .rdx).toNat ≠ 0 := fun h ↦ c3 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    have hshl := shl_one_toNat hlt
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, beq_iff_eq] at c5
    change CmpOp.apply .eq .W8 (BinOp.apply .and .W8
      (BinOp.apply .merge .W8 (reg m .rdx)
        (if CmpOp.apply .ult .W64 (reg m .rdx) (BitVec.ofNat 64 4096) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m .r8))
        (if CmpOp.apply .eq .W64 (reg m .rdx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m .r8))
          then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true at c4
    rw [setcc_and_eq] at c4
    have hbig : ¬ ((reg m .rdx).toNat < 4096 ∧ (reg m .rdx).toNat = 2 ^ (reg m .r8).toNat) := by
      rintro ⟨h1, h2⟩
      have e1 : CmpOp.apply .ult .W64 (reg m .rdx) (BitVec.ofNat 64 4096) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
        exact decide_eq_true (by omega)
      have e2 : CmpOp.apply .eq .W64 (reg m .rdx) (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m .r8)) =
          true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hshl, h2])
      rw [e1, e2] at c4
      exact absurd c4 (by decide)
    have hle2 : (reg m .rdx).toNat ≤ 2 ^ (reg m .r8).toNat := by
      rcases c5 with h | h
      · rw [hshl] at h; omega
      · rw [h, hshl]
    have hrspE : rspOf st.data = fb m := by
      show st.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hsp]
      show fb m + BitVec.ofInt 64 0 = fb m
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact cont st {
      pc := hpc.1
      ret := hpc.2
      rsp := hrspE
      rdi := hm.regs _ _ hdi
      rsi := hm.regs _ _ hsi
      rdx := (hm.regs _ _ hdx).trans hlvE
      rbx := hm.regs _ _ hbx
      r12 := hm.regs _ _ h12
      r14 := hm.regs _ _ h14
      r15 := (hm.regs _ _ h15).trans (by
        show reg m .rdi + BitVec.ofInt 64 0 = reg m .rdi
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      rbp := reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep (by simp)
      r13 := reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep (by simp)
      df := hm.df
      point := FillDbl.wordAt_of_find hm rfl (by omega) hpt
      lv := by
        have := FillDbl.wordAt_of_find (q := 0) hm rfl (by omega) hlv
        rwa [hlvE, hlv10] at this
      push := fun j hj ↦ FillDbl.wordAt_of_find hm rfl (by omega) (hpush j hj)
      same := fun q hq ↦ hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        obtain ⟨hr, hn⟩ := hwr w hw
        rw [hr] at hb
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold NoWrap at hfnw
        exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
      kept := hm.kept hwf
      len_ne := hne
      len_le := hle2
      n3 := by omega
      dvd := hdvd
      big := hbig }
  · -- A whole table below `PAR_THRESHOLD`: the tail jump to `mle_eval`.
    obtain ⟨hm, -, hpc⟩ := h
    obtain ⟨hsp, hdi, hkeep, hwr⟩ := entry_out
    have hrsp : rspOf st.data = rspOf m := by
      show st.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hsp]
      show (rspOf m - BitVec.ofNat 64 304) + BitVec.ofInt 64 304 = rspOf m
      rw [show BitVec.ofInt 64 304 = BitVec.ofNat 64 304 from rfl, BitVec.sub_add_cancel]
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15, .rsi, .rdx, .rcx, .r8],
        reg st.data r = reg m r := fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hr
    have hrdi : reg st.data .rdi = reg m .rdi := (hm.regs _ _ hdi).trans (by
      show reg m .rdi + BitVec.ofInt 64 0 = reg m .rdi
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    have hk : Kept m.dmem st.data.dmem := hm.kept hwf
    have hd : SameOutside m.dmem st.data.dmem (scratch m S) := fun q hq ↦
      hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦
        hq (hwr0 q w b sz hb (hwr w hw).1 (hwr w hw).2 h1 h2)
    have hsv : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r := fun r hr ↦ by
      cases r <;> simp [calleeSaved] at hr <;> exact hreg _ (by simp)
    have hpre' := mleEvalPre_of_par hpre0 hrsp hrdi (hreg .rsi (by simp)) (hreg .rdx (by simp))
      (hreg .rcx (by simp)) (hreg .r8 (by simp)) hm.df hk hd
    have hret : ∀ j < 8, st.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) =
        m.dmem.get? (rspOf m + BitVec.ofNat 64 j) := fun j hj ↦ hd _ fun hs ↦ by
      unfold scratch at hs
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hS1, toNat_add (by omega)] at hs
      omega
    obtain ⟨d, pc⟩ := st
    simp only at hpc
    subst hpc
    refine (hEval σ T pool wp sc table point htb hoff d hpre').mono fun st' h' ↦
      h'.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, MleEvalParPost.of_jump hpre0 hrsp hrdi hsv hk hd h3⟩
    · rw [h1]; exact retOf_congr hrsp hret
    · rw [h2, hrsp]

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.entry
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleValue_eq_padTable

end ProverX64V3Clmul.Mle.EvalPar
