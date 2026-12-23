module

public import ProverAsm.Bus.X64.BalanceCallees.TasksNext.Facts

/-!
# `FlatMap<…build_leaves…>::next`: the front iterator's run

At `C` (`.LBB378_30`) the front iterator `(g, rows, z, k + 1)` (`PC`) yields its first run `(g, z, z + rows)`: the
walk from `C` (`wC`) writes it to the result, steps the iterator to `(g, rows, z + rows, k)` and returns
(`c_step`), as `TasksNextPost` says.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.TasksNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees
open ProverAsm.Model.Bus.Leaves hiding off
open ProverAsm.Bus.X64.LayoutTables (usize_leaf wrote_spec exitOk_within)
open ProverAsm.Runtime.X64.FinishGrow (rtpost_mono)

@[expose] public section

/-- **At `C`**: DF clear, the runtime as at the entry, the iterator at RSI `it1` with a front iterator of `k + 1`
steps left, which has the tasks `it` has; the ghosts `40` and `41` its `rows - 1` and `k + 1`. -/
def PC [Kraken.Labels] (rt : Runtime) (σ : RtState) (shapes : List (Nat × Nat))
    (groups : List (List LeafBlock)) (it : TasksIt) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  d.df = false ∧ RtAt rt σ m0 [] σ d ∧ ∃ (it1 : TasksIt) (G rows z k : Nat), it1.front = some (G, rows, z, k + 1) ∧
    it1.sp = it.sp ∧ it1.gp = it.gp ∧ TasksItAt d.dmem (reg m0 .rsi) shapes groups it1 ∧ it1.rest shapes groups = it.rest shapes groups ∧
    g 40 = BitVec.ofNat 64 (rows - 1) ∧ g 41 = BitVec.ofNat 64 (k + 1)

/-- `next`'s return. -/
def Done [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (shapes : List (Nat × Nat))
    (groups : List (List LeafBlock)) (it : TasksIt) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ TasksNextPost rt S σ shapes groups it m0 st.data

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {shapes : List (Nat × Nat)}
  {groups : List (List LeafBlock)} {it : TasksIt} {m0 : MachineData}

omit [Host] in
/-- The cuts' regions `0` to `2` at the entry's ghosts are `frameRs`. -/
theorem regions3 {g : Nat → BitVec 64} (hf : Fixed m0 112 g) :
    [(g 17, 120), (g Reg64.rdi.idx, 32), (g Reg64.rsi.idx, 152)] = frameRs 112 objs m0 := by
  rw [hf.base_eq, hf.regs .rdi, hf.regs .rsi]
  rfl

omit [Host] in
/-- The writes of a return are the result's and the iterator's. -/
theorem wr_post {a : BitVec 64} (h : WrIn objs [1, 2] m0 a ∨ InRegions [] a) :
    InRange (reg m0 .rdi) 32 a ∨ InRange (reg m0 .rsi) 152 a := by
  rcases h with ⟨j, hj, o, -, ho, hin⟩ | ⟨_, hr, _⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [objs, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ho
      subst ho
      exact .inl hin
    · simp only [objs, Nat.add_one_sub_one, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at ho
      subst ho
      exact .inr hin
  · cases hr

/-- **The front iterator's run**: from `C`, the return with the run in the result. -/
theorem c_step (hp : Placed ProverX64V3Clmul.Bus.LeafLeafBlockNext.code k) (hS : 112 ≤ S)
    (hpre : TasksNextPre rt S σ shapes groups it m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ S 112 m0 []) NoH C (PC rt σ shapes groups it m0) g st) :
    Eventually (step1 Host.exe) (Done rt S σ shapes groups it m0) st := by
  have hreg : C.regions g = frameRs 112 objs m0 := regions3 hA.fixed
  let env := C.envAt k g st.data
  have hb1 : env.regions[1]? = some (reg m0 .rdi, 32) := by
    show (C.regions g)[1]? = _; rw [hreg]; rfl
  have hb2 : env.regions[2]? = some (reg m0 .rsi, 152) := by
    show (C.regions g)[2]? = _; rw [hreg]; rfl
  obtain ⟨hdf, hrt, it1, G, rows, z, n, hfr, hsp1, hgp1, hit, hrest, h40, h41⟩ := hA.p
  obtain ⟨h0, h16, h32, h40', h48, hidx, hfront, h144, hsp, hlen, hnws, hnwg, hbs, hbg⟩ := hit
  rw [hfr] at hfront
  obtain ⟨hG, hrows, hz, hk, hr1, hr0, hlt, htag⟩ := hfront
  have e56 : env.load 2 56 8 = BitVec.ofNat 64 G := load_usize hb2 hG
  have e64 : env.load 2 64 8 = BitVec.ofNat 64 rows := load_usize hb2 hrows
  have e72 : env.load 2 72 8 = BitVec.ofNat 64 z := load_usize hb2 hz
  refine At2.walk hp hA wC ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨h1, h2, hdf', -, hpost, -⟩ := exit_rt (fpre_of hpre) (oldOk_nil _ _ _) hS hA hreg hm hpc exC
    limC_ok.1 limC_ok.2 hdf hrt
  have hso := hm.sameOutside_within hA.wf (exitOk_within exC)
  obtain ⟨w1, w8, w16, w24, w72, w80, u0, u88⟩ := wC_ret
  have hwr : ∀ p, InLim env limR p → Wr S m0 p := fun p hp =>
    inLim_wr hpre hS (fun q _ => by show (C.regions g)[q.1]? = _; rw [hreg]) (by decide) hp
  have hzr : z + rows < 2 ^ 64 := by
    have := Nat.zero_le (n * rows)
    rw [Nat.add_mul, Nat.one_mul] at hlt; omega
  have v24 : (Sym.bin .add .W64 (.load 2 72 8) (.load 2 64 8)).eval env = BitVec.ofNat 64 (z + rows) := by
    show BinOp.apply .add .W64 (env.load 2 72 8) (env.load 2 64 8) = _
    rw [e72, e64, add_apply]
  have v72 : (Sym.bin .add .W64 (.bin .add .W64 (.load 2 72 8) (.var 40)) (.lit 1)).eval env =
      BitVec.ofNat 64 (z + rows) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.load 2 72 8) (g 40)) (BitVec.ofNat 64 1) = _
    rw [e72, h40, add_apply, add_apply]
    congr 1; omega
  have v80 : (Sym.bin .sub .W64 (.var 41) (.lit 1)).eval env = BitVec.ofNat 64 n := by
    show BinOp.apply .sub .W64 (g 41) (BitVec.ofNat 64 1) = _
    rw [h41, sub_apply (by have := hk.1; omega) (by omega)]
    rfl
  have keep {w v : Nat} (h1 : w + 8 ≤ 72 ∨ 88 ≤ w) (h2 : w + 8 ≤ 152) (h : UsizeAt st.data.dmem (off (reg m0 .rsi) w) v) :
      UsizeAt st'.data.dmem (off (reg m0 .rsi) w) v := by
    rcases h1 with h1 | h1
    · exact usize_untouched hm hb2 u0 (Nat.zero_le _) h1 (by decide) h
    · exact usize_untouched hm hb2 u88 h1 (by omega) (by decide) h
  have hbs' := bufs_keep hpre (d := st.data.dmem) (by rw [hsp1] at hbs; rw [hgp1] at hbg; exact ⟨hbs, hbg⟩) hso hwr
  obtain ⟨hbs', hbg'⟩ := hbs'
  rw [← hsp1] at hbs'
  rw [← hgp1] at hbg'
  refine .done _ ⟨h1, h2, rtpost_mono hpost fun _ h => wr_post h, hdf', ⟨it1.sp, it1.gp, it1.idx, some (G, rows, z + rows, n)⟩,
    ⟨by simpa only [off, BitVec.add_zero] using keep (w := 0) (by omega) (by omega) (by simpa only [off, BitVec.add_zero] using h0), keep (by omega) (by omega) h16, keep (by omega) (by omega) h32,
      keep (by omega) (by omega) h40', keep (by omega) (by omega) h48, hidx,
      ⟨keep (by omega) (by omega) hG, keep (by omega) (by omega) hrows, ?_, ?_,
        keep (by omega) (by omega) hr1, hr0, ?_, ?_⟩,
      bytes_untouched hm hb2 u88 (by omega) (by simp) (by decide) h144, hsp, hlen, hnws, hnwg, hbs', hbg'⟩, ?_⟩
  · have := usize_leaf hm hb2 (off := 72) (by decide) (wrote_spec w72)
    rwa [v72, ofNat_toNat_lt hzr] at this
  · have := usize_leaf hm hb2 (off := 80) (by decide) (wrote_spec w80)
    rwa [v80, ofNat_toNat_lt (by have := hk.1; omega)] at this
  · rw [Nat.add_mul, Nat.one_mul] at hlt; omega
  · exact htag.imp (bytes_untouched hm hb2 u88 (by omega) (by simp) (by decide))
      (bytes_untouched hm hb2 u88 (by omega) (by simp) (by decide))
  · rw [← hrest]
    simp only [TasksIt.rest, hfr]
    rw [show (List.range (n + 1)).map (fun j ↦ (G, z + j * rows, z + j * rows + rows)) = runs G rows z (n + 1)
      from rfl, runs_succ]
    refine ⟨?_, ?_, ?_, ?_, rfl⟩
    · have := usize_leaf hm hb1 (off := 0) (by decide) (wrote_spec w1)
      rw [BitVec.add_zero] at this
      exact this
    · have := usize_leaf hm hb1 (off := 8) (by decide) (wrote_spec w8)
      rwa [show (Sym.load 2 56 8).eval env = _ from e56, ofNat_toNat_lt hG.1] at this
    · have := usize_leaf hm hb1 (off := 16) (by decide) (wrote_spec w16)
      rwa [show (Sym.load 2 72 8).eval env = _ from e72, ofNat_toNat_lt hz.1] at this
    · have := usize_leaf hm hb1 (off := 24) (by decide) (wrote_spec w24)
      rwa [v24, ofNat_toNat_lt hzr] at this

end

end ProverAsm.Bus.X64.BalanceCallees.TasksNext
