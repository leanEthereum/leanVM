module

public import ProverX64V3Clmul.Pool.FinishCall.CntHead
import ProverAsm.Heavy

/-!
# The count pass's environment in `segments::run` (x86-64)

`cnt_chain`: from `L636` (`3927`, `CHead`), `run` writes the count pass's task count
`⌈P / 4096⌉` (the frame's word at `80`), sets `IN_TASK` and writes the environment's chain
(`cntLayout`: the closure at `448`, its references at `664` and `672`, the `Vec` of the count
arrays' addresses at `528`, the view at `1024`, the environment's word at `704`), then goes to the
inline scan (`L662`, `4070`) for fewer than `4097` pcs or one thread, else to `POOL`'s test (`3965`).
`IN_TASK` is clear at `L636` and `TOPOLOGY` initialized, so neither of the chain's two stops is
reached.

`CHead.same`: memory at `L636` is `L608`'s but where the runtime owned it or it was unmapped,
`IN_TASK`, the allocation's stack and the frame's word at `312`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.FinishCall.Fix (renv_ptr run_infix off_window rm_toNat frame_hole)
open ProverX64V3Clmul.Pool.Fixups (reg_of_keepsAll load_eval wordAt_of_write)
open ProverX64V3Clmul.Trace (eval_load ult_apply eq_apply add_ofNat_apply add_ofNat_zero shr_apply)

@[expose] public section

section
variable [Kraken.Labels]

/-- The frame's bytes the chain writes: the task count's word at `80`, the chain's `[448, 1048)`. -/
def chainW (R : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (R + 80#64) 8 q ∨ InRange (R + 448#64) 600 q

/-- What the chain leaves, from `L636`'s memory `dc`: RSP the frame, R14 the pc count `P`; memory
kept, changed only in `chainW` and `IN_TASK`, now set; the environment's chain for the buffer `b`
(`cntLayout`) and the task count at `80`. -/
structure ChainOut (R it b tot : BitVec 64) (seg : Nat → BitVec 64) (L P : Nat) (dc : DataMem)
    (m : MachineData) : Prop where
  rsp : reg m .rsp = R
  r14 : reg m .r14 = BitVec.ofNat 64 P
  kept : Kept dc m.dmem
  same : SameOutside dc m.dmem (fun q ↦ chainW R q ∨ InRange it 1 q)
  env : FinishCountsEnvAt (cntLayout R tot b seg L P) m.dmem
  nT : WordAt m.dmem (R + 80#64) 8 ((P + 4096 - 1) / 4096)
  it1 : WordAt m.dmem it 1 1
  cap : WordAt m.dmem (R + 528#64) 8 L
  rm : ∀ q, chainKept R q → m.dmem.get? q = dc.get? q

end

section
variable [Host]

/-- **After the chain**: at the inline scan (`L662`, `4070`) with fewer than `4097` pcs or one
thread, or at `POOL`'s test (`3965`) with two threads or more and at least `4097` pcs; the direction
flag clear and `ChainOut` from `L636`'s memory `dc`. -/
def CChain (k : Nat) (R it b tot : BitVec 64) (seg : Nat → BitVec 64) (L P T : Nat) (dc : DataMem)
    (st : MachineState) : Prop :=
  ((st.pc = Host.addrOf (k + 4070) ∧ (P < 4097 ∨ T < 2)) ∨
    (st.pc = Host.addrOf (k + 3965) ∧ 4097 ≤ P ∧ 2 ≤ T)) ∧
  st.data.df = false ∧ ChainOut R it b tot seg L P dc st.data

end

end

public section

/-- The chain misses the frame's kept windows. -/
theorem chain_rm : ∀ w ∈ chainMem, w.r = 0 → (w.off + w.n ≤ 720 ∨ 808 ≤ w.off) ∧ (w.off + w.n ≤ 824 ∨ 1032 ≤ w.off) ∧
    (w.off + w.n ≤ 664 ∨ 672 ≤ w.off) := by
  decide

theorem chain_ws : ∀ w ∈ chainMem, (w.r = 0 ∧ 80 + 8 ≤ w.off ∧ w.off + w.n ≤ 88 + 8) ∨
    (w.r = 0 ∧ 448 + 8 ≤ w.off ∧ w.off + w.n ≤ 1048 + 8) ∨ (w.r = 1 ∧ w.off = 0 ∧ w.n = 1) := by
  decide

/-- The frame's offset `o` as a number. -/
theorem frame_toNat {S : Nat} {R : BitVec 64} (hF : FrameFit S R) {o : Nat} (ho : o < 2448) :
    (R + BitVec.ofNat 64 o).toNat = (R - 8#64).toNat + 8 + o := by
  have := hF.fb
  have := hF.hi
  have := hF.lo
  rw [← fr_add R o, toNat_add_ofNat _ _ (by omega)]
  omega

theorem chainW_stk {S : Nat} {R q : BitVec 64} (hF : FrameFit S R) (h : chainW R q) : stk R S q :=
  h.elim (hF.win_stk (by decide) (by decide)) (hF.win_stk (by decide) (by decide))

/-- A frame word off the chain's windows survives the chain. -/
theorem chainW_word {S : Nat} {R q : BitVec 64} (hF : FrameFit S R) {o n : Nat}
    (hon : o + n ≤ 80 ∨ (88 ≤ o ∧ o + n ≤ 448) ∨ (1048 ≤ o ∧ o + n ≤ 2448)) (hn : 0 < n)
    (hq : InRange (R + BitVec.ofNat 64 o) n q) : ¬ chainW R q := by
  have h1 := hF.win_ge (by omega) hn hq
  rintro (h' | h')
  · have := hF.win_ge (lo := 80) (n := 8) (by decide) (by decide) h'
    omega
  · have := hF.win_ge (lo := 448) (n := 600) (by decide) (by decide) h'
    omega

section
variable [Host] {k : Nat}

/-- **The buffer at `L636`** holds no byte mapped in `L608`'s `d` and not the runtime's. -/
theorem CHead.notBuf {rt : Runtime} {Sa : Nat} {R it base : BitVec 64} {L : Nat} {σ : RtState}
    {d : DataMem} {st0 st : MachineState} (h : CHead k rt Sa R it base L σ d st0 st) :
    ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ InRange (reg st.data .rax) (8 * L) q := by
  obtain ⟨-, -, -, -, -, σ', d1, ha, hc⟩ := h
  intro q hq ho hin
  rcases ha.blk with hL | ⟨-, -, hbb⟩
  · subst hL
    unfold InRange at hin
    omega
  · have e := addr_of_sub' (reg st.data .rax) q
    rcases (hbb _ hin).1 with h' | h'
    · rw [e] at h'; exact ho h'
    · rw [e, Option.isNone_iff_eq_none] at h'
      rw [h'] at hq
      exact absurd hq (by simp)

/-- **Memory at `L636`** is `L608`'s `d` at the bytes mapped there, not the runtime's, not
`IN_TASK`, not the allocation's stack and not the frame's word at `312`. -/
theorem CHead.same {rt : Runtime} {Sa : Nat} {R it base : BitVec 64} {L : Nat} {σ : RtState}
    {d : DataMem} {st0 st : MachineState} (h : CHead k rt Sa R it base L σ d st0 st) :
    ∀ q, (d.get? q).isSome → ¬ σ.own q → ¬ InRange it 1 q → ¬ wakeSt R Sa q →
      ¬ InRange (R + 312#64) 8 q → ¬ InRange (reg st.data .rax) (8 * L) q ∧
        st.data.dmem.get? q = d.get? q := by
  have hnb := h.notBuf
  obtain ⟨-, -, -, -, -, σ', d1, ha, hc⟩ := h
  intro q hq ho hi hw h3
  exact ⟨hnb q hq ho, (hc.2.1 q (hnb q hq ho)).trans (ha.same q hq ho hi hw h3)⟩

/-- **The count pass's environment** (`L636` to `L662` or `POOL`'s test): `CChain`. -/
theorem cnt_chain (hp : Placed code k) {rt : Runtime} {S Sa : Nat}
    {R it cell base rs tot : BitVec 64} {seg : Nat → BitVec 64} {L P T : Nat} {σ : RtState}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : CntSite rt S Sa R it cell base rs tot seg L P T σ tbs off lines d)
    {st0 st : MachineState} (hc : CHead k rt Sa R it base L σ d st0 st) :
    Eventually (step1 Host.exe)
      (CChain k R it (reg st.data .rax) tot seg L P T st.data.dmem) st := by
  have hsm := hc.same
  have hnb := hc.notBuf
  obtain ⟨hpc, hrcx, hrsp, hdf, -, σ', d1, ha, hcp⟩ := hc
  set b := reg st.data .rax with hb
  set dc := st.data.dmem with hdc
  have hF := h.frame
  have hsa := h.sa
  have hkc : KeptOff (σ.own ·) d dc := fun q hn hq ↦ hcp.2.2 q (ha.kept q hn hq)
  have hit_stk : ∀ q, stk R S q → ¬ InRange it 1 q := fun q hq hi ↦ by
    rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hi] at hq; exact h.itLow hq
  have hstk : ∀ q, stk R S q → ¬ wakeSt R Sa q ∧ ¬ InRange (R + 312#64) 8 q → dc.get? q = d.get? q :=
    fun q hq h2 ↦ (hsm q (h.lowOk q hq).1 (h.lowOk q hq).2 (hit_stk q hq) h2.1 h2.2).2
  have hfw : ∀ {o n v : Nat}, o + n ≤ 312 → 0 < n → WordAt d (R + BitVec.ofNat 64 o) n v →
      WordAt dc (R + BitVec.ofNat 64 o) n v := by
    intro o n v hon hn hw
    refine hw.of_agree fun i hi ↦ ?_
    have hq := inRange_add (a := R + BitVec.ofNat 64 o) (show n < 2 ^ 64 by omega) hi
    obtain ⟨hs, hws, h3⟩ := frame_lo hF hsa hon hn hq
    exact hstk _ hs ⟨hws, h3⟩
  have hfar : ∀ q, CntFar base rs tot seg L P q → (d.get? q).isSome →
      ¬ InRange b (8 * L) q ∧ dc.get? q = d.get? q := fun q hq hm ↦ by
    obtain ⟨hs, hi⟩ := h.far q hq
    exact hsm q hm (h.rtOff q (.inr (.inr hq))).1 hi (fun hw ↦ hs (wakeSt_stk hF hsa hw))
      (fun h3 ↦ hs (hF.win_stk (by decide) (by decide) h3))
  have hstat : ∀ q, Statics q → (d.get? q).isSome → dc.get? q = d.get? q := fun q hq hm ↦ by
    have hs := h.statLow q hq
    refine (hsm q hm (h.statOff q hq).1 (fun hi ↦ h.itStatics ?_) (fun hw ↦ hs (wakeSt_stk hF hsa hw))
      (fun h3 ↦ hs (hF.win_stk (by decide) (by decide) h3))).2
    rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hi]; exact hq
  have hitm : (d.get? it).isSome := by have := h.itm 0 (by decide); rwa [BitVec.add_zero] at this
  -- `L636`'s memory: the frame, `IN_TASK` clear, `TOPOLOGY`, the run's state's words.
  have hfm : Mapped dc (R - 8#64) 2456 := fun i hi ↦ hkc _ (h.lowOk _ (hF.frame_stk hi)).2 (h.lowOk _ (hF.frame_stk hi)).1
  have hfnw : NoWrap (R - 8#64) 2456 := by
    have := hF.fb; have := hF.hi; unfold NoWrap; omega
  have hit0 : WordAt dc it 1 0 := ha.it0.of_agree fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]
    exact hcp.2.1 it (hnb it hitm h.itOwn)
  have htopo : TopologyAt T dc := TopologyAt.of_agree h.topo fun i hi ↦
    hstat _ (.inl (inRange_add (by decide) hi)) (TopologyAt.mapped h.topo i hi)
  have hrs : ∀ {o v : Nat}, o + 8 ≤ 16 → WordAt d (rs + 32#64 + BitVec.ofNat 64 o) 8 v →
      WordAt dc (rs + 32#64 + BitVec.ofNat 64 o) 8 v := by
    intro o v ho hw
    refine hw.of_agree fun i hi ↦ ?_
    rw [add_ofNat_add_ofNat]
    exact (hfar _ (.inr (.inl (inRange_add (by decide) (by omega))))
      (by rw [← add_ofNat_add_ofNat]; exact hw.1 i hi)).2
  have hTot : WordAt dc (rs + 32#64 + BitVec.ofNat 64 0) 8 tot.toNat :=
    hrs (by decide) (by rw [add_ofNat_zero]; exact h.rsTot)
  have e40 : rs + 32#64 + BitVec.ofNat 64 8 = rs + 40#64 := by rw [BitVec.add_assoc]; rfl
  have hPw : WordAt dc (rs + 32#64 + BitVec.ofNat 64 8) 8 P := hrs (by decide) (by rw [e40]; exact h.rsP)
  have hrsm : Mapped dc (rs + 32#64) 16 := fun i hi ↦ by
    by_cases h8 : i < 8
    · have := hTot.1 i h8; rwa [add_ofNat_zero] at this
    · have := hPw.1 (i - 8) (by omega)
      rwa [add_ofNat_add_ofNat, show 8 + (i - 8) = i by omega] at this
  have hP64 : P < 2 ^ 64 := by have := h.totNw; omega
  -- The buffer's words: the count arrays' addresses.
  have hbuf : ∀ j < L, WordAt dc (b + BitVec.ofNat 64 (8 * j)) 8 (seg j).toNat := by
    intro j hj
    have hw := hcp.1 j hj
    have e : wordOf d1 (outW base j) 8 = (seg j).toNat := by
      refine (ProverAsm.Runtime.wordOf_congr fun i hi ↦ ?_).trans (h.segW j hj).2
      have hin : InRange base (584 * L) (outW base j + BitVec.ofNat 64 i) := by
        rw [outW, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_add h.o64 (by omega)
      have hmp : (d.get? (outW base j + BitVec.ofNat 64 i)).isSome := (h.segW j hj).1 i hi
      obtain ⟨hs, hit⟩ := h.far _ (.inl hin)
      exact ha.same _ hmp (h.rtOff _ (.inr (.inr (.inl hin)))).1 hit
        (fun hw ↦ hs (wakeSt_stk hF hsa hw)) (fun h3 ↦ hs (hF.win_stk (by decide) (by decide) h3))
    rwa [e] at hw
  -- The walk.
  let env : Env := renv R st.data [(it, 1), (addrOf topologyLabel, topoBytes), (rs + 32#64, 16)] [2, 3]
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfnw⟩, ⟨fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact hkc _ (by rw [BitVec.add_zero]; exact h.itOwn) (h.itm 0 (by decide)), h.itNw⟩, ⟨TopologyAt.mapped htopo, h.topoNw⟩, ⟨hrsm, h.rsNw⟩, trivial⟩ ?_
    intro r r' b1 b2 n n' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (R - 8#64) 2456 it 1 := hF.apart Nat.one_pos fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]; exact h.itLow
    have h02 : Apart (R - 8#64) 2456 (addrOf topologyLabel) topoBytes := hF.apart (show 0 < topoBytes by decide) fun i hi ↦
      h.statLow _ (.inl (inRange_add (by decide) hi))
    have h03 : Apart (R - 8#64) 2456 (rs + 32#64) 16 := hF.apart (show 0 < 16 by decide) fun i hi ↦
      (h.far _ (.inr (.inl (inRange_add (by decide) hi)))).1
    have h12 : Apart it 1 (addrOf topologyLabel) topoBytes := by
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange Nat.one_pos (show 0 < topoBytes by decide) fun i hi hin ↦ ?_
      apply h.itStatics
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]
      exact .inl (inRange_add (by decide) hi)
    have h13 : Apart it 1 (rs + 32#64) 16 := ProverX64V3Clmul.Trace.apart_of_not_inRange Nat.one_pos (show 0 < 16 by decide)
      fun i hi hin ↦ (h.far _ (.inr (.inl (inRange_add (by decide) hi)))).2 hin
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
      · exact h13
  have hwIt : WordAt dc (R + BitVec.ofNat 64 64) 8 it.toNat := hfw (by decide) (by decide) h.wIt
  have hwRs : WordAt dc (R + BitVec.ofNat 64 120) 8 rs.toNat := hfw (by decide) (by decide) h.wRs
  have hwL : WordAt dc (R + BitVec.ofNat 64 16) 8 L := hfw (by decide) (by decide) h.wL
  have hm : Match env chainS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ ⟨rfl, trivial⟩
      trivial ⟨?_, ?_, trivial⟩
    · show env.load 0 72 8 = env.base 1 + BitVec.ofInt 64 0
      rw [show env.load 0 72 8 = (Sym.load 0 (64 + 8) 8).eval env from rfl, renv_word hwIt,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.add_zero _).symm
    · show env.load 0 128 8 = env.base 3 + BitVec.ofInt 64 (-32)
      rw [show env.load 0 128 8 = (Sym.load 0 (120 + 8) 8).eval env from rfl, renv_word hwRs,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
      show rs = rs + 32#64 + BitVec.ofInt 64 (-32)
      rw [BitVec.add_assoc, show (32#64 : BitVec 64) + BitVec.ofInt 64 (-32) = 0#64 by decide,
        BitVec.add_zero]
  have hb3 : env.base 3 = rs + 32#64 := rfl
  have hPv : (Sym.load 3 8 8).eval env = BitVec.ofNat 64 P := load_eval (by rw [hb3]; exact hPw)
  have hTv : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 tot.toNat := load_eval (by rw [hb3]; exact hTot)
  have c_it : cItSet.eval env = false := by
    have hrcx' : env.regs .rcx = 0#64 := hrcx
    simp only [cItSet, SBool.eval, Sym.eval, hrcx', CmpOp.apply, BinOp.apply]
    decide
  have c_topo : cTopoC.eval env = false := by
    have hov : env.load 2 16 4 = BitVec.ofNat 64 0 :=
      load_eval (show WordAt dc (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0 from TopologyAt.once htopo)
    simp only [cTopoC, SBool.eval, Sym.eval, hov, CmpOp.apply, BinOp.apply]
    decide
  have c_small : cSmallP.eval env = decide (P < 4097) := by
    show CmpOp.apply .ult .W64 ((Sym.load 3 8 8).eval env) (BitVec.ofNat 64 4097) = _
    rw [hPv, ult_apply hP64 (by decide)]
  obtain ⟨perf, eff, hperf, heff, hT, hT1⟩ := TopologyAt.counts htopo
  have hTl := h.tlt
  have c_T : cT1C.eval env = decide (T ≤ 1) := by
    have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
      eval_load (show WordAt dc (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf by
        rw [add_ofNat_zero]; exact hperf)
    have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load heff
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8))
        (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8))
        (BitVec.ofNat 64 1)) = _
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The chain written.
  have h0 : env.regions[0]? = some (R - 8#64, 2456) := rfl
  have post : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .r14 = some (.load 3 8 8) → S'.mem = chainMem →
      ChainOut R it b tot seg L P dc m := by
    intro S' m hms hs hr14 hmem
    have hsame : SameOutside dc m.dmem (fun q ↦ chainW R q ∨ InRange it 1 q) := fun q hq ↦
      hms.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', hl, hh⟩ ↦ by
        rw [hmem] at hw
        have hnw1 := h.itNw
        unfold NoWrap at hnw1
        have e80 := frame_toNat hF (o := 80) (by decide)
        have e448 := frame_toNat hF (o := 448) (by decide)
        have := (R - 8#64).isLt
        have := hF.fb
        have := hF.hi
        rcases chain_ws w hw with ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ | ⟨hr, h1, h2⟩ <;> rw [hr] at hb' <;>
          simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Option.some.injEq, Prod.mk.injEq] at hb' <;> obtain ⟨rfl, rfl⟩ := hb'
        · exact hq (.inl (.inl ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr
            ⟨by omega, by omega⟩)))
        · exact hq (.inl (.inr ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr
            ⟨by omega, by omega⟩)))
        · exact hq (.inr ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).mpr ⟨by omega, by omega⟩))
    have hw8 : ∀ {o : Nat} {u : Sym} {x : Nat}, o + 8 ≤ 2448 →
        (∀ i < 8, findWrite 0 (o + 8 + i) S'.mem = some (u, i)) → u.eval env = BitVec.ofNat 64 x →
        x < 2 ^ 64 → WordAt m.dmem (R + BitVec.ofNat 64 o) 8 x := by
      intro o u x ho hw hu hx
      have := wordAt_of_write hms h0 (off := o + 8) (by omega) hw hu (by simpa using hx) (by decide)
      rwa [fr_add] at this
    have hptr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env =
        BitVec.ofNat 64 (R + BitVec.ofNat 64 o).toNat := fun o ↦ by
      rw [renv_ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hLv : (Sym.load 0 24 8).eval env = BitVec.ofNat 64 L := renv_word (o := 16) hwL
    refine ⟨(hms.regs .rsp _ hs).trans ((renv_rsp hrsp).symm.trans hrsp),
      (hms.regs .r14 _ hr14).trans hPv, hms.kept_ro hwf, hsame, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩, ?_, ?_, ?_, fun q hq ↦ ?_⟩
    · exact hw8 (o := 704) (u := .ptr 0 ((448 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) (hptr 448) (BitVec.isLt _)
    · exact hw8 (o := 448) (u := .ptr 0 ((672 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) (hptr 672) (BitVec.isLt _)
    · exact hw8 (o := 672) (u := .ptr 0 ((664 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) (hptr 664) (BitVec.isLt _)
    · exact hw8 (o := 664) (u := .ptr 0 ((528 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) (hptr 528) (BitVec.isLt _)
    · show WordAt _ (R + 528#64 + 8#64) 8 b.toNat
      rw [BitVec.add_assoc, show (528#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 536 from rfl]
      exact hw8 (o := 536) (u := .reg .rax) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide)
        (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl) (BitVec.isLt _)
    · show WordAt _ (R + 528#64 + 16#64) 8 L
      rw [BitVec.add_assoc, show (528#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 544 from rfl]
      exact hw8 (o := 544) (u := .load 0 24 8) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hLv (by have := h.o64; omega)
    · intro j hj
      replace hj : j < L := hj
      refine (hbuf j hj).of_agree fun i hi ↦ hsame _ ?_
      have hin : InRange b (8 * L) (b + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
        rw [add_ofNat_add_ofNat]
        exact inRange_add (n := 8 * L) (i := 8 * j + i) (by have := h.o64; omega) (by omega)
      rintro (hw | hw)
      · exact hnb _ (h.lowOk _ (chainW_stk hF hw)).1 (h.lowOk _ (chainW_stk hF hw)).2 hin
      · rw [ProverX64V3Clmul.Runtime.eq_of_inRange_one hw] at hin
        exact hnb it hitm h.itOwn hin
    · show WordAt _ (R + 448#64 + 8#64) 8 (R + 1024#64).toNat
      rw [BitVec.add_assoc, show (448#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 456 from rfl]
      exact hw8 (o := 456) (u := .ptr 0 ((1024 + 8 : Nat) : Int)) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) (hptr 1024) (BitVec.isLt _)
    · exact hw8 (o := 1024) (u := .load 3 0 8) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hTv (BitVec.isLt _)
    · show WordAt _ (R + 1024#64 + 8#64) 8 4096
      rw [BitVec.add_assoc, show (1024#64 : BitVec 64) + 8#64 = BitVec.ofNat 64 1032 from rfl]
      exact hw8 (o := 1032) (u := .lit 4096) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) rfl (by decide)
    · show WordAt _ (R + 1024#64 + 16#64) 8 P
      rw [BitVec.add_assoc, show (1024#64 : BitVec 64) + 16#64 = BitVec.ofNat 64 1040 from rfl]
      exact hw8 (o := 1040) (u := .load 3 8 8) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hPv hP64
    · refine hw8 (o := 80) (u := nTC) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) ?_ (by omega)
      show BinOp.apply .shr .W64 (BinOp.apply .add .W64 ((Sym.load 3 8 8).eval env)
        (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 12) = _
      have hP62 : P + 4095 < 2 ^ 64 := by have := h.totNw; omega
      rw [hPv, add_ofNat_apply, shr_apply hP62 12 (by decide)]
      show BitVec.ofNat 64 ((P + 4095) / 2 ^ 12) = BitVec.ofNat 64 ((P + 4096 - 1) / 4096)
      rw [show P + 4096 - 1 = P + 4095 by omega]
      rfl
    · have := wordAt_of_write (n := 1) (off := 0) hms (r := 1) rfl (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i; rfl) (v := .lit 1) (x := 1) rfl (by decide)
        (by decide)
      rwa [BitVec.add_zero] at this
    · exact hw8 (o := 528) (u := .load 0 24 8) (by decide)
        (fun i hi ↦ by rw [hmem]; interval_cases i <;> decide) hLv (by have := h.o64; omega)
    · obtain ⟨lo, hi, hl, hq1, hq2⟩ := rm_toNat hF.noWrap hq
      refine frame_hole hms hwf h0 hq1 hq2 (by rw [hmem]; exact fun w hw h0' ↦ off_window hl (chain_rm w hw h0')) ?_
      intro w hw h0' b' sz hb' h1 h2
      rw [hmem] at hw
      rcases chain_ws w hw with ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hr, ho, hn⟩
      · exact h0' hr
      · exact h0' hr
      rw [hr] at hb'
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have e : q = it := BitVec.eq_of_toNat_eq (by omega)
      exact h.itLow (e ▸ hq.elim (hF.win_stk (lo := 712) (n := 88) (by decide) (by decide))
        (·.elim (hF.win_stk (lo := 816) (n := 208) (by decide) (by decide))
          (hF.win_stk (lo := 656) (n := 8) (by decide) (by decide))))
  obtain ⟨hs2, hr2, hmem2, -, hs3, hr3, hmem3, -⟩ := kC_S
  refine walk_then hp kC_eq hwf (by walk_ret) hpc hm
    ⟨fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans c_it) (by decide),
      fun _ ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans c_topo) (by decide), ?_, ?_, ?_, trivial⟩
  · rintro s ⟨hms, ⟨hc1, -⟩, hps⟩
    rw [c_small] at hc1
    exact .done _ ⟨.inl ⟨hps, .inl (of_decide_eq_true hc1)⟩, hms.df.trans hdf,
      post hms hs2 hr2 hmem2⟩
  · rintro s ⟨hms, ⟨hc1, -⟩, hps⟩
    rw [c_T] at hc1
    exact .done _ ⟨.inl ⟨hps, .inr (by have := of_decide_eq_true hc1; omega)⟩, hms.df.trans hdf,
      post hms hs3 hr3 hmem3⟩
  · rintro s ⟨hms, ⟨hc1, hc2, -⟩, hps⟩
    rw [c_T] at hc1
    rw [c_small] at hc2
    exact .done _ ⟨.inr ⟨hps, by have := of_decide_eq_false hc2; omega,
      by have := of_decide_eq_false hc1; omega⟩, hms.df.trans hdf, post hms hs3 hr3 hmem3⟩

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt
