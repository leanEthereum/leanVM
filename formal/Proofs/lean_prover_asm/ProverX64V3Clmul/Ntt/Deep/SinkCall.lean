module

public import ProverX64V3Clmul.Ntt.Deep.Sink
public import ProverAsm.Bus.X64.Kit
public import ProverX64V3Clmul.KeccakGkr.Blocks
public meta import ProverX64V3Clmul.Ntt.Deep.Walks

/-!
# `DeepPass::in_place`'s closure: the sink's call of a task

- `callAtS`: a call leaf through a symbolic target whose value is an entry `e` (the sink's, from its vtable's
  `call` slot), the callee's run possibly stopping.
- `Ok.sinkPre`: the sink's precondition (`SinkSpecR`'s) at the call of task `t`: its block ready (`ReadyE`, moved
  across the window's write `W t` and the claim's unstated bytes by `jtransfer`), the task's rows in its words.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.DeepDeepPassClosure0
open ProverX64V3Clmul.Ntt.HandOver (Acc Safe SinkSpecR SinkPost acc_call safe_call isNone_of_kept inRange_add' inRange_base
  inRange_one GotApart.ne)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open LeanVM.Parameters (K)
open ProverX64V3Clmul.Ntt.HandOver (load_usize load_byte add_ofNat_zero ofNat_toNat' eval_zext8' shl_ofNat sinkSpecR_of_sinkSpec)
open ProverAsm.Commit.X64.RunLayers (wordOf_congr)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call leaf through a symbolic target whose value is the entry `e`, the callee's run possibly stopping**:
its contract is `Qc` on a return or `Stp`, and the proof is then at `Stp` instead of at `B`. -/
theorem callAtS {Stp : MachineState → Prop} (hA : At2 k m0 fsz Out H A P g st) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {Qc : MachineData → MachineData → Prop} {t : Sym}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt t i)) {e : Int64}
    (he : Int64.ofBitVec (t.eval (A.envAt k g st.data)) = e) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩)
    (hPc : Pc st1.data) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  obtain ⟨m, pc⟩ := st1
  have h1 : pc = e := hpc.1.trans he
  subst h1
  exact Eventually.bind (hspec m hPc) fun st' h ↦ h.elim
    (fun h ↦ .done _ (.inl (At2.call_result hA hm hi hok (h.1.trans hpc.2) h.2.1 h.2.2 hB)))
    (fun h ↦ .done _ (.inr h))

end

/-- **Two live blocks are apart.** -/
theorem live_apart [Kraken.Labels] {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d)
    {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live) (hne : b ≠ b') {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ InRange b'.1 b'.2 p :=
  ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' (h.2.1.2.2 _ hb).2.1 (h.2.1.2.2 _ hb').2.1
    (ProverX64V3Clmul.KeccakGkr.apart_of_pairwise h.2.1.2.1 hb hb' hne) hp

/-- A byte of a line's block: the line is not empty. -/
theorem line_pos {l : BitVec 64 × Nat} {p : BitVec 64} (h : InRange (lineBlock l).1 (lineBlock l).2 p) :
    0 < l.2 := by
  rcases Nat.eq_zero_or_pos l.2 with h0 | h0
  · exfalso
    unfold InRange lineBlock at h
    simp [h0] at h
  · exact h0

namespace DCtx

variable {x : DCtx} [Host]

omit [Host] in
/-- A `usize`'s first byte. -/
theorem usize_byte0 {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    BytesAt d a [UInt8.ofNat v] := fun i hi ↦ by
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h 0 (by decide)]
  simp [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]

/-- **The claim's own bytes are `Safe`**: the frame, `memset`'s GOT slot, worker `0`'s cell, the job's regions. -/
theorem Ok.own_safe (hx : x.Ok) {a : BitVec 64} (h : x.Own a) : Safe x.σ0 x.T x.lines x.m0 x.Jx x.H a := by
  rcases h with h | h | h | h
  · exact hx.stack_safe (hx.frame_stack h)
  · obtain ⟨e, hl⟩ := inRange_base h
    have hgs := hx.got
    have hm := (hgs.1 _ memset_mem)
    refine ⟨fun hj ↦ hx.jb_got (jx_jb hj) memset_mem hl e, by rw [← e]; exact hm.2.2 _ hl,
      by rw [← e]; exact hm.1.1 _ hl, fun b hb hin ↦ ?_, fun i hi hin ↦ ?_⟩
    · exact ((hx.heap.1 b hb).2 a hin).2.1 "memset" memset_mem _ hl (inRange_one.mpr e)
    · rcases Nat.eq_zero_or_pos (x.lines i).2 with h0 | h0
      · unfold InRange lineBlock at hin; rw [h0] at hin; exact absurd hin (Nat.not_lt_zero _)
      · exact hgs.2.1 _ ((hx.tls i hi).2.1 h0) "memset" memset_mem _ hl (by rw [e]; exact hin)
  · exact hx.cell_safe hx.T_pos h
  · exact hx.jb_safe (let ⟨r, hr, hin⟩ := h; ⟨r, List.mem_append_left _ hr, hin⟩)

/-- **The sink's precondition at task `t`'s call**: RSP `160` bytes below the entry's, RDI the sink's environment,
RSI the task's first row, RDX its words (where the window holds its rows), RCX their count. -/
theorem Ok.sinkPre (hx : x.Ok) (hdef : x.defer = false) {s : Sink × SinkJob} (hs : x.sink = some s) {t : Nat}
    (hlo : x.c.start ≤ t)
    (hhi : t < x.c.stop) {G : BitVec 64 → Prop} {σ : RtState} {l : BitVec 64 × Nat} {d : MachineData}
    (h : x.RunE (x.W t (x.E t)) G σ l d) (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 160)
    (hrdi : reg d .rdi = s.1.data) (hrsi : reg d .rsi = BitVec.ofNat 64 (x.first t))
    (hrdx : reg d .rdx = x.taddr t) (hrcx : reg d .rcx = BitVec.ofNat 64 x.chunk) :
    let xs := x.rows (x.E t) t
    RtPre x.rt x.Ss σ d ∧ reg d .rdi = s.1.data ∧ (reg d .rsi).toNat = x.first t ∧
      (reg d .rcx).toNat = xs.length ∧ KsAt d.dmem (reg d .rdx) xs ∧ s.2.Inv d.dmem ∧
      s.2.Pre (x.first t) xs d.dmem ∧ ¬ s.2.Done d.dmem (x.first t) ∧ s.2.Fits x.lt (x.first t) xs.length d.dmem ∧
      d.df = false ∧ (rspOf d).toNat % 16 = 8 ∧
      (∀ p, scratchRet d x.Ss p → ¬ x.J p) ∧ (∀ p, x.J p → ¬ σ.own p ∧ GotApart p 1) ∧
      (∀ b ∈ x.H d.dmem, b ∈ σ.live) ∧
      OffStack d x.Ss (reg d .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (Commit.off (reg d .rdx) i)) ∧
      GotApart (reg d .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ x.J (Commit.off (reg d .rdx) i)) ∧
      RowsOffHeap x.H d xs ∧ (∀ p, RtMem σ 0 noLines d.dmem p → s.2.Fresh p) ∧ HeapOffStack x.Ss x.H d := by
  intro xs
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss; have h16 := hx.rsp16
  have acc := h.acc
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  obtain ⟨hta, hle⟩ := hx.taddr_toNat htk
  have hch : 2 ^ x.lt * x.p.numNtts = x.chunk := by unfold chunk; rw [Nat.mul_comm]
  have hlen : xs.length = x.chunk := by rw [length_rows, hch]
  have hjs : x.j = s.2 := j_some hs
  have hJs : x.Jx = x.J := jx_some hs
  have hsome : x.sink.isSome = true := by rw [hs]; rfl
  -- the sink's stack and return address are the claim's
  have hSs : x.Ss < 2 ^ 64 := by omega
  have hA160 : (rspOf x.m0 - BitVec.ofNat 64 160).toNat = (rspOf x.m0).toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 160 < 2 ^ 64)]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 160 < 2 ^ 64)]
  have hb0 : (rspOf x.m0 - BitVec.ofNat 64 160 - BitVec.ofNat 64 x.Ss).toNat = (rspOf x.m0).toNat - 160 - x.Ss := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSs, hA160]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSs, hA160]
  have hstkR : ∀ p, scratchRet d x.Ss p → scratchRet x.m0 x.S p := fun p hp ↦ by
    unfold scratchRet at hp
    rw [hrsp, ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb0] at hp
    rw [hx.scratchRet_iff]
    omega
  have hrsp' : (rspOf d).toNat = (rspOf x.m0).toNat - 160 := by rw [hrsp, hA160]
  have hcpos : 0 < x.chunk := Nat.mul_pos hx.nPos (Nat.two_pow_pos x.lt)
  -- the task's words: the window's
  have htw : ∀ i < 8 * x.chunk, InRange x.w (8 * x.len) (x.taddr t + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.task_win htk (inRange_add' hi)).1
  have hsafe : ∀ i < 8 * x.chunk, Safe x.σ0 x.T x.lines x.m0 x.Jx x.H (x.taddr t + BitVec.ofNat 64 i) :=
    fun i hi ↦ hx.jb_safe (win_mem (htw i hi))
  -- the block ready, moved across the window's write and the claim's unstated bytes
  obtain ⟨hinv, hb, hwf, hmap, hoff⟩ := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hr : x.rows (x.E t) t = x.rows x.m0.dmem t := rows_congr hx fun b hb' ↦
    hwf _ (hx.task_lt htk hb') (by rw [task_byte hb'])
  obtain ⟨hsW, -⟩ := hx.W_same hmap t
  have hHW := hx.H_W hmap hoff t
  have hG : ∀ p, x.TaskB t p → ¬ x.Jx p ∧ ¬ HeapAt x.H (x.W t (x.E t)) p := fun p hp ↦ by
    obtain ⟨b, hb', _, ep⟩ := taskB_def.mp hp
    subst ep
    exact ⟨(hx.jb_safe (win_mem (inRange_add' hb'))).1, fun ⟨bl, hbl, hin⟩ ↦ hoff b hb' bl (hHW ▸ hbl) hin⟩
  have htr := hx.jtransfer hG ⟨x.E t, hx.jrefl _, hsW⟩
  have htr2 := hx.jtransfer (G := G) (m := d.dmem) (fun p hp ↦ ⟨acc.offJ p hp, fun ⟨b, hb', hin⟩ ↦ acc.offH p hp b hb' hin⟩)
    acc.rel
  obtain ⟨hd0, hf0, hp0⟩ := hb t (Nat.le_refl _) hhi
  rw [hjs] at htr htr2 hinv hd0 hf0 hp0
  have hjx : ∀ p, x.J p → x.Jx p := fun p hp ↦ ⟨hsome, hp⟩
  have hfirst : x.first t < 2 ^ 64 := by
    unfold first
    have := hx.sub_lt htk
    have h63 : 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt ≤ 2 ^ 63 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by have := hx.logD; have := hx.ltLe; omega)
    have : (x.k0 + t + 1) * 2 ^ x.lt ≤ 2 ^ (x.p.logD - x.lt) * 2 ^ x.lt := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul] at this
    omega
  have hks : KsAt d.dmem (x.taddr t) xs := by
    obtain ⟨hnw, hby⟩ := hx.ksAt_rows_W hdef hmap htk
    refine ⟨hnw, fun i hi ↦ ?_⟩
    rw [← hby i hi]
    have hi' : i < 8 * x.chunk := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes] at hi; rw [← hlen]; exact hi
    have hlt := hx.task_lt htk hi'
    rw [Nat.mul_comm t] at hlt
    unfold taddr
    rw [NativeRustcX64.Sym.addr_add]
    exact h.win _ hlt
  refine ⟨⟨⟨by rw [hrsp']; omega, by rw [hrsp']; omega,
        fun j hj ↦ acc.kept _ (hx.stack_safe (hstkR _ (inRange_add' hj))).2.2.1⟩,
      acc.rtAt.1, acc.rtAt.2.1, fun p hp ↦ acc.safe_not_own (hx.stack_safe (hstkR p hp)), acc.rtAt.2.2,
      fun l hl i hi hp ↦ (hx.offRt _ (.inr (hstkR _ hp))).2.1 l hl i hi (inRange_one.mpr rfl)⟩,
    hrdi, by rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfirst],
    by rw [hrcx, hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by rw [hrdx]; exact hks,
    htr2.1 (htr.1 hinv), htr2.2.2.2 _ _ (htr.2.2.2 _ _ (by show s.2.Pre (x.first t) (x.rows (x.E t) t) (x.E t); rw [hr]; exact hp0)), htr2.2.1 _ (htr.2.1 _ hd0),
    by rw [length_rows]; exact htr2.2.2.1 _ _ _ (htr.2.2.1 _ _ _ hf0), h.df, by rw [hrsp']; omega,
    fun p hp hj ↦ hx.stackJ p (hstkR p hp) (.inr ⟨hsome, hj⟩),
    fun p hj ↦ ⟨(acc.j_ok (fun q hq ↦ hx.jx_rtMem hq) (hjx p hj)).1, (hx.offRt p (.inl (jx_jb (hjx p hj)))).2.1⟩,
    acc.heapLive, ?_, fun i hi ↦ ?_, fun l hl i hi hin ↦ ?_, fun i hi hj ↦ ?_, fun i hi b hb' hin ↦ ?_,
    fun p hp ↦ hx.fresh p (acc.rtMem_back hp) s (by rw [hs]; rfl),
    fun b hb' p hin hsr ↦ acc.safe_not_heap (hx.stack_safe (hstkR p hsr)) b hb' hin⟩
  · rw [hrdx, hlen]
    refine ⟨by unfold NoWrap; rw [hta]; omega, apart_of_ne (by omega) (by omega)
      fun i hi j hj e ↦ hx.stackJ _ (hstkR _ (inRange_add' hj)) ?_⟩
    rw [← e]
    exact .inl (win_mem (htw i hi))
  · rw [hlen] at hi
    show ¬ σ.own (reg d .rdx + BitVec.ofNat 64 i)
    rw [hrdx]
    exact acc.safe_not_own (hsafe i hi)
  · rw [hrdx, hlen] at hin
    obtain ⟨e, hj⟩ := inRange_base hin
    exact GotApart.ne (hx.offRt _ (.inl (.inl (win_mem (htw _ hj))))).2.1 l hl i hi (by rw [e])
  · rw [hlen] at hi
    change x.J (reg d .rdx + BitVec.ofNat 64 i) at hj
    rw [hrdx] at hj
    exact (hsafe i hi).1 (hjx _ hj)
  · rw [hlen] at hi
    change InRange b.1 b.2 (reg d .rdx + BitVec.ofNat 64 i) at hin
    rw [hrdx] at hin
    exact acc.safe_not_heap (hsafe i hi) b hb' hin

/-- **The sink's call of task `t` keeps the claim**: from the claim with the window's write of task `t` in its
effects, the call (`SinkSpecR`'s post) leaves the claim before task `t + 1`. -/
theorem Ok.run_sink (hx : x.Ok) {s : Sink × SinkJob} (hs : x.sink = some s) {t : Nat} (hlo : x.c.start ≤ t)
    (hhi : t < x.c.stop) {G : BitVec 64 → Prop} {σ σ' : RtState} {l : BitVec 64 × Nat} {d1 d2 : MachineData}
    (h : x.RunE (x.W t (x.E t)) G σ l d1) (hrsp : rspOf d1 = rspOf x.m0 - BitVec.ofNat 64 160)
    (hpre : x.j.Pre (x.first t) (x.rows (x.E t) t) d1.dmem)
    (hrel : SinkRel x.j (RtFrame x.Ss σ σ' 0 noLines noLines d1) d2.dmem
      (x.j.eff (x.first t) (x.rows (x.E t) t) d1.dmem))
    (hpost : SinkPost x.rt x.H σ σ' d1.dmem d2.dmem)
    (hfr : SameOutside d1.dmem d2.dmem fun p ↦ x.Jx p ∨ HeapAt x.H d1.dmem p ∨ HeapAt x.H d2.dmem p ∨
      RtFrame x.Ss σ σ' 0 noLines noLines d1 p)
    (hk : Kept d1.dmem d2.dmem) (hhole : HoleKept d1 d2) (hdf : d2.df = false) :
    ∃ G', x.RunAt (t + 1) G' σ' l d2 := by
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss
  have acc := h.acc
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hseq : SinkSeq x.j x.Jx x.H (InRange x.win.1 x.win.2) := by
    rw [j_some hs, jx_some hs]; exact (hx.ctx hs).1.seq
  -- the sink's stack: the claim's, below the frame's offset `48`
  have hstk : ∀ p, scratch d1 x.Ss p → scratch x.m0 x.S p := fun p hp ↦
    (hx.callee_stk hrsp (by omega) hp).1
  have acc' := acc_call hseq acc hpost hpre hrel hk (fun p hp ↦ ⟨.inl (hstk p hp), hx.stack_safe (hx.scratch_ret (hstk p hp))⟩)
    (fun p hp ↦ hx.jx_rtMem hp) hhole
  have hE1 : x.E (t + 1) = x.j.eff (x.first t) (x.rows (x.E t) t) (x.W t (x.E t)) := by
    rw [E_succ hlo, body_W]
  -- a byte that is `Safe` and off the sink's stack is kept
  have hkeep : ∀ p, Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p → ¬ scratch d1 x.Ss p → d2.dmem.get? p = d1.dmem.get? p :=
    fun p hsf hns ↦ safe_call acc hpost hfr hsf hns
  obtain ⟨-, -, -, hmap, hoff⟩ := hx.readyE' hlo (Nat.le_of_lt hhi)
  have hHW := hx.H_W hmap hoff t
  refine ⟨fun p ↦ (G p ∧ ¬ NewHeap x.H d1.dmem d2.dmem p) ∨ RtFrame x.Ss σ σ' 0 noLines noLines d1 p, ?_⟩
  show x.RunE (x.E (t + 1)) _ σ' l d2
  rw [hE1]
  refine ⟨acc', h.scr.of_sameOutside hk (R := fun p ↦ ¬ (Safe x.σ0 x.T x.lines x.m0 x.Jx x.H p ∧ ¬ scratch d1 x.Ss p))
      (fun p hp ↦ hkeep p (not_not.mp hp).1 (not_not.mp hp).2) fun i hi _ hn ↦ hn ⟨hx.cell_safe hx.T_pos
        (inRange_add' hi), fun hsc ↦ (hx.offRt _ (.inr (hx.scratch_ret (hstk _ hsc)))).2.2 0 hx.T_pos (.inl (inRange_add' hi))⟩,
    fun i hi ↦ ?_, (h.wr.trans hfr).mono fun p hp ↦ hp.elim id fun hw ↦ ?_, hdf, fun b hb hn p hin hl ↦ ?_, fun hl ↦ ?_⟩
  · have hwin := win_mem (x := x) (inRange_add' hi)
    rw [hkeep _ (hx.jb_safe hwin) fun hsc ↦ hx.stackJ _ (hx.scratch_ret (hstk _ hsc)) (.inl hwin), h.win i hi,
      (hx.jkeep _ _ _ (inRange_add' hi) fun ⟨b, hb, hin⟩ ↦ hoff i hi b (hHW ▸ hb) hin).1]
  · rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
    · exact .inr (.inr (.inl hj))
    · rcases acc.heapOld b hb with h1 | h1 | ⟨i, hi, he, -⟩
      · exact .inr (.inr (.inr (.inl ⟨b, h1, hin⟩)))
      · exact .inr (.inr (.inr (.inr (acc.newMem b (acc.heapLive b hb) h1 p hin))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, he ▸ hin⟩)))))
    · rcases hpost.heapOld b hb with h1 | h1
      · rcases acc.heapOld b h1 with h2 | h2 | ⟨i, hi, he, -⟩
        · exact .inr (.inr (.inr (.inl ⟨b, h2, hin⟩)))
        · exact .inr (.inr (.inr (.inr (acc.newMem b (acc.heapLive b h1) h2 p hin))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨i, hi, he ▸ hin⟩)))))
      · rcases hpost.newMem b (hpost.heapLive b hb) h1 p hin with h2 | h2
        · exact .inr (.inr (.inr (.inr (acc.own p h2))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl (isNone_of_kept acc.kept h2))))))
    · rcases hf with hsc | ⟨hr, -⟩
      · exact .inl (.inl (hstk p hsc))
      · exact .inr (.inr (.inr (.inr (acc.rtMem_back hr))))
  · -- a block the sink added to the heap is apart from worker `0`'s line, live across the call
    rcases hpost.heapOld b hb with h1 | h1
    · exact h.lineHeap b h1 hn p hin hl
    · have hll : lineBlock l ∈ σ.live := by
        have := acc.linesLive 0 hx.T_pos (by simpa using line_pos hl)
        simpa using this
      exact live_apart hpost.rtAt (hpost.heapLive b hb) (hpost.keeps _ hll) (fun e ↦ h1 (e ▸ hll)) hin hl
  · by_cases h0 : lineBlock (x.lines 0) ∈ σ.live
    · exact (h.lineOld h0).imp_right (hpost.heapMono _)
    · exact .inr (hpost.newHeap _ hl h0)

section
variable {k : Nat}

/-- **The non-deferred sink's call** (`c216`, `call *40(%rax)`), to `c222` or a stop: the sink's contract
(`SinkSpecR`) on the task's rows (`sinkPre`), its writes outer memory, the claim before task `t + 1` after it
(`run_sink`). -/
theorem c216_c222 (hp : Placed code k) (hx : x.Ok) (hdef : x.defer = false) {t : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 208 x.Out NoH c216 (x.P216 t) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 208 x.Out NoH c222 (x.P222 t) g' st') ∨ AtStop st') st := by
  obtain ⟨s, hs, hgh, g35, hlo, hhi, g37, g38, g39, g61, g62, g44, g69, g70, g45, g46, G, σ, l, hrun⟩ := hA.p
  have htk : t < x.held / 2 ^ x.lt := Nat.lt_of_lt_of_le hhi hx.stop_le
  have hE := hx.run_E hrun
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, ha9, -⟩, -, -, -, -, hvt⟩ := hE
  have hS := hx.S_le; have hrl := hx.rsp_lt; have hss := hx.ss; have hfb := hx.fb_toNat; have hsr := hx.sr
  have hlt63 : x.lt ≤ 63 := by have := hx.logD; have := hx.ltLe; omega
  have hsome : x.sink.isSome = true := by rw [hs]; rfl
  let env := c216.envAt k g st.data
  have hb16 : env.base 16 = x.a9 := base_rsJ (c := c216) (by decide) hgh (by decide)
  have l16 : env.load 16 0 1 = BitVec.ofNat 64 x.lt :=
    load_byte (by rw [hb16]; exact usize_byte0 ha9) (by omega)
  have hreg17 : env.regions[17]? = some (x.a8 + 8#64, 8) := by
    show (c216.regions g)[17]? = _
    rw [Cut.regions_get, show c216.rs[17]? = some (70, 8) from rfl, Option.map_some, g70]
  have hreg18 : env.regions[18]? = some (s.1.vtable + BitVec.ofNat 64 vtableCall, 8) := by
    show (c216.regions g)[18]? = _
    rw [Cut.regions_get, show c216.rs[18]? = some (46, 8) from rfl, Option.map_some, g46]
  have hent : Int64.ofBitVec ((Sym.load 18 0 8).eval env) = s.1.entry := by
    show Int64.ofBitVec (env.load 18 0 8) = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    show Int64.ofBitVec (BitVec.ofNat 64 (wordOf env.mem0 (env.base 18 + BitVec.ofNat 64 0) 8)) = _
    rw [Env.base_eq hreg18, add_ofNat_zero,
      show wordOf env.mem0 (s.1.vtable + BitVec.ofNat 64 vtableCall) 8 = s.1.entry.toBitVec.toNat from
        (hvt s (by rw [hs]; rfl)).1.2, ofNat_toNat', Int64.ofBitVec_toBitVec]
  have hreg0 : env.regions[0]? = some (x.fb, 216) := by
    rw [show env.regions[0]? = _ from regions_rsH (c := c216) (by decide) hgh (r := 0) (by decide)]; rfl
  refine At2.walk hp hA w216 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨rsp0, rdi0, rsi0, rdx0, rcx0, -⟩ := w216_0_regs
  have hk := hm.kept_ro hA.wf
  have hwi : writesWithin w216.S0 [(0, 48, 56)] = true := by
    have := w216_0
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hrun1 := hx.run_stack hrun (fun a h ↦ (hx.lim_scratch (c := c216) rfl hgh.1 (by decide) h)) hW hk
    (hm.df.trans hrun.df)
  have hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 160 := (hm.regs .rsp _ rsp0).trans (by
    show env.base 0 + BitVec.ofInt 64 48 = _
    rw [Env.base_eq hreg0]
    exact fb48 _)
  have hrdi : reg st1.data .rdi = s.1.data := (hm.regs .rdi _ rdi0).trans g44
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (x.first t) := (hm.regs .rsi _ rsi0).trans (by
    show BinOp.apply .shl .W64 (g 39) ((Sym.un (.zext .W8) .W32 (.load 16 0 1)).eval env) = _
    rw [g39, eval_zext8' l16 (by omega), shl_ofNat _ hlt63]
    rfl)
  have hrdx : reg st1.data .rdx = x.taddr t := (hm.regs .rdx _ rdx0).trans g37
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 x.chunk := (hm.regs .rcx _ rcx0).trans g38
  have hpre := hx.sinkPre hdef hs hlo hhi hrun1 hrsp hrdi hrsi hrdx hrcx
  have hspec := sinkSpecR_of_sinkSpec (hx.ctx hs).1.spec σ x.lt (x.first t) (x.rows (x.E t) t)
  unfold SpecOrStop at hspec
  beta_reduce at hspec
  have acc := hrun1.acc
  -- a byte the sink's call writes, outside the frame's first `48` bytes, is outer memory
  have hlim : ∀ a, x.fb.toNat ≤ a.toNat → a.toNat < x.fb.toNat + 48 → InLim env [(0, 0, 48)] a :=
    fun a h1 h2 ↦ ⟨(0, 0, 48), List.mem_singleton_self _, x.fb, 216, hreg0, by simpa using h1, h2⟩
  have notW : ∀ {σ' : RtState} {d2 : DataMem} {a : BitVec 64}, SinkPost x.rt x.H σ σ' st1.data.dmem d2 →
      (x.J a ∨ HeapAt x.H st1.data.dmem a ∨ HeapAt x.H d2 a ∨ RtFrame x.Ss σ σ' 0 noLines noLines st1.data a) →
      ¬ InLim env [(0, 0, 48)] a → x.Out a := by
    intro σ' d2 a hpost hw hl ho
    have hsf := hx.own_safe ho
    rcases hw with hj | ⟨b, hb, hin⟩ | ⟨b, hb, hin⟩ | hf
    · exact hsf.1 ⟨hsome, hj⟩
    · exact acc.safe_not_heap hsf b hb hin
    · rcases hpost.heapOld b hb with h1 | h1
      · exact acc.safe_not_heap hsf b h1 hin
      · rcases hpost.newMem b (hpost.heapLive b hb) h1 a hin with h2 | h2
        · exact acc.safe_not_own hsf h2
        · exact ProverX64V3Clmul.Ntt.HandOver.some_none (acc.kept a hsf.2.2.1) h2
    · rcases hf with hsc | ⟨h1 | h1 | ⟨i, hi, -⟩, -⟩
      · obtain ⟨hs2, h1, h2⟩ := hx.callee_stk hrsp (by omega) hsc
        replace hs2 := hx.scratch_ret hs2
        rcases ho with h | h | h | h
        · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
          exact hl (hlim a h.1 (by omega))
        · obtain ⟨e, hj⟩ := inRange_base h
          exact hx.stack_got hs2 memset_mem hj e
        · exact (hx.offRt a (.inr hs2)).2.2 0 hx.T_pos (.inl h)
        · exact hx.rs_stack h hs2
      · exact acc.safe_not_own hsf h1
      · exact ProverX64V3Clmul.Ntt.HandOver.some_none (acc.kept a hsf.2.2.1) h1
      · exact absurd hi (Nat.not_lt_zero _)
  refine (callAtS (Stp := AtStop) (Rc := x.Out) (Qc := fun m m' ↦ (∃ σ', SinkRel s.2 (RtFrame x.Ss σ σ' 0 noLines noLines m)
      m'.dmem (s.2.eff (x.first t) (x.rows (x.E t) t) m.dmem) ∧ SinkPost x.rt x.H σ σ' m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun p ↦ x.J p ∨ HeapAt x.H m.dmem p ∨ HeapAt x.H m'.dmem p ∨
        RtFrame x.Ss σ σ' 0 noLines noLines m p)) ∧ Saved m m' ∧ m'.df = false ∧ HoleKept m m') hA hm hpc hent hspec ?_ rfl w216_0 fun st2 hq ↦ ?_).mono
    fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  · exact hpre
  obtain ⟨⟨σ', hrel, hpost, hfr⟩, hsv, hdf2, hhole⟩ := hq
  have hgC : ∀ j, gC [] [] [] env st2.data j = g j := fun _ ↦ rfl
  have hgh2 : x.Gh (gC [] [] [] env st2.data) := hgh.congr fun i _ ↦ hgC i
  obtain ⟨G', hrun2⟩ := hx.run_sink hs hlo hhi hrun1 hrsp (by rw [j_some hs]; exact hpre.2.2.2.2.2.2.1)
    (by rw [j_some hs]; exact hrel) hpost (hfr.mono fun p h ↦ h.imp_left fun hj ↦ ⟨hsome, hj⟩) hsv.2 hhole hdf2
  refine ⟨⟨hfr.mono fun a h ↦ ?_, fun a h ↦ .inl h, fun r b n hr i hi hout ↦ ?_, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq ↦ ?_,
    fun q hq ↦ by simp [c222, base] at hq, fun a h ↦ ?_,
    ⟨hgh2, (hgC 35).trans g35, hlo, hhi, (hgC 61).trans g61, (hgC 62).trans g62, G', σ', l, hrun2⟩⟩
  · by_cases hl : InLim env [(0, 0, 48)] a
    · exact .inl hl
    · exact .inr (.inl (notW hpost h hl))
  · -- the call's regions are the claim's own bytes
    have hlt : r < 19 := lt_of_regions (c := c216) hr
    have hown : x.Own (b + BitVec.ofNat 64 i) := by
      rcases Nat.lt_or_ge r 17 with h17 | h17
      · have hr' : x.rsJ[r]? = some (b, n) := (regions_rsH (c := c216) (by decide) hgh h17).symm.trans hr
        exact cls_own ((hx.rsJ_cls hr').2.2 i hi)
      · have hmem := DArgs.mem_rs_sink (x := x.toDArgs) (s := s) (by rw [hs]; rfl)
        rcases (show r = 17 ∨ r = 18 by omega) with rfl | rfl
        · rw [hreg17] at hr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          exact .inr (.inr (.inr ⟨_, hmem.2, inRange_add' hi⟩))
        · rw [hreg18] at hr
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
          exact .inr (.inr (.inr ⟨_, hmem.1, inRange_add' hi⟩))
    exact hout hown
  · have hb2 : ∀ r (hr : r < 17), (c222.envAt k (gC [] [] [] env st2.data) st2.data).base r =
        (x.rsJ[r]'(by simp [rsJ]; omega)).1 := fun r hr ↦ base_rsJ (c := c222) (by decide) hgh2 hr
    rcases List.mem_append.mp hq with hq | hq
    · simp only [aliasesT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gC [] [] [] env st2.data 61 = _
        rw [hgC, g61, hb2 6 (by decide)]
        exact (BitVec.add_zero _).symm
      · show gC [] [] [] env st2.data 62 = _
        rw [hgC, g62, hb2 14 (by decide)]
        exact (BitVec.add_zero _).symm
    · exact aliasesH_ok (by decide) hgh2 (hx.run_E hrun2) q hq
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) w216_0_cov (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

end

end DCtx

end

end ProverX64V3Clmul.Ntt.Deep
