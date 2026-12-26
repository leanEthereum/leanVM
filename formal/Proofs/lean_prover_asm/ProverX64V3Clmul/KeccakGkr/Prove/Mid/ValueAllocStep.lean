module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAlloc
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCopy
import Elf.X64.Sym.Cfg.RtPost

/-!
# `AtInstance::value`'s dispatch: the accumulators' buffer (x86-64)

From `TOPOLOGY`'s read with its region (`c1272T`) to `posix_memalign`'s return (`c1309`), over the
walk `w1272`: `T` is `TOPOLOGY`'s two counts' sum (`1277`–`1279`); `T > 2^57 - 1` calls
`handle_error` (`1296`, a stop); `posix_memalign(&1032(%rsp), 128, 128 T)` (`1302`–`1308`).

- `PPm`: at `c1309`, `PDiv`'s facts but the run; `T` (ghost `127`) below `2^57`; `posix_memalign`'s
  result (`130`): `0` with the buffer (`131`, `128`-aligned) a new block of the run of `128 T`
  bytes, or an error with the run as before;
- `topoRegions`: a cut with `topoCut`'s regions and labels has the entry's regions, `TOPOLOGY`'s
  and `posix_memalign`'s slot; `topo_regByte`: their bytes are no outer memory, data memory at the
  entry;
- `DispAt.T_lt`: `num_threads()` is below `2^64` (with two threads the workers' array does not wrap
  around);
- `pm_leaf`: the call;
- `c1272T_walk`: the walk's four leaves. `TOPOLOGY` uninitialized (`2295`) and `128 T` wrapping to
  `0` (`1345`, `T = 0` modulo `2^64` below `2^57`) are infeasible.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero)

/-! ## The state at `posix_memalign`'s return -/

@[expose] public section

variable [Kraken.Labels]

/-- **`posix_memalign` returned** (`c1309`): `PDiv`'s facts but the run; `T` (ghost `127`), below
`2^57` (the size check, `1283`); the result (`130`): `0` with the buffer (`131`, `128`-aligned) a
new block of the run of `128 T` bytes, or an error (the next walk's `handle_error`) with the run's
blocks as before. -/
structure PPm (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  ai : AtI c g d
  tls : g 112 = c.X.it ∧ g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp
  chunk : g 122 = 512#64
  tasks : g 123 = BitVec.ofNat 64 (tasksM c)
  rem : g 124 = 0#64
  T : g 127 = BitVec.ofNat 64 c.X.T
  T57 : c.X.T < 2 ^ 57
  T1 : 1 ≤ c.X.T
  /-- `TOPOLOGY`'s two counts, RBX (`128`) and code `40` (`129`). -/
  cnt : g 128 + g 129 = BitVec.ofNat 64 c.X.T
  run : ((g 130).setWidth 32 = 0 ∧ (g 131).toNat % 128 = 0 ∧
      MidRun c ((g 131, 128 * c.X.T) :: blk1239 c g) d) ∨
    ((g 130).setWidth 32 ≠ 0 ∧ MidRun c (blk1239 c g) d)

end

/-! ## `T` -/

public section

variable [Kraken.Labels]

/-- **`num_threads()` is below `2^64`**: with two threads the workers' array does not wrap
around. -/
theorem DispAt.T_lt {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : DispAt X σ lines d) : X.T < 2 ^ 64 := by
  by_cases hT : 2 ≤ X.T
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hnw, -, -⟩ := (h.pool hT).pool
    unfold NoWrap workerBytes at hnw
    omega
  · omega

omit [Kraken.Labels] in
/-- `T << 7` for `T` below `2^57`. -/
theorem shl7_toNat {T : Nat} (hT : T < 2 ^ 57) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 T) (BitVec.ofNat 64 7)).toNat = 128 * T := by
  have h7 : shiftCount .W64 (BitVec.ofNat 64 7) = 7 := by decide
  have hT' : (BitVec.ofNat 64 T).toNat = T := toNat_ofNat_lt (by omega)
  simp only [BinOp.apply, low_W64, ext_W64, h7, BitVec.toNat_shiftLeft, hT', Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt] <;> omega

end

/-! ## The regions of `topoCut`'s cuts -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A cut with `topoCut`'s regions and labels** (and maybe more regions `ex`): its first ten
regions are the entry's, `TOPOLOGY`'s and `posix_memalign`'s GOT slot. -/
theorem topoRegs {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {ex : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ topoRs ++ ex) (hlab : A.labels = entryC.labels ++ topoLabs) :
    (rs0 ++ topoRs).map (fun p ↦ (g p.1, p.2)) = entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8)] := by
  have hlabE : ∀ l r, (entryC.labels ++ topoLabs).lookup l = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l).toBitVec := fun l r h ↦
    hA.m.labels l r (by show A.labels.lookup l = _; rw [hlab]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hL : (rs0 ++ topoRs).length = 10 := rfl
  have hb : ∀ r j n, r < 10 → (rs0 ++ topoRs)[r]? = some (j, n) →
      (A.envAt k g st.data).base r = g j := fun r j n hr h ↦ by
    rw [Env.base_eq (b := g j) (n := n)]
    rw [hreg, Cut.regions_get, hrs, List.getElem?_append_left (by rw [hL]; exact hr), h]
    rfl
  have h18 := (hb 5 18 8 (by decide) rfl).symm.trans (hlabE (gotLabel "malloc") 5 (by decide))
  have h19 := (hb 6 19 8 (by decide) rfl).symm.trans (hlabE (gotLabel "memcpy") 6 (by decide))
  have h20 := (hb 7 20 8 (by decide) rfl).symm.trans (hlabE (gotLabel "free") 7 (by decide))
  have h125 := (hb 8 125 topoBytes (by decide) rfl).symm.trans
    (hlabE topologyLabel 8 (by decide))
  have h126 := (hb 9 126 8 (by decide) rfl).symm.trans (hlabE pmGot 9 (by decide))
  rw [rs0_eq, entry_regions]
  simp only [topoRs, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]
  · rw [hA.fixed.regs]
  · rw [hA.fixed.regs]
  · rw [hA.fixed.regs]
  · rw [hA.fixed.regs]
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl
  · rw [h125]; rfl
  · rw [h126]; rfl

/-- **A cut with `topoCut`'s regions and labels**: the entry's regions, then `TOPOLOGY`'s and
`posix_memalign`'s GOT slot. -/
theorem topoRegions {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ topoRs)
    (hlab : A.labels = entryC.labels ++ topoLabs) :
    (A.envAt k g st.data).regions = entryC.regions (gE c) ++
      [(addrOf topologyLabel, topoBytes), (gotAddr "posix_memalign", 8)] := by
  rw [← topoRegs hA (ex := []) (by rw [hrs, List.append_nil]) hlab]
  show A.rs.map _ = _
  rw [hrs]

omit [Host] in
/-- The first ten regions of `topoCut`'s cuts read the ghosts below `127` only. -/
theorem topo_map_congr {g g' : Nat → BitVec 64} (e : ∀ i < 127, g' i = g i) :
    (rs0 ++ topoRs).map (fun p ↦ (g' p.1, p.2)) = (rs0 ++ topoRs).map (fun p ↦ (g p.1, p.2)) := by
  have hb : ∀ p ∈ rs0 ++ topoRs, p.1 < 127 := by decide
  exact List.map_congr_left fun p hp ↦ by rw [e p.1 (hb p hp)]

/-- **The bytes of `topoCut`'s regions are clean**: of positive size, no outer memory, data memory
at the entry. -/
theorem topoRegs_clean (he : Entry c) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (entryC.regions (gE c) ++ [(addrOf topologyLabel, topoBytes),
      (gotAddr "posix_memalign", 8)])[r]? = some (b, n)) :
    0 < n ∧ ∀ i < n, ¬Out c (b + BitVec.ofNat 64 i) ∧ (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  have hlen : (entryC.regions (gE c)).length = 8 := rfl
  rcases Nat.lt_or_ge r 8 with h8 | h8
  · rw [List.getElem?_append_left (by omega)] at hr
    obtain ⟨-, hmap, hno⟩ := he.regions_clean hr
    have hpos : 0 < n := by
      rw [entry_regions] at hr
      have := List.mem_of_getElem? hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ |
        ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
    exact ⟨hpos, fun i hi ↦ ⟨hno i hi, hmap i hi⟩⟩
  · rw [List.getElem?_append_right (by omega), hlen] at hr
    match r - 8, hr with
    | 0, hr =>
      cases hr
      exact ⟨by decide, fun i hi ↦ ⟨topo_notOut he hi,
        he.disp.mapped _ (topo_shared c.X c.lines c.m0.dmem hi)⟩⟩
    | 1, hr =>
      cases hr
      have hpmc := he.got_clean (l := "posix_memalign") (by simp [runtimeSyms])
      exact ⟨by decide, fun i hi ↦ ⟨hpmc.2.2 i hi, hpmc.2.1 i hi⟩⟩
    | j + 2, hr => simp at hr

/-- **A byte of a `topoCut` cut's regions** is no outer memory and was data memory at the entry. -/
theorem topo_regByte (he : Entry c) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) (hrs : A.rs = rs0 ++ topoRs)
    (hlab : A.labels = entryC.labels ++ topoLabs) {p : BitVec 64}
    (hp : InRegs (A.envAt k g st.data) p) : ¬Out c p ∧ (c.m0.dmem.get? p).isSome := by
  obtain ⟨r, b, n, hr, hin⟩ := hp
  rw [topoRegions hA hrs hlab] at hr
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  exact (topoRegs_clean he hr).2 i hi

end

/-! ## The call -/

section

variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {G : BitVec 64 → Prop}
  {m m' : MachineData}

/-- A call that gives the runtime nothing (`NoGift`): its `RtPost` is a `Frame` that writes its
scratch stack and `G`, and gives nothing. -/
private theorem frame_noGift {S : Nat} (h : RtPost rt S σ σ' G m m') (hn : NoGift σ σ' m) :
    Frame rt σ σ' (fun p ↦ scratch m S p ∨ G p) (fun _ ↦ False) m m' :=
  ⟨h.1.2, h.2.1, h.2.2.1, fun p hp ↦ h.2.2.2.1 p fun h' ↦ hp (by
      rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inl h'))
      · exact .inr (.inl (.inr h'))
      · exact .inr (.inr (.inr h'))),
    fun p hp ↦ (hn p hp).elim .inl fun h' ↦ .inr (.inl h'), h.got, h.threads⟩

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **`posix_memalign(&1032(%rsp), 128, 128 T)`** from `w1272`'s call leaf (`T` below `2^57`): at
`c1309` with `PPm`. -/
theorem pm_leaf (he : Entry c) (hpm : PosixMemalignSpec c.rt c.S) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c1272T (PDiv c) g st (rtRel (RelC c)))
    (hm : Match (c1272T.envAt k g st.data) w1272.S2 st1.data)
    (hpc : Stop.Ok (c1272T.envAt k g st.data) k st1 (.call "posix_memalign" 1309))
    (hT57 : c.X.T < 2 ^ 57)
    (htopo : topoT.eval (c1272T.envAt k g st.data) = BitVec.ofNat 64 c.X.T) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ ∃ g', At2 k c.m0 2008 (Out c) NoH c1309 (PPm c) g' st2 (rtRel (RelC c))) st1 := by
  obtain ⟨r8, rdi, rsi, rdx, cW, cW1576, -⟩ := w1272_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  set env := c1272T.envAt k g st.data with henv
  have hb0 := region0 hA rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel (RelC c)) c.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r8]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  have hrs1 : (rspOf st1.data).toNat = c.base.toNat + 8 := by
    rw [hr1, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat]
    omega
  have hP1 : PDiv c g st1.data :=
    hA.p.keep he hk1 (hm.sameOutside_within hA.wf cW) (fun p hp ↦ lim0_stack he hb0 hp)
      (mu_walk he hA rfl hm cW1576) (hm.df.trans hA.p.p.k.df)
  obtain ⟨⟨lines, σc, hrun1⟩, hpos, hdj⟩ := hP1.p.run
  obtain ⟨-, -, -, -, -, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts hrun1.disp.pub.topo
  have hpre : RtPre c.rt c.S σc st1.data := hrun1.rtPre he hr1
  -- The out word: region `0`'s `1048`, code offset `1032`.
  set out := c.base + BitVec.ofNat 64 1048 with hout
  have hrdi : reg st1.data .rdi = out := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rdi]
    exact eval_ptr hb0 1048
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 128 := hm.regs .rsi _ rsi
  have hrdx : (reg st1.data .rdx).toNat = 128 * c.X.T := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx]
    show (BinOp.apply .shl .W64 (topoT.eval env) (BitVec.ofNat 64 7)).toNat = _
    rw [htopo]
    exact shl7_toNat hT57
  have hframe : ∀ t, t < 2016 → (c.base + BitVec.ofNat 64 t).toNat = c.base.toNat + t :=
    fun t ht ↦ toNat_add_ofNat _ _ (by omega)
  have houtS : ∀ i < 8, scratchRet c.m0 c.n (out + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hout, add_add_ofNat]
    exact he.frame_stack (by omega)
  have hG : ∀ p, oldLine c p → ¬scratchRet c.m0 c.n p := fun _ hp ↦ (he.oldLine_off hp).1
  have houtO : ∀ i < 8, ¬σc.own (out + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hrun1.frame hG (houtS i hi)
  -- The call's own stack is below the frame's `16`.
  have hsr : ∀ p, scratchRet st1.data c.S p → p.toNat < c.base.toNat + 16 := fun p h ↦ by
    have hsub : (rspOf st1.data - BitVec.ofNat 64 c.S).toNat = c.base.toNat + 8 - c.S := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
        BitVec.toNat_ofNat, hrs1, Nat.mod_eq_of_lt (by omega)]
    have := (inRange_iff (x := rspOf st1.data - BitVec.ofNat 64 c.S) (n := c.S + 8) (a := p)
      (by rw [hsub]; omega)).mp h
    omega
  have houtNS : ∀ i < 8, ¬scratchRet st1.data c.S (out + BitVec.ofNat 64 i) := fun i hi h ↦ by
    have := hsr _ h
    rw [hout, add_add_ofNat, hframe _ (by omega)] at this
    omega
  have hmap : Mapped st1.data.dmem out 8 := fun i hi ↦ hk01.getRt (he.stack_not_rel (houtS i hi)) (he.stack_mapped (houtS i hi))
  have hnw : NoWrap out 8 := by
    unfold NoWrap
    rw [hout, hframe _ (by omega)]
    omega
  have hgot : GotApart out 8 := fun l hl i hi hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    have hs := houtS j hj
    rw [← e] at hs
    exact he.rt.2.2.2.2.2 l hl i hi hs
  have hcl : cstk ∈ pmClim := List.mem_cons_self
  refine (At2.call hA hm hpc (hpm σc) ⟨⟨hpre, ⟨7, by decide, by rw [hrsi]; decide⟩,
      by rw [hrdi]; exact hmap, by rw [hrdi]; exact hnw,
      by rw [hrdi]; exact fun i hi ↦ ⟨houtO i hi, houtNS i hi⟩, by rw [hrdi]; exact hgot,
      by rw [hrdx]; omega⟩, hP1.p.k.df⟩ rfl
    (σ := σPm) (res := [(.rax, 130)]) (resM := [(0, 1048, 131)]) (p := 10) (lim := lim0)
    (clim := pmClim) (cp := []) (Rc := RcOf c env) e1309 fun st2 hq ↦ ?_).mono
    fun _ h ↦ ⟨_, h⟩
  simp only [PosixMemalignPost] at hq
  obtain ⟨⟨σ2, hcase⟩, hdf2⟩ := hq
  rw [hrdi, hrdx, show (reg st1.data .rsi).toNat = 128 by rw [hrsi]; rfl] at hcase
  set g' := gC σPm [(.rax, 130)] [(0, 1048, 131)] env st2.data with hg'
  have hlow : ∀ i < 125, g' i = g i := fun i hi ↦
    gC_keep (fun q hq ↦ by
        simp only [σPm, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp <;> omega)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp; omega)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp; omega)
  have hg127 : g' 127 = BitVec.ofNat 64 c.X.T := by
    rw [← htopo]
    simp [hg', gC, σPm, sv, List.lookup]
  have hg130 : g' 130 = reg st2.data .rax := by simp [hg', gC]
  have hcnt : g' 128 + g' 129 = BitVec.ofNat 64 c.X.T := by
    have e1 : g' 128 = (Sym.load 8 8 8).eval env := by simp [hg', gC, σPm, sv, List.lookup]
    have e2 : g' 129 = (Sym.load 8 0 8).eval env := by simp [hg', gC, σPm, sv, List.lookup]
    rw [e1, e2, ← htopo, BitVec.add_comm]
    show _ = BinOp.apply .add .W64 ((Sym.load 8 0 8).eval env) ((Sym.load 8 8 8).eval env)
    simp only [BinOp.apply, low_W64, ext_W64]
  have hg131 : g' 131 = word st2.data.dmem out := by
    have : g' 131 = word st2.data.dmem (env.base 0 + BitVec.ofNat 64 1048) := by simp [hg', gC]
    rw [this, Env.base_eq hb0]
  -- What the call may change, in both cases: its stack and the out word.
  have hfr : Frame c.rt σc σ2 (fun p ↦ scratch st1.data c.S p ∨ InRange out 8 p) (fun _ ↦ False)
      st1.data st2.data ∧
      ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r := by
    rcases hcase with ⟨-, q, hpost, hng, -⟩ | ⟨-, hpost, -⟩
    · exact ⟨frame_noGift hpost hng, hpost.1.1⟩
    · exact ⟨(ProverX64V3Clmul.KeccakGkr.Frame.of_post hpost).mono (fun p h ↦ .inl h)
        fun _ h ↦ h, hpost.1.1⟩
  have hsame : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ σc.own p ∨
      scratch st1.data c.S p ∨ InRange out 8 p ∨ (st1.data.dmem.get? p).isNone) :=
    fun p hp ↦ hfr.1.2.2.2.1 p fun h ↦ hp (by
      rcases h with h | (h | h) | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact h.elim
      · exact .inr (.inr (.inr h)))
  have hreg : ∀ p, InRegs env p → (¬Out c p ∧ (c.m0.dmem.get? p).isSome) ∨
      ((∃ b ∈ blk1239 c g, InRange b.1 b.2 p) ∧ (InRange out 8 p → InLim env pmClim p)) :=
    fun p hp ↦ .inl (topo_regByte he hA rfl rfl hp)
  have hWx : ∀ p, InRange out 8 p → InLim env pmClim p ∨
      (∃ b ∈ blk1239 c g, InRange b.1 b.2 p) ∨ Out c p ∨ Unm c.m0 p := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    refine .inl ⟨(0, 1048, 1056), List.mem_cons_of_mem _ List.mem_cons_self, c.base, 2016, hb0,
      ?_, ?_⟩ <;> rw [hout, add_add_ofNat, hframe _ (by omega)] <;> simp only <;> omega
  -- The blocks and the first claim's `mu` across the call.
  have hagB : AgreeBl (blk1239 c g) st1.data.dmem st2.data.dmem :=
    hrun1.agree_frame hfr.1 fun b hb p hp ↦ ⟨fun hx ↦ by
      rcases hx with hx | hx
      · exact he.block_not_stack hrun1 hb hp (he.scratch_call hr1 hx)
      · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
        exact he.block_not_stack hrun1 hb hp (houtS j hj), id⟩
  have hmu : AgreeOn st1.data.dmem st2.data.dmem (BitVec.ofNat 64 (fr c 1560)) 384 :=
    agree_mu hsame fun i hi hx ↦ by
      have hq := he.frame_stack (i := 1576 + i) (by omega)
      have hq' := hframe (1576 + i) (by omega)
      rcases hx with hx | hx | hx | hx
      · exact ProverX64V3Clmul.KeccakGkr.Frame.not_own he.rt hrun1.frame hG hq hx
      · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
        omega
      · have hon : out.toNat = c.base.toNat + 1048 := hframe 1048 (by omega)
        rw [inRange_iff (by omega)] at hx
        omega
      · exact not_isNone_of_isSome (hk01.getRt (he.stack_not_rel hq) (he.stack_mapped hq)) hx
  have hmuL : 24 * (firstM c).mu.length = 384 := by
    rw [show (firstM c).mu = muM c from rfl, muM_length he]
  have hk' : MidK c g' st2.data :=
    (hP1.p.k.keep (hagB.of_sub fun b hb ↦ by simp [blk1239, hb]) (by rw [hmuL]; exact hmu)
      hdf2).congr fun i hi ↦ hlow i (by omega)
  have hai' : AtI c g' st2.data := (hP1.p.ai.keep hagB).congr fun i hi ↦ hlow i (by omega)
  have hblk : blk1239 c g' = blk1239 c g := blk1239_congr fun i hi ↦ hlow i (by omega)
  have hpsW : ∀ p, (scratch st1.data c.S p ∨ InRange out 8 p) → ¬PsBytes c p := fun p hp hps ↦ by
    rcases hp with hp | hp
    · exact (he.psBytes_off hps).1 (he.scratch_call hr1 hp)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact (he.psBytes_off hps).1 (houtS j hj)
  have hW' : ∀ p, (scratch st1.data c.S p ∨ InRange out 8 p) →
      scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) psSize p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact .inl (he.scratch_call hr1 hp)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact .inl (houtS j hj)
  have hold : ∀ b ∈ blk1239 c g, ∀ σ' : RtState, (∀ b ∈ σc.live, b ∈ σ'.live) →
      b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p → (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧
        ¬c.X.Shared lines st1.data.dmem p ∧ ¬PsBytes c p := fun b hb σ' hl ↦
    ⟨hl b (hrun1.blocks b hb).1, fun p hp ↦ ⟨(hrun1.blocks b hb).2 p hp, hrun1.blOff b hb p hp⟩⟩
  refine ⟨callEff_rt he hA rfl hrun1 hr1 hcl (Wx := InRange out 8) hWx hreg hfr.1.1
      hsame hfr.2 _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by decide),
    fun q hq ↦ (by rw [show c1309.aliases = [] from rfl] at hq; cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok σPm _ _ env st2.data) e1309_cov
      (H' := NoH _) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h), ?_⟩
  · rw [show c1309.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c1309.regions g')[0]? = _
    rw [Cut.regions_get, show c1309.rs[0]? = some (17, 2016) from rfl]
    show some (g' 17, 2016) = _
    rw [hlow 17 (by decide), hA.fixed.base_eq]
  refine ⟨hk', hai', by rw [hlow 112 (by decide), hlow 113 (by decide)]; exact hP1.p.tls,
    (hlow 122 (by decide)).trans hP1.chunk, (hlow 123 (by decide)).trans hP1.tasks,
    (hlow 124 (by decide)).trans hP1.rem, hg127, hT57, hT1, hcnt, ?_⟩
  rw [hblk, hg130]
  rcases hcase with ⟨hax, q, hpost, hng, hword, hh, hal, hl⟩ | ⟨hax, hpost, hl⟩
  · -- the buffer, a new block of the run
    have hq131 : g' 131 = q := by
      rw [hg131, word_of_wordAt hword, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [hq131]
    have hf := frame_noGift hpost hng
    have hl' : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
      rw [hl]; exact List.mem_cons_of_mem _ hb
    have hnew : ∀ p, InRange q (128 * c.X.T) p → σc.own p ∨ (st1.data.dmem.get? p).isNone :=
      fun p hp ↦ by
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
        exact (hh.2.2 i hi).1.imp_right fun h ↦ h.elim id False.elim
    have hps := hrun1.ps_call he hf hpsW (fun _ h ↦ h.elim) fun b hb ↦
      hl' b (hrun1.psLive he b hb)
    refine .inl ⟨hax, hal, ⟨lines, σ2, hrun1.call he hf hW' (fun _ h ↦ h.elim)
      (fun b hb ↦ .inl (hl' b hb)) (fun b hb ↦ by
        rw [hl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact .inr fun p hp ↦ (hrun1.off_of_born he (hnew p hp)).1
        · exact .inl hb) (bl' := (q, 128 * c.X.T) :: blk1239 c g) (fun b hb ↦ ?_)
      hps⟩, fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hdj⟩⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦
          ⟨hrun1.born (hnew p hp), hrun1.off_of_born he (hnew p hp)⟩⟩
      · exact hold b hb σ2 hl'
    · rcases List.mem_cons.mp hb with rfl | hb
      · show 0 < 128 * c.X.T
        omega
      · exact hpos b hb
    · refine apart_of_bytes (by omega) (hpos b hb) fun i hi hin ↦ ?_
      obtain ⟨hno, hmap'⟩ := hrun1.block_off hb (inRange_of_lt _ hi)
      rcases hnew _ hin with h | h
      · exact hno h
      · exact not_isNone_of_isSome hmap' h
  · -- an error: the run as before
    have hf := ProverX64V3Clmul.KeccakGkr.Frame.of_post hpost
    have hl' : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by rw [hl]; exact hb
    have hps := hrun1.ps_call he hf (fun p hp ↦ hpsW p (.inl hp)) (fun _ h ↦ h.elim) fun b hb ↦
      hl' b (hrun1.psLive he b hb)
    exact .inr ⟨hax, ⟨lines, σ2, hrun1.call he hf (fun p hp ↦ hW' p (.inl hp)) (fun _ h ↦ h.elim)
      (fun b hb ↦ .inl (hl' b hb)) (fun b hb ↦ .inl (by rw [hl] at hb; exact hb))
      (fun b hb ↦ hold b hb σ2 hl') hps⟩, hpos, hdj⟩

/-- **From `TOPOLOGY`'s read** (`c1272T`): a stop (`handle_error` for `T` above `2^57 - 1`), or
`posix_memalign`'s return (`c1309`) with `PPm`. -/
theorem c1272T_walk (hp : Placed WitnessProve.code k) (he : Entry c)
    (hpm : PosixMemalignSpec c.rt c.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1272T (PDiv c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c1309 (PPm c) g' st' (rtRel (RelC c))) st := by
  obtain ⟨-, -, -, -, -, -, r16⟩ := w1272_ok
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := hA.p.p.run
  have hT64 := DispAt.T_lt hr.disp
  have htopo := hr.disp.pub.topo
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ :=
    ProverX64V3Clmul.Runtime.TopologyAt.counts htopo
  have hb8 : (c1272T.envAt k g st.data).base 8 = addrOf topologyLabel := hA.m.labels topologyLabel 8 (by decide)
  have hL16 : (c1272T.envAt k g st.data).load 8 16 4 = BitVec.ofNat 64 0 := eval_load (by
    rw [hb8]; exact ProverX64V3Clmul.Runtime.TopologyAt.once htopo)
  have hLp : (c1272T.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 perf := eval_load (by
    rw [hb8, add_ofNat_zero]; exact hperf)
  have hLe : (c1272T.envAt k g st.data).load 8 8 8 = BitVec.ofNat 64 eff := eval_load (by rw [hb8]; exact heff)
  have hadd : BinOp.apply .add .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff) =
      BitVec.ofNat 64 c.X.T := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hTT, BitVec.ofNat_add]
  have hx : topoT.eval (c1272T.envAt k g st.data) = BitVec.ofNat 64 c.X.T := by
    show BinOp.apply .add .W64 ((c1272T.envAt k g st.data).load 8 0 8) ((c1272T.envAt k g st.data).load 8 8 8) = _
    rw [hLp, hLe, hadd]
  -- The size check passed: `T ≤ 2^57 - 1`.
  have hsize : (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775680)
      (.ite ((SBool.cmp .ult .W64 (.bin .shl .W64 topoT (.lit 7)) (.lit 9223372036854775680)).not.and
        (SBool.cmp .eq .W64 (.bin .shl .W64 topoT (.lit 7)) (.lit 9223372036854775680)).not)
        (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.lit 144115188075855871)
        (.ite ((SBool.cmp .ult .W64 topoT (.lit 144115188075855871)).not.and
          (SBool.cmp .eq .W64 topoT (.lit 144115188075855871)).not) (.lit 1) (.lit 0))))
      (.lit 0)).eval (c1272T.envAt k g st.data) = true → c.X.T < 2 ^ 57 := fun h ↦ by
    by_contra hbig
    have hlt : CmpOp.apply .ult .W64 (BitVec.ofNat 64 c.X.T)
        (BitVec.ofNat 64 144115188075855871) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, toNat_ofNat_lt hT64, decide_eq_false_iff_not]
      rw [toNat_ofNat_lt (by decide)]
      omega
    have heq : CmpOp.apply .eq .W64 (BitVec.ofNat 64 c.X.T)
        (BitVec.ofNat 64 144115188075855871) = false := by
      simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
      intro he'
      have := congrArg BitVec.toNat he'
      rw [toNat_ofNat_lt hT64, toNat_ofNat_lt (by decide)] at this
      omega
    simp only [SBool.eval, Sym.eval, hx, hlt, heq, Bool.not_false, Bool.and_self, ↓reduceIte] at h
    revert h
    split <;> decide
  refine At2.walk hp hA w1272 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st1 ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r16 (by decide) hpc).mono fun _ h ↦ .inl h,
      trivial⟩
  · -- `TOPOLOGY` uninitialized
    have h0 := hc.1
    simp only [SBool.eval, Sym.eval, hL16] at h0
    exact absurd h0 (by decide)
  · -- `128 T` is `0`: `T` is `0` modulo `2^64`
    have h57 := hsize hc.2.1
    have hX : (Sym.bin .shl .W64 topoT (.lit 7)).eval (c1272T.envAt k g st.data) = BitVec.ofNat 64 (128 * c.X.T) := by
      show BinOp.apply .shl .W64 (topoT.eval (c1272T.envAt k g st.data)) (BitVec.ofNat 64 7) = _
      rw [hx]
      apply BitVec.eq_of_toNat_eq
      rw [shl7_toNat h57, toNat_ofNat_lt (by omega)]
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        ((Sym.bin .shl .W64 topoT (.lit 7)).eval (c1272T.envAt k g st.data)) ((Sym.bin .shl .W64 topoT (.lit 7)).eval (c1272T.envAt k g st.data)))
        (BitVec.ofNat 64 0) = true := hc.1
    rw [hX] at h0
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h0
    have h1 := congrArg BitVec.toNat h0
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)] at h1
    omega
  · -- `posix_memalign`
    exact (pm_leaf he hpm hA hm hpc (hsize hc.2.1) hx).mono fun _ h ↦ .inr h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c1272T_walk
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.pm_leaf

end ProverX64V3Clmul.KeccakGkr.Prove
