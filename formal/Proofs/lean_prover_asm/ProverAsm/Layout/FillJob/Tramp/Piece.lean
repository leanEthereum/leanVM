module

public import ProverAsm.Layout.FillJob.Tramp.PiecePre

/-!
# The fills' trampolines: the block's piece

`c67_step`: from the block's piece's start (`c67`), the table's `FillBlockSpec` (its piece from `hd` to `tl`) takes
the machine to `c730` with block `t` in the buffer, or to a stop. Its precondition from the cut (`Ok.blockPre`); its
postcondition back into the cut's terms: the frame's live words (`keep`, `frameOffs`), the memory facts (the runtime
stepped, `TABLES` built or kept, `MemOk.ofPiece`) and the windows (the piece writes none).
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions FragmentOrStop)
open ProverAsm.Statement.Commit (off UsizeAt KsAt)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

/-- The frame's words of the cuts from the piece on: their offsets from RSP. -/
@[expose] def frameOffs (O : Offs) : List Nat :=
  [O.stop, O.hp, O.pad, O.np, O.clo, O.wo] ++ O.extra.map (·.1) ++ [O.s32, O.n32, O.p63, O.n256, O.p256] ++
    [O.t, O.h, O.L, O.b32]

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

omit [Kraken.Labels] in
theorem c730_words : (c730 O).words = (c67 O).words := rfl

/-- **The words of the piece's end**: the saved registers and the return address at the frame's top, frame words at
`frameOffs` from RSP, `memcpy`'s GOT slot; their values read no memory. -/
theorem words730 : ∀ w ∈ (c730 O).words,
    ((w.r = 0 ∧ O.fsz - 48 ≤ w.off ∧ w.off + w.n ≤ O.fsz + 8) ∨
      (w.r = 0 ∧ w.n = 8 ∧ ∃ o ∈ frameOffs O, w.off = o + 8) ∨ (w.r = 2 ∧ w.off = 0 ∧ w.n = 8)) ∧
    ∀ env env' : Env, env.vars = env'.vars → w.v.eval env = w.v.eval env' := by
  intro w hw
  simp only [c730, base, savedWords, gotW, envWords, taskWords, blockWords, List.mem_append, List.mem_cons,
    List.mem_map, List.not_mem_nil, or_false] at hw
  have fwO : ∀ o v, o ∈ frameOffs O → (∀ env env' : Env, env.vars = env'.vars → v.eval env = v.eval env') →
      ((fw o v).r = 0 ∧ O.fsz - 48 ≤ (fw o v).off ∧ (fw o v).off + (fw o v).n ≤ O.fsz + 8 ∨
        (fw o v).r = 0 ∧ (fw o v).n = 8 ∧ (∃ o' ∈ frameOffs O, (fw o v).off = o' + 8) ∨
        (fw o v).r = 2 ∧ (fw o v).off = 0 ∧ (fw o v).n = 8) ∧
      ∀ env env' : Env, env.vars = env'.vars → (fw o v).v.eval env = (fw o v).v.eval env' :=
    fun o v ho hv ↦ ⟨.inr (.inl ⟨rfl, rfl, o, ho, rfl⟩), hv⟩
  have vv : ∀ j, ∀ env env' : Env, env.vars = env'.vars → (Sym.var j).eval env = (Sym.var j).eval env' :=
    fun j env env' h ↦ by simp only [Sym.eval, h]
  have vl : ∀ n, ∀ env env' : Env, env.vars = env'.vars → (Sym.lit n).eval env = (Sym.lit n).eval env' :=
    fun _ _ _ _ ↦ rfl
  have vt : ∀ env env' : Env, env.vars = env'.vars → t32.eval env = t32.eval env' :=
    fun env env' h ↦ by simp only [t32, Sym.eval, h]
  rcases hw with ((((h | h) | h) | h) | h | h)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨.inl ⟨rfl, by dsimp only; omega, by dsimp only; omega⟩, vv _⟩
  · subst h; exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), fun _ _ _ ↦ rfl⟩
  · rcases h with h | ⟨e, he, rfl⟩
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact fwO _ _ (by simp [frameOffs]) (vv _)
    · exact fwO _ _ (by simp only [frameOffs, List.mem_append, List.mem_map]; exact .inl (.inl (.inr ⟨e, he, rfl⟩)))
        (vl _)
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact fwO _ _ (by simp [frameOffs]) (vv _)
  · rcases h with rfl | rfl | rfl <;> exact fwO _ _ (by simp [frameOffs]) (vv _)
  · subst h; exact fwO _ _ (by simp [frameOffs]) vt

/-- A byte of a range from RSP within the frame is on the claim's stack. -/
theorem Ok.aboveRsp (hx : Ok O x) {n : Nat} (hn : n + 8 ≤ O.fsz + 8) {a : BitVec 64} (h : InRange (x.rsp O) n a) :
    scratchRet x.m0 x.S a ∧ (x.fr O).toNat + 8 ≤ a.toNat ∧ a.toNat < (x.fr O).toNat + 8 + n := by
  have hr := hx.rsp_toNat
  have hfr := hx.frame_ok.1
  unfold NoWrap at hfr
  simp only [InRange] at h
  rw [BitVec.toNat_sub, hr] at h
  have := a.isLt; have := (x.fr O).isLt
  have hb : (x.fr O).toNat + 8 ≤ a.toNat ∧ a.toNat < (x.fr O).toNat + 8 + n := by omega
  obtain ⟨i, hi, rfl⟩ : ∃ i < n + 8, a = x.fr O + BitVec.ofNat 64 i :=
    ⟨a.toNat - (x.fr O).toNat, by omega, by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  exact ⟨(hx.frameByte (show i < O.fsz + 8 by omega)).1, hb⟩

end

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- **The memory facts after the piece**: the runtime stepped from the cut's (`RtStep`), `TABLES` built or kept,
its new buffers from the runtime's memory. -/
theorem MemOk.ofPiece (hx : Ok O x) {m m' : MachineData} (hM : MemOk x m) (hk0 : Kept x.m0.dmem m.dmem)
    {σ σ' : RtState} (hown : ∀ p, σ.own p → RtMem x.σ0 x.T x.lines x.m0.dmem p)
    (hlive : ∀ b ∈ x.σ0.live, (∀ i < x.T, b ≠ lineBlock (x.lines i)) → b ∈ σ.live)
    (hnew : ∀ p, NewLive x.σ0 σ x.T x.lines x.lines p → InRegions (gPowBlocks m.dmem) p)
    (hfr : ∀ b ∈ σ.live, b ∉ x.σ0.live → ∀ p, InRange b.1 b.2 p → RtMem x.σ0 x.T x.lines x.m0.dmem p)
    (hstep : RtStep x.rt x.T x.tbs x.off σ x.lines σ' x.lines m m')
    (hjh : JobHeap σ' x.T x.tbs x.off x.lines gPowBlocks m'.dmem) (hgp : GPowTablesMem (fun _ ↦ True) m'.dmem)
    (hnew' : ∀ p, NewLive σ σ' x.T x.lines x.lines p → InRegions (gPowBlocks m'.dmem) p)
    (hbuilt : gPowBlocks m.dmem ≠ [] → gPowBlocks m'.dmem = gPowBlocks m.dmem)
    (hfresh : gPowBlocks m.dmem = [] → ∀ b ∈ gPowBlocks m'.dmem, ∀ i < b.2,
      RtMem σ x.T x.lines m.dmem (b.1 + BitVec.ofNat 64 i)) (hdf : m'.df = false)
    (hkeep : gPowBlocks m.dmem ≠ [] → ∀ p, T56 p ∨ InRegions (gPowBlocks m.dmem) p →
      m'.dmem.get? p = m.dmem.get? p) (hhk : HoleKept m m') : MemOk x m' := by
  obtain ⟨hrt', htls', -, hlv, hown', hfr'⟩ := hstep
  have back : ∀ p, RtMem σ x.T x.lines m.dmem p → RtMem x.σ0 x.T x.lines x.m0.dmem p :=
    fun p h ↦ rtMem_back hown hk0 h
  have blk : ∀ b ∈ gPowBlocks m'.dmem, (b ∈ gPowBlocks m.dmem) ∨
      ∀ i < b.2, RtMem x.σ0 x.T x.lines x.m0.dmem (b.1 + BitVec.ofNat 64 i) := by
    intro b hb
    by_cases h0 : gPowBlocks m.dmem = []
    · exact .inr fun i hi ↦ back _ (hfresh h0 b hb i hi)
    · exact .inl (hbuilt h0 ▸ hb)
  refine ⟨⟨σ', hrt', htls', hjh, fun p ho ↦ ?_, fun b hb hnl ↦ hlv b (hlive b hb hnl) hnl, fun p hp ↦ ?_,
      fun b hb hb0 p hp ↦ (Classical.em (b ∈ σ.live)).elim (fun hbs ↦ hfr b hbs hb0 p hp)
        fun hbs ↦ back p (hfr' b hb hbs p hp)⟩,
    gPowTablesMem_of_blocks hgp fun b hb ↦ ?_, fun hne ↦ ?_, fun b hb i hi hs ↦ ?_, hdf, fun hne p hp ↦ ?_,
    fun h0 b hb i hi ↦ ?_, hM.hole.trans hhk⟩
  · exact back p (hown' p ho)
  · obtain ⟨b, hb, hn, hnl, hin⟩ := hp
    by_cases hbs : b ∈ σ.live
    · have h1 := hnew p ⟨b, hbs, hn, hnl, hin⟩
      by_cases h0 : gPowBlocks m.dmem = []
      · rw [h0] at h1; obtain ⟨_, h, _⟩ := h1; cases h
      · rw [hbuilt h0]; exact h1
    · exact hnew' p ⟨b, hb, .inl hbs, hnl, hin⟩
  · rcases blk b hb with h | h
    · exact gPowBlocks_live hM.gp b h
    · exact fun i hi ↦ ⟨fun hj ↦ hx.jRt hj (h i hi), fun hw ↦ hx.jRt (hx.winJ hw) (h i hi)⟩
  · have hne' : gPowBlocks m.dmem ≠ [] := by rw [hM.built hne]; exact hne
    rw [hbuilt hne', hM.built hne]
  · rcases blk b hb with h | h
    · exact hM.off b h i hi hs
    · exact hx.stackRt hs (h i hi)
  · have h0 := hM.built hne
    exact (hkeep (by rw [h0]; exact hne) p (by rw [h0]; exact hp)).trans (hM.kept hne p hp)
  · rcases blk b hb with h | h
    · exact hM.freshB h0 b h i hi
    · exact h i hi

/-- **The frame at the block's piece** (`StdFrame`), from the cut `c67`. -/
theorem Ok.stdFrame (hx : Ok O x) (hcr : CutRegs O) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c67 O) (P67 O x) g st)
    (h0 : ((c67 O).regions g)[0]? = some (x.fr O, O.fsz + 8)) (hrsp : rspOf st.data = x.rsp O) :
    StdFrame O x (g 25).toNat st.data := by
  obtain ⟨⟨⟨hR, hT, -, -⟩, hG, -⟩, h34⟩ := hA.p
  have tlt := hx.task_lt hT.2.1
  obtain ⟨-, -, -, -, -, -, h23, h24, -⟩ := hR
  obtain ⟨-, -, h27, h28, -, -, -⟩ := hT
  have hrr : runRows = 32 := rfl
  rw [hrr] at tlt
  simp only [StdFrame, hrr]
  have hhn : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1
  have hrows : fillRows x.kind x.a.trace < 2 ^ 64 := hx.inv.1.2.2.2.2.2.2.1.1
  set E := (c67 O).envAt k g st.data
  have ht32 : t32.eval E = BitVec.ofNat 64 (32 * (g 25).toNat) := by
    rw [t32, eval_shl _ (by decide)]; rfl
  have mem : ∀ o v, fw o v ∈ (c67 O).words → slotAt st.data o (v.eval E).toNat := fun o v hw ↦
    slot_of hA h0 hrsp hw
  have l32 : (BitVec.ofNat 64 (32 * (g 25).toNat)).toNat = 32 * (g 25).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, hrows, fun r hr ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun hb ↦ ?_, fun e he ↦ ?_⟩
  · rw [show reg st.data O.r32 = _ from hA.m.regs O.r32 _ hcr.r32, ht32, l32]
  · rw [show reg st.data r = _ from hA.m.regs r _ (hcr.rows r hr)]; exact h34
  · have := mem O.h (.var 32) (by simp [c67, base, blockWords])
    rwa [show (Sym.var 32).eval E = g 32 from rfl, hG.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhn] at this
  · have := mem O.n32 (.var 28) (by simp [c67, base, taskWords])
    rw [show (Sym.var 28).eval E = g 28 from rfl, h28, BitVec.toNat_sub, l32] at this
    simpa using this
  · have := mem O.L (.var 33) (by simp [c67, base, blockWords])
    rwa [show (Sym.var 33).eval E = g 33 from rfl, hG.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      unfold Ctx.L; have := Nat.min_le_left runRows (x.a.height - runRows * (g 25).toNat); rw [hrr] at this; omega),
      Ctx.L, hrr] at this
  · have := mem O.s32 (.var 27) (by simp [c67, base, taskWords])
    rwa [show (Sym.var 27).eval E = g 27 from rfl, h27, l32] at this
  · have := mem O.b32 t32 (by simp [c67, base])
    rwa [ht32, l32] at this
  · have := mem O.clo (.var 23) (by simp [c67, base, envWords])
    rwa [show (Sym.var 23).eval E = g 23 from rfl, h23] at this
  · have := mem O.wo (.var 24) (by simp [c67, base, envWords])
    rwa [show (Sym.var 24).eval E = g 24 from rfl, h24] at this
  · rw [show reg st.data .rbx = _ from hA.m.regs .rbx _ (hcr.rbx hb)]; exact h24
  · have := mem e.1 (.lit e.2) (by
      show _ ∈ savedWords O ++ [gotW] ++ envWords O ++ taskWords O ++ _
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)))))
    rwa [show (Sym.lit e.2).eval E = BitVec.ofNat 64 e.2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (hcr.extra e he)] at this

/-- **The block piece**: from `c67`, the table's piece (`FillBlockSpec`) to `c730`, block `t` in the buffer; or a
stop. -/
theorem c67_step (hx : Ok O x) {fs bo : Nat} (hpo : PieceOk O fs bo) (hcr : CutRegs O)
    {keep : List (Nat × Nat)} {regs : List Reg64} (hkeep : ∀ o ∈ frameOffs O, ∃ e ∈ keep, e.1 ≤ o ∧ o + 8 ≤ e.1 + e.2)
    (hrbx : O.woRbx = true → .rbx ∈ regs) {FA : FillEnv → FillArgs → Nat → MachineData → Prop}
    (hFA : ∀ t m, StdFrame O x t m → FA x.y x.a t m)
    (hspec : FillBlockSpec x.rt x.Sb x.kind k O.hd O.tl fs bo keep regs FA)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c67 O) (P67 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k x.m0 O.fsz (x.Out O) NoH (c730 O) (P730 O x) g st' ∨
      AtStop st') st := by
  obtain ⟨⟨⟨hR, hT, hM, hW⟩, hG, hBuf⟩, h34⟩ := hA.p
  have hreg := regions_rsT (c := c67 O) rfl hR
  have h0 : ((c67 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  have hreg' := regions_rsT (c := c730 O) rfl hR
  have h0' : ((c730 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg']; rfl
  have hd : ∀ q ∈ (c67 O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by simpa [c67, base] using hq
  set E := (c67 O).envAt k g st.data with hE
  have hb0 : E.base 0 = x.fr O := by
    show ((((c67 O).regions g)[0]?).map (·.1)).getD 0 = _
    rw [h0]; rfl
  have hrsp : rspOf st.data = x.rsp O := by
    show reg st.data .rsp = _
    rw [show reg st.data .rsp = _ from hA.m.regs .rsp _ hcr.rsp,
      show ((8 : Int)) = ((8 : Nat) : Int) from rfl, eval_ptr (show E.regions[0]? = _ from h0)]
    rfl
  have hk0 := hA.kept
  have hfr := hx.frame_ok.1
  unfold NoWrap at hfr
  have hr := hx.rsp_toNat
  have hfs := hpo.fsLe
  have hl := hx.lo_le_fr
  have hf := hx.fr_toNat
  have hlo := hx.lo_toNat
  obtain ⟨σ, hrt, htls, hjh, hown, hlive, hnew, hfr⟩ := hM.rt
  set t := (g 25).toNat
  -- the stack below RSP and the piece's frame: on the claim's stack
  have below : ∀ a, scratchRet st.data x.Sb a → scratchRet x.m0 x.S a ∧ (x.fr O).toNat + 8 - x.Sb ≤ a.toNat ∧
      a.toNat < (x.fr O).toNat + 16 := fun a h ↦ by
    simp only [scratchRet, hrsp] at h
    exact hx.belowRsp (n := 8) (by omega) (by omega) h
  have above : ∀ a, InRange (rspOf st.data) fs a → scratchRet x.m0 x.S a ∧ (x.fr O).toNat + 8 ≤ a.toNat ∧
      a.toNat < (x.fr O).toNat + 8 + fs := fun a h ↦ by
    rw [hrsp] at h; exact hx.aboveRsp (by omega) h
  have hpre : FillBlockPre x.rt x.Sb fs bo x.kind FA x.T x.tbs x.off x.y x.a x.Fresh st.data.dmem σ x.lines t st.data := by
    refine ⟨hFA _ _ (hx.stdFrame hcr hA h0 hrsp), hx.invNow hA (fun _ h ↦ h) h0 hd hM,
      by rw [hrsp, hpo.bo]; exact hBuf, by rw [Nat.mul_comm]; exact hx.task_lt hT.2.1,
      ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, fun i hi ↦ hk0 _ (hx.stackMapped (below _ (by
        simp only [scratchRet]; exact inRange_add hi)).1)⟩, hM.df, hrt, htls,
      ⟨hjh, fun b hb p hp hs ↦ ?_⟩, fun p hp ↦ hx.offRtNow hown ?_, fun p hp hj ↦ ?_,
      fun i hi ↦ hk0 _ (hx.stackMapped (above _ (inRange_add hi)).1), by rw [hrsp]; unfold NoWrap; omega,
      by rw [hrsp, hr]; have := hx.align; have := hpo.al; have := hx.big; have := hx.stack.1; omega,
      fun b hb p hp hin ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hM.off b hb j hj (below _ hs).1
    · rcases hp with h | h | h
      · exact .inl h
      · exact .inr (below _ h).1
      · exact .inr (above _ h).1
    · rcases hp with h | h
      · exact hx.stackJ p (below _ h).1 hj
      · exact hx.stackJ p (above _ h).1 hj
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
      exact hM.off b hb j hj (above _ hin).1
  have hst : st = ⟨st.data, Host.addrOf (k + O.hd)⟩ := by
    obtain ⟨d, pc⟩ := st
    exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hA.pc
  rw [hst]
  refine (hspec x.T x.tbs x.off x.y x.a x.Fresh st.data.dmem σ x.lines t st.data hpre).mono fun st' h ↦
    h.imp (fun ⟨hpc, hpost⟩ ↦ ?_) id
  obtain ⟨hrsp', hdf', hk, hbuf', hkeepP, hregsP, σ', hstep, hjh', hgp', hnew', hbuilt', hfresh', hso, h56, hhk⟩ := hpost
  -- `TABLES` built: its 56 bytes by the piece's contract, its buffers off the piece's writes
  have hkeepT : gPowBlocks st.data.dmem ≠ [] → ∀ p, T56 p ∨ InRegions (gPowBlocks st.data.dmem) p →
      st'.data.dmem.get? p = st.data.dmem.get? p := fun hne p hp ↦ by
    by_cases h5 : T56 p
    · exact h56 hne p h5
    obtain ⟨b, hb, hin⟩ := hp.resolve_left h5
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    obtain ⟨hlv, hoffb⟩ := hjh b hb
    refine hso _ fun h ↦ ?_
    rcases h with h | h | h | h | h | ⟨i, hi, h⟩
    · exact hM.off b hb j hj (below _ (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)).1
    · exact hM.off b hb j hj (above _ h).1
    · exact h5 h
    · exact (hoffb _ hin).1 h
    · have := (hrt.2.1.2.2 b hlv).1 j hj
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact (hoffb _ hin).2.2 i hi (.inr h)
  -- what the piece may change, but the live frame words
  let KeepByte : BitVec 64 → Prop := fun p ↦
    ∃ o ∈ keep, ∃ i < o.2, p = rspOf st.data + BitVec.ofNat 64 (o.1 + i)
  let W : BitVec 64 → Prop := fun p ↦ (scratch st.data x.Sb p ∨ InRange (rspOf st.data) fs p ∨
    InRange (addrOf gPowTablesLabel) 56 p ∨ RtMem σ x.T x.lines st.data.dmem p) ∧ ¬ KeepByte p
  have hframe : SameOutside st.data.dmem st'.data.dmem W := fun p hp ↦ by
    by_cases hkb : KeepByte p
    · obtain ⟨o, ho, i, hi, rfl⟩ := hkb
      exact hkeepP o ho i hi
    · exact hso p fun h ↦ hp ⟨h, hkb⟩
  have stkW : ∀ p, scratchRet x.m0 x.S p → (RtMem σ x.T x.lines st.data.dmem p → False) ∧ ¬ T56 p :=
    fun p hs ↦ ⟨fun h ↦ hx.stackRt hs (rtMem_back hown hk0 h), fun h ↦ hx.stackJ p hs (t56J h)⟩
  have notW_hi : ∀ j, fs + 8 ≤ j → j < O.fsz + 8 → ¬ W (x.fr O + BitVec.ofNat 64 j) := fun j h1 h2 ⟨hw, _⟩ ↦ by
    have := hpo.bufIn; have := hx.colsPos
    have hs := (hx.frameByte h2).1
    have e := hx.frameByte_toNat h2
    rcases hw with h | h | h | h
    · have := below (x.fr O + BitVec.ofNat 64 j) (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
      omega
    · have := above _ h; omega
    · exact (stkW _ hs).2 h
    · exact (stkW _ hs).1 h
  have notW_reg : ∀ q, RegOk O x q → ∀ i < q.2, ¬ W (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ⟨hw, _⟩ ↦ by
    have h3 := hq.2.2 i hi
    rcases hw with h | h | h | h
    · exact h3.2.1 (below _ (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)).1
    · exact h3.2.1 (above _ h).1
    · exact h3.2.2 (.inr (.inr (.inl h)))
    · exact h3.2.2 (.inr (.inl (rtMem_back hown hk0 h)))
  have notW_keep : ∀ o ∈ frameOffs O, ∀ i < 8, ¬ W (x.fr O + BitVec.ofNat 64 (o + 8 + i)) :=
    fun o ho i hi ⟨_, hk'⟩ ↦ by
      obtain ⟨e, he, h1, h2⟩ := hkeep o ho
      exact hk' ⟨e, he, o - e.1 + i, by omega, by rw [hrsp, Ctx.rsp, add_add_ofNat]; congr 2; omega⟩
  have hgot : E.base 2 = gotAddr "memcpy" := by
    show ((((c67 O).regions g)[2]?).map (·.1)).getD 0 = _
    rw [hreg]; rfl
  refine At2.ofPiece (B := c730 O) (H' := NoH) (P' := P730 O x) hA (by rw [hpc]; rfl) rfl rfl rfl
    (fun q hq ↦ by simpa [c67, c730, base] using hq) (fun _ h ↦ h) hk hframe (fun a ha ↦ ?_) (fun p hp ↦ ?_)
    (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) rfl ?_
  · -- the piece's writes: the frame, the outer stack, `TABLES`, the runtime's memory
    have hd0 : ((c730 O).envAt k g st'.data).regions[0]? = some (x.fr O, O.fsz + 8) := h0'
    rcases ha.1 with h | h | h | h
    · have hb := below a (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
      by_cases h8 : (x.fr O).toNat ≤ a.toNat
      · exact .inl ⟨(0, 0, O.fsz), List.mem_singleton_self _, _, _, hd0, by dsimp only; omega,
          by dsimp only; omega⟩
      · refine .inr (.inr (.inl (.inl ?_)))
        simp only [InRange]
        rw [BitVec.toNat_sub, BitVec.toNat_sub]
        have := a.isLt; have := x.lo.isLt; have := (x.fr O).isLt
        omega
    · have hb := above _ h
      exact .inl ⟨(0, 0, O.fsz), List.mem_singleton_self _, _, _, hd0, by dsimp only; omega,
        by dsimp only; omega⟩
    · exact .inr (.inr (.inl (.inr (.inr (.inl h)))))
    · exact .inr (.inr (.inl (.inr (.inl (rtMem_back hown hk0 h)))))
  · -- the registers: RSP, the windows' array in RBX
    simp only [c730, base, List.mem_cons] at hp
    rcases hp with rfl | hp
    · show rspOf st'.data = _
      rw [hrsp', hrsp]
      show x.fr O + 8#64 = (Sym.ptr 0 8).eval ((c730 O).envAt k g st'.data)
      rw [show ((8 : Int)) = ((8 : Nat) : Int) from rfl, eval_ptr (show ((c730 O).envAt k g st'.data).regions[0]? = _
        from h0')]
    · unfold woRegs at hp
      split at hp
      · next hb =>
        simp only [List.mem_singleton] at hp
        subst hp
        show reg st'.data .rbx = g 24
        rw [hregsP _ (hrbx hb), show reg st.data .rbx = _ from hA.m.regs .rbx _ (hcr.rbx hb)]
        rfl
      · cases hp
  · -- the words: the frame's top, the live frame words, `memcpy`'s slot
    obtain ⟨hcl, hev⟩ := words730 w hw
    refine ⟨c730_words ▸ hw, hev _ _ rfl, fun i hi ↦ ?_⟩
    rcases hcl with ⟨hr0, h1, h2⟩ | ⟨hr0, hn, o, ho, hoff⟩ | ⟨hr2, hoff, hn⟩
    · rw [hr0, hb0]; exact notW_hi _ (by omega) (by omega)
    · rw [hr0, hb0, hoff]; exact notW_keep o ho i (by omega)
    · rw [hr2, hgot, hoff, Nat.zero_add]
      exact notW_reg _ hx.gotRegion i (by rw [hn] at hi; exact hi)
  · simp only [c730, base, labs, List.mem_singleton] at hp
    subst hp; rfl
  · exact envAliases_ok (E := []) (by rw [List.append_nil]; exact hreg') hR q (by simpa [c730, base] using hq)
  · simp [c730, base] at hq
  · -- the facts at the piece's end
    have hdfm : st'.data.df = false := hdf'
    have hM' := MemOk.ofPiece hx hM hk0 hown hlive hnew hfr hstep hjh' hgp' hnew' hbuilt' hfresh' hdfm hkeepT hhk
    have hW' : WinOk x (tk g) 0 0 st'.data.dmem := hW.frame hframe (fun p hp hwin ↦ by
      rcases hp.1 with h | h | h | h
      · exact hx.stk_notWin (below _ (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)).1 hwin
      · exact hx.stk_notWin (above _ h).1 hwin
      · exact hx.winNotReads hwin (.inr (.inr h))
      · exact hx.jRt (hx.winJ hwin) (rtMem_back hown hk0 h)) hx.layout
    refine ⟨⟨hR, hT, hM', hW'⟩, hG, ?_⟩
    rw [← hpo.bo, ← hrsp]
    exact hbuf'

end

end

end ProverAsm.Contract.Layout.FillTramp
