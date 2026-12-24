module

public import ProverX64V3Clmul.Ntt.Transform.ValTpOut
public import ProverX64V3Clmul.Ntt.Transform.SegAll

/-!
# The transpose's segment: its end

The parameters `segments_of` takes for the transpose's dispatch (`c291` to `c427`), for a call `c`: the pool
(`Call.tpX`), the output's bytes (`Call.tpBf`, the window's words the claims write and worker `0`'s `SCRATCH`
cell), what the dispatch did (`Call.tpVal`, the claims of the closure on `transform`'s captures, `Call.tpc`) and
the caller's facts at the head (`Call.TpHd`). `Call.tp_hout`: from the dispatch's end (`KitDone`) and the fact
at `c291`, the fact at `c427`: the base part kept (`BaseAt.tp_hop`), and the phase-memory part (`Call.pm`) of
phase 1, the window holding the model's transpose (`Call.tp_out`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose ProverAsm.Model.Ntt
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

/-- `omega` with `2^64` an atom: `omega` on the literal reaches the maximum recursion depth here. -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = M at *; omega))

@[expose] public section

private theorem stk_lt {lo S b : Nat} (hlo : lo + (S - 8) = b) (htop : b + 640 ≤ 2 ^ 64) :
    lo + (S - 8 + 640) ≤ 2 ^ 64 := by
  rw [← Nat.add_assoc, hlo]
  exact htop

namespace Call
variable [Kraken.Labels] (c : Call)

/-- **The transpose's captures as `transform` makes them**: the window's words the output, rows of `num_ntts`
words, the message's `2^(N - start)` rows in tiles of `tileRows`, its lanes past the message's padding. The
addresses of the closure's words, which the claims do not read, are `0`. -/
def tpc : TCapture where
  cl := 0
  fp := 0
  cap := 0
  view := 0
  out := c.a.w
  chunk := tileRows c.a.numNtts c.msgRows * c.a.numNtts
  outLen := c.a.numNtts * c.msgRows
  pTileRows := 0
  pRowWords := 0
  pPad := 0
  pRows := 0
  pStream := 0
  msg := c.a.msgPtr
  msgLen := c.a.msg.length
  tileRows := tileRows c.a.numNtts c.msgRows
  rowWords := c.a.numNtts
  pad := c.a.numNtts - c.a.nLanes
  rows := c.msgRows
  stream := false

omit [Kraken.Labels] in
theorem tpCap : c.TpCap c.tpc := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The pool of `transform`'s dispatches (the dispatcher's worker index unused by `KitAt`). -/
abbrev tpX : DispPool := ⟨c.T, c.pool, c.wp, c.itA, c.cell, 0, c.sc.tbs, c.sc.off⟩

/-- The transpose's output's bytes. -/
abbrev tpBf : BitVec 64 → Prop := tlmBf c.tpc (c.sc.tbs 0) c.sc.off

/-- **What the transpose's dispatch did**: its claims' bytes, no heap, no block new and kept but the lines. -/
abbrev tpVal : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData →
    MachineData → Prop :=
  JobVal c.T c.tpc.tiles (tlmEff c.tpc) (CellSame (c.sc.tbs 0) c.sc.off) c.tpBf (fun _ ↦ False) c.sc.tbs c.sc.off
    (fun _ ↦ []) True

/-- **The caller's facts at the transpose's head**: `transform`'s precondition, a plan that does not read the
lanes, the kit's stack within `transform`'s frame and stack, between two dispatches with some window, the read-only
bytes the dispatches read as at the entry and the message in memory. -/
def TpHd (kc : DispCtx) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (d : MachineData) : Prop :=
  Pre c ∧ c.plan.readsLanes = false ∧ kc.S + fsz ≤ c.S ∧ c.DoneAt [] σc lines d ∧ c.HeapAt σc lines d ∧
    (∃ f, c.WinAt f d.dmem) ∧ c.RoAt d.dmem ∧ c.MsgAt d.dmem

end Call

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d0 d : MachineData}

/-- **Across the transpose's dispatch, the base part**: the ghosts are kept. -/
theorem BaseAt.tp_hop (h : BaseAt c 291 g d0) (hdf : d.df = false) : BaseAt c 427 g d :=
  ⟨⟨hdf, h.b0.logd, h.b0.num⟩, fun _ ↦ h.g22 (by decide), fun _ ↦ h.g23 (by decide),
    fun h' ↦ absurd h' (by decide), fun _ ↦ h.g25 (by decide), fun _ ↦ h.g26 (by decide),
    fun _ ↦ h.g27 (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    fun _ _ ↦ h.rl (by decide) (by decide), fun h' ↦ absurd h' (by decide), fun h' ↦ absurd h' (by decide),
    SegAt.none (by decide), SrcF.none (by decide)⟩

end

section
variable [Host] {c : Call}

/-- The kit's context is `transform`'s call's. -/
theorem kitCtx_of {X : DispPool} (hX : X = c.tpX) {kc : DispCtx} (hrt : kc.rt = c.rt)
    (hx : kc.X.T = X.T ∧ kc.X.p = X.p ∧ kc.X.wp = X.wp ∧ kc.X.it = X.it ∧ kc.X.cell = X.cell ∧
      kc.X.tbs = X.tbs ∧ kc.X.off = X.off) : c.KitCtx kc := by
  subst hX
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨hrt, h1, h2, h3, h4, h5, h6, h7⟩

/-- **A dispatch's call's stack**, for a site of `640` frame bytes whose slots are below `120`: the kit's frame
`transform`'s from `16` below the body's RSP, its callees' stack within `transform`'s: its bytes are `transform`'s stack or its return address, which the dispatch does not
write. -/
theorem Call.kitStkK (h : Pre c) {K : DispSite} (hfsz : K.fsz = 640) (hslot : ∀ s ∈ K.slots, s.1 + s.2.1 ≤ 120)
    {kc : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hI : HeadInv K kc σc lines d0) (hkc : c.KitCtx kc) {bs : List Nat} (hd : c.DoneAt bs σc lines d0)
    (hbase : kc.base = rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64) (hS : kc.S + fsz ≤ c.S) :
    c.KitStk K kc d0 := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, hR, -, -, -, -, -, -, -, hSA, -⟩ := h.pre
  have hf := hI.fr
  have hD := hd.choose_spec.1
  have hR0 := hRt.1.1
  have hR8 := hRt.1.2.1
  have hS8 := hf.S8
  have hlo := hf.lo
  have hF : fsz = 624 := rfl
  rw [hF] at hS hbase
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := 624) (by omega64)
  have e2 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf c.m0) (n := c.S) hR0
  have hb : kc.base.toNat = (rspOf c.m0).toNat - 632 := by
    rw [hbase, ProverAsm.Commit.X64.toNat_sub_ofNat (by rw [e1]; omega64), e1]
    omega64
  have htop := hf.top
  rw [hfsz] at htop
  intro q hq
  have hlt : kc.lo.toNat + (kc.S - 8 + 640) ≤ 2 ^ 64 := stk_lt hlo htop
  replace hq := (ProverX64V3Clmul.Runtime.inRange_iff hlt).mp (show InRange kc.lo (kc.S - 8 + 640) q by rw [← hfsz]; exact hq)
  have hret : scratchRet c.m0 c.S q := by
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega64), e2]
    omega64
  by_cases hq2 : q.toNat < (rspOf c.m0).toNat
  · left
    unfold scratch
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega64), e2]
    omega64
  right
  refine ⟨hret, by rw [hfsz]; exact (ProverX64V3Clmul.Runtime.inRange_iff htop).mpr (by omega64),
    ?_⟩
  rintro (h1 | h1 | ⟨s, hs, h1⟩ | ⟨-, h1⟩ | h1)
  · -- `IN_TASK` is off the stack
    rw [hkc.2.2.2.2.1] at h1
    have mI : (c.itA, 1) ∈ (off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
        tableRegions transformTables ++ trInl c.sc) :=
      List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    have hI1 := (hR.1 _ mI).1
    exact not_both_of_apart hI1.2 hI1.1 (by unfold NoWrap; omega64) (by rw [h1]; unfold InRange; simp) hret
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega64)] at h1
    omega64
  · have hs' := hslot s hs
    have e3 : (kc.base + BitVec.ofNat 64 s.1).toNat = kc.base.toNat + s.1 := by
      have h1' : s.1 < 2 ^ 64 := Nat.lt_of_lt_of_le (show s.1 < kc.base.toNat + 640 by omega) htop
      have h2' : kc.base.toNat + s.1 < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (show kc.base.toNat + s.1 < kc.base.toNat + 640 by omega) htop
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2']
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e3]; exact le_trans (by omega) htop), e3] at h1
    omega64
  · obtain ⟨-, hT, hp, hwp, -⟩ := hkc
    rw [hT, hp, hwp] at h1
    exact (hSA.2.2.2 q (.inl (hD.2.2.2.1 q h1))).1 hret
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega64)] at h1
    omega64

/-- **The transpose's call's stack** (`Call.kitStkK`). -/
theorem Call.tp_kitStk (h : Pre c) {kc : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}
    (hI : HeadInv tpK kc σc lines d0) (hkc : c.KitCtx kc) {bs : List Nat} (hd : c.DoneAt bs σc lines d0)
    (hbase : kc.base = rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64) (hS : kc.S + fsz ≤ c.S) :
    c.KitStk tpK kc d0 :=
  c.kitStkK h rfl (by decide) hI hkc hd hbase hS

/-- `transform`'s pool has a thread. -/
theorem Pre.T_pos (h : Pre c) : 0 < c.T := by
  obtain ⟨_, _, _, _, _, h1⟩ := h.topo
  omega

/-- **The transpose's segment's end**: from the kit's end (`KitDone`) and the fact at `c291`, the fact at
`c427`. -/
theorem Call.tp_hout {k : Nat} {PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop}
    (g : Nat → BitVec 64) (st : MachineState) (d : MachineData)
    (h291 : At2 k c.m0 fsz c.Out (c.heap 291) c291 (fact c c.pm 291) g st)
    (hK : KitDone tpK k c.Out c.tpBf c.tpVal PreD g (g 8) c.rt c.tpX
      (fun kc σ l d1 ↦ c.TpHd kc σ l d1 ∧ d1 = st.data) d) : fact c c.pm 427 g d := by
  obtain ⟨⟨-, hb⟩, -, h17, h8, -⟩ := h291.p
  obtain ⟨kc, σc, lines, n, Sd, Sw, d0, σ', lines', hK, ⟨⟨h, hrl, hS, hd, hJH, ⟨f, hw⟩, hro, hm⟩, rfl⟩, hA⟩ := hK
  have hkc : c.KitCtx kc := kitCtx_of rfl hK.rtEq hK.xEq
  have hbase : kc.base = rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64 := by rw [hK.base, kbase, h17]
  have hStk := Call.tp_kitStk h hK.inv hkc hd hbase hS
  obtain ⟨hmid, hmsg⟩ := Call.tp_out h hrl c.tpCap hkc hd hJH hw hm hro hK.inv hA trivial hStk h.T_pos
  exact ⟨⟨by decide, hb.tp_hop hA.df⟩, h, h17, h8, ⟨f, hmid⟩, hmsg⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
