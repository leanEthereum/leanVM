module

public import Elf.X64.Sym.Cfg.RtPost
public import ProverAsm.Transcript.X64Tier.Grind.Entry
public import ProverX64V3Clmul.Mle.FillTab.Exec
public import ProverAsm.Runtime.DispatchRt
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Transcript.X64Tier.Grind.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind

/-!
# `grind`'s head: from the zero nonce's join to the first window

From `join0` the walk stores the zero nonce with `DS_POW_NONCE` at lane `4 p` of the copy (`p < 4`
scalars waiting), counts it, and copies the copy's lanes to the template at the frame's offset 424
(`tmpl_bytes`): the template is the lanes of the state with the zero nonce absorbed (`tmplOf`), and
the nonce's lane `4 p` (`posOf`). Then `__tls_get_addr` (`TlsGetAddrSpec`, through its PLT entry)
gives the thread's block, and the walk reaches the first window's head.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open NativeRustc NativeRustcX64.Hasher NativeProver.Transcript NativeRustcProverX64.Transcript
open NativeRustcProverX64.Transcript.Observe LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Commit.X64 (DispatchRt)
open ProverAsm.Commit.X64 (Apart.symm InRange.exists)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wJoin0 := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts join0.i join0.S
sym_walk wStore00 := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts 47 (store0S 0)
sym_walk wStore01 := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts 47 (store0S 1)
sym_walk wStore02 := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts 47 (store0S 2)
sym_walk wStore03 := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts 47 (store0S 3)
sym_walk wTls := run ProverX64V3Clmul.Transcript.ProverStateGrind.code (jumpTable ProverX64V3Clmul.Transcript.ProverStateGrind.code) cuts afterTls.i afterTls.S

@[expose] public section

/-! ## The template -/

/-- The grind's template: the lanes of the state with the zero nonce absorbed. -/
def tmplOf (s : Sponge) : KeccakState := duplexInput (nonced s)

/-- The nonce's lane in the template: `4 p`, `p` the scalars waiting before it. -/
def posOf (s : Sponge) : Nat := 4 * ((nonced s).pending.length - 1)

/-- Byte `i` of `src` written at `off` into `h`. -/
theorem getD_writeAt (h src : List UInt8) (off i : Nat) (hl : off + src.length ≤ h.length) :
    (writeAt h off src).getD i 0 =
      if off ≤ i ∧ i < off + src.length then src.getD (i - off) 0 else h.getD i 0 := by
  unfold writeAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append,
    List.length_take, List.getElem?_take, List.getElem?_drop]
  split_ifs <;> first
    | omega
    | rfl
    | (congr 2; omega)

theorem length_writeAt' (h src : List UInt8) (off : Nat) (hl : off + src.length ≤ h.length) :
    (writeAt h off src).length = h.length := by
  simp only [writeAt, List.length_append, List.length_take, List.length_drop]
  omega

theorem getD_append_mid (a b c : List UInt8) {j k : Nat} (hk : k = a.length + j) (hj : j < b.length) :
    (a ++ b ++ c).getD k 0 = b.getD j 0 := by
  subst hk
  simp only [List.getD_eq_getElem?_getD, List.append_assoc]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- **A byte of the template**: in the nonce's 32 bytes (lane `4 p` on), the zero scalar's and
the tag's; elsewhere the state's lanes' byte, `B` the state's bytes before the nonce. -/
theorem tmpl_byte {B : List UInt8} {s : Sponge} (hB : StateBytes B s) (hp : s.pending.length < 4)
    {j : Nat} (hj : j < 200) :
    (lanesBytes (tmplOf s)).getD j 0 =
      if 32 * s.pending.length ≤ j ∧ j < 32 * s.pending.length + 32 then
        ((0 : E).toBytes ++ wordBytes dsPowNonce.toUInt64).getD (j - 32 * s.pending.length) 0
      else B.getD (32 + j) 0 := by
  have hBl : B.length = 240 := length_stateBytes hB
  have hsrc : ((0 : E).toBytes ++ wordBytes dsPowNonce.toUInt64).length = 32 := by
    rw [List.length_append, length_toBytes, length_wordBytes]
  have h' := stateBytes_absorb hB (0 : E) dsPowNonce
  rw [absorbBytes_room _ _ (by omega)] at h'
  obtain ⟨-, spare, hsp, hEq⟩ := h'
  have hG := length_groundBytes (Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)).ground hsp
  have hL := length_lanesBytes (duplexInput (Id.run (absorb (m := Id) keccakF1600 s 0 dsPowNonce)))
  have hw1 := length_writeAt' B _ (32 + 32 * s.pending.length) (by rw [hsrc, hBl]; omega)
  have key := congrArg (fun l => l.getD (32 + j) 0) hEq
  rw [getD_writeAt _ _ _ _ (by rw [hw1, hBl, length_wordBytes]),
    ite_eq_right_iff.mpr (fun h => by rw [length_wordBytes] at h; omega), getD_writeAt _ _ _ _ (by rw [hsrc, hBl]; omega),
    hsrc] at key
  rw [getD_append_mid _ _ _ (by rw [hG]) (by rw [hL]; exact hj)] at key
  unfold tmplOf nonced
  rw [← key]
  by_cases hin : 32 * s.pending.length ≤ j ∧ j < 32 * s.pending.length + 32
  · rw [ite_eq_left_iff.mpr (fun h => absurd hin h), ite_eq_left_iff.mpr (fun h => by omega), show 32 + j - (32 + 32 * s.pending.length) =
      j - 32 * s.pending.length by omega]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hin), ite_eq_right_iff.mpr (fun h => by omega)]

/-- The walk's write at byte `j` of the template, the copy at the frame's offset 184 holding `p`
scalars: the zero scalar's limbs at lanes `4 p` to `4 p + 2`, the tag at `4 p + 3`, else the copy's
lane. -/
def tmplW (p j : Nat) : Option (Sym × Nat) :=
  if 4 * p ≤ j / 8 ∧ j / 8 < 4 * p + 3 then some (.lit 0, j % 8)
  else if j / 8 = 4 * p + 3 then some (.lit 4, j % 8)
  else some (.load 0 (216 + 8 * (j / 8)) 8, j % 8)

theorem zero_toBytes_getD {i : Nat} (hi : i < 24) (X : List UInt8) :
    ((0 : E).toBytes ++ X).getD i 0 = 0 := by
  have h : (0 : E).toBytes = List.replicate 24 0 := by decide
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_replicate_of_lt hi]
  rfl

theorem getD_append_right' (a b : List UInt8) {i : Nat} (hi : a.length ≤ i) :
    (a ++ b).getD i 0 = b.getD (i - a.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem zero_byte : ∀ t : Fin 8, Sym.byteOf (BitVec.ofNat 64 0) t = 0 := by decide

theorem tag_byte : ∀ t : Fin 8, Sym.byteOf (BitVec.ofNat 64 4) t = (wordBytes dsPowNonce.toUInt64).getD t 0 := by
  decide

/-- **The template the walk wrote**scalars waiting, and the walk's writes at the template's 200 bytes at 424 `tmplW`: the template is
`tmplOf s`'s lanes. -/
theorem tmpl_at [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {b0 : BitVec 64} (hb0 : env.regions[0]? = some (b0, 680)) {s : Sponge}
    (hfs : FsAt env.mem0 (b0 + BitVec.ofNat 64 184) s) {p : Nat} (hp : s.pending.length = p)
    (hp4 : p < 4) (hfw : ∀ j < 200, findWrite 0 (424 + j) S.mem = tmplW p j) :
    BytesAt d.dmem (b0 + BitVec.ofNat 64 424) (lanesBytes (tmplOf s)) := by
  obtain ⟨B, hB, hat⟩ := hfs
  have hBl : B.length = 240 := length_stateBytes hB
  have hbase : env.base 0 = b0 := Env.base_eq hb0
  intro j hj
  have hL := length_lanesBytes (tmplOf s)
  unfold lanesSize at hL
  rw [hL] at hj
  rw [addr_add, hm.mem 0 b0 680 hb0 (424 + j) (by omega), memByte, hfw j hj]
  have hv : (lanesBytes (tmplOf s))[j]'(by rw [hL]; exact hj) = (lanesBytes (tmplOf s)).getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
  rw [hv, tmpl_byte hB (by omega) hj, hp]
  have hk := Nat.div_add_mod j 8
  have ht := Nat.mod_lt j (by decide : 8 > 0)
  unfold tmplW
  by_cases h1 : 4 * p ≤ j / 8 ∧ j / 8 < 4 * p + 3
  · have h1' : 32 * p ≤ j ∧ j < 32 * p + 32 := by omega
    simp only [h1, h1', and_self, ↓reduceIte]
    rw [zero_toBytes_getD (by omega)]
    refine congrArg some ?_
    exact zero_byte ⟨j % 8, ht⟩
  · by_cases h2 : j / 8 = 4 * p + 3
    · have h1' : 32 * p ≤ j ∧ j < 32 * p + 32 := by omega
      simp only [h1, ↓reduceIte]
      simp only [h2, h1', and_self, ↓reduceIte]
      rw [getD_append_right' _ _ (by rw [length_toBytes]; unfold scalarSize; omega), length_toBytes,
        show j - 32 * p - scalarSize = j % 8 by unfold scalarSize; omega]
      refine congrArg some ?_
      exact tag_byte ⟨j % 8, ht⟩
    · have h1' : ¬(32 * p ≤ j ∧ j < 32 * p + 32) := by omega
      simp only [h1, h2, h1', ↓reduceIte]
      refine congrArg some ?_
      show Sym.byteOf (env.load 0 (216 + 8 * (j / 8)) 8) (j % 8) = _
      rw [byteOf_load ht (by decide), hbase, show 216 + 8 * (j / 8) + j % 8 = 184 + (32 + j) by omega,
        ← addr_add, hat (32 + j) (by omega), Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl

/-- With fewer than four scalars waiting, the zero nonce waits after them. -/
theorem nonced_length {s : Sponge} (h : s.pending.length < 4) :
    (nonced s).pending.length = s.pending.length + 1 := by
  have h4 : s.pending.length ≠ 4 := by omega
  simp [nonced, absorb, h4, rateScalars]

/-! ## The stack of the calls from the frame -/

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

omit [Kraken.Labels] he in
theorem n_S (c : Call) : 672 + c.S ≤ c.n := by
  show 672 + c.S ≤ grindStack c.S
  unfold grindStack
  have := Nat.le_max_right (max duplexStack ProverAsm.Statement.Keccak.firstNonceStack)
    (c.S + drainFrame)
  omega

/-- A callee's stack and return slot, RSP at the frame's base: the call's stack. -/
theorem callee_stk {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672) {q : BitVec 64}
    (h : scratchRet d c.S q) : InRange c.stk.1 c.stk.2 q := by
  have h1 := he.stack.1
  have hB := base_toNat he
  have hs := stk_toNat he
  have hn := n_S c
  unfold scratchRet at h
  rw [hd] at h
  have hb : (rspOf c.m0 - BitVec.ofNat 64 672 - BitVec.ofNat 64 c.S).toNat =
      (rspOf c.m0).toNat - 672 - c.S := by
    rw [BitVec.toNat_sub, hB, BitVec.toNat_ofNat]; omega
  have hst : c.stk.2 = c.n + 8 := rfl
  exact inRange_sub h (by rw [hb, hs]; omega) (by rw [hb, hs, hst]; omega)

/-- A callee's stack, RSP at the frame's base: the call's stack below the frame. -/
theorem callee_out {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672) {q : BitVec 64}
    (h : scratch d c.S q) : Out c q := by
  have h1 := he.stack.1
  have hB := base_toNat he
  have hs := stk_toNat he
  have hn := n_S c
  unfold scratch at h
  rw [hd] at h
  have hb : (rspOf c.m0 - BitVec.ofNat 64 672 - BitVec.ofNat 64 c.S).toNat =
      (rspOf c.m0).toNat - 672 - c.S := by
    rw [BitVec.toNat_sub, hB, BitVec.toNat_ofNat]; omega
  exact .inl (inRange_sub h (by rw [hb, hs]; omega) (by rw [hb, hs]; omega))

/-- A callee's stack, RSP at the frame's base, is below the frame. -/
theorem callee_frame {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672) {i : Nat}
    (hi : i < 680) : ¬scratch d c.S (rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 i) := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hB := base_toNat he
  have hn := n_S c
  intro h
  unfold scratch InRange at h
  have hb : (rspOf c.m0 - BitVec.ofNat 64 672 - BitVec.ofNat 64 c.S).toNat =
      (rspOf c.m0).toNat - 672 - c.S := by
    rw [BitVec.toNat_sub, hB, BitVec.toNat_ofNat]; omega
  have hq : (rspOf c.m0 - BitVec.ofNat 64 672 + BitVec.ofNat 64 i).toNat =
      (rspOf c.m0).toNat - 672 + i := by
    rw [toNat_add_ofNat _ _ (by omega), hB]
  rw [hd, BitVec.toNat_sub, hq, hb] at h
  omega

/-- A callee's stack, RSP at the frame's base, memory kept from the entry: `StackOk`. -/
theorem stackOk_at {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672)
    (hk : Kept c.m0.dmem d.dmem) : StackOk d c.S := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hB := base_toNat he
  have hst := stk_toNat he
  have hn := n_S c
  refine ⟨by rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
    by rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, fun i hi => hk _ ?_⟩
  have := he.stack.2.2 (c.n - 672 - c.S + i) (by omega)
  have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 672 - c.S + i) =
      rspOf d - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have hb : (rspOf c.m0 - BitVec.ofNat 64 672 - BitVec.ofNat 64 c.S).toNat =
        (rspOf c.m0).toNat - 672 - c.S := by
      rw [BitVec.toNat_sub, hB, BitVec.toNat_ofNat]; omega
    have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hst
    rw [hd, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', hb]
    omega
  rwa [e] at this

/-- A callee's stack, RSP at the frame's base, memory kept from the entry but for `c.R0`: `StackOk`. -/
theorem stackOk_at_rt {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672)
    (hk : KeptRel (rtRel c.R0) c.m0.dmem d.dmem) : StackOk d c.S := by
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hB := base_toNat he
  have hst := stk_toNat he
  have hn := n_S c
  refine ⟨by rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega,
    by rw [hd, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega, fun i hi => ?_⟩
  have := he.stack.2.2 (c.n - 672 - c.S + i) (by omega)
  have e : rspOf c.m0 - BitVec.ofNat 64 c.n + BitVec.ofNat 64 (c.n - 672 - c.S + i) =
      rspOf d - BitVec.ofNat 64 c.S + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    have hb : (rspOf c.m0 - BitVec.ofNat 64 672 - BitVec.ofNat 64 c.S).toNat =
        (rspOf c.m0).toNat - 672 - c.S := by
      rw [BitVec.toNat_sub, hB, BitVec.toNat_ofNat]; omega
    have hs' : (rspOf c.m0 - BitVec.ofNat 64 c.n).toNat = (rspOf c.m0).toNat - c.n := hst
    rw [hd, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hs', hb]
    omega
  rw [← e]
  exact stk_kept he hk (inRange_add c.stk.1 (n := c.stk.2) (show c.n - 672 - c.S + i < c.stk.2 by
    have hh : c.stk.2 = c.n + 8 := rfl
    omega))

/-- The runtime's precondition at a call whose RSP is the frame's base, memory as at the entry but
on the stack. -/
theorem rtPre_at {d : MachineData} (hd : rspOf d = rspOf c.m0 - BitVec.ofNat 64 672)
    (hk : Kept c.m0.dmem d.dmem) (hs : StackOnly c d) : RtPre c.rt c.S c.σ d := by
  have hn := n_S c
  have hown : ∀ q, scratch c.m0 c.n q → ¬c.σ.own q := fun q h =>
    he.scrRet q (InRange.mono h (by omega))
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬scratch c.m0 c.n (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi h => he.gotOff l hl i hi (InRange.mono h (by omega))
  have hrt := ProverX64V3Clmul.Runtime.RtAt.of_same (rt := c.rt) ⟨he.inv, he.liveApart, he.got⟩ hk hs
    hown hgot
  exact ⟨stackOk_at he hd hk, hrt.1, hrt.2.1, fun q h => he.scrRet q (callee_stk he hd h), hrt.2.2,
    fun l hl i hi h => he.gotOff l hl i hi (callee_stk he hd h)⟩

/-- Shared memory (`GrindShared`) is no byte of the stack and none of the runtime's. -/
theorem shared_off {q : BitVec 64} (h : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q) :
    ¬InRange c.stk.1 c.stk.2 q ∧ ¬c.σ.own q :=
  let ⟨hreg, hown⟩ := he.shared q h
  ⟨fun hs => hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..), hs⟩, hown⟩

/-- Nor is the closure's vtable or `IN_TASK`'s `tls_index` (`GrindRo`). -/
theorem ro_off {q : BitVec 64} (h : GrindRo q) : ¬InRange c.stk.1 c.stk.2 q ∧ ¬c.σ.own q :=
  let ⟨hreg, hown⟩ := he.ro q h
  ⟨fun hs => hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..), hs⟩, hown⟩

/-- A `SCRATCH` cell is no byte of the stack and none of the runtime's. -/
theorem cell_off {q : BitVec 64} {i : Nat} (hi : i < c.T)
    (h : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) :
    ¬InRange c.stk.1 c.stk.2 q ∧ ¬c.σ.own q :=
  ⟨fun hs => he.scratch q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩
      ⟨_, List.mem_cons_self .., hs⟩,
    ((he.ready.1.2.2.2.1 i hi).2.2.2.1 q h).1⟩

end

/-! ## `__tls_get_addr` -/

/-- At `afterTls`: the state as at the entry, the direction flag clear, the template at the frame's
offset 424 and the nonce's lane `4 p` (ghost 30), the thread's block (ghost 31), and the runtime and
the pool after a call that only read them. -/
def Pt [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ d.df = false ∧
    BytesAt d.dmem (g 17 + BitVec.ofNat 64 424) (lanesBytes (tmplOf c.sponge)) ∧
    (g 30).toNat = posOf c.sponge ∧ g 31 = c.tb ∧ OldAt c d ∧
    ∃ σ', DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] c.sc.lines c.m0 d

/-- The lane `4 p` the walk stores at the frame's offset 80. -/
abbrev σLane : List (Nat × Sym) :=
  [(30, .bin .add .W64 (.bin .mul .W64 (.load 0 416 8) (.lit 4)) (.lit 0))]

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **The call of `__tls_get_addr`** (through its PLT entry) from the head, after the zero nonce's
store (`p` scalars waiting) and the template's copy (`hfw`): `TlsGetAddrSpec` on the runtime at the
entry, RDI `IN_TASK`'s `tls_index`; then `afterTls`. -/
theorem tls_call (hT : TlsGetAddrSpec c.rt c.S c.tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH join0 (Pj0 c) g st) {p : Nat} (hp : (g 30).toNat = p)
    {S : SState} {st1 : MachineState} (hm : Match (join0.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (join0.envAt k g st.data) k st1 (.call "__tls_get_addr@PLT" 78))
    (hok : callOk2 σLane [(.rax, 31)] [] join0 afterTls 3 S [(0, 0, 672)] [] [] = true)
    (hlim : writesWithin S [(0, 0, 672)] = true)
    (hrdi : S.reg .rdi = some (.label inTaskTlsIndexLabel)) (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hfw : ∀ j < 200, findWrite 0 (424 + j) S.mem = tmplW p j) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k c.m0 672 (Out c) NoH afterTls (Pt c) g' st2 (rtRel c.R0))
      st1 := by
  obtain ⟨⟨hfs, hdf, hstk⟩, hp4, s, hcp, hsp, hns⟩ := hA.p
  rw [hp] at hp4 hsp
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hg18 : g 18 = addrOf topologyLabel :=
    (Env.base_eq (env := join0.envAt k g st.data) (r := 2) rfl).symm.trans
      (hA.m.labels topologyLabel 2 rfl)
  have hB := base_toNat he
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hb0 : (join0.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hs1 := hm.sameOutside_within hA.wf hlim
  have hlimB : ∀ {a : BitVec 64}, InLim (join0.envAt k g st.data) [(0, 0, 672)] a →
      InRange (rspOf c.m0 - BitVec.ofNat 64 672) 672 a := fun h => by
    have := inLim_single (env := join0.envAt k g st.data) (r := 0) (sz := 680) hb0
      (by rw [hg17]; unfold NoWrap; omega) h
    rwa [hg17] at this
  have hstk1 : StackOnly c st1.data := (hstk.trans hs1).mono fun a h => h.elim id fun h =>
    below_scratch he rfl (n_ge c) (le_refl _) (hlimB h)
  have hrsp1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [show rspOf st1.data = _ from (hm.regs .rsp (.ptr 0 0) hrsp).trans (eval_ptr (sz := 680) rfl 0),
      hg17]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs .rdi _ hrdi
  -- Bytes off the stack and not the runtime's, mapped at the entry, are as at the entry at the call.
  have off1 : ∀ q, ¬InRange c.stk.1 c.stk.2 q → st1.data.dmem.get? q = c.m0.dmem.get? q :=
    fun q hq => hstk1 q fun h => hq (InRange.mono h (Nat.le_add_right _ _))
  have hpre := rtPre_at he hrsp1 hk1 hstk1
  have htls1 : WordAt st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := he.tlsOff.of_agree fun i hi => off1 _
    fun h => (ro_off he (.inr (by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by
        rw [← BitVec.ofNat_add]]
      exact inRange_add _ (by omega : 8 + i < 16)))).1 h
  have hcnt : (join0.envAt k g st.data).load 0 416 8 = BitVec.ofNat 64 p := by
    rw [← hsp]
    exact load_count_at (r := 0) (o := 184) hcp
  have htm : BytesAt st1.data.dmem (g 17 + BitVec.ofNat 64 424) (lanesBytes (tmplOf c.sponge)) := by
    have := tmpl_at hm hb0 hcp hsp hp4 hfw
    rwa [tmplOf, hns] at this
  refine At2.call (B := afterTls) (H' := NoH) (P' := Pt c) (hA.toRel (rel := rtRel c.R0)) hm hpc
    (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt hT hplt c.σ)
    ⟨hpre, by rw [hrdi1]; exact fun i hi => hk1 _ (he.tlsMapped i hi), by rw [hrdi1]; exact he.tlsNw,
      hm.df.trans hdf⟩ rfl
    (σ := σLane) (res := [(.rax, 31)]) (resM := []) (p := 3) (lim := [(0, 0, 672)]) (clim := [])
    (cp := []) (Rc := fun a => c.σ.own a ∨ scratch st1.data c.S a ∨ Unm st1.data a) hok
    (fun st2 hq => ?_) |>.mono fun st2 h => ⟨_, h⟩
  obtain ⟨⟨σ', hrt, hkl, hrax, -⟩, hdf2⟩ := hq
  have hso := hrt.frame
  have hown' := hrt.owns
  have hk2 : KeptRel (rtRel c.σ.own) c.m0.dmem st2.data.dmem :=
    (Kept.toRel (rel := rtRel c.σ.own) hk1).trans_rt hrt.keep (fun _ h => h) fun _ h => .inl h
  have unm1 : ∀ {a : BitVec 64}, Unm st1.data a → Unm c.m0 a := fun {a} h => by
    unfold Unm at h ⊢
    cases e : c.m0.dmem.get? a with
    | none => rfl
    | some v =>
      have := hk1 a (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  -- What the call writes: the runtime's, its stack (below the frame), the unmapped.
  have keep2 : ∀ q, ¬c.σ.own q → ¬scratch st1.data c.S q → (st1.data.dmem.get? q).isSome →
      st2.data.dmem.get? q = st1.data.dmem.get? q := fun q ho hs hm1 => hso q fun h => by
    rcases h with h | h | h | h
    · exact ho h
    · exact hs h
    · exact h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm1
      exact absurd hm1 (by decide)
  have hg' : ∀ j, j ≠ 30 → j ≠ 31 →
      gC σLane [(.rax, 31)] [] (join0.envAt k g st.data) st2.data j = g j := fun j h30 h31 =>
    (gC_gok _ _ _ _ _ j (by simp [exOf, h31])).trans (by
      simp [sv, List.lookup, show (j == 30) = false from by simpa using h30]; rfl)
  -- The state's bytes: off the stack, none of the runtime's, mapped.
  have psOff : ∀ i < psSize, ¬InRange c.stk.1 c.stk.2 (c.ps + BitVec.ofNat 64 i) := fun i hi =>
    not_inRange_of_apart (Apart.symm he.stk_ps) he.ps_nw he.stk_nw hi
  have hps1 : FsAt st1.data.dmem c.ps c.sponge := FsAt.keep he.fs hstk1 fun i hi h =>
    psOff i (Nat.lt_of_lt_of_le hi (by decide)) (InRange.mono h (Nat.le_add_right _ _))
  have hps2 : FsAt st2.data.dmem c.ps c.sponge := FsAt.keep hps1 hso fun i hi h => by
    have hi' : i < psSize := Nat.lt_of_lt_of_le hi (by decide)
    rcases h with h | h | h | h
    · exact he.psNO i hi' h
    · exact psOff i hi' (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _)))
    · exact h
    · have := hk1 _ (he.psMap i hi')
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  refine ⟨⟨hso.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi h => ?_,
      hrt.keep.map_rt (f := fun R a => (c.σ.own a ∨ scratch st1.data c.S a ∨ Unm st1.data a) ∧ (R a ∨ Unm c.m0 a))
        fun a h => ⟨.inl h, .inl (Call.R0_of_own h)⟩, hrt.regs⟩,
    (fun cc hc => by cases hc), fresh2_none (by decide : afterTls.rs.length ≤ 3),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 31)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact h.elim
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · exact .inl (.inr (.inl h))
    · exact .inl (callee_out he hrsp1 h)
    · exact .inr (unm1 h)
  · -- The call's writes are apart from the frame, the state and `TOPOLOGY`.
    have hL : (join0.envAt k g st.data).regions = [(g 17, 680), (g 5, 288), (g 18, 20)] := rfl
    rw [hL] at hr
    match r, hr with
    | 0, hr =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg17] at h
      rcases h with h | h | h
      · exact he.scrRet _ (frame_in he (inRange_add _ hi)).1 h
      · exact callee_frame he hrsp1 hi h
      · have := hk1 _ (frame_mapped he i hi)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    | 1, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg5] at h
      rcases h with h | h | h
      · exact he.psNO i hi h
      · exact psOff i hi (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _)))
      · have := hk1 _ (he.psMap i hi)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    | 2, hr =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [hg18] at h
      have ht := topo he (inRange_add _ hi)
      rcases h with h | h | h
      · exact ht.2.1 h
      · exact ht.1 ⟨_, List.mem_append_left _ (List.mem_cons_self ..),
          callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _))⟩
      · have := hk1 _ (ProverX64V3Clmul.Runtime.TopologyAt.mapped he.ready.1.1 i hi)
        unfold Unm at h
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    | r + 3, hr => simp at hr
  · -- The facts at `afterTls`.
    refine ⟨?_, hdf2, ?_, ?_, ?_, fun q hq => ?_, σ', ?_⟩
    · rw [hg' 5 (by decide) (by decide), hg5]
      exact hps2
    · rw [hg' 17 (by decide) (by decide)]
      refine BytesAt.keep htm hso fun i hi h => ?_
      have hi' : 424 + i < 680 := by
        have := length_lanesBytes (tmplOf c.sponge); unfold lanesSize at this; omega
      rw [addr_add, hg17] at h
      rcases h with h | h | h | h
      · exact he.scrRet _ (frame_in he (inRange_add _ hi')).1 h
      · exact callee_frame he hrsp1 hi' h
      · exact h
      · have := hk1 _ (frame_mapped he _ hi')
        rw [Option.isNone_iff_eq_none] at h
        rw [h] at this
        exact absurd this (by decide)
    · show ((sv σLane 30).eval (join0.envAt k g st.data)).toNat = _
      simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some, Sym.eval, BinOp.apply,
        low_W64, ext_W64, hcnt]
      rw [posOf, ← hns, nonced_length (by omega), hsp]
      simp only [Nat.add_sub_cancel]
      rw [BitVec.add_zero, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · show reg st2.data .rax = c.tb
      rw [hrax, hrdi1, htls1.2]
      exact BitVec.add_zero _
    · obtain ⟨hs, -, -, ho, hmap⟩ := he.old_off hq
      rw [keep2 q ho (fun h => hs (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _))))
        (by rw [off1 q hs]; exact hmap), off1 q hs]
    · refine DispatchRt.of_agree hrt.rtAt he.ready hrt.threads hk2.off (fun q hq hq0 => ?_) hkl
        (fun q hq => ?_)
      · have hoff : ¬InRange c.stk.1 c.stk.2 q ∧ ¬c.σ.own q := by
          rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
          · exact shared_off he (.inl (.inl h))
          · exact shared_off he (.inl (.inr (.inl (InRange.mono h (by decide)))))
          · exact shared_off he (.inl (.inr (.inr (.inl (InRange.mono h (by decide))))))
          · exact shared_off he (.inl (.inr (.inr (.inr h))))
          · exact shared_off he (.inr (.inl h))
          · exact cell_off he hi h
        rw [keep2 q hoff.2 (fun h => hoff.1 (callee_stk he hrsp1 (InRange.mono h (Nat.le_add_right _ _))))
          (by rw [off1 q hoff.1]; exact hq0), off1 q hoff.1]
      · rcases hown' q hq with h | h | h
        · exact .inl h
        · exact .inr (by
            cases e : c.m0.dmem.get? q with
            | none => rfl
            | some v =>
              have := hk1 q (by rw [e]; rfl)
              rw [Option.isNone_iff_eq_none] at h
              rw [h] at this
              exact absurd this (by decide))
        · exact h.elim

/-- **From `join0`**: the lane's bound holds (`4 p < 22`), the zero nonce is stored at lane `4 p`,
counted, copied to the template; then `__tls_get_addr` (`tls_call`) and `afterTls`. -/
theorem join0_spec (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k)
    (hT : TlsGetAddrSpec c.rt c.S c.tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH join0 (Pj0 c) g st) {R : MachineState → Prop}
    (kT : ∀ g st, At2 k c.m0 672 (Out c) NoH afterTls (Pt c) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hc4 := hA.p.2.1
  have hsh := shl_two hc4
  refine At2.walk hp hA wJoin0 (by simp [AllOf, Stop.RetOk])
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- The lane's bound fails: unreachable.
    exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      shiftCount_lit .W64 2 (by decide)] at hc
    change (!((g 30 <<< 2).ult (BitVec.ofNat 64 22))) = true ∧ True at hc
    rw [hsh.1] at hc
    exact absurd hc.1 (by decide)
  · -- The store, at the literal lane index.
    have hS : wJoin0.S1 = stuck0 := by
      unfold stuck0
      rw [wJoin0]
      rfl
    have hrdi : st'.data.regs.get64 .rdi =
        (Sym.lit (4 * (g 30).toNat)).eval (join0.envAt k g st.data) := by
      rw [hm.regs .rdi (.bin .shl .W64 (.var 30) (.lit 2)) rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, shiftCount_lit .W64 2 (by decide)]
      exact hsh.2
    have hm' : Match (join0.envAt k g st.data) (store0S (g 30).toNat) st'.data := by
      rw [store0S, ← hS]
      exact hm.withReg hrdi
    generalize hc : (g 30).toNat = cc at hm' hc4
    obtain rfl | rfl | rfl | rfl : cc = 0 ∨ cc = 1 ∨ cc = 2 ∨ cc = 3 := by omega
    · exact walk_then hp wStore00 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (tls_call he hT hplt hA hc hm1 hpc1
          (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kT _ _ hA2, trivial⟩
    · exact walk_then hp wStore01 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (tls_call he hT hplt hA hc hm1 hpc1
          (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kT _ _ hA2, trivial⟩
    · exact walk_then hp wStore02 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (tls_call he hT hplt hA hc hm1 hpc1
          (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kT _ _ hA2, trivial⟩
    · exact walk_then hp wStore03 hA.wf (by simp [AllOf, Stop.RetOk]; rfl) hpc hm'
        ⟨fun st1 ⟨hm1, _, hpc1⟩ => Eventually.bind (tls_call he hT hplt hA hc hm1 hpc1
          (by decide +kernel) (by decide +kernel) rfl rfl (by decide +kernel))
          fun _ ⟨_, hA2⟩ => kT _ _ hA2, trivial⟩


end

/-! ## The first window's head -/

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

/-- **The thread's `IN_TASK` byte** is off the stack, none of the runtime's, and no outer memory. -/
theorem it_off : ¬InRange c.stk.1 c.stk.2 c.it ∧ ¬c.σ.own c.it ∧ ¬Out c c.it := by
  have hg : GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem c.it := by
    refine .inr (.inr ?_)
    show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
    rw [BitVec.sub_self]; decide
  obtain ⟨hreg, hown⟩ := he.shared _ hg
  have hstk : ¬InRange c.stk.1 c.stk.2 c.it := fun h =>
    hreg ⟨_, List.mem_append_left _ (List.mem_cons_self ..), h⟩
  refine ⟨hstk, hown, ?_⟩
  rintro (h | h | h | (⟨i, hi, hs⟩ | h | h) | ⟨b, hb, h⟩)
  · exact hstk (InRange.mono h (show c.n - 672 ≤ c.n + 8 by omega))
  · exact hown h
  · exact he.pool_it h.2
  · simp only [InScratch] at hs
    rcases hs with hs | hs
    · exact hreg ⟨_, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩), hs⟩
    · exact hreg ⟨_, List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
        List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩), hs⟩
  · exact hown h
  · have := he.inTask.1 0 (by decide)
    rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at this
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at this
    exact absurd this (by decide)
  · exact hreg ⟨b, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_cons_of_mem _ (by simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb))))),
      h⟩

/-- **A byte of the stack, the tables, the state or its blocks that is not the runtime's, after
calls that dispatch** and may hand back the blocks `f` (none of its): none of the runtime's, none
of the bytes `PoolReady` reads. -/
theorem rest_rt {q : BitVec 64} (hq : InRegions (c.stk :: c.rest) q) (hown : ¬c.σ.own q)
    {σ' : RtState} {f : List Region} {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    (hmap : (c.m0.dmem.get? q).isSome) (hf : ¬InRegions f q) :
    ¬σ'.own q ∧ ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q := by
  have off : ∀ {q : BitVec 64}, InRegions (c.stk :: c.rest) q →
      ¬GrindShared c.p c.wp c.T c.tb c.cell c.m0.dmem q := fun hq h => by
    obtain ⟨r, hr, hin⟩ := hq
    exact (he.shared _ h).1 ⟨r, List.mem_append_left _ hr, hin⟩
  refine ⟨fun ho => ?_, fun hr => ?_⟩
  · rcases disp_owns hrt ho with h | h | ⟨r, hr, h⟩
    · exact hown h
    · rw [Option.isNone_iff_eq_none] at h
      rw [h] at hmap
      exact absurd hmap (by decide)
    · rcases List.mem_append.mp hr with hr | hr
      · exact hf ⟨r, hr, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact he.scratch q ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩,
        h⟩ hq
  · rcases hr with (h | h | h | h | h) | ⟨i, hi, h⟩
    · exact (he.pool_off (.of_later hrt h)).1
        ⟨_, List.mem_append_left _ hq.choose_spec.1, hq.choose_spec.2⟩
    · exact off hq (.inl (.inr (.inl (InRange.mono h (by decide)))))
    · exact off hq (.inl (.inr (.inr (.inl (InRange.mono h (by decide))))))
    · exact off hq (.inl (.inr (.inr (.inr h))))
    · exact off hq (.inr (.inl h))
    · exact he.scratch q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self ..⟩, h⟩
        hq

/-- **A byte of the stack, after calls that dispatch** and may hand back some of the proof's old
block: none of the runtime's, none of the bytes `PoolReady` reads. -/
theorem stk_rt {q : BitVec 64} (hq : InRange c.stk.1 c.stk.2 q) {σ' : RtState} {f : List Region}
    {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    (hmap : (c.m0.dmem.get? q).isSome) (hf : ∀ b ∈ f, b ∈ c.old := by simp) :
    ¬σ'.own q ∧ ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem q :=
  rest_rt he ⟨_, List.mem_cons_self .., hq⟩ (he.scrRet q hq) hrt hmap
    fun ⟨r, hr, h⟩ => (he.old_off ⟨r, hf r hr, h⟩).1 hq

/-- **A byte of the state, after calls that dispatch** and may hand back some of the proof's old
block: none of the runtime's, none of the bytes `PoolReady` reads. -/
theorem ps_rt {i : Nat} (hi : i < psSize) {σ' : RtState} {f : List Region}
    {lines' : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc f lines' c.m0 d)
    (hf : ∀ b ∈ f, b ∈ c.old := by simp) :
    ¬σ'.own (c.ps + BitVec.ofNat 64 i) ∧
      ¬PoolReads c.p c.wp c.T c.cell c.sc.tbs c.sc.off d.dmem (c.ps + BitVec.ofNat 64 i) :=
  rest_rt he ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)),
    inRange_add _ hi⟩ (he.psNO i hi) hrt (he.psMap i hi)
    fun ⟨r, hr, h⟩ => (he.old_off ⟨r, hf r hr, h⟩).2.1 (inRange_add _ hi)

end

/-- **In window `n`**: the state as at the entry, the direction flag clear, the template at the
frame's offset 424 and the nonce's lane, `IN_TASK` region 3 (ghost 34), `1024 - n` windows left
(ghost 32), the window's first batch `512 n` (ghost 33), no batch before it hit, and the runtime
and the pool after calls that dispatch. -/
def Pl [Kraken.Labels] (c : Call) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FsAt d.dmem (g 5) c.sponge ∧ d.df = false ∧
    BytesAt d.dmem (g 17 + BitVec.ofNat 64 424) (lanesBytes (tmplOf c.sponge)) ∧
    (g 30).toNat = posOf c.sponge ∧ g 34 = c.it ∧ n < 1024 ∧ g 32 = BitVec.ofNat 64 (1024 - n) ∧ g 33 = BitVec.ofNat 64 (512 * n) ∧
    (∀ b < 512 * n,
      batchHits (tmplOf c.sponge) (posOf c.sponge) (grindMask Whir.queryGrindingBits) b = false) ∧
    OldAt c d ∧ ∃ σ' lines', DispatchRt c.rt c.σ σ' c.p c.wp c.cell c.T c.sc [] lines' c.m0 d

/-- **At the window head** (`win`), `n` windows searched: `Pl`, `IN_TASK` clear. -/
def Pw [Kraken.Labels] (c : Call) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pl c n g d ∧ WordAt d.dmem c.it 1 0

/-- The window loop's ghosts from `afterTls`: `1024` windows, the first batch `0`, `IN_TASK`. -/
abbrev σWin : List (Nat × Sym) :=
  [(32, .lit 1024), (33, .lit 0), (34, .bin .add .W64 (.var 31) (.label inTaskDtpoffLabel))]

section
variable [Host] {k : Nat} {c : Call} (he : Entry c)
include he

/-- **From `afterTls` to the first window's head**: `IN_TASK`'s address (the thread's block plus
`IN_TASK@DTPOFF`) stored at the frame's offset 64, `1024` windows from batch `0`. -/
theorem tls_win (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 672 (Out c) NoH afterTls (Pt c) g st (rtRel c.R0)) {R : MachineState → Prop}
    (kW : ∀ g st, At2 k c.m0 672 (Out c) NoH win (Pw c 0) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hfs, hdf, htm, hpos, h31, hold, σ', hrt⟩ := hA.p
  have hg17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 672 := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hB := base_toNat he
  have h1 := he.stack.1
  have h2 := he.stack.2.1
  have hb0 : (afterTls.envAt k g st.data).regions[0]? = some (g 17, 680) := rfl
  have hnw0 : NoWrap (g 17) 680 := by rw [hg17]; unfold NoWrap; omega
  have hfr0 : ∀ {q : BitVec 64}, InRange (g 17) 680 q → InRange c.stk.1 c.stk.2 q := fun h =>
    (frame_in he (hg17 ▸ h)).1
  have hito := it_off he
  have hg5 : g 5 = c.ps := hA.fixed.regs .rdi
  -- `IN_TASK` at `afterTls` is as at the entry: not the frame, not outer memory, mapped.
  have hit0 : st.data.dmem.get? c.it = c.m0.dmem.get? c.it := hA.frame _ fun h => by
    rcases h with h | h | h | h
    · exact hito.1 (hfr0 (InRange.mono (inLim_single (r := 0) (lo := 0) (hi := 672) hb0
        (by unfold NoWrap at hnw0 ⊢; omega) h) (by decide)))
    · exact h
    · exact hito.2.2 h
    · have := he.inTask.1 0 (by decide)
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at this
      unfold Unm at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at this
      exact absurd this (by decide)
  refine At2.walk hp hA wTls (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hsame := hm.sameOutside_within hA.wf (lim := [(0, 64, 72)]) (by decide +kernel)
  have hlim : ∀ {a : BitVec 64}, InLim (afterTls.envAt k g st.data) [(0, 64, 72)] a →
      InRange (g 17) 680 a := fun h => InRange.mono (inLim_single (r := 0) (lo := 64) (hi := 72) hb0
        (by unfold NoWrap at hnw0 ⊢; omega) h) (by decide)
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hg' : ∀ j, j ≠ 32 → j ≠ 33 → j ≠ 34 →
      gOf σWin (afterTls.envAt k g st.data) j = g j := fun j h32 h33 h34 => by
    simp [gOf, sv, List.lookup, show (j == 32) = false from by simpa using h32,
      show (j == 33) = false from by simpa using h33, show (j == 34) = false from by simpa using h34]
    rfl
  have h34 : gOf σWin (afterTls.envAt k g st.data) 34 = c.it := by
    show (Sym.bin .add .W64 (.var 31) (.label inTaskDtpoffLabel)).eval (afterTls.envAt k g st.data) = c.it
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (afterTls.envAt k g st.data).vars 31 = g 31 from rfl, h31]
    rfl
  have hitm : ∀ i < 1, (st'.data.dmem.get? (c.it + BitVec.ofNat 64 i)).isSome := fun i hi => by
    obtain rfl : i = 0 := by omega
    have h0 := he.inTask.1 0 (by decide)
    rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at h0 ⊢
    exact hk1 _ (Call.kept_at hA.kept (fun h => hito.2.2 (Call.R0_out h)) h0)
  have hfr : Fresh2 c.m0 st'.data (Out c) win (gOf σWin (afterTls.envAt k g st.data)) 3 := by
    intro r hr b n hb
    obtain rfl | ⟨r, rfl⟩ : r = 3 ∨ ∃ r', r = r' + 4 := by
      rcases Nat.lt_or_ge r 4 with h | h
      · exact .inl (by omega)
      · exact .inr ⟨r - 4, by omega⟩
    · have : (some (gOf σWin (afterTls.envAt k g st.data) 34, 1) : Option (BitVec 64 × Nat)) =
          some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [h34]
      have hitnw : NoWrap c.it 1 := by unfold NoWrap; have := c.it.isLt; omega
      have hnot : ∀ {b2 : BitVec 64} {n2 : Nat}, 0 < n2 → ¬InRange b2 n2 c.it → Apart c.it 1 b2 n2 :=
        fun hn2 h => apart_of_bytes (by decide) hn2 hitnw fun i hi => by
          obtain rfl : i = 0 := by omega
          rwa [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _]
      refine ⟨hitm, hitnw, fun r2 b2 n2 hne hb2 _ => ?_, fun _ i hi => ?_, fun h => by cases h⟩
      · have hL : (win.regions (gOf σWin (afterTls.envAt k g st.data))) =
            [(gOf σWin (afterTls.envAt k g st.data) 17, 680), (gOf σWin (afterTls.envAt k g st.data) 5, 288),
              (gOf σWin (afterTls.envAt k g st.data) 18, 20), (gOf σWin (afterTls.envAt k g st.data) 34, 1)] :=
          rfl
        rw [hL] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg' 17 (by decide) (by decide) (by decide)]
          exact hnot (by decide) fun h => hito.1 (hfr0 h)
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg' 5 (by decide) (by decide) (by decide), hg5]
          exact hnot (by decide) fun h => (he.shared _ (.inr (.inr (by
            show ((c.tb + addrOf inTaskDtpoffLabel) - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1
            rw [BitVec.sub_self]; decide)))).1
            ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_self ..))), h⟩
        | 2, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [hg' 18 (by decide) (by decide) (by decide),
            (Env.base_eq (env := afterTls.envAt k g st.data) (r := 2) rfl).symm.trans
              (hA.m.labels topologyLabel 2 rfl)]
          exact hnot (by decide) fun h => he.itReads (.inl (.inr (.inl h)))
        | 3, _ => exact absurd rfl hne
        | r2 + 4, hb2 => simp at hb2
      · obtain rfl : i = 0 := by omega
        rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _]
        exact hito.2.2
    · simp [win, rsW, rs0, Cut.regions] at hb
  refine kW _ _ (hA.next (B := win) hm hpc (σ := σWin) (p := 3) (lim := [(0, 64, 72)])
    (by decide +kernel) hfr (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
      (h.elim id False.elim))) ⟨⟨?_, hm.df.trans hdf, ?_, ?_, h34, by decide, rfl, rfl,
      fun b hb => absurd hb (by omega),
      fun q hq => (hsame q fun h => (he.old_off hq).1 (hfr0 (hlim h))).trans (hold q hq),
      σ', c.sc.lines, ?_⟩, ?_⟩)
  · rw [hg' 5 (by decide) (by decide) (by decide)]
    refine FsAt.keep hfs hsame fun i hj => ?_
    have := not_inLim hA.wf (r' := 1) (hi := 240) (lim := [(0, 64, 72)]) rfl (by decide)
      (by decide +kernel) (Nat.zero_le _) hj
    exact this
  · rw [hg' 17 (by decide) (by decide) (by decide)]
    refine BytesAt.keep htm hsame fun i hi => ?_
    have hl := length_lanesBytes (tmplOf c.sponge)
    unfold lanesSize at hl
    rw [addr_add]
    exact not_inLim hA.wf (r' := 0) (lo := 424) (hi := 624) (lim := [(0, 64, 72)]) rfl (by decide)
      (by decide +kernel) (by omega) (by omega)
  · rw [hg' 30 (by decide) (by decide) (by decide)]
    exact hpos
  · refine hrt.keep hk1 hsame (fun q h => stk_rt he (hfr0 (hlim h)) hrt ?_) fun l hl i hi h =>
      he.gotOff l hl i hi (hfr0 (hlim h))
    have h' := hlim h
    obtain ⟨j, hj, rfl⟩ := InRange.exists h'
    rw [hg17]
    exact frame_mapped he j hj
  · refine he.inTask.of_agree fun i hi => ?_
    obtain rfl : i = 0 := by omega
    rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _, ← hit0]
    exact hsame _ fun h => hito.1 (hfr0 (hlim h))


/-- **From the entry to the first window's head**: `entry_join`, `join0_spec`, `tls_win`. -/
theorem entry_win (hp : Placed ProverX64V3Clmul.Transcript.ProverStateGrind.code k) (hD : DuplexSpec)
    (hT : TlsGetAddrSpec c.rt c.S c.tb) (hplt : PltJmp "__tls_get_addr")
    {R : MachineState → Prop}
    (kW : ∀ g st, At2 k c.m0 672 (Out c) NoH win (Pw c 0) g st (rtRel c.R0) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨c.m0, Host.addrOf k⟩ :=
  entry_join he hp hD fun _ _ hA => join0_spec he hp hT hplt hA fun _ _ hA => tls_win he hp hA kW
end

end

end ProverAsm.Transcript.X64Tier.Grind
