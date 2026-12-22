module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Transcript.X64Tier.GrindClaimCmpxchg
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0
public import ProverAsm.Transcript.X64Tier.GrindClaimMem
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.GrindClaimCmpxchg
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirProverFiatShamirStateClosure0

/-!
# The grind closure of the x86v3clmul tier

**`grind_claim_correct`**: the ingested `Fn::call` of `parallel::find_first`'s closure inside
`FiatShamirState::grind` (`grindClaimSym`), placed, meets `GrindClaimSpec` given `FirstNonceSpec`,
on an entry where `ClaimFree` (`GrindClaimMem.lean`) holds too: the clause `GrindClaimPre` lacks
(the direction flag clear, and the stack, the return address included, apart from what the closure
reads).

The closure, by the cuts of
`Elf.X64.Sym.Cfg.At2`. Its frame (region 0, ghost 17 its base) is the 64 bytes below the entry's RSP
and the return address: the pushed RAX at 8, RBX at 16, R12 to R15 at 24 to 48, RBP at 56, the
return address at 64, and the call's return slot at 0. Below it is the outer memory, the stack of
`first_nonce`.

The ghosts: 18 the task `i`, 19 the end of the range (`max start stop`), 20 the window's context
`ctx`, 21 `best`, 22 the inner environment, 23 the window's first batch's address, 26 the lane's
address, 28 the bits' address, 29 `first_nonce`'s tag.

- `entry`: the frame and the environment at RDI (region 1, read-only); the walk reaches the loop's
  head (directive 16) with R15 and R13 the environment's two words;
- `head0`, `head1`, `head`: the loop's head, its regions found one level of pointers at a time
  (`best` and `ctx` from the environment, the inner environment and the window from `ctx`, the lane
  and the bits from the inner environment); the read-only regions may overlap;
- from `head` the walk returns (the range is done, or `best` is at or below the task) or calls
  `first_nonce` (`after`, directive 38);
- from `after` the walk goes back to `head` (no hit) or stops at the `lock cmpxchg` (directive 46),
  which `cmpxchgEq` steps (`casS`); from there the walk returns.

Until the `lock cmpxchg`, memory is the entry's but on the scratch stack (`Call.Mem`), so every word
the walks load is the entry's (`loads`); the facts at the head (`Loop`) carry the scan of the tasks
left, `findScan` from the task, equal to the scan of the whole range; `loop_spec` is by induction on
the tasks left.
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier ProverAsm.Statement.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript.FiatShamirProverFiatShamirStateClosure0 (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The frame's words: the pushed callee-saved registers and the return address. -/
def words : List Write :=
  [⟨0, 16, 8, .var 1⟩, ⟨0, 24, 8, .var 12⟩, ⟨0, 32, 8, .var 13⟩, ⟨0, 40, 8, .var 14⟩,
    ⟨0, 48, 8, .var 15⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 64, 8, .var 16⟩]

/-- The registers the loop keeps: RBX the end, R15 `best`, R13 `ctx`, RBP all ones, RSP. -/
def keep : List (Reg64 × Sym) :=
  [(.rbx, .var 19), (.r15, .var 21), (.r13, .var 20), (.rbp, .lit 18446744073709551615),
    (.rsp, .ptr 0 8)]

/-- The entry: the frame, the environment at RDI (16 bytes, read-only). -/
def entry : Cut2 := Cut2.entry 64 [(Reg64.rdi.idx, 16)] [] [] 0 [1]

/-- The head, first: the environment, `best` and `ctx`. -/
def head0 : Cut2 where
  i := 16
  rs := [(17, 72), (5, 16), (21, 8), (20, 16)]
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := [(.var 21, 2, 0), (.var 20, 3, 0)]
  ro := [1, 3]
  dirty := [(0, 0, 64)]

/-- The head, second: `best`, `ctx`, the inner environment and the window. -/
def head1 : Cut2 where
  i := 16
  rs := [(17, 72), (21, 8), (20, 16), (22, 24), (23, 8)]
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := [(.var 21, 1, 0), (.var 20, 2, 0)]
  ro := [2, 3, 4]
  dirty := [(0, 0, 64)]

/-- The regions of the loop. -/
def loopRs : List (Nat × Nat) := [(17, 72), (21, 8), (20, 16), (22, 24), (23, 8), (26, 8), (28, 1)]

/-- The loop's aliases: the registers and the pointers it loads. -/
def loopAl : List (Sym × Nat × Int) :=
  [(.var 21, 1, 0), (.var 20, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0), (.load 3 8 8, 5, 0),
    (.load 3 16 8, 6, 0)]

/-- **The loop's head** (directive 16): R14 the task (ghost 18). The walk's call returns to 38. -/
def head : Cut2 where
  i := 16
  rs := loopRs
  regs := (.r14, .var 18) :: keep
  words := words
  aliases := loopAl
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, 64)]
  ret := 38

/-- **After `first_nonce`** (directive 38): RAX its tag (ghost 29), R12 the task, R14 the next. -/
def after : Cut2 where
  i := 38
  rs := loopRs
  regs := (.rax, .var 29) :: (.r12, .var 18) :: (.r14, .bin .add .W64 (.var 18) (.lit 1)) :: keep
  words := words
  aliases := loopAl
  ro := [2, 3, 4, 5, 6]
  dirty := [(0, 0, 64)]

/-- The `lock cmpxchg` (directive 46): RCX into `best`, RAX its old word. -/
def casSrc : Reg .W64 := .low .rcx .W64

/-- Its address, `(%r15)`. -/
def casAddr : AddrExpr := { base := some (.reg .r15), idx := none, disp := .int64 0 }

theorem drop_cas : code.drop 46 =
    .instr (.regular .W64 .W64 (.lock (.cmpxchg casSrc) casAddr)) :: code.drop 47 := by
  decide +kernel

sym_walk wEntry := run code (jumpTable code) [16] entry.i entry.S
sym_walk wHead := run code (jumpTable code) [16] head.i head.S
sym_walk wAfter := run code (jumpTable code) [16, 46] after.i after.S

/-- The state after the `lock cmpxchg`. -/
def casS : SState := ((cmpxchgEq wAfter.S1 casSrc casAddr).getD (init []))

theorem cmpxchg_after : cmpxchgEq wAfter.S1 casSrc casAddr = some casS := by decide +kernel

sym_walk wCas := run code (jumpTable code) [42] 47 casS

end

@[expose] public section

variable [Host] {k : Nat} (c : Call)

/-! ## The facts at the cuts -/

/-- The outer memory: `first_nonce`'s stack, below the frame. -/
def Out (a : BitVec 64) : Prop := InRange c.stk firstNonceStack a

/-- No heap part. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The closure returned from the entry, as `GrindClaimSpec` says. -/
def Done (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    GrindClaimPost c.e c.tmpl c.pos c.bits c.w c.b c.start c.stop c.m0 st.data

/-- At every cut: memory as at the entry but on the scratch stack, DF clear, `best` and `ctx` in
ghosts 21 and 20, the end of the range in ghost 19. -/
structure Base (g : Nat → BitVec 64) (d : MachineData) : Prop where
  mem : c.Mem d
  df : d.df = false
  best : g 21 = c.e.best
  ctx : g 20 = c.e.ctx
  hi : (g 19).toNat = max c.start c.stop

/-- At the head: the task (ghost 18) in the range, and the scan from it `target`. -/
structure Loop (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base c g d where
  lo : c.start ≤ (g 18).toNat
  le : (g 18).toNat ≤ (g 19).toNat
  scan : findScan c.pred (List.range' (g 18).toNat ((g 19).toNat - (g 18).toNat)) c.b = c.target

/-- The inner environment and the window in ghosts 22 and 23. -/
def Ids1 (g : Nat → BitVec 64) : Prop := g 22 = c.e.inner ∧ g 23 = c.e.window

/-- And the lane and the bits in ghosts 26 and 28. -/
def Ids2 (g : Nat → BitVec 64) : Prop := Ids1 c g ∧ g 26 = c.e.lane ∧ g 28 = c.e.bits

/-- At `head1`. -/
def P1 (g : Nat → BitVec 64) (d : MachineData) : Prop := Loop c g d ∧ Ids1 c g

/-- At `head`. -/
def Ph (g : Nat → BitVec 64) (d : MachineData) : Prop := Loop c g d ∧ Ids2 c g

/-- At `after`: the task below the end and below `best`'s word, the scan from it `target`, the
tag 1 exactly when the task hits. -/
def Pa (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Base c g d ∧ Ids2 c g ∧ c.start ≤ (g 18).toNat ∧ (g 18).toNat < (g 19).toNat ∧
    (g 18).toNat < c.b ∧
    findScan c.pred (List.range' (g 18).toNat ((g 19).toNat - (g 18).toNat)) c.b = c.target ∧
    (g 29 = 1#64 ↔ c.pred (g 18).toNat = true)

/-! ## The return -/

theorem g17_toNat {g : Nat → BitVec 64} (hf : (rspOf c.m0 - BitVec.ofNat 64 64) = g 17) :
    (g 17).toNat + 64 = (rspOf c.m0).toNat ∧ (g 17).toNat = c.stk.toNat + firstNonceStack := by
  have h1 := c.stk_toNat
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  rw [← hf, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf c.m0).isLt
  constructor <;> omega

/-- The writes of a walk from a loop cut: in the frame's first 64 bytes, the scratch stack, or in
`best`. -/
theorem lim_sub {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 64 (Out c) NoH A P g st) (h0 : A.rs[0]? = some (17, 72))
    (h1 : A.rs[1]? = some (21, 8)) (hb : g 21 = c.e.best) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) [(0, 0, 64), (1, 0, 8)] a) :
    scratch c.m0 grindClaimStack a ∨ InRange c.e.best 8 a := by
  obtain ⟨q, hq, b', sz, hb', h1', h2'⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hnw := c.stk_nw
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  rcases hq with rfl | rfl
  · have : (A.toCut.regions g)[0]? = some (b', sz) := hb'
    rw [Cut.regions_get, h0] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have ⟨e1, e2⟩ := g17_toNat c hA.fixed.base_eq.symm
    refine .inl ?_
    unfold scratch InRange
    rw [BitVec.toNat_sub]
    simp only at h1' h2'
    show (2 ^ 64 - c.stk.toNat + a.toNat) % 2 ^ 64 < _
    omega
  · have : (A.toCut.regions g)[1]? = some (b', sz) := hb'
    rw [Cut.regions_get, h1] at this
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    have hbn := c.best_ok.2
    refine .inr ?_
    rw [← hb]
    unfold InRange
    unfold NoWrap at hbn
    rw [hb] at h1' h2' ⊢
    rw [BitVec.toNat_sub]
    simp only at h1' h2'
    omega

/-- **A `ret` leaf of a loop cut**: the contract's return, `best` holding `target`. -/
theorem exit_done {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} (hA : At2 k c.m0 64 (Out c) NoH A P g st)
    (hB : Base c g st.data) (h0 : A.rs[0]? = some (17, 72)) (h1 : A.rs[1]? = some (21, 8))
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk 64 A.toCut S (.var 16) [(0, 0, 64), (1, 0, 8)] = true)
    (hv : WordAt st'.data.dmem c.e.best 8 c.target) : Done c st' := by
  obtain ⟨hpc', hrsp, hsv, -⟩ := hA.exit hm hpc hok
  have hlim : writesWithin S [(0, 0, 64), (1, 0, 8)] = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have hso := hm.sameOutside_within hA.wf hlim
  refine ⟨hpc', hrsp, hv, (hB.mem.trans hso).mono fun a h => ?_, hsv⟩
  rcases h with h | h
  · exact .inr h
  · exact (lim_sub c hA h0 h1 hB.best h).elim .inr .inl

/-! ## The loads of the loop -/

omit [Host] in
theorem w0 {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) :
    WordAt d (a + BitVec.ofNat 64 0) n v := by
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] in
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The loop's environment over the regions `loopRs`. -/
abbrev loopEnv (g : Nat → BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine d (loopRs.map fun p => (g p.1, p.2)) g ret with roRegions := [2, 3, 4, 5, 6] }

/-- **The words the loop loads**: `best`'s `b`, the inner environment, the window's address, the
template's, the lane's, the bits', `w`, `pos` and `bits`. -/
theorem loads {g : Nat → BitVec 64} {d : MachineData} (hM : c.Mem d) (hb : g 21 = c.e.best)
    (hctx : g 20 = c.e.ctx) (hI : Ids2 c g) (ret : BitVec 64) :
    (loopEnv g d ret).load 1 0 8 = BitVec.ofNat 64 c.b ∧
    (loopEnv g d ret).load 2 0 8 = c.e.inner ∧ (loopEnv g d ret).load 2 8 8 = c.e.window ∧
    (loopEnv g d ret).load 3 0 8 = c.e.template ∧ (loopEnv g d ret).load 3 8 8 = c.e.lane ∧
    (loopEnv g d ret).load 3 16 8 = c.e.bits ∧ (loopEnv g d ret).load 4 0 8 = BitVec.ofNat 64 c.w ∧
    (loopEnv g d ret).load 5 0 8 = BitVec.ofNat 64 c.pos ∧
    (loopEnv g d ret).load 6 0 1 = BitVec.ofNat 64 c.bits := by
  obtain ⟨⟨h22, h23⟩, h26, h28⟩ := hI
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, -, e10, e11⟩ := c.envAt hM
  have hB := c.bestAt hM
  have b1 : (loopEnv g d ret).base 1 = c.e.best := hb
  have b2 : (loopEnv g d ret).base 2 = c.e.ctx := hctx
  have b3 : (loopEnv g d ret).base 3 = c.e.inner := h22
  have b4 : (loopEnv g d ret).base 4 = c.e.window := h23
  have b5 : (loopEnv g d ret).base 5 = c.e.lane := h26
  have b6 : (loopEnv g d ret).base 6 = c.e.bits := h28
  refine ⟨load8 (by rw [b1]; exact w0 hB), ?_, ?_, ?_, ?_, ?_, load8 (by rw [b4]; exact w0 e5),
    load8 (by rw [b5]; exact w0 e10), load1 (by rw [b6]; exact e11)⟩
  · rw [load8 (by rw [b2]; exact w0 e3), ofNat_toNat']
  · rw [load8 (by rw [b2]; exact e4), ofNat_toNat']
  · rw [load8 (by rw [b3]; exact w0 e6), ofNat_toNat']
  · rw [load8 (by rw [b3]; exact e7), ofNat_toNat']
  · rw [load8 (by rw [b3]; exact e8), ofNat_toNat']

/-! ## The loop's head -/

/-- The frame's first 64 bytes are scratch stack. -/
theorem lim0_sub {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 64 (Out c) NoH A P g st) (h0 : A.rs[0]? = some (17, 72))
    {a : BitVec 64} (h : InLim (A.envAt k g st.data) [(0, 0, 64)] a) :
    scratch c.m0 grindClaimStack a := by
  obtain ⟨q, hq, b', sz, hb', h1', h2'⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  have hnw := c.stk_nw
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  subst hq
  have : (A.toCut.regions g)[0]? = some (b', sz) := hb'
  rw [Cut.regions_get, h0] at this
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
  obtain ⟨rfl, rfl⟩ := this
  have ⟨e1, e2⟩ := g17_toNat c hA.fixed.base_eq.symm
  unfold scratch InRange
  rw [BitVec.toNat_sub]
  simp only at h1' h2'
  show (2 ^ 64 - c.stk.toNat + a.toNat) % 2 ^ 64 < _
  omega

/-- A leaf whose writes are in the frame's first 64 bytes keeps memory as at the entry but on the
scratch stack. -/
theorem mem_leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S : SState} (hA : At2 k c.m0 64 (Out c) NoH A P g st)
    (h0 : A.rs[0]? = some (17, 72)) (hM : c.Mem st.data)
    (hm : Match (A.envAt k g st.data) S st'.data) (hlim : writesWithin S [(0, 0, 64)] = true) :
    c.Mem st'.data :=
  (hM.trans (hm.sameOutside_within hA.wf hlim)).mono fun _ h => h.elim id (lim0_sub c hA h0)

omit [Host] in
theorem findScan_ge {p : Nat → Bool} {b i : Nat} (h : b ≤ i) (n : Nat) :
    findScan p (List.range' i n) b = b := by
  cases n with
  | zero => rfl
  | succ n => simp [List.range', findScan, h]

/-- **From the head**: the range is done, or `best` at or below the task, and the closure returns;
or it calls `first_nonce`, which `hcall` takes on. -/
theorem head_walk (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 64 (Out c) NoH head (Ph c) g st)
    (hcall : ∀ st1, Match (head.envAt k g st.data) wHead.S2 st1.data →
      (g 18).toNat < (g 19).toNat → (g 18).toNat < c.b →
      Stop.Ok (head.envAt k g st.data) k st1
        (.call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 38) →
      Eventually (step1 Host.exe) (Done c) st1) :
    Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hL, hI⟩ := hA.p
  have hld := loads c hL.mem hL.best hL.ctx hI (Host.addrOf (k + head.ret)).toBitVec
  have hb64 := wordAt_lt (c.bestAt hL.mem)
  have hl1 : (head.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 c.b := hld.1
  refine At2.walk hp hA wHead ⟨trivial, trivial, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · -- The range is done.
    intro st' ⟨hm, hc, hpc⟩
    have he : g 19 = g 18 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
      exact this
    have hM := mem_leaf c hA rfl hL.mem hm (by decide +kernel)
    refine .done _ (exit_done c hA hL.toBase rfl rfl hm hpc (by decide +kernel) ?_)
    have := hL.scan
    rw [he, Nat.sub_self] at this
    rw [← this]
    exact c.bestAt hM
  · -- `best` is at or below the task.
    intro st' ⟨hm, hc, hpc⟩
    have hge : c.b ≤ (g 18).toNat := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl1, BitVec.ult, Bool.not_eq_true',
        decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64] at this
      show c.b ≤ ((head.envAt k g st.data).vars 18).toNat
      omega
    have hM := mem_leaf c hA rfl hL.mem hm (by decide +kernel)
    refine .done _ (exit_done c hA hL.toBase rfl rfl hm hpc (by decide +kernel) ?_)
    rw [← hL.scan, findScan_ge hge]
    exact c.bestAt hM
  · intro st' ⟨hm, hc, hpc⟩
    have hlt : (g 18).toNat < c.b := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl1, BitVec.ult, Bool.not_eq_false',
        decide_eq_true_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64] at this
      exact this
    have hne : (g 18).toNat < (g 19).toNat := by
      have := hc.2.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at this
      have hle := hL.le
      have : (g 19).toNat ≠ (g 18).toNat := fun h => this (BitVec.eq_of_toNat_eq h)
      omega
    exact hcall st' hm hne hlt hpc

/-! ## The call of `first_nonce` -/

/-- The loop's aliases hold. -/
theorem alias_loop {g : Nat → BitVec 64} {d : MachineData} (hM : c.Mem d) (hb : g 21 = c.e.best)
    (hctx : g 20 = c.e.ctx) (hI : Ids2 c g) (ret : BitVec 64) :
    ∀ q ∈ loopAl, q.1.eval (loopEnv g d ret) =
      (loopEnv g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, l2, l3, -, l5, l6, -⟩ := loads c hM hb hctx hI ret
  obtain ⟨⟨h22, h23⟩, h26, h28⟩ := hI
  intro q hq
  simp only [loopAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  have z : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · show g 21 = g 21 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero]
  · show g 20 = g 20 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero]
  · show (loopEnv g d ret).load 2 0 8 = g 22 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero, l2, h22]
  · show (loopEnv g d ret).load 2 8 8 = g 23 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero, l3, h23]
  · show (loopEnv g d ret).load 3 8 8 = g 26 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero, l5, h26]
  · show (loopEnv g d ret).load 3 16 8 = g 28 + BitVec.ofInt 64 0
    rw [z, BitVec.add_zero, l6, h28]

omit [Host] in
/-- RDX at the call: the batch's first nonce. -/
theorem rdx_val (x : BitVec 64) (w : Nat) :
    BinOp.apply .shl .W64 (BinOp.apply .add .W64 x (BitVec.ofNat 64 w)) (BitVec.ofNat 64 6) =
      BitVec.ofNat 64 ((w + x.toNat) * 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, shiftCount_lit .W64 6 (by decide), ext, low, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  have := x.isLt
  omega

omit [Host] in
/-- RCX at the call: the batch's end. -/
theorem rcx_val (x : BitVec 64) (w : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 x (BitVec.ofNat 64 w)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 64) =
      BitVec.ofNat 64 ((w + x.toNat) * 64 + 64) := by
  rw [rdx_val]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem mask_lit : ∀ n : Fin 64,
    UInt64.ofBitVec (~~~((BitVec.ofNat 64 18446744073709551615) <<< n.val)) =
      (1 <<< n.val.toUInt64) - 1 := by
  decide

omit [Host] in
/-- R8 at the call: the mask. -/
theorem r8_val {bits : Nat} (h : bits < 64) :
    UInt64.ofBitVec (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 bits)))) = grindMask bits := by
  have hz : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 bits) = BitVec.ofNat 64 bits := by
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, ext, low, Width.bits]
    omega
  rw [hz]
  simp only [UnOp.apply, BinOp.apply, shiftCount_lit .W64 bits (by simpa [Width.bits] using h),
    low_W64, ext, BitVec.setWidth_eq]
  exact mask_lit ⟨bits, h⟩

theorem apart_fn {a : BitVec 64} {n : Nat} (h : Apart a n c.stk (grindClaimStack + 8)) :
    Apart a n c.stk (firstNonceStack + 8) := by
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  unfold Apart at *
  omega

/-- The task's batch, as `first_nonce` searches it, is `pred`'s. -/
theorem firstPassing_eq {d : MachineData} (hM : c.Mem d) (i : Nat) :
    firstPassing (lanesOf (NativeRustcX64.bytesOf d.dmem c.e.template 200)) (BitVec.ofNat 64 c.pos).toNat
        (UInt64.ofBitVec (BitVec.ofNat 64 ((c.w + i) * 64)))
        (UInt64.ofBitVec (BitVec.ofNat 64 ((c.w + i) * 64 + 64))) (grindMask c.bits) =
      firstPassing c.tmpl c.pos ((c.w + i) * 64).toUInt64 ((c.w + i) * 64 + 64).toUInt64
        (grindMask c.bits) := by
  have hB := (c.envAt hM).2.2.2.2.2.2.2.2.1
  have hl : (lanesBytes c.tmpl).length = 200 := by simp [lanesBytes, wordBytes]
  have hpos : c.pos < 25 := c.pre.2.2.2.2.2.2.1
  rw [← hl, NativeRustcX64.Hasher.bytesOf_of_bytesAt hB, lanesOf_lanesBytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  rfl

/-- **The call of `first_nonce`**: from the head's walk, the callee's contract reaches `after`,
the tag 1 exactly when the task hits. -/
theorem head_call (hFN : FirstNonceSpec) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 64 (Out c) NoH head (Ph c) g st) {st1 : MachineState}
    (hm : Match (head.envAt k g st.data) wHead.S2 st1.data) (hlt : (g 18).toNat < (g 19).toNat)
    (hltb : (g 18).toNat < c.b)
    (hpc : Stop.Ok (head.envAt k g st.data) k st1
      (.call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 38)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k c.m0 64 (Out c) NoH after (Pa c) g' st2 ∧
      g' 19 = g 19 ∧ g' 18 = g 18) st1 := by
  obtain ⟨hL, hI⟩ := hA.p
  obtain ⟨-, -, -, l4, -, -, l7, l8, l9⟩ :=
    loads c hL.mem hL.best hL.ctx hI (Host.addrOf (k + head.ret)).toBitVec
  have hM1 : c.Mem st1.data := mem_leaf c hA rfl hL.mem hm (by decide +kernel)
  have hk : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have ⟨e1, e2⟩ := g17_toNat c hA.fixed.base_eq.symm
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  have hnw := c.stk_nw
  have hrsp : rspOf st1.data = g 17 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show g 17 + BitVec.ofInt 64 (0 : Int) = _
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hso : stackOf st1.data firstNonceStack = c.stk := by
    unfold stackOf
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    show _ = c.stk.toNat
    omega
  have hrdi : reg st1.data .rdi = c.e.template := (hm.regs .rdi (.load 3 0 8) rfl).trans l4
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 c.pos := (hm.regs .rsi (.load 5 0 8) rfl).trans l8
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 ((c.w + (g 18).toNat) * 64) := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rfl, ← rdx_val (g 18) c.w, ← l7]
    rfl
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 ((c.w + (g 18).toNat) * 64 + 64) := by
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ rfl, ← rcx_val (g 18) c.w, ← l7]
    rfl
  have hr8 : UInt64.ofBitVec (reg st1.data .r8) = grindMask c.bits := by
    show UInt64.ofBitVec (st1.data.regs.get64 .r8) = _
    rw [hm.regs .r8 _ rfl, ← r8_val c.pre.2.2.2.2.2.2.2.1, ← l9]
    rfl
  have hE := c.envAt hM1
  have rt := c.reads_ok (r := (c.e.template, 200)) (by simp [GrindEnv.reads])
  have hpre : FirstNoncePre st1.data := by
    refine ⟨hm.df.trans hL.df, ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, ?_⟩, fun t ht => ?_, ?_, ?_⟩
    · rw [← stackOf, hso]
      exact fun i hi => hk _ (c.pre.2.2.1.2.2 i (by omega))
    · obtain ⟨hb, hmap, hnwt, hap⟩ := c.pre.2.2.2.1 t ht
      exact ⟨c.keepBytes hap hnwt hM1 hb, fun i hi => hk _ (hmap i hi), hnwt,
        hso ▸ apart_fn c hap⟩
    · rw [hrdi]
      have hl : (lanesBytes c.tmpl).length = 200 := by simp [lanesBytes, wordBytes]
      refine ⟨fun i hi => ?_, rt.2.1, hso ▸ apart_fn c rt.1⟩
      rw [hE.2.2.2.2.2.2.2.2.1 i (by omega)]
      rfl
    · rw [hrsi, BitVec.toNat_ofNat]
      have := c.pre.2.2.2.2.2.2.1
      omega
  refine Eventually.mono (At2.call hA hm hpc hFN hpre rfl (σ := []) (res := [(.rax, 29)])
    (resM := []) (p := 7) (lim := [(0, 0, 8)]) (clim := []) (cp := []) (Rc := Out c)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, rfl, rfl⟩
  intro st2 ⟨htag, ⟨hso2, hsv⟩, hdf⟩
  have hg' : ∀ j, j ≠ 29 →
      gC [] [(.rax, 29)] [] (head.envAt k g st.data) st2.data j = g j := fun j hj =>
    (gC_gok [] [(.rax, 29)] [] _ _ j (by simp [exOf]; omega)).trans rfl
  have h29 : gC [] [(.rax, 29)] [] (head.envAt k g st.data) st2.data 29 = reg st2.data .rax := by
    simp [gC]
  have hout : ∀ a, (False ∨ InRange (stackOf st1.data firstNonceStack) firstNonceStack a) →
      Out c a := fun a h => by
    rcases h with h | h
    · exact h.elim
    · rw [hso] at h; exact h
  have hM2 : c.Mem st2.data := (hM1.trans hso2).mono fun a h => by
    rcases h with h | h
    · exact h
    · have := hout a h
      unfold Out InRange at this
      unfold scratch InRange
      show (a - c.stk).toNat < grindClaimStack
      omega
  have hI' : Ids2 c (gC [] [(.rax, 29)] [] (head.envAt k g st.data) st2.data) := by
    obtain ⟨⟨h22, h23⟩, h26, h28⟩ := hI
    exact ⟨⟨(hg' 22 (by decide)).trans h22, (hg' 23 (by decide)).trans h23⟩,
      (hg' 26 (by decide)).trans h26, (hg' 28 (by decide)).trans h28⟩
  have hb' := (hg' 21 (by decide)).trans hL.best
  have hc' := (hg' 20 (by decide)).trans hL.ctx
  rw [hrdi, hrsi, hrdx, hrcx, show (⟨reg st1.data .r8⟩ : UInt64) = grindMask c.bits from hr8,
    firstPassing_eq c hM1] at htag
  have htag' : reg st2.data .rax = 1#64 ↔ c.pred (g 18).toNat = true := by
    show _ ↔ (firstPassing c.tmpl c.pos ((c.w + (g 18).toNat) * 64).toUInt64
      ((c.w + (g 18).toNat) * 64 + 64).toUInt64 (grindMask c.bits)).isSome = true
    revert htag
    cases firstPassing c.tmpl c.pos ((c.w + (g 18).toNat) * 64).toUInt64
      ((c.w + (g 18).toNat) * 64 + 64).toUInt64 (grindMask c.bits) with
    | none => intro h; simp [h]
    | some x => intro h; simp [h.1]
  refine ⟨⟨hso2.mono fun a h => .inr (.inl (hout a h)), fun a h => .inl h,
    fun r b n hr i hi h => hA.outer r b n hr (List.not_mem_nil) i hi h, hsv.2, hsv.1⟩,
    (fun q hq => by cases hq), fresh2_none (by decide : after.rs.length ≤ 7),
    (fun q hq => by
      have := alias_loop c hM2 hb' hc' hI' (Host.addrOf (k + after.ret)).toBitVec q hq
      exact this),
    (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [(.rax, 29)] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ?_⟩
  refine ⟨⟨hM2, hdf, hb', hc', by rw [hg' 19 (by decide)]; exact hL.hi⟩, hI', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg' 18 (by decide)]; exact hL.lo
  · rw [hg' 18 (by decide), hg' 19 (by decide)]; exact hlt
  · rw [hg' 18 (by decide)]; exact hltb
  · rw [hg' 18 (by decide), hg' 19 (by decide)]; exact hL.scan
  · rw [hg' 18 (by decide), h29]; exact htag'

/-! ## After the call -/

/-- The ghosts at the head after a miss: the next task. -/
def σNext : List (Nat × Sym) := [(18, .bin .add .W64 (.var 18) (.lit 1))]

/-- **After `first_nonce`**: no hit, the head with the next task (`IH`); a hit, `best` takes the
task by the `lock cmpxchg` and the closure returns. -/
theorem after_spec (hp : Placed code k) {n : Nat}
    (IH : ∀ g st, (g 19).toNat - (g 18).toNat < n → At2 k c.m0 64 (Out c) NoH head (Ph c) g st →
      Eventually (step1 Host.exe) (Done c) st)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 64 (Out c) NoH after (Pa c) g st)
    (hn : (g 19).toNat - (g 18).toNat = n) : Eventually (step1 Host.exe) (Done c) st := by
  obtain ⟨hB, hI, hlo, hlt, hltb, hscan, htag⟩ := hA.p
  have hb64 := wordAt_lt (c.bestAt hB.mem)
  refine At2.walk hp hA wAfter ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · -- No hit: the next task.
    intro st' ⟨hm, hc, hpc⟩
    have hmiss : c.pred (g 18).toNat = false := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne,
        ne_eq] at this
      cases h : c.pred (g 18).toNat
      · rfl
      · exact absurd (htag.mpr h) this
    have hM := mem_leaf c hA rfl hB.mem hm (by decide +kernel)
    have hg' : ∀ j, j ≠ 18 → gOf σNext (after.envAt k g st.data) j = g j := fun j hj => by
      have hb : (j == 18) = false := by simpa using hj
      have : sv σNext j = .var j := by
        simp [sv, σNext, List.lookup, hb]
      show (sv σNext j).eval _ = _
      rw [this]
      rfl
    have h18 : (gOf σNext (after.envAt k g st.data) 18).toNat = (g 18).toNat + 1 := by
      show (BinOp.apply .add .W64 (g 18) (BitVec.ofNat 64 1)).toNat = _
      simp only [BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      have := (g 19).isLt
      omega
    have hI' : Ids2 c (gOf σNext (after.envAt k g st.data)) := by
      obtain ⟨⟨h22, h23⟩, h26, h28⟩ := hI
      exact ⟨⟨(hg' 22 (by decide)).trans h22, (hg' 23 (by decide)).trans h23⟩,
        (hg' 26 (by decide)).trans h26, (hg' 28 (by decide)).trans h28⟩
    have hb' := (hg' 21 (by decide)).trans hB.best
    have hc' := (hg' 20 (by decide)).trans hB.ctx
    have h19 := hg' 19 (by decide)
    have hA' := hA.next (B := head) hm hpc (σ := σNext) (p := 7) (lim := [(0, 0, 64)])
      (by decide +kernel) (fresh2_none (by decide : head.rs.length ≤ 7))
      (fun q hq => by
        have := alias_loop c hM hb' hc' hI' (Host.addrOf (k + head.ret)).toBitVec q hq
        exact this)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
        (h.elim id False.elim)))
      (H' := NoH) (P' := Ph c) ⟨⟨⟨hM, hm.df.trans hB.df, hb', hc', by rw [h19]; exact hB.hi⟩,
        by rw [h18]; omega, by rw [h18, h19]; omega, ?_⟩, hI'⟩
    · exact IH _ _ (by rw [h18, h19]; omega) hA'
    · rw [h18, h19, ← hscan]
      obtain ⟨j, hj⟩ : ∃ j, (g 19).toNat - (g 18).toNat = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
        (by omega)).symm⟩
      rw [hj, show (g 19).toNat - ((g 18).toNat + 1) = j by omega, List.range'_succ]
      simp [findScan, hmiss, show ¬c.b ≤ (g 18).toNat by omega]
  · -- A hit: `best` takes the task.
    intro st' ⟨hm, hc, hpc⟩
    have hhit : c.pred (g 18).toNat = true := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at this
      exact htag.mp this
    obtain ⟨d', pc'⟩ := st'
    simp only [Stop.Ok] at hpc
    subst hpc
    refine Eventually.bind (cmpxchgEq_step hp drop_cas hA.wf hm cmpxchg_after)
      fun st'' ⟨hm'', hpc''⟩ => ?_
    refine walk_then hp wCas hA.wf ⟨trivial, trivial⟩ hpc'' hm''
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
    refine .done _ (exit_done c hA hB rfl rfl hm3 hpc3 (by decide +kernel) ?_)
    have htarget : c.target = (g 18).toNat := by
      rw [← hscan]
      obtain ⟨j, hj⟩ : ∃ j, (g 19).toNat - (g 18).toNat = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
        (by omega)).symm⟩
      rw [hj, List.range'_succ]
      simp [findScan, hhit, show ¬c.b ≤ (g 18).toNat by omega]
      omega
    rw [htarget, ← hB.best]
    refine wordAt_of_bytes fun i hi => ?_
    rw [hm3.mem 1 (g 21) 8 rfl i hi]
    have hl1 : (after.envAt k g st.data).load 1 0 8 = BitVec.ofNat 64 c.b :=
      (loads c hB.mem hB.best hB.ctx hI _).1
    have hv : (Sym.ite (.or (.cmp .ult .W64 (.load 1 0 8) (.var 18)) (.cmp .eq .W64 (.load 1 0 8)
        (.var 18))) (.load 1 0 8) (.var 18)).eval (after.envAt k g st.data) = g 18 := by
      simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hl1, BitVec.ult]
      have h2 : BitVec.ofNat 64 c.b ≠ g 18 := fun h => by
        rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64] at hltb; omega
      rw [show (decide ((BitVec.ofNat 64 c.b).toNat < ((after.envAt k g st.data).vars 18).toNat) ||
          (BitVec.ofNat 64 c.b == (after.envAt k g st.data).vars 18)) = false from ?_]
      · rfl
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      refine ⟨?_, h2⟩
      change ¬(BitVec.ofNat 64 c.b).toNat < (g 18).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb64]
      omega
    have hS : wCas.S0.mem = [⟨1, 0, 8, .ite (.or (.cmp .ult .W64 (.load 1 0 8) (.var 18))
        (.cmp .eq .W64 (.load 1 0 8) (.var 18))) (.load 1 0 8) (.var 18)⟩] := by decide +kernel
    simp only [memByte, hS, findWrite]
    simp only [Nat.sub_zero]
    simp [show i < 8 from hi]
    rw [hv]

/-! ## The loop -/

/-- **The loop**: from the head, the closure returns as `GrindClaimSpec` says, by induction on the
tasks left. -/
theorem loop_spec (hp : Placed code k) (hFN : FirstNonceSpec) : ∀ n (g : Nat → BitVec 64)
    (st : MachineState), (g 19).toNat - (g 18).toNat = n →
    At2 k c.m0 64 (Out c) NoH head (Ph c) g st → Eventually (step1 Host.exe) (Done c) st := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro g st hn hA
    refine head_walk c hp hA fun st1 hm hlt hltb hpc => ?_
    refine Eventually.bind (head_call c hFN hA hm hlt hltb hpc) fun st2 ⟨g', hA', h19, h18⟩ => ?_
    exact after_spec c hp (n := n) (fun g2 st2 hlt2 hA2 => IH _ hlt2 g2 st2 rfl hA2) hA'
      (by rw [h19, h18, hn])

/-! ## The regions -/

omit [Host] in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- A region the cuts hold: apart from the stack, not wrapping, data memory at the entry. -/
structure RegOk (a : BitVec 64) (n : Nat) : Prop where
  ap : Apart a n c.stk (grindClaimStack + 8)
  nw : NoWrap a n
  mp : Mapped c.m0.dmem a n

omit [Host] in
theorem mapped_two {d : DataMem} {a : BitVec 64} {o n : Nat} (h1 : Mapped d a o)
    (h2 : Mapped d (a + BitVec.ofNat 64 o) n) : Mapped d a (o + n) := fun i hi => by
  by_cases h : i < o
  · exact h1 i h
  · have := h2 (i - o) (by omega)
    rwa [addr_add, Nat.add_sub_cancel' (by omega)] at this

theorem regOk_read {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ c.e.reads c.data)
    (hm : Mapped c.m0.dmem a n) : RegOk c a n :=
  ⟨(c.reads_ok hr).1, (c.reads_ok hr).2.1, hm⟩

theorem regOk_best : RegOk c c.e.best 8 :=
  ⟨c.best_ok.1, c.best_ok.2, c.pre.2.2.2.2.2.1.1⟩

theorem regOk_data : RegOk c c.data 16 := by
  obtain ⟨h1, h2, -⟩ := c.pre.2.2.2.2.1
  exact regOk_read c (by simp [GrindEnv.reads]) (mapped_two (o := 8) h1.1 h2.1)

theorem regOk_ctx : RegOk c c.e.ctx 16 := by
  obtain ⟨-, -, h3, h4, -⟩ := c.pre.2.2.2.2.1
  exact regOk_read c (by simp [GrindEnv.reads]) (mapped_two (o := 8) h3.1 h4.1)

theorem regOk_inner : RegOk c c.e.inner 24 := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, -⟩ := c.pre.2.2.2.2.1
  exact regOk_read c (by simp [GrindEnv.reads])
    (mapped_two (o := 16) (mapped_two (o := 8) h6.1 h7.1) h8.1)

theorem regOk_window : RegOk c c.e.window 8 :=
  regOk_read c (by simp [GrindEnv.reads]) c.pre.2.2.2.2.1.2.2.2.2.1.1

theorem regOk_lane : RegOk c c.e.lane 8 :=
  regOk_read c (by simp [GrindEnv.reads]) c.pre.2.2.2.2.1.2.2.2.2.2.2.2.2.2.1.1

theorem regOk_bits : RegOk c c.e.bits 1 :=
  regOk_read c (by simp [GrindEnv.reads]) c.pre.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2.1

/-- A region the cuts hold is apart from the frame. -/
theorem RegOk.frame {a : BitVec 64} {n : Nat} (h : RegOk c a n) {g : Nat → BitVec 64}
    (hf : rspOf c.m0 - BitVec.ofNat 64 64 = g 17) : Apart a n (g 17) 72 := by
  have ⟨e1, e2⟩ := g17_toNat c hf
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  have := h.ap
  unfold Apart at *
  omega

/-- A region the cuts hold is not outer memory. -/
theorem RegOk.out {a : BitVec 64} {n : Nat} (h : RegOk c a n) : ∀ i < n,
    ¬Out c (a + BitVec.ofNat 64 i) := fun i hi ho => by
  refine c.notScr h.ap h.nw hi ?_
  unfold Out InRange at ho
  unfold scratch InRange
  show (_ - c.stk).toNat < grindClaimStack
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  omega

/-- A read region is apart from `best`. -/
theorem best_apart {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ c.e.reads c.data) :
    Apart c.e.best 8 a n := (c.reads_ok hr).2.2

/-- New regions of a cut, from regions the cuts hold. -/
theorem fresh_of {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {d : MachineData}
    (hk : Kept c.m0.dmem d.dmem) (hborn : B.born = [])
    (h : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → RegOk c b n ∧
      ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
        Apart b n b2 n2) :
    Fresh2 c.m0 d (Out c) B g' p := fun r hr b n hb => by
  obtain ⟨hok, hap⟩ := h r hr b n hb
  exact ⟨fun i hi => hk _ (hok.mp i hi), hok.nw, hap, fun _ => RegOk.out c hok,
    fun h => by simp [hborn] at h⟩

/-! ## The entry -/

/-- The ghosts at `head0`: the task `start`, the end `max start stop`, `ctx` and `best`. -/
def σ0 : List (Nat × Sym) :=
  [(18, .var 4), (19, .ite (.or (.cmp .ult .W64 (.var 3) (.var 4)) (.cmp .eq .W64 (.var 3) (.var 4)))
    (.var 4) (.var 3)), (20, .load 1 8 8), (21, .load 1 0 8)]

/-- The ghosts at `head1`: the inner environment and the window, from `ctx` (region 3). -/
def σ1 : List (Nat × Sym) := [(22, .load 3 0 8), (23, .load 3 8 8)]

/-- The ghosts at `head`: the lane and the bits, from the inner environment (region 3). -/
def σ2 : List (Nat × Sym) := [(26, .load 3 8 8), (28, .load 3 16 8)]

theorem frame_ok {g : Nat → BitVec 64} (hf : rspOf c.m0 - BitVec.ofNat 64 64 = g 17) :
    Mapped c.m0.dmem (g 17) 72 ∧ NoWrap (g 17) 72 ∧ ∀ i < 72, ¬Out c (g 17 + BitVec.ofNat 64 i) := by
  have ⟨e1, e2⟩ := g17_toNat c hf
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  have hnw := c.stk_nw
  have hs : g 17 = c.stk + BitVec.ofNat 64 firstNonceStack := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun i hi ho => ?_⟩
  · have := c.pre.2.2.1.2.2 (firstNonceStack + i) (by omega)
    rwa [hs, addr_add]
  · unfold Out InRange at ho
    rw [hs, addr_add, BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega)] at ho
    omega

/-- A new read-only region `r` of a cut whose read-write regions are the frame (0) and `best` (1). -/
theorem fresh_ro {B : Cut2} {g' : Nat → BitVec 64} {r : Nat} {a : BitVec 64} {n : Nat}
    (hok : RegOk c a n) (hr : r ∈ B.ro)
    (hro : ∀ j b n, j ∉ B.ro → (B.regions g')[j]? = some (b, n) → j = 0 ∨ j = 1)
    (h0 : (B.regions g')[0]? = some (g' 17, 72)) (h1 : (B.regions g')[1]? = some (c.e.best, 8))
    (hf : rspOf c.m0 - BitVec.ofNat 64 64 = g' 17) (hb : Apart c.e.best 8 a n) :
    RegOk c a n ∧ ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) →
      (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart a n b2 n2 := by
  refine ⟨hok, fun r2 b2 n2 _ hb2 hro2 => ?_⟩
  rcases hro2 with h | h
  · exact absurd hr h
  rcases hro r2 b2 n2 h hb2 with rfl | rfl
  · rw [h0] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact RegOk.frame c hok hf
  · rw [h1] at hb2
    simp only [Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    exact apart_symm hb

theorem alias_var {env : Env} {j r : Nat} (h : env.vars j = env.base r) :
    Sym.eval env (.var j) = env.base r + BitVec.ofInt 64 0 := by
  rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  exact h

theorem loop_of {g g' : Nat → BitVec 64} {d : MachineData} (hL : Loop c g d) (h18 : g' 18 = g 18)
    (h19 : g' 19 = g 19) (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) : Loop c g' d := by
  obtain ⟨⟨hm, hdf, hb, hc, hi⟩, hlo, hle, hs⟩ := hL
  exact ⟨⟨hm, hdf, h21 ▸ hb, h20 ▸ hc, h19 ▸ hi⟩, h18 ▸ hlo, h18 ▸ h19 ▸ hle, h18 ▸ h19 ▸ hs⟩

/-- **From `head0`** to the loop's head, its regions found from `ctx` and the inner environment. -/
theorem head_of_head0 (hp : Placed code k) (hFN : FirstNonceSpec) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 64 (Out c) NoH head0 (Loop c) g st) :
    Eventually (step1 Host.exe) (Done c) st := by
  have hL := hA.p
  obtain ⟨-, -, e3, e4, -, e6, e7, e8, -⟩ := c.envAt hL.mem
  have hf : rspOf c.m0 - BitVec.ofNat 64 64 = g 17 := hA.fixed.base_eq.symm
  have hb3 : (head0.envAt k g st.data).base 3 = c.e.ctx := hL.ctx
  have v22 : gOf σ1 (head0.envAt k g st.data) 22 = c.e.inner := by
    show (head0.envAt k g st.data).load 3 0 8 = _
    rw [load8 (by rw [hb3]; exact w0 e3), ofNat_toNat']
  have v23 : gOf σ1 (head0.envAt k g st.data) 23 = c.e.window := by
    show (head0.envAt k g st.data).load 3 8 8 = _
    rw [load8 (by rw [hb3]; exact e4), ofNat_toNat']
  have hro1 : ∀ j b n, j ∉ head1.ro →
      (head1.regions (gOf σ1 (head0.envAt k g st.data)))[j]? = some (b, n) → j = 0 ∨ j = 1 := by
    intro j b n hj hb
    match j, hj, hb with
    | 0, _, _ => exact .inl rfl
    | 1, _, _ => exact .inr rfl
    | 2, hj, _ => simp [head1] at hj
    | 3, hj, _ => simp [head1] at hj
    | 4, hj, _ => simp [head1] at hj
    | j + 5, _, hb => simp [Cut.regions, head1] at hb
  have hA1 := hA.next (B := head1) hA.m hA.pc (σ := σ1) (p := 3) (lim := []) (by decide +kernel)
    (fresh_of c hA.kept rfl fun r hr b n hb => by
      match r, hr, hb with
      | 3, _, hb =>
        have : (some (gOf σ1 (head0.envAt k g st.data) 22, 24) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v22]
        exact fresh_ro c (regOk_inner c) (by decide) hro1 rfl (by rw [← hL.best]; rfl) hf
          (best_apart c (by simp [GrindEnv.reads]))
      | 4, _, hb =>
        have : (some (gOf σ1 (head0.envAt k g st.data) 23, 8) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v23]
        exact fresh_ro c (regOk_window c) (by decide) hro1 rfl (by rw [← hL.best]; rfl) hf
          (best_apart c (by simp [GrindEnv.reads]))
      | r + 5, _, hb => simp [Cut.regions, head1] at hb)
    (fun q hq => by
      simp only [head1, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_var rfl
      · exact alias_var rfl)
    (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (l := head0.dirty ++ []) (fun _ _ => rfl)
      (by decide +kernel) (h.elim id False.elim)))
    (H' := NoH) (P' := P1 c) ⟨loop_of c hL rfl rfl rfl rfl, v22, v23⟩
  have hL1 := hA1.p.1
  have hb3' : (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data).base 3 = c.e.inner := v22
  have v26 : gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data) 26 = c.e.lane := by
    show (head1.envAt k _ st.data).load 3 8 8 = _
    rw [load8 (by rw [hb3']; exact e7), ofNat_toNat']
  have v28 : gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data) 28 = c.e.bits := by
    show (head1.envAt k _ st.data).load 3 16 8 = _
    rw [load8 (by rw [hb3']; exact e8), ofNat_toNat']
  have hroh : ∀ j b n, j ∉ head.ro →
      (head.regions (gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data)))[j]? =
        some (b, n) → j = 0 ∨ j = 1 := by
    intro j b n hj hb
    match j, hj, hb with
    | 0, _, _ => exact .inl rfl
    | 1, _, _ => exact .inr rfl
    | 2, hj, _ => simp [head] at hj
    | 3, hj, _ => simp [head] at hj
    | 4, hj, _ => simp [head] at hj
    | 5, hj, _ => simp [head] at hj
    | 6, hj, _ => simp [head] at hj
    | j + 7, _, hb => simp [Cut.regions, head, loopRs] at hb
  have hI : Ids2 c (gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data)) :=
    ⟨⟨v22, v23⟩, v26, v28⟩
  have hL2 : Loop c (gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data)) st.data :=
    loop_of c hL1 rfl rfl rfl rfl
  have hA2 := hA1.next (B := head) hA1.m hA1.pc (σ := σ2) (p := 5) (lim := []) (by decide +kernel)
    (fresh_of c hA1.kept rfl fun r hr b n hb => by
      match r, hr, hb with
      | 5, _, hb =>
        have : (some (gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data) 26, 8) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v26]
        exact fresh_ro c (regOk_lane c) (by decide) hroh rfl (by rw [← hL.best]; rfl) hf
          (best_apart c (by simp [GrindEnv.reads]))
      | 6, _, hb =>
        have : (some (gOf σ2 (head1.envAt k (gOf σ1 (head0.envAt k g st.data)) st.data) 28, 1) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v28]
        exact fresh_ro c (regOk_bits c) (by decide) hroh rfl (by rw [← hL.best]; rfl) hf
          (best_apart c (by simp [GrindEnv.reads]))
      | r + 7, _, hb => simp [Cut.regions, head, loopRs] at hb)
    (fun q hq => by
      have := alias_loop c hL2.mem hL2.best hL2.ctx hI (Host.addrOf (k + head.ret)).toBitVec q hq
      exact this)
    (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (l := head1.dirty ++ []) (fun _ _ => rfl)
      (by decide +kernel) (h.elim id False.elim)))
    (H' := NoH) (P' := Ph c) ⟨hL2, hI⟩
  exact loop_spec c hp hFN _ _ _ rfl hA2

/-- **The entry**: from the call, the head of the loop with the first task. -/
theorem entry_spec (hp : Placed code k) (hFN : FirstNonceSpec) :
    Eventually (step1 Host.exe) (Done c) ⟨c.m0, Host.addrOf k⟩ := by
  have hg17 : rspOf c.m0 - BitVec.ofNat 64 64 = entryG c.m0 64 [] 17 := by
    rw [entryG_low (by decide)]; rfl
  have hg5 : entryG c.m0 64 [] 5 = c.data := by
    rw [entryG_low (by decide)]; exact fixedG_reg c.m0 64 .rdi
  have rd := regOk_data c
  have fo := frame_ok c hg17
  have hwf : (entry.envAt k (entryG c.m0 64 []) c.m0).WFRo := by
    refine Env.wf_of_ro ?_ ?_
    · show AllOf _ [(entryG c.m0 64 [] 17, 72), (entryG c.m0 64 [] 5, 16)]
      rw [hg5]
      exact ⟨⟨fo.1, fo.2.1⟩, ⟨rd.mp, rd.nw⟩, trivial⟩
    · intro r r' b b' n n' hro hne hb hb'
      have hL : (entry.envAt k (entryG c.m0 64 []) c.m0).regions =
          [(entryG c.m0 64 [] 17, 72), (entryG c.m0 64 [] 5, 16)] := rfl
      have hR : (entry.envAt k (entryG c.m0 64 []) c.m0).roRegions = [1] := rfl
      rw [hL] at hb hb'
      rw [hR] at hro
      match r, r', hb, hb' with
      | 0, 1, hb, hb' =>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at hb hb'
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨rfl, rfl⟩ := hb'
        rw [hg5]
        exact apart_symm (RegOk.frame c rd hg17)
      | 1, _, _, _ => simp at hro
      | 0, 0, _, _ => exact absurd rfl hne
      | r + 2, _, hb, _ => simp at hb
      | 0, r' + 2, _, hb' => simp at hb'
  have hA := At2.entry2 (k := k) (Out := Out c) (H := NoH) (P := fun _ d => c.Mem d ∧ d.df = false)
    (rest := [(Reg64.rdi.idx, 16)]) (labs := []) (lw := []) (ret := 0) (ro := [1]) hwf
    (fun w hw => by cases hw) (fun r b n hr i hi => by
      match r, hr with
      | 0, hr =>
        have : (some (entryG c.m0 64 [] 17, 72) : Option (BitVec 64 × Nat)) = some (b, n) := hr
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact fo.2.2 i hi
      | 1, hr =>
        have : (some (entryG c.m0 64 [] 5, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hr
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [hg5]
        exact RegOk.out c rd i hi
      | r + 2, hr => simp [Cut2.entry, Cut.entry, Cut.regions] at hr)
    ⟨c.mem_refl, c.free.1⟩
  refine At2.walk hp hA wEntry ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hM := mem_leaf c hA rfl c.mem_refl hm (by decide +kernel)
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨h1, h2, -⟩ := c.pre.2.2.2.2.1
  have hb1 : (entry.envAt k (entryG c.m0 64 []) c.m0).base 1 = c.data := hg5
  have l0 : (entry.envAt k (entryG c.m0 64 []) c.m0).load 1 0 8 = c.e.best := by
    rw [load8 (by rw [hb1]; exact w0 h1), ofNat_toNat']
  have l8 : (entry.envAt k (entryG c.m0 64 []) c.m0).load 1 8 8 = c.e.ctx := by
    rw [load8 (by rw [hb1]; exact h2), ofNat_toNat']
  have v21 : gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 21 = c.e.best := l0
  have v20 : gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 20 = c.e.ctx := l8
  have v17 : gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 17 = entryG c.m0 64 [] 17 := rfl
  have v5 : gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 5 = c.data := hg5
  have v18 : (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 18).toNat = c.start := by
    show (entryG c.m0 64 [] 4).toNat = _
    rw [entryG_low (by decide), show (4 : Nat) = Reg64.rsi.idx from rfl, fixedG_reg]
    exact c.pre.1
  have v19 : (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 19).toNat = max c.start c.stop := by
    have e4 : (entryG c.m0 64 [] 4).toNat = c.start := by
      rw [entryG_low (by decide), show (4 : Nat) = Reg64.rsi.idx from rfl, fixedG_reg]
      exact c.pre.1
    have e3 : (entryG c.m0 64 [] 3).toNat = c.stop := by
      rw [entryG_low (by decide), show (3 : Nat) = Reg64.rdx.idx from rfl, fixedG_reg]
      exact c.pre.2.1
    show (Sym.eval _ (.ite _ (.var 4) (.var 3))).toNat = _
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, BitVec.ult]
    show (if (decide ((entryG c.m0 64 [] 3).toNat < (entryG c.m0 64 [] 4).toNat) ||
      (entryG c.m0 64 [] 3 == entryG c.m0 64 [] 4)) = true then entryG c.m0 64 [] 4
      else entryG c.m0 64 [] 3).toNat = _
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with h | h
      · omega
      · rw [h] at e3; omega
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at h
      have : (entryG c.m0 64 [] 3).toNat ≠ (entryG c.m0 64 [] 4).toNat :=
        fun h' => h.2 (BitVec.eq_of_toNat_eq h')
      omega
  have rb := regOk_best c
  have rc := regOk_ctx c
  have bd := best_apart c (a := c.data) (n := 16) (by simp [GrindEnv.reads])
  have bc := best_apart c (a := c.e.ctx) (n := 16) (by simp [GrindEnv.reads])
  have hA0 := hA.next (B := head0) hm hpc (σ := σ0) (p := 2) (lim := [(0, 0, 64)])
    (by decide +kernel)
    (fresh_of c hk rfl fun r hr b n hb => by
      match r, hr, hb with
      | 2, _, hb =>
        have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 21, 8) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v21]
        refine ⟨rb, fun r2 b2 n2 hne hb2 _ => ?_⟩
        match r2, hne, hb2 with
        | 0, _, hb2 =>
          have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 17, 72) :
            Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact RegOk.frame c rb hg17
        | 1, _, hb2 =>
          have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 5, 16) :
            Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          rw [v5]; exact bd
        | 2, hne, _ => exact absurd rfl hne
        | 3, _, hb2 =>
          have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 20, 16) :
            Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          rw [v20]; exact bc
        | r2 + 4, _, hb2 => simp [Cut.regions, head0] at hb2
      | 3, _, hb =>
        have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 20, 16) :
          Option (BitVec 64 × Nat)) = some (b, n) := hb
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        rw [v20]
        refine ⟨rc, fun r2 b2 n2 hne hb2 hro => ?_⟩
        match r2, hne, hb2 with
        | 0, _, hb2 =>
          have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 17, 72) :
            Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact RegOk.frame c rc hg17
        | 1, _, _ => simp [head0] at hro
        | 2, _, hb2 =>
          have : (some (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 21, 8) :
            Option (BitVec 64 × Nat)) = some (b2, n2) := hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          rw [v21]; exact apart_symm bc
        | 3, hne, _ => exact absurd rfl hne
        | r2 + 4, _, hb2 => simp [Cut.regions, head0] at hb2
      | r + 4, _, hb => simp [Cut.regions, head0] at hb)
    (fun q hq => by
      simp only [head0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σ0 _ 21 = gOf σ0 _ 21 + BitVec.ofInt 64 (0 : Int)
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
      · show gOf σ0 _ 20 = gOf σ0 _ 20 + BitVec.ofInt 64 (0 : Int)
        rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero])
    (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel)
      (h.elim id False.elim)))
    (H' := NoH) (P' := Loop c)
    ⟨⟨hM, hm.df.trans hA.p.2, v21, v20, v19⟩,
      by show c.start ≤ (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 18).toNat; rw [v18],
      by show (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 18).toNat ≤ (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 19).toNat; rw [v18, v19]; omega,
      by
        show findScan c.pred (List.range' (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 18).toNat
          ((gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 19).toNat - (gOf σ0 (entry.envAt k (entryG c.m0 64 []) c.m0) 18).toNat)) c.b = c.target
        rw [v18, v19, show max c.start c.stop - c.start = c.stop - c.start by omega]; rfl⟩
  exact head_of_head0 c hp hFN hA0

end

/-! ## The contract -/

@[expose] public section

/-- `GrindClaimSpec` with `ClaimFree`, the clause its precondition lacks, added. -/
def GrindClaimSpecFree [Host] : Prop :=
  ∀ e tmpl pos bits w b start stop, Spec (Kraken.label! grindClaimSym)
    (fun m => GrindClaimPre e tmpl pos bits w b start stop m ∧ ClaimFree e m)
    (GrindClaimPost e tmpl pos bits w b start stop)

/-- **The grind closure's ingested code, placed, meets its contract given `first_nonce`'s**, on an
entry where `ClaimFree` holds (`GrindClaimCorrect` with that clause). -/
theorem grind_claim_correct [Host] {k : Nat} (hp : Placed code k) (hFN : FirstNonceSpec) :
    GrindClaimSpecFree := by
  intro e tmpl pos bits w b start stop m ⟨hpre, hfree⟩
  have hl : Kraken.label! grindClaimSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  exact entry_spec ⟨e, tmpl, pos, bits, w, b, start, stop, m, hpre, hfree⟩ hp hFN

end

end ProverAsm.Transcript.X64Tier.GrindClaim
