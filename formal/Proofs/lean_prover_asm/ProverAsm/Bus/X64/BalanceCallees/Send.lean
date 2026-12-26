module

public import ProverAsm.Transcript.X64Tier.Push
public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Heavy
public import ProverAsm.Bus.X64.Kit
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSend
public meta import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSend

/-!
# `ProverState::send`

`send_spec`: `send(ps, &words)` meets `SendSpec` given `do_reserve_and_handle`'s contract. The
function tests the proof's room for the 24 bytes; without room it spills the first two words and
calls `do_reserve_and_handle` (`post`, directive 28, after the call); at `.LBB150_2` (`slot`) it
stores the words after the proof's bytes and adds 24 to the length. The proof's growth and the
final `ProofGrown` are the transcript tier's generic push (`Transcript.X64Tier.Push`: `push_room`,
`reserve_pre`, `push_grow_rt`, `PushMidRt.done`); this module has the walks, their checks and the
glue.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.Send

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Transcript.X64Tier ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Transcript.ProverStateSend (code)
open NativeRustcX64.Hasher (ite_pos' ite_neg')
open ProverAsm.Statement.Transcript
open ProverAsm.Commit.X64 (Apart.symm Apart.sub InRange.exists wfro_of)

set_option Elab.async false

@[expose] public section

/-- The pushes and the return address in the frame. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var Reg64.r14.idx⟩, ⟨0, 32, 8, .var Reg64.rbx.idx⟩]

/-- The entry: the frame (two pushes, 24 bytes, the callee's return address), the `ProverState`
at RDI (region 1), the words at RSI (region 2, read only); the call of `do_reserve_and_handle` returns to directive 28. -/
def entry : Cut2 :=
  Cut2.entry 48 [(Reg64.rdi.idx, psSize), (Reg64.rsi.idx, 24)] [] [] 28 [2] [alignFactAt 0 8 16]

/-- The registers the walks keep. -/
def keep : List (Reg64 × Sym) :=
  [(.rbp, .var Reg64.rbp.idx), (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx),
    (.r15, .var Reg64.r15.idx)]

/-- After `do_reserve_and_handle` (directive 28): R14 the `ProverState`, RBX the third word (ghost
21), the first two (ghosts 19, 20) spilled at 8. -/
def post : Cut2 where
  i := 28
  rs := entry.rs
  regs := (.rsp, .ptr 0 8) :: (.r14, .ptr 1 0) :: (.rbx, .var 21) :: keep
  words := pushW ++ [⟨0, 8, 8, .var 19⟩, ⟨0, 16, 8, .var 20⟩]
  dirty := [(0, 0, 48), (1, 240, 256)]
  ro := [2]
  bounds := [alignFactAt 0 8 16]

/-- `.LBB150_2` (directive 11): RDI the `ProverState`, RSI the proof's length (ghost 23), XMM0 the
first two words, RBX the third; region 3 the 24 bytes after the proof's (ghost 22, the block's
pointer plus the length), born. -/
def slot : Cut2 where
  i := 11
  rs := entry.rs ++ [(22, 24)]
  regs := (.rsp, .ptr 0 8) :: (.rdi, .ptr 1 0) :: (.rsi, .var 23) :: (.rbx, .var 21) :: keep
  vregs := [(.mm0, [.var 19, .var 20])]
  words := pushW
  aliases := [(.bin .add .W64 (.load 1 248 8) (.var 23), 3, 0)]
  dirty := [(0, 0, 48), (1, 240, 256)]
  born := [3]
  ro := [2]

/-- The walks' cuts. -/
def cuts : List Nat := [11, 28]

/-- The jump table, `jumpTable code` written out. -/
def jt : List (Nat × Nat) := [(10, 21), (31, 11)]

end

sym_walk wEntry := run code jt cuts entry.i entry.S
sym_walk wPost := run code jt cuts post.i post.S
sym_walk wSlot := run code jt cuts slot.i slot.S

/-! ## The walks' checks -/

/-- The ghosts at `slot` from a cut over the `ProverState`: region 3 the proof's block plus the
length, ghost 23 the length. -/
abbrev σSlot : List (Nat × Sym) :=
  [(22, .bin .add .W64 (.load 1 248 8) (.load 1 256 8)), (23, .load 1 256 8)]

/-- The words' ghosts, loaded from region 2 at the entry. -/
abbrev σWords : List (Nat × Sym) :=
  [(19, .load 2 0 8), (20, .load 2 8 8), (21, .load 2 16 8)]

theorem room_edge : edgeOk2 (σWords ++ σSlot) entry slot 3 wEntry.S1 [(0, 0, 48)] = true := by
  decide +kernel

theorem room_cov :
    (entry.dirty ++ [(0, 0, 48)]).all (covered (σWords ++ σSlot) [] entry slot) = true := by
  decide +kernel

theorem call_ok : callOk2 σWords [] [] entry post 3 wEntry.S0 [(0, 0, 48)] [(1, 240, 256)] [] = true := by
  decide +kernel

theorem call_cov :
    (entry.dirty ++ [(0, 0, 48)] ++ [(1, 240, 256)]).all (covered σWords (exOf [] []) entry post) = true := by
  decide +kernel

theorem post_edge : edgeOk2 σSlot post slot 3 wPost.S0 [] = true := by decide +kernel

theorem post_cov : (post.dirty ++ []).all (covered σSlot [] post slot) = true := by decide +kernel

/-- The return writes the frame, the proof's length and region 3. -/
abbrev slotLim : List (Nat × Nat × Nat) := [(0, 0, 48), (1, 256, 264), (3, 0, 24)]

theorem w0_lim : writesWithin wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

theorem w1_lim : writesWithin wEntry.S1 [(0, 0, 48)] = true := by decide +kernel

theorem call_regs : wEntry.S0.reg .rsp = some (.ptr 0 0) ∧ wEntry.S0.reg .rdi = some (.ptr 1 240) ∧
    wEntry.S0.reg .rsi = some (.load 1 256 8) ∧ wEntry.S0.reg .rdx = some (.lit 24) := by
  decide +kernel

theorem exit_ok : exitOk 48 slot.toCut wSlot.S0 (.var 16) slotLim = true := by decide +kernel

theorem slot_len : ∀ j < 8, findWrite 1 (256 + j) wSlot.S0.mem =
    some (.bin .add .W64 (.lit 24) (.var 23), j) := by decide +kernel

theorem slot_words : ∀ j < 24, findWrite 3 j wSlot.S0.mem =
    some (if j < 8 then .var 19 else if j < 16 then .var 20 else .var 21, j % 8) := by
  decide +kernel

@[expose] public section

theorem entry_regions (g : Nat → BitVec 64) :
    entry.regions g = [(g 17, 56), (g 5, psSize), (g 4, 24)] := rfl

theorem post_regions (g : Nat → BitVec 64) :
    post.regions g = [(g 17, 56), (g 5, psSize), (g 4, 24)] := rfl

theorem slot_regions (g : Nat → BitVec 64) :
    slot.regions g = [(g 17, 56), (g 5, psSize), (g 4, 24), (g 22, 24)] := rfl

/-! ## The facts at the cuts -/

/-- What the function may change besides its frame and the `ProverState`: the runtime's bytes, the
stack below its frame, the proof's old block. -/
def Out (c : PsCall) (S : Nat) (a : BitVec 64) : Prop :=
  c.σ.own a ∨ InRange (rspOf c.m0 - BitVec.ofNat 64 S) (S - 48) a ∨ InRegions c.old a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- The words in ghosts 19 to 21, byte by byte. -/
def Lanes (bs : List UInt8) (g : Nat → BitVec 64) : Prop :=
  ∀ t < 8, Sym.byteOf (g 19) t = bs.getD t 0 ∧ Sym.byteOf (g 20) t = bs.getD (8 + t) 0 ∧
    Sym.byteOf (g 21) t = bs.getD (16 + t) 0

/-- After `do_reserve_and_handle`: the run with room for the words, the words. -/
def Pp [Kraken.Labels] (c : PsCall) (S : Nat) (bs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  (∃ σ' pv, PushMidRt c S c.sponge 24 σ' pv d) ∧ Lanes bs g ∧ d.df = false

/-- At `slot`: the run with room for the words, region 3 the bytes after the proof's, ghost 23 its
length, the words. -/
def Ps [Kraken.Labels] (c : PsCall) (S : Nat) (bs : List UInt8) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  (∃ σ' pv, PushMidRt c S c.sponge 24 σ' pv d ∧ g 22 = pv.ptr + BitVec.ofNat 64 c.proof.length ∧
    g 23 = BitVec.ofNat 64 c.proof.length) ∧ Lanes bs g ∧ d.df = false

/-- The call: `SendPre`'s facts on the `PsCall` `c`, the words `bs`. -/
structure Entry [Kraken.Labels] (c : PsCall) (S : Nat) (bs : List UInt8) : Prop where
  pre : PsPre c S [(reg c.m0 .rsi, 24)]
  len : bs.length = 24
  words : BytesAt c.m0.dmem (reg c.m0 .rsi) bs
  hS : 48 ≤ S

section
variable [Host] {k : Nat} {c : PsCall} {S : Nat} {bs : List UInt8}

namespace Entry
variable (he : Entry c S bs)
include he

theorem xmap : Mapped c.m0.dmem (reg c.m0 .rsi) 24 := he.len ▸ BytesAt.mapped he.words

theorem clear_x : Clear c (reg c.m0 .rsi, 24) := he.pre.clear_extra List.mem_cons_self he.xmap

theorem stk_toNat : (rspOf c.m0 - BitVec.ofNat 64 S).toNat = (rspOf c.m0).toNat - S :=
  he.pre.stk_toNat

theorem fb_toNat : (rspOf c.m0 - BitVec.ofNat 64 48).toNat = (rspOf c.m0).toNat - 48 := by
  have := he.pre.stack.1
  have := he.hS
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame lies in the stack. -/
theorem frame_in {p : BitVec 64} (h : InRange (rspOf c.m0 - BitVec.ofNat 64 48) 56 p) :
    InRange (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 p := by
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have := he.hS
  have := he.fb_toNat
  exact inRange_sub h (by simp only [stackRegion]; rw [he.stk_toNat]; omega)
    (by simp only [stackRegion]; rw [he.stk_toNat]; omega)

/-- The frame's first 48 bytes are the scratch stack. -/
theorem frame_scratch {p : BitVec 64} (h : InRange (rspOf c.m0 - BitVec.ofNat 64 48) 48 p) :
    scratch c.m0 S p := by
  have := he.pre.stack.1
  have := he.hS
  have := he.fb_toNat
  unfold scratch
  exact inRange_sub h (by rw [he.stk_toNat]; omega) (by rw [he.stk_toNat]; omega)

theorem nF : NoWrap (rspOf c.m0 - BitVec.ofNat 64 48) 56 := by
  have := he.pre.stack.2.1
  unfold NoWrap
  rw [he.fb_toNat]
  omega

/-- A region apart from the stack, of none of the runtime's bytes and apart from the old block, has
no byte of `Out`. -/
theorem not_out {q : Region} (hnw : NoWrap q.1 q.2)
    (hs : Apart q.1 q.2 (stackRegion c.m0 S).1 (stackRegion c.m0 S).2)
    (hno : ∀ i < q.2, ¬c.σ.own (q.1 + BitVec.ofNat 64 i)) (hold : ∀ r ∈ c.old, Apart q.1 q.2 r.1 r.2) :
    ∀ i < q.2, ¬Out c S (q.1 + BitVec.ofNat 64 i) := fun i hi h => by
  have nS := he.pre.stk_apart.1
  rcases h with h | h | ⟨r, hr, h⟩
  · exact hno i hi h
  · exact not_inRange_of_apart hs hnw nS hi (InRange.mono (inRange_sub h (by
      simp only [stackRegion]; omega) (by simp only [stackRegion]; omega)) (le_refl _))
  · exact not_inRange_of_apart (hold r hr) hnw (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hi h

/-- The frame has no byte of `Out`. -/
theorem frame_not_out : ∀ i < 56, ¬Out c S (rspOf c.m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i) :=
  fun i hi h => by
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have := he.hS
  have hfb := he.fb_toNat
  have hin := he.frame_in (inRange_add _ hi)
  rcases h with h | h | ⟨r, hr, h⟩
  · exact he.pre.stkNO _ hin h
  · unfold InRange at h
    rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), he.stk_toNat] at h
    omega
  · obtain ⟨j, hj, he'⟩ := InRange.exists hin
    rw [he'] at h
    exact not_inRange_of_apart (he.pre.aSB r (PsPre.old_mem r hr)) he.pre.stk_apart.1
      (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hj h

end Entry

/-- `send` returned as `SendSpec` says, or stopped. -/
def Done (c : PsCall) (S : Nat) (bs : List UInt8) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    SendPost c.rt S c.σ c.sponge c.proof c.openings c.h bs c.m0 st.data) ∨ AtStop st

/-- The frame's alignment fact, for an environment whose region 0 is the frame. -/
theorem align_bound (he : Entry c S bs) {env : Env} {n : Nat}
    (h0 : env.regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 48, n)) :
    ∀ q ∈ [alignFactAt 0 8 16], (q.1.eval env).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  have hal := he.pre.2.1
  have h1 := he.pre.stack.1
  have := he.hS
  have hfb := he.fb_toNat
  show ((Sym.bin .and .W64 (.ptr 0 ((8 : Nat) : Int)) (.lit (16 - 1))).eval env).toNat < 1
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Env.base_eq h0, BitVec.ofInt_natCast, BitVec.toNat_and,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by have := he.pre.stack.2.1; omega), hfb]
  omega

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 []

theorem g0_17 (m0 : MachineData) : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 48 := rfl

theorem g0_reg (m0 : MachineData) (r : Reg64) : g0 m0 r.idx = reg m0 r :=
  (entryG_low (by cases r <;> decide)).trans (fixedG_reg m0 48 r)

/-- **The entry.** -/
theorem entry_at (he : Entry c S bs) :
    At2 k c.m0 48 (Out c S) NoH entry (fun _ d => d.df = false) (g0 c.m0) ⟨c.m0, Host.addrOf k⟩ := by
  have hreg : (entry.envAt k (g0 c.m0) c.m0).regions =
      [(rspOf c.m0 - BitVec.ofNat 64 48, 56), (c.ps, psSize), (reg c.m0 .rsi, 24)] := by
    show entry.regions (g0 c.m0) = _
    rw [entry_regions, g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl,
      show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg, g0_reg]
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have hfb := he.fb_toNat
  have hstk := he.stk_toNat
  have := he.hS
  have hfS : (stackRegion c.m0 S).1.toNat ≤ (rspOf c.m0 - BitVec.ofNat 64 48).toNat ∧
      (rspOf c.m0 - BitVec.ofNat 64 48).toNat + 56 ≤ (stackRegion c.m0 S).1.toNat + (stackRegion c.m0 S).2 := by
    simp only [stackRegion]
    rw [hstk, hfb]
    omega
  have aFP : Apart (rspOf c.m0 - BitVec.ofNat 64 48) 56 c.ps psSize := Apart.sub he.pre.aSP hfS.1 hfS.2
  have aFX : Apart (rspOf c.m0 - BitVec.ofNat 64 48) 56 (reg c.m0 .rsi) 24 :=
    Apart.sub (he.pre.stk_apart.2 _ (List.mem_cons_self ..)) hfS.1 hfS.2
  have aXP : Apart (reg c.m0 .rsi) 24 c.ps psSize := (he.pre.extra_apart List.mem_cons_self).2 _ List.mem_cons_self
  have hwf : (entry.envAt k (g0 c.m0) c.m0).WFRo := by
    refine wfro_of ?_ ?_ ?_ <;> rw [hreg]
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨he.nF, he.pre.nP, (he.pre.extra_apart List.mem_cons_self).1⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨fun i hi => he.pre.stk_mapped (he.frame_in (inRange_add _ hi)), he.pre.psMap, he.xmap⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨aFP, aFX⟩, Apart.symm aXP⟩
  refine At2.entry2b (labs := []) (lw := []) hwf (fun _ hw => by cases hw) ?_
    (align_bound he (by show (entry.envAt k (g0 c.m0) c.m0).regions[0]? = _; rw [hreg]; rfl)) he.pre.df
  intro r b n hr i hi
  rw [show ((Cut2.entry 48 _ [] [] 28 [2] [alignFactAt 0 8 16]).regions (entryG c.m0 48 [])) =
    (entry.envAt k (g0 c.m0) c.m0).regions from rfl, hreg] at hr
  match r, hr with
  | 0, hr =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact he.frame_not_out i hi
  | 1, hr =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact he.not_out (q := (c.ps, psSize)) he.pre.nP (Apart.symm he.pre.aSP) he.pre.psNO
      he.pre.clear_ps.2.2.2 i hi
  | 2, hr =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact he.not_out (q := (reg c.m0 .rsi, 24)) he.clear_x.1
      (Apart.symm (he.pre.stk_apart.2 _ (List.mem_cons_self ..))) he.clear_x.2.2.1 he.clear_x.2.2.2 i hi
  | r + 3, hr => simp at hr

/-- **Into `slot`**, from a cut `A` whose walk reaches directive 11 with the run with room for the
words (`pv`), ghost 22 the proof's block plus the length, 23 the length. -/
theorem to_slot (he : Entry c S bs) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 48 (Out c S) NoH A P g st (rtRel fun p => c.σ.own p ∨ InRegions c.old p))
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + slot.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A slot 3 Sy lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A slot) = true)
    (hfx : σ.all (fun q => decide (18 ≤ q.1)) = true) {σ' : RtState} {pv : VecHdr}
    (hmid : PushMidRt c S c.sponge 24 σ' pv st'.data)
    (h22 : gOf σ (A.envAt k g st.data) 22 = pv.ptr + BitVec.ofNat 64 c.proof.length)
    (h23 : gOf σ (A.envAt k g st.data) 23 = BitVec.ofNat 64 c.proof.length)
    (hl : Lanes bs (gOf σ (A.envAt k g st.data))) (hdf : st'.data.df = false) :
    At2 k c.m0 48 (Out c S) NoH slot (Ps c S bs) (gOf σ (A.envAt k g st.data)) st' (rtRel fun p => c.σ.own p ∨ InRegions c.old p) := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hlow : ∀ j < 18, g' j = g j := fun j hj => by
    show (sv σ j).eval _ = _
    rw [fixed_sv hfx hj]
    rfl
  have h17 : g' 17 = rspOf c.m0 - BitVec.ofNat 64 48 := (hlow 17 (by decide)).trans hA.fixed.base_eq
  have h5 : g' 5 = c.ps := (hlow 5 (by decide)).trans (hA.fixed.regs .rdi)
  have h4 : g' 4 = reg c.m0 .rsi := (hlow 4 (by decide)).trans (hA.fixed.regs .rsi)
  -- the slot inside the proof's block
  obtain ⟨hhdr, hblk, -⟩ := hmid.vec
  have hroom := hmid.room
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hmemB : (pv.ptr, 1 * pv.cap.toNat) ∈ pv.block 1 := by rw [hpvb]; exact List.mem_singleton_self _
  have hpvL := hblk _ hmemB
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hsN : (pv.ptr + BitVec.ofNat 64 c.proof.length).toNat = pv.ptr.toNat + c.proof.length :=
    toNat_add_ofNat _ _ (by unfold NoWrap at nwB; omega)
  have sub : ∀ {b : BitVec 64} {m : Nat}, Apart pv.ptr pv.cap.toNat b m →
      Apart (pv.ptr + BitVec.ofNat 64 c.proof.length) 24 b m := fun h =>
    Apart.sub h (by omega) (by omega)
  have aBS : Apart pv.ptr pv.cap.toNat (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 := by
    have := Apart.symm (hmid.stkApart _ hmemB)
    simpa only [Nat.one_mul] using this
  have aBP : Apart pv.ptr pv.cap.toNat c.ps psSize := by
    have := Apart.symm (Disjoint.head_apart hmid.disj (pv.ptr, 1 * pv.cap.toNat) (by simp [PsHeap.blocks, hpvb]))
    simpa only [Nat.one_mul] using this
  have aBX : Apart pv.ptr pv.cap.toNat (reg c.m0 .rsi) 24 := by
    have := hmid.apart_clear he.pre he.clear_x (by simp) _ hmemB
    simpa only [Nat.one_mul] using this
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have := he.hS
  have hfS : (stackRegion c.m0 S).1.toNat ≤ (rspOf c.m0 - BitVec.ofNat 64 48).toNat ∧
      (rspOf c.m0 - BitVec.ofNat 64 48).toNat + 56 ≤ (stackRegion c.m0 S).1.toNat + (stackRegion c.m0 S).2 := by
    simp only [stackRegion]
    rw [he.stk_toNat, he.fb_toNat]
    omega
  have hfr : Fresh2 c.m0 st'.data (Out c S) slot g' 3 := by
    intro r hr b n hb
    rw [slot_regions] at hb
    match r, hr, hb with
    | 3, _, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [show g' 22 = pv.ptr + BitVec.ofNat 64 c.proof.length from h22]
      refine ⟨fun i hi => ?_, by unfold NoWrap at nwB ⊢; omega, fun r2 b2 n2 hne hb2 _ => ?_,
        fun h => absurd (List.mem_singleton_self 3) h, fun _ i hi => ?_⟩
      · rw [addr_add]
        exact hpvL.2.1 _ (by simp only; omega)
      · rw [slot_regions] at hb2
        match r2, hb2 with
        | 0, hb2 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h17]
          exact sub (Apart.symm (Apart.sub (Apart.symm aBS) hfS.1 hfS.2))
        | 1, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h5]
          exact sub aBP
        | 2, hb2 =>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb2
          obtain ⟨rfl, rfl⟩ := hb2
          rw [h4]
          exact sub aBX
        | 3, _ => exact absurd rfl hne
        | r2 + 4, hb2 => simp at hb2
      · have hi' : c.proof.length + i < 1 * pv.cap.toNat := by omega
        have := hmid.handed _ hmemB (c.proof.length + i) hi'
        rw [← addr_add] at this
        rcases this with h | h | h
        · exact .inl (.inl h)
        · exact .inr (Option.isNone_iff_eq_none.mp h)
        · exact .inl (.inr (.inr h))
    | r + 4, _, hb => simp at hb
  have hb1 : (slot.envAt k g' st'.data).base 1 = c.ps := by
    show ((slot.regions g')[1]?.map (·.1)).getD 0 = _
    rw [slot_regions]
    exact h5
  refine hA.next hm hpc hok hfr (fun q hq => ?_) (fun q hq => by cases hq)
    (fun a h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv (h.elim id False.elim)))
    ⟨⟨σ', pv, hmid, h22, h23⟩, hl, hdf⟩
  simp only [slot, List.mem_singleton] at hq
  subst hq
  have hl' := vec_loads hmid.vec (E := slot.envAt k g' st'.data) hb1
  show BinOp.apply .add .W64 ((slot.envAt k g' st'.data).load 1 248 8) (g' 23) =
    (slot.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
  rw [hl'.2.1, h23, show (slot.envAt k g' st'.data).base 3 = g' 22 from by
    show ((slot.regions g')[3]?.map (·.1)).getD 0 = _; rw [slot_regions]; rfl, h22]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **From `slot`**: the words stored after the proof's bytes, the length increased by 24, the
return, as `SendPost` says. -/
theorem slot_exit (hp : Placed code k) (he : Entry c S bs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 48 (Out c S) NoH slot (Ps c S bs) g st (rtRel fun p => c.σ.own p ∨ InRegions c.old p)) :
    Eventually (step1 Host.exe) (Done c S bs) st := by
  obtain ⟨⟨σ', pv, hmid, h22, h23⟩, hl, hdf⟩ := hA.p
  refine At2.walk hp hA wSlot ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc exit_ok
  have hwl : writesWithin wSlot.S0 slotLim = true := by
    have := exit_ok
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hso := hm.sameOutside_within hA.wf hwl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = c.ps := hA.fixed.regs .rdi
  have nP := he.pre.nP
  obtain ⟨hhdr, hblk, -⟩ := hmid.vec
  have hroom := hmid.room
  have hpvb := VecHdr.block_of_lt (size := 1) (show c.proof.length < pv.cap.toNat by omega)
  have hpvL := hblk _ (by rw [hpvb]; exact List.mem_singleton_self _)
  have nwB : NoWrap pv.ptr pv.cap.toNat := by simpa using hpvL.2.2
  have hcapLt := pv.cap.isLt
  have hPS : psSize = 288 := rfl
  have hfb := he.fb_toNat
  have hmid' : PushMidRt c S c.sponge bs.length σ' pv st.data := by rw [he.len]; exact hmid
  refine ⟨h1, h2, PushMidRt.done he.pre hmid' (by rw [he.len]; decide) hk (hso.mono fun a ha => ?_)
    ?_ ?_ h3.regs (hm.df.trans hdf)⟩
  · -- what the return wrote
    obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
    simp only [slotLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have hb' : some (g 17, 56) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h17] at hlo hhi
      refine .inl (he.frame_scratch ?_)
      rw [inRange_iff (by have := he.nF; unfold NoWrap at this; omega)]
      simp only at hlo hhi
      omega
    · have hb' : some (g 5, psSize) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h5] at hlo hhi
      refine .inr (.inl ?_)
      unfold NoWrap at nP
      have hpN : (c.ps + BitVec.ofNat 64 (proofOff + 16)).toNat = c.ps.toNat + 256 :=
        toNat_add_ofNat _ _ (by simp only [proofOff, psSize] at nP ⊢; omega)
      rw [inRange_iff (by rw [hpN]; simp only [psSize] at nP; omega), hpN]
      simp only at hlo hhi
      omega
    · have hb' : some (g 22, 24) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h22] at hlo hhi
      refine .inr (.inr ?_)
      unfold NoWrap at nwB
      rw [he.len, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)]
      simp only at hlo hhi
      omega
  · -- the length
    have hw := wordAt_of_bytes (d := st'.data.dmem) (a := c.ps + BitVec.ofNat 64 256)
      (w := BitVec.ofNat 64 24 + g 23) fun j hj => by
        rw [addr_add, ← h5, hm.mem 1 (g 5) psSize rfl (256 + j) (by omega)]
        unfold memByte
        rw [slot_len j hj]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rfl
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    convert hw using 1
    rw [List.length_append, he.len, h23, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · -- the words
    intro j hj
    rw [he.len] at hj
    rw [← h22, hm.mem 3 (g 22) 24 rfl j hj]
    unfold memByte
    rw [slot_words j hj]
    simp only [Option.some.injEq]
    rw [List.getElem_eq_getD 0]
    by_cases ha : j < 8
    · rw [ite_pos' ha, Nat.mod_eq_of_lt ha]
      exact (hl j ha).1
    · rw [ite_neg' ha]
      by_cases hb : j < 16
      · obtain ⟨t, rfl⟩ : ∃ t, j = 8 + t := ⟨j - 8, by omega⟩
        rw [ite_pos' hb, show (8 + t) % 8 = t by omega]
        exact (hl t (by omega)).2.1
      · obtain ⟨t, rfl⟩ : ∃ t, j = 16 + t := ⟨j - 16, by omega⟩
        rw [ite_neg' hb, show (16 + t) % 8 = t by omega]
        exact (hl t (by omega)).2.2

/-- **From `post`**: the run with room for the words, `slot`. -/
theorem post_step (hp : Placed code k) (he : Entry c S bs) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 48 (Out c S) NoH post (Pp c S bs) g st (rtRel fun p => c.σ.own p ∨ InRegions c.old p)) :
    Eventually (step1 Host.exe) (Done c S bs) st := by
  obtain ⟨⟨σ', pv, hmid⟩, hl, hdf⟩ := hA.p
  refine At2.walk hp hA wPost ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf rfl
  have hb1 : (post.envAt k g st.data).base 1 = c.ps := by
    show ((post.regions g)[1]?.map (·.1)).getD 0 = _
    rw [post_regions]
    exact hA.fixed.regs .rdi
  have hlo := vec_loads hmid.vec (E := post.envAt k g st.data) hb1
  refine slot_exit hp he (to_slot he hA hm hpc post_edge post_cov (by decide) (hmid.congr hd) ?_ hlo.2.2
    hl (hm.df.trans hdf))
  show BinOp.apply .add .W64 ((post.envAt k g st.data).load 1 248 8) ((post.envAt k g st.data).load 1 256 8) = _
  rw [hlo.2.1, hlo.2.2]
  rfl


omit [Host] in
/-- With room for 24 bytes: the free bytes `x - y` neither below nor equal to `23`. -/
theorem room_of {x : BitVec 64} {y : Nat} (hy : y ≤ x.toNat)
    (h : (BitVec.ult (x - BitVec.ofNat 64 y) (BitVec.ofNat 64 23) ||
      (x - BitVec.ofNat 64 y == BitVec.ofNat 64 23)) = false) : y + 24 ≤ x.toNat := by
  have hx := x.isLt
  have hs : (x - BitVec.ofNat 64 y).toNat = x.toNat - y := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [Bool.or_eq_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ¬(x - BitVec.ofNat 64 y).toNat < 23 := by simpa [BitVec.ult] using h1
  have h2' : (x - BitVec.ofNat 64 y).toNat ≠ 23 := fun he => by
    have : x - BitVec.ofNat 64 y = BitVec.ofNat 64 23 := BitVec.eq_of_toNat_eq (by rw [he]; rfl)
    simp [this] at h2
  omega

/-- **From the entry**: with room for the words, `slot`; else the call of `do_reserve_and_handle`,
then `post`. -/
theorem entry_step (hp : Placed code k) (he : Entry c S bs) {Sr : Nat} (hR : ReserveSpec c.rt Sr)
    (hSr : Sr + 48 ≤ S) : Eventually (step1 Host.exe) (Done c S bs) ⟨c.m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) he).toRel (rel := rtRel fun p => c.σ.own p ∨ InRegions c.old p)
  set E := entry.envAt k (g0 c.m0) c.m0 with hE
  have hregE : E.regions =
      [(rspOf c.m0 - BitVec.ofNat 64 48, 56), (c.ps, psSize), (reg c.m0 .rsi, 24)] := by
    show entry.regions (g0 c.m0) = _
    rw [entry_regions, g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl,
      show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg, g0_reg]
  have hreg0 : E.regions[0]? = some (rspOf c.m0 - BitVec.ofNat 64 48, 56) := by rw [hregE]; rfl
  have hreg1 : E.regions[1]? = some (c.ps, psSize) := by rw [hregE]; rfl
  have hb1 : E.base 1 = c.ps := Env.base_eq hreg1
  have hb2 : E.base 2 = reg c.m0 .rsi := by
    show ((entry.regions (g0 c.m0))[2]?.map (·.1)).getD 0 = _
    rw [entry_regions]
    exact g0_reg c.m0 .rsi
  have hlo := vec_loads (E := E) he.pre.ps.2.1 hb1
  have hle := he.pre.ps.2.1.1.2.2.2
  have hcapLt := c.h.proof.cap.isLt
  have hwordsE : BytesAt E.mem0 (E.base 2) bs := by rw [hb2]; exact he.words
  have hL : ∀ g' : Nat → BitVec 64, g' 19 = E.load 2 0 8 → g' 20 = E.load 2 8 8 →
      g' 21 = E.load 2 16 8 → Lanes bs g' := fun g' e19 e20 e21 t ht => by
    rw [e19, e20, e21]
    exact ⟨(byteOf_load_bytes (o := 0) hwordsE ht (by rw [he.len]; omega)).trans (by rw [Nat.zero_add]),
      byteOf_load_bytes hwordsE ht (by rw [he.len]; omega),
      byteOf_load_bytes hwordsE ht (by rw [he.len]; omega)⟩
  have h1 := he.pre.stack.1
  have h2 := he.pre.stack.2.1
  have hfb := he.fb_toNat
  have hstk := he.stk_toNat
  have nP := he.pre.nP
  -- what the walk writes before a call or `slot`: the frame, the scratch stack
  have fw : ∀ {Sy : SState} {d : MachineData}, Match E Sy d → writesWithin Sy [(0, 0, 48)] = true →
      SameOutside c.m0.dmem d.dmem (scratch c.m0 S) := fun hm hw =>
    (hm.sameOutside_within hA.wf hw).mono fun a ⟨q, hq, b, sz, hb, hlo', hhi⟩ => by
      rw [List.mem_singleton] at hq
      subst hq
      rw [hreg0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine he.frame_scratch ?_
      rw [inRange_iff (by have := he.nF; unfold NoWrap at this; omega)]
      simp only at hlo' hhi
      omega
  have hfs : ∀ {d : DataMem}, SameOutside c.m0.dmem d (scratch c.m0 S) → FsAt d c.ps c.sponge :=
    fun hso => FsAt.keep he.pre.ps.1 hso fun i hi h =>
      not_inRange_of_apart (Apart.symm he.pre.aSP) nP he.pre.stk_apart.1
        (by simp only [stateSize, psSize] at hi ⊢; omega) (PsPre.scratch_stk h)
  refine At2.walk hp hA wEntry ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  swap
  · -- room for the words: `slot`
    have hso0 := fw hm w1_lim
    have hk : Kept c.m0.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hroom : c.proof.length + 24 ≤ c.h.proof.cap.toNat := by
      have hc1 := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64] at hc1
      rw [hlo.1, hlo.2.2] at hc1
      exact room_of hle hc1
    have hmid := (push_room he.pre hk (hso0.mono fun _ h => .inl h) (hfs hso0) hroom).toRt
    refine slot_exit hp he (to_slot he hA hm hpc room_edge room_cov (by decide) hmid ?_ hlo.2.2
      (hL _ rfl rfl rfl) (hm.df.trans hA.p))
    show BinOp.apply .add .W64 (E.load 1 248 8) (E.load 1 256 8) = _
    rw [hlo.2.1, hlo.2.2]
    rfl
  · -- no room: `do_reserve_and_handle`, then `post`
    have hso0 := fw hm w0_lim
    have hk : Kept c.m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    obtain ⟨rsp0, rdi0, rsi0, rdx0⟩ := call_regs
    have hrsp : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 48 :=
      (hm.regs .rsp _ rsp0).trans ((eval_ptr (sz := 56) hreg0 0).trans (BitVec.add_zero _))
    have hrdi : reg st1.data .rdi = c.ps + BitVec.ofNat 64 proofOff :=
      (hm.regs .rdi _ rdi0).trans (eval_ptr (sz := psSize) hreg1 240)
    have hrsi : (reg st1.data .rsi).toNat = c.proof.length := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi0]
      show (E.load 1 256 8).toNat = _
      rw [hlo.2.2, BitVec.toNat_ofNat]
      omega
    have hrdx : (reg st1.data .rdx).toNat = 24 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx0]
      rfl
    have hr1N : (rspOf st1.data).toNat = (rspOf c.m0).toNat - 48 := by rw [hrsp, hfb]
    have hr1SN : (rspOf st1.data - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - 48 - Sr := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hr1N]
      omega
    have hsc0 : ∀ p, scratch st1.data Sr p → scratch c.m0 S p := fun p h => by
      unfold scratch at h ⊢
      exact inRange_sub h (by rw [hr1SN, hstk]; omega) (by rw [hr1SN, hstk]; omega)
    have hin : ∀ p, scratchRet st1.data Sr p → InRange (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 p :=
      fun p h => by
        unfold scratchRet at h
        exact inRange_sub h (by simp only [stackRegion]; rw [hr1SN, hstk]; omega)
          (by simp only [stackRegion]; rw [hr1SN, hstk]; omega)
    have hpre := reserve_pre he.pre hk (hso0.mono fun _ h => .inl h) (hm.df.trans hA.p)
      (by rw [hr1N]; omega) (by rw [hr1N]; omega) hin hrdi hrsi
    let Rc : BitVec 64 → Prop := fun a => c.σ.own a ∨ scratch st1.data Sr a ∨ InRegions c.old a ∨
      (st1.data.dmem.get? a).isNone
    -- the call's footprint misses the regions
    have nRc : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
        ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i) := by
      have nRcQ : ∀ {q : Region}, Clear c q →
          Apart q.1 q.2 (stackRegion c.m0 S).1 (stackRegion c.m0 S).2 →
          ∀ i < q.2, ¬Rc (q.1 + BitVec.ofNat 64 i) := fun hq hs i hi h => by
        obtain ⟨hnw, hmap, hno, hold⟩ := hq
        rcases h with h | h | ⟨r, hr, h⟩ | h
        · exact hno i hi h
        · exact not_inRange_of_apart hs hnw he.pre.stk_apart.1 hi (PsPre.scratch_stk (hsc0 _ h))
        · exact not_inRange_of_apart (hold r hr) hnw (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hi h
        · have := hk _ (hmap i hi)
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      intro r b n hr i hi
      match r, hr with
      | 0, hr =>
        rw [hreg0, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hin' := he.frame_in (inRange_add _ hi)
        intro h
        rcases h with h | h | ⟨r, hr, h⟩ | h
        · exact he.pre.stkNO _ hin' h
        · unfold scratch InRange at h
          rw [BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hfb, hr1SN] at h
          omega
        · obtain ⟨j, hj, he'⟩ := InRange.exists hin'
          rw [he'] at h
          exact not_inRange_of_apart (he.pre.aSB r (PsPre.old_mem r hr)) he.pre.stk_apart.1
            (he.pre.psBlocks r (PsPre.old_mem r hr)).2 hj h
        · have := hk _ (he.pre.stk_mapped hin')
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      | 1, hr =>
        rw [hreg1, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact nRcQ he.pre.clear_ps (Apart.symm he.pre.aSP) i hi
      | 2, hr =>
        have hr2 : E.regions[2]? = some (reg c.m0 .rsi, 24) := by rw [hregE]; rfl
        rw [hr2, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact nRcQ he.clear_x (Apart.symm (he.pre.stk_apart.2 _ (List.mem_cons_self ..))) i hi
      | r + 3, hr => rw [hregE] at hr; simp at hr
    refine Eventually.bind (At2.callS (Stp := AtStop) (B := post) hA hm hpc (hR c.σ c.h.proof) hpre rfl
      (σ := σWords) (res := []) (resM := []) (p := 3) (lim := [(0, 0, 48)]) (clim := [(1, 240, 256)])
      (cp := []) (Rc := Rc) call_ok fun st2 hq => ?_)
      fun st2 h => h.elim (fun hA2 => post_step hp he hA2) fun hs => .done _ (.inr hs)
    have hq' := hq
    obtain ⟨σ', h', hrp, -, -, -, -, -, -, -, -, -, -, -, hdf2⟩ := hq'
    refine ⟨⟨hrp.frame.mono fun a ha => ?_, fun a ha => ?_, nRc,
      (RtPostGive.keepGive (Gr := fun p => InRegions c.old p) hrp).map_rt
        (f := fun R a => Rc a ∧ (R a ∨ Unm c.m0 a))
        (fun a h => h.elim (fun h => ⟨.inl h, .inl (.inl h)⟩)
          fun h => ⟨.inr (.inr (.inl h)), .inl (.inr h)⟩),
      hrp.regs⟩, (fun _ hc => by cases hc),
      fresh2_none (by decide), (fun _ hq => by cases hq), align_bound he rfl,
      (fun a hh => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) call_cov (hh.elim id False.elim))),
      ⟨push_grow_rt he.pre hk (hso0.mono fun _ h => .inl h) (hfs hso0) hsc0 hrdi hrsi hrdx (by decide) hq,
        hL _ rfl rfl rfl, hdf2⟩⟩
    · rcases ha with h | h | (h | h) | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · rw [hrdi] at h
        refine .inl ⟨(1, 240, 256), List.mem_singleton_self _, c.ps, psSize, hreg1, ?_⟩
        unfold NoWrap at nP
        have hpN : (c.ps + BitVec.ofNat 64 proofOff).toNat = c.ps.toNat + 240 :=
          toNat_add_ofNat _ _ (by simp only [proofOff, psSize] at nP ⊢; omega)
        rw [inRange_iff (by rw [hpN]; simp only [psSize] at nP; omega), hpN] at h
        simp only
        omega
      · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inl (.inr (.inr (.inr h))))
    · rcases ha with h | h | h | h
      · exact .inl (.inl h)
      · refine .inl (.inr (.inl ?_))
        unfold scratch at h
        exact inRange_sub h (by rw [hr1SN, hstk]; omega) (by rw [hr1SN, hstk]; omega)
      · exact .inl (.inr (.inr h))
      · exact .inr (none_of_kept hk h)

/-- **`ProverState::send` meets `SendSpec`** with `S` bytes of stack, given the contract of
`do_reserve_and_handle` with 48 bytes less. -/
theorem send_spec (hp : Placed code k) {rt : Runtime} {Sr : Nat} (hR : ReserveSpec rt Sr) (hSr : Sr + 48 ≤ S) :
    SendSpec rt S := by
  intro σ sponge proof openings h bs m ⟨hpre, hlen, hbs⟩
  have hl : Kraken.label! sendLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  exact entry_step (c := ⟨rt, S, σ, sponge, proof, openings, h, m⟩) hp ⟨hpre, hlen, hbs, by omega⟩ hR hSr
end

end

#guard_axioms send_spec

end ProverAsm.Bus.X64.BalanceCallees.Send
