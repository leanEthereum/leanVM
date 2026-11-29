module

public import X86.Pilot.NC13Steps2

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the task loop's contract

Block `b`'s task loop runs its tasks `bLo m b .. bHi m b` from the task head (directive 58) back to it, or after the
last task on to the block's tail, `memcpy`'s entry from directive 382. `TaskOk` states one turn of that loop over its
head (`At58`) and its exit (`AtT`); the spec (`NC13Spec`) takes it as a hypothesis. The empty range leaves `block`'s
return (`NC13Steps3.bstep`) for `AtT` directly, so `AtT` is also the exit of a block without tasks.

Frame offsets are from `G m` (RSP is `G m + 32` at both cuts, so `n(%rsp)` is offset `n + 32`).
-/

namespace X86.Pilot.NC13Task

open X86.Sym X86.Cfg X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Steps2

@[expose] public section

/-! ## The messages so far -/

/-- Block `b`'s messages after its tasks before `task`: tree `t`, coefficient `c`, word `w`. -/
def msgTo (m : MachineData) (b task t c w : Nat) : BitVec 64 :=
  (List.range' (bLo m b) (task - bLo m b)).foldl (fun x u => x ^^^ accSum (treeAcc m t u c) w) 0

theorem msgTo_lo (m : MachineData) (b t c w : Nat) : msgTo m b (bLo m b) t c w = 0 := by
  simp only [msgTo, Nat.sub_self, List.range'_zero, List.foldl_nil]

theorem msgTo_hi (m : MachineData) (b t c w : Nat) : msgTo m b (bHi m b) t c w = blkMsg m b t c w := rfl

/-- A task's sums XORed in. -/
theorem msgTo_succ (m : MachineData) {b task : Nat} (h : bLo m b ≤ task) (t c w : Nat) :
    msgTo m b (task + 1) t c w = msgTo m b task t c w ^^^ accSum (treeAcc m t task c) w := by
  unfold msgTo
  rw [show task + 1 - bLo m b = task - bLo m b + 1 by omega, List.range'_concat, List.foldl_append,
    show bLo m b + 1 * (task - bLo m b) = task by omega]
  rfl

/-! ## What the loop has written -/

/-- The bytes written before task `task` of block `b`: blocks `s..b`'s and the stack (`Fr`), and block `b`'s groups
of the tasks before `task`. -/
def FrT (m : MachineData) (b task : Nat) (p : BitVec 64) : Prop :=
  Fr m b p ∨ ∃ task' t j, task' < task ∧ Grp m b task' t j ∧ InRange (grA m t task' j) 1024 p

/-- Block `b` up to task `task`: its index in range, the bytes written (`FrT`), blocks `s..b` done (`Prog`), and the
groups of block `b`'s tasks before `task` as the Rust leaves them. -/
structure Done (m : MachineData) (b task : Nat) (d : DataMem) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  frame : SameOutside m.dmem d (FrT m b task)
  prog : Prog m d b
  grp : ∀ task' t j, task' < task → Grp m b task' t j → ∀ q < 128,
    word d (grA m t task' j + BitVec.ofNat 64 (8 * q)) = grpW m t task' j q

/-- The task loop's frame constants, written by directives 38 to 57: `b` (136), the views (144), `bHi` (152), the
trees (168), `r`'s value (184), `&eq` (192), `&r` (200), `&span` (208), `&chunk` (216). -/
structure Cst2 (m : MachineData) (b : Nat) (d : DataMem) : Prop where
  c136 : fwd m d 136 = BitVec.ofNat 64 b
  c144 : fwd m d 144 = viewsP m
  c152 : fwd m d 152 = BitVec.ofNat 64 (bHi m b)
  c168 : fwd m d 168 = treesP m
  c184 : fwd m d 184 = rP m + BitVec.ofNat 64 32
  c192 : fwd m d 192 = eqPP m
  c200 : fwd m d 200 = rP m
  c208 : fwd m d 208 = spanP m
  c216 : fwd m d 216 = chunkP m

section
variable [Host]

/-- **The task head** (58) of task `task` of block `b`: RBX `task`, inside the block's range; RSP `G m + 32`, RBP,
the caller's frame words and the prologue's constants (`Base`); the loop's constants (`Cst2`); the messages at frame
offset `512 + 64 t + 16 c + 8 w` the fold over the tasks before (`msgTo`); what is written and done (`Done`). -/
structure At58 (k : Nat) (m : MachineData) (b task : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 58)
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 task
  lo : bLo m b ≤ task
  hi : task < bHi m b
  base : Base m st
  c2 : Cst2 m b st.data.dmem
  msg : ∀ t < 3, ∀ c < 4, ∀ w < 2, fwd m st.data.dmem (512 + 64 * t + 16 * c + 8 * w) = msgTo m b task t c w
  dn : Done m b task st.data.dmem

/-- **The block's tail** (the first `memcpy`'s entry, from directive 382, back at 383): the call's registers (the
destination `G m + 1312`, the source `G m + 512`, 192 bytes, RSP `G m + 24`), RBX block `b`'s output, R14 `b + 1`,
R15 the destination, RBP, the caller's frame words, the prologue's constants, the messages at frame offset
`512 + 64 t + 16 c + 8 w` block `b`'s (`blkMsg`), and every task of the block done (`Done` at `bHi m b`). -/
structure AtT (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Labels.label "memcpy"
  ret : X86.retOf st.data = Host.addrOf (k + 383)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 24
  rdi : st.data.regs.get64 .rdi = G m + BitVec.ofNat 64 1312
  rsi : st.data.regs.get64 .rsi = G m + BitVec.ofNat 64 512
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 192
  rbx : st.data.regs.get64 .rbx = outA m b
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (b + 1)
  r15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 1312
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem
  msg : ∀ t < 3, ∀ c < 4, ∀ w < 2, fwd m st.data.dmem (512 + 64 * t + 16 * c + 8 * w) = blkMsg m b t c w
  dn : Done m b (bHi m b) st.data.dmem

/-- **One turn of the task loop**, the hypothesis the spec takes: from task `task`'s head (directive 58), its three
trees' messages summed in and its groups written, to the next task's head, or, after the block's last task, to the
block's tail (directive 382 calling `memcpy`). Its proof takes the callees' contracts (`memset`, `known`,
`mul_unreduced`, `Acc8::reduce`, `SplitEq::lanes`, `add_message`). -/
def TaskOk (k : Nat) : Prop :=
  ∀ m, PreX m → ∀ b task st, At58 k m b task st →
    Eventually (step1 Host.exe) (fun st' => At58 k m b (task + 1) st' ∨ AtT k m b st') st

end

/-! ## Kept by writes to the stack -/

theorem frT_wr {m : MachineData} {b task : Nat} {p : BitVec 64} (h : FrT m b task p) : Wr m p := by
  rcases h with h | ⟨task', t, j, -, hg, h⟩
  · exact fr_wr h
  · exact .inr (.inl ⟨b, task', t, j, hg, h⟩)

section
variable [Host]

/-- A group's word, kept by writes to the stack. -/
theorem grp_keep {m : MachineData} (hpre : PreX m) {b task t j : Nat} (hg : Grp m b task t j) {q : Nat}
    (hq : q < 128) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → InRange (Z m) 8200 p) :
    word d' (grA m t task j + BitVec.ofNat 64 (8 * q)) = word d (grA m t task j + BitVec.ofNat 64 (8 * q)) := by
  have k0 := hpre.kNw
  have ha := hpre.zGrp b task t j hg
  have hn := hpre.gNw b task t j hg
  unfold NoWrap at k0 hn
  unfold Apart at ha
  have e : (grA m t task j + BitVec.ofNat 64 (8 * q)).toNat = (grA m t task j).toNat + 8 * q :=
    toNat_add_ofNat _ _ (by omega)
  refine keepW hf (by rw [e]; omega) fun p hp => ?_
  have h := hX p hp
  rw [inRange_iff (by omega)] at h
  rw [e]
  omega

/-- A word of an object the walks read keeps its entry value (`envKeep` over `FrT`). -/
theorem envKeepT {m : MachineData} (hpre : Pre m) {b task : Nat} {d : DataMem}
    (hf : SameOutside m.dmem d (FrT m b task)) {q : BitVec 64 × Nat} (hq : q ∈ env0 m) {o : Nat} (ho : o + 8 ≤ q.2) :
    word d (q.1 + BitVec.ofNat 64 o) = word m.dmem (q.1 + BitVec.ofNat 64 o) := by
  obtain ⟨-, hn, ha⟩ := envQ hpre hq
  have k0 := hpre.kNw
  unfold NoWrap at hn k0
  unfold Apart at ha
  have e : (q.1 + BitVec.ofNat 64 o).toNat = q.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine keepW hf (by rw [e]; omega) fun p hp => ?_
  rw [e]
  by_cases hz : InRange (Z m) 8200 p
  · rw [inRange_iff (by omega)] at hz
    omega
  · have h := (hpre.wAp p (frT_wr hp) hz).1 q hq
    rw [inRange_iff (by omega)] at h
    omega

/-- `Done`, kept by writes to the stack. -/
theorem done_keep {m : MachineData} (hpre : PreX m) {b task : Nat} {d d' : DataMem} (hD : Done m b task d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (Z m) 8200 p) :
    Done m b task d' :=
  ⟨hD.ge, hD.lt, (hD.frame.trans hf).mono fun q hq => hq.elim id fun h => .inl (.inr (.inr (hX q h))),
    prog_keep hpre (Nat.le_of_lt hD.lt) hD.prog hf hX,
    fun task' t j h1 hg q hq => (grp_keep hpre hg hq hf hX).trans (hD.grp task' t j h1 hg q hq)⟩

end

end

end X86.Pilot.NC13Task
