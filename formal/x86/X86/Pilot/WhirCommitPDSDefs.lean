module

public import X86.Pilot.WhirCommitPDDefs

/-!
# `stable_pcs::whir::commit_words`: the cuts of `transform`

`transform(data, n_lanes, log_inv_rate, leaves, hash)` past `written`: `split` (`Args.split`, the first layer from
`log_inv_rate` with 128 blocks, or `log_inv_rate` for a codeword below `CHUNK`), then `top_layers` (layers
`log_inv_rate..split` on each block of layer `log_inv_rate`: `ticG`, `Args.cwT`), then each block of layer `split`.

The cuts: `H282` (past the division `len / n_lanes`), `H308 j` (the search for `split` at layer `j`), `T328`
(`top_layers`' entry, `split > log_inv_rate`), `L421` (`.LWhir_commit_words_41efdcb8_69`: the blocks' `Vec` next, the codeword
`cwT`). The steps: `S1Ok` (`A272` to `H282`), `S2Ok` (to the blocks, or the search), `S3Ok` (a turn of the search),
`TopOk` (`top_layers`, `New_call_26`'s dispatch), `RestLOk` (the blocks, the tree, the return). `restA_of`:
`RestAOk` from them, the search by the layers left.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

/-- `transform`'s `split`: `log_inv_rate` below `CHUNK` words, else the first layer from it with `2^7` blocks, or
`log_domain`. -/
def Args.split (a : Args) : Nat := if a.cwLen < 16384 then a.lir else max a.lir (min 7 a.ld)

/-- The first `g` layers of `transform_in_cache` on a block of `nn * 2^r` words (`TransformCache.tic` cut after
`g` layers). -/
def ticG (tw : Nat → BitVec 64 → BitVec 64) (nn : Nat) :
    Nat → Nat → Nat → BitVec 64 → (Nat → BitVec 64) → Nat → BitVec 64
  | 0, _, _, _, f => f
  | _ + 1, 0, _, _, f => f
  | g + 1, r + 1, L, x, f => fun i =>
    if i < nn * 2 ^ r then ticG tw nn g r (L + 1) (x + x) (fun j => fwdU (f j) (f (j + nn * 2 ^ r)) (tw L x)) i
    else ticG tw nn g r (L + 1) (x + x + 1) (fun j => fwdV (f j) (f (j + nn * 2 ^ r)) (tw L x)) (i - nn * 2 ^ r)

/-- **The codeword after `top_layers`**: layers `log_inv_rate..split` on each block of layer `log_inv_rate`. -/
def Args.cwT (a : Args) (i : Nat) : BitVec 64 :=
  ticG (fun L x => twP a.ld L x) a.rw (a.split - a.lir) (a.ld - a.lir) a.lir (BitVec.ofNat 64 (i / a.blk))
    (fun j => a.cw0 (i / a.blk * a.blk + j)) (i % a.blk)

theorem cwT_of {a : Args} (h : a.split = a.lir) (i : Nat) : a.cwT i = a.cw0 i := by
  unfold Args.cwT
  rw [h, Nat.sub_self]
  simp only [ticG]
  rw [Nat.div_add_mod' i a.blk]

section
variable [XHostV] [AllocModel]

/-- The codeword's block: allocated in this run, apart from the leaves and the rows. -/
structure CwB (m : MachineData) (d : DataMem) (p : BitVec 64) : Prop where
  db : Blk m.dmem d p (32768 * (argsOf m).items)
  aL : Apart p (32768 * (argsOf m).items) (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  aR : (fw m d 112).toNat ≠ 0 → Apart p (32768 * (argsOf m).items) (fw m d 120) (8 * (fw m d 112).toNat)

/-- What `transform`'s cuts keep: the frame, `MFix`, `n_lanes` at `G + 200` and `G + 304`, the codeword's block at
R15, its items in R12, `isize::MAX & !7` in R14. -/
structure QF (SX : Nat) (m : MachineData) (st : MachineState) : Prop where
  fx : Fx SX m st.data
  mf : MFix m st.data.dmem
  rsp : rspOf st.data = G m
  nl : fw m st.data.dmem 200 = BitVec.ofNat 64 (argsOf m).rw
  cb : CwB m st.data.dmem (st.data.regs.get64 .r15)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).items
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 9223372036854775800

/-- **What the cuts past `top_layers` keep**: `Fx` but the reused argument words. -/
structure Fx2 (SX : Nat) (m : MachineData) (d : MachineData) : Prop where
  cf : CallFrame m (G m) (ws m) d
  fr : SameOutside m.dmem d.dmem (Xf SX m)
  lv : ∀ q, (m.dmem.get? q).isSome → live d.dmem q = live m.dmem q
  w192 : fw m d.dmem 192 = reg m .rcx
  w280 : fw m d.dmem 280 = outOf m
  rg : RegInv m.dmem → RegInv d.dmem

omit [XHostV] in
theorem Fx.fx2 {SX : Nat} {m d : MachineData} (h : Fx SX m d) : Fx2 SX m d := by
  refine ⟨h.cf, h.fr, h.lv, ?_, ?_, h.rg⟩
  · exact h.ew (192, reg m .rcx) (by unfold etbl; simp)
  · exact h.ew (280, outOf m) (by unfold etbl; simp)

/-- **`MFix` but `log_domain`'s frame word** (`G + 64`, reused by `top_layers`). -/
structure MFix2 (m : MachineData) (d : DataMem) : Prop where
  hs : StAt m d 864 (argsOf m).hst
  rb : fw m d 1064 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  im : fw m d 1072 = BitVec.ofNat 64 (argsOf m).img
  lb : Blk m.dmem d (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  lz : ∀ t < 2 ^ (argsOf m).ld, ∀ j < 4, word d (fw m d 176 + BitVec.ofNat 64 (32 * t + 8 * j)) = 0
  ln : fw m d 184 = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  lw : fw m d 272 = reg m .r8
  ha : fw m d 288 = G m + BitVec.ofNat 64 864
  rc : nRows (argsOf m).ld ≤ (fw m d 112).toNat
  cb : 8 * (fw m d 112).toNat < 2 ^ 63
  rl : fw m d 128 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  dm : fw m d 136 = BitVec.ofNat 64 (argsOf m).ld
  rbk : (fw m d 112).toNat ≠ 0 → Blk m.dmem d (fw m d 120) (8 * (fw m d 112).toNat)
  ap : (fw m d 112).toNat ≠ 0 → Apart (fw m d 120) (8 * (fw m d 112).toNat) (fw m d 176) (32 * 2 ^ (argsOf m).ld)
  rows : ∀ i < (argsOf m).ld, RowsAt (argsOf m).ld d (fw m d 120) i

omit [XHostV] in
theorem MFix.m2 {m : MachineData} {d : DataMem} (h : MFix m d) : MFix2 m d :=
  ⟨h.hs, h.rb, h.im, h.lb, h.lz, h.ln, h.lw, h.ha, h.rc, h.cb, h.rl, h.dm, h.rbk, h.ap, h.rows⟩

/-- **`QF` past `top_layers`**: `Fx2` (the argument words `G + 8`, `G + 56`, `G + 72` reused) and `MFix2`. -/
structure QF2 (SX : Nat) (m : MachineData) (st : MachineState) : Prop where
  fx : Fx2 SX m st.data
  mf : MFix2 m st.data.dmem
  rsp : rspOf st.data = G m
  nl : fw m st.data.dmem 200 = BitVec.ofNat 64 (argsOf m).rw
  cb : CwB m st.data.dmem (st.data.regs.get64 .r15)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (argsOf m).items
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 9223372036854775800

omit [XHostV] in
theorem QF.q2 {SX : Nat} {m : MachineData} {st : MachineState} (h : QF SX m st) : QF2 SX m st :=
  ⟨h.fx.fx2, h.mf.m2, h.rsp, h.nl, h.cb, h.r12, h.r14⟩

/-- The codeword's words, `f`. -/
def CwAt (m : MachineData) (st : MachineState) (f : Nat → BitVec 64) : Prop :=
  ∀ w < (argsOf m).cwLen, word st.data.dmem (st.data.regs.get64 .r15 + BitVec.ofNat 64 (8 * w)) = f w

/-- **Past `len / n_lanes`**: RAX `2^log_domain`. -/
structure H282 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 282)
  qf : QF SX m st
  n304 : fw m st.data.dmem 304 = BitVec.ofNat 64 (argsOf m).rw
  cw : CwAt m st (argsOf m).cw0
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 (2 ^ (argsOf m).ld)
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (argsOf m).rw
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen

/-- **The search for `split` at layer `j`**: the layers from `log_inv_rate` below `j` have fewer than `2^7`
blocks. -/
structure H308 (SX k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 308)
  qf : QF SX m st
  n304 : fw m st.data.dmem 304 = BitVec.ofNat 64 (argsOf m).rw
  cw : CwAt m st (argsOf m).cw0
  big : 16384 ≤ (argsOf m).cwLen
  lo : (argsOf m).lir ≤ j
  hi : j ≤ (argsOf m).ld
  sm : j = (argsOf m).lir ∨ j ≤ 7
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (argsOf m).ld
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).lir
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (argsOf m).rw
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **`top_layers`' entry**: `split > log_inv_rate` at `G + 208`, `log_inv_rate` at `G + 312`, the slab
`n_lanes << (log_domain - split)` in R8. -/
structure T328 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 328)
  qf : QF SX m st
  n304 : fw m st.data.dmem 304 = BitVec.ofNat 64 (argsOf m).rw
  n208 : fw m st.data.dmem 208 = BitVec.ofNat 64 (argsOf m).split
  n312 : fw m st.data.dmem 312 = BitVec.ofNat 64 (argsOf m).lir
  cw : CwAt m st (argsOf m).cw0
  sl : (argsOf m).lir < (argsOf m).split
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).split)
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 (argsOf m).split
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (argsOf m).lir
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (argsOf m).rw
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 ((argsOf m).rw * 2 ^ ((argsOf m).ld - (argsOf m).split))
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

/-- **Before the blocks** (`.LWhir_commit_words_41efdcb8_69`): the codeword `cwT`, `split` at `G + 208`. -/
structure L421 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 421)
  qf : QF2 SX m st
  n304 : fw m st.data.dmem 304 = BitVec.ofNat 64 (argsOf m).rw
  n208 : fw m st.data.dmem 208 = BitVec.ofNat 64 (argsOf m).split
  cw : CwAt m st (argsOf m).cwT
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).split)
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 ((argsOf m).rw * 2 ^ ((argsOf m).ld - (argsOf m).split))
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen
  r13 : st.data.regs.get64 .r13 = fw m st.data.dmem 176

def S1Ok (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, A272 SX k m st → Eventually stepX (H282 SX k m) st

def S2Ok (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, H282 SX k m st →
    Eventually stepX (fun st' => L421 SX k m st' ∨ H308 SX k m (argsOf m).lir st') st

def S3Ok (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ j st, H308 SX k m j st →
    Eventually stepX (fun st' => H308 SX k m (j + 1) st' ∨ L421 SX k m st' ∨ T328 SX k m st') st

def TopOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, T328 SX k m st → Eventually stepX (L421 SX k m) st

def RestLOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, L421 SX k m st → Eventually stepX (Ret SX m) st

/-- The search for `split`: from layer `j`, to the blocks or the top layers. -/
theorem loopS {SX k : Nat} (h3 : S3Ok SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ n j st, (argsOf m).ld + 1 - j = n → H308 SX k m j st →
      Eventually stepX (fun st' => L421 SX k m st' ∨ T328 SX k m st') st := by
  intro n
  induction n with
  | zero => intro j st hn hH; exact absurd hH.hi (by omega)
  | succ n ih =>
    intro j st hn hH
    refine (h3 m hpre j st hH).bind fun s1 h1 => ?_
    rcases h1 with h1 | h1
    · exact ih (j + 1) s1 (by have := h1.hi; omega) h1
    · exact .done _ h1

/-- **`RestAOk` from the steps.** -/
theorem restA_of {SX k : Nat} (h1 : S1Ok SX k) (h2 : S2Ok SX k) (h3 : S3Ok SX k) (ht : TopOk SX k)
    (hr : RestLOk SX k) : RestAOk SX k :=
  fun m hpre st hA => (h1 m hpre st hA).bind fun s1 hH => (h2 m hpre s1 hH).bind fun s2 h2' => by
    have hL : Eventually stepX (L421 SX k m) s2 := by
      rcases h2' with h | h
      · exact .done _ h
      · refine (loopS h3 hpre _ _ s2 rfl h).bind fun s3 h3' => ?_
        rcases h3' with h | h
        · exact .done _ h
        · exact ht m hpre s3 h
    exact hL.bind fun s3 h => hr m hpre s3 h

end

end

end X86.Pilot.WhirCommit
