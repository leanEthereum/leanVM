module

public import ProverAsm.Witness.X64.Tramp.Round.Chi
public meta import ProverAsm.Witness.X64.Tramp.Round.Walks

/-!
# ι of a round on the machine

After χ, ι (directives `iotaEntry` to `roundEnd`) inverts the words of each position `z < 64` whose
bit of the round constant `RC[r - 1]` is set: the loop at `iotaAt` runs RAX over `0 .. 64`, tests
bit RAX of the constant (`bt`) and, if set, XORs the position's 64 bytes with all ones (YMM1, set by
`vpcmpeqd`). The check of the round against 25 at `iotaEntry` and the bounds check of the position
against 1600 never fail.

- `iotaPart r a C k`: word `k` of the state after the loop's first `a` positions, from χ's `C`;
- `IotaOk`: the machine at the loop's head, position `a`;
- `iota_entry`: from `iotaEntry` to the loop's head, position 0;
- `iota_step`: an iteration, to the head at the next position or out at `roundEnd`;
- `iota_loop`: from the loop's head to `roundEnd`, every position done.
-/

namespace ProverAsm.Witness.X64.Tramp.Round

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open LeanVM.Parameters (keccakRC)
open ProverAsm.Statement.Keccak (rcLabel)

@[expose] public section

/-- Bit `z` of the round constant of round `r`. -/
def rcBitOf (r z : Nat) : Bool := (keccakRC.getD (r - 1) 0).toBitVec.getLsbD z

/-- Word `k` of the state after ι's first `a` positions, from the words `C`: inverted when its
position is one of them and its bit of the round constant is set. -/
def iotaPart (r a : Nat) (C : Buf) (k : Nat) : UInt64 :=
  if k / 8 < a ∧ rcBitOf r (k / 8) = true then ~~~ C k else C k

/-- The registers ι's loop changes. -/
def iotaRegs : List Reg64 := [.rax, .rcx, .rdx, .rdi]

theorem mem_iotaKept {r : Reg64} (h : r ∉ iotaRegs) : r ∈ iotaKept := by
  cases r <;> simp_all [iotaRegs, iotaKept]

section
variable [Kraken.Labels]

/-- The address of the round constant of round `r`. -/
def rcWordAddr (r : Nat) : BitVec 64 :=
  (Kraken.label! rcLabel).toBitVec + BitVec.ofNat 64 (8 * (r - 1))

/-- **At ι's loop's head**, position `a`, round `r`: RAX `a`, RCX 64, R13 `r`, RSP the frame `f`
whose first word is the state's address; the round constant at its label; the state (102400
bytes) apart from the frame's word and the constant; word `k` of the state `iotaPart r a C k`. -/
structure IotaOk (m : MachineData) (st f : BitVec 64) (r a : Nat) (C : Buf) : Prop where
  ha : a ≤ 64
  hr1 : 1 ≤ r
  hr : r ≤ 24
  rax : reg m .rax = BitVec.ofNat 64 a
  rcx : reg m .rcx = 64#64
  r13 : reg m .r13 = BitVec.ofNat 64 r
  rsp : rspOf m = f
  frame : WordBytes m.dmem f st
  frameNw : NoWrap f 8
  rc : WordBytes m.dmem (rcWordAddr r) (keccakRC.getD (r - 1) 0).toBitVec
  rcNw : NoWrap (rcWordAddr r) 8
  stMap : Mapped m.dmem st 102400
  stNw : NoWrap st 102400
  apartF : Apart st 102400 f 8
  apartRc : Apart st 102400 (rcWordAddr r) 8
  words : ∀ k < 12800, WordBytes m.dmem (st + BitVec.ofNat 64 (8 * k)) (iotaPart r a C k).toBitVec

/-- What ι keeps of the state `m` it starts from: memory but the state's bytes, the registers but
`iotaRegs`, the mapped bytes, the direction flag. -/
def IotaFrame (st : BitVec 64) (m d : MachineData) : Prop :=
  SameOutside m.dmem d.dmem (InRange st 102400) ∧ (∀ r, r ∉ iotaRegs → reg d r = reg m r) ∧
    Kept m.dmem d.dmem ∧ d.df = m.df

/-- ι's loop's regions: position `a`'s 64 bytes of the state, the round constant, the frame's
first word. -/
def rlRegions (st f : BitVec 64) (r a : Nat) : List (BitVec 64 × Nat) :=
  [(st + BitVec.ofNat 64 (64 * a), 64), (rcWordAddr r, 8), (f, 8)]

/-- ι's loop's ghosts: the position, the round, the state's address. -/
def rlVars (st : BitVec 64) (r a : Nat) (j : Nat) : BitVec 64 :=
  if j = 40 then BitVec.ofNat 64 a else if j = 41 then BitVec.ofNat 64 r else st

/-- ι's loop's environment. -/
def rlEnv (m : MachineData) (st f : BitVec 64) (r a : Nat) : Env :=
  rlT.env m (rlRegions st f r a) (rlVars st r a)

/-- ι's entry's environment. -/
def r0Env (m : MachineData) (r : Nat) : Env := r0T.env m [] fun _ ↦ BitVec.ofNat 64 r

end

end

public section

variable [Host] {k : Nat}

theorem onesLane_eval (env : Env) (j : Nat) : (onesLane j).eval env = BitVec.allOnes 64 := by
  simp only [onesLane, Sym.eval, SBool.eval, CmpOp.apply, beq_self_eq_true, ite_true]
  rfl

omit [Host] in
/-- ι's loop's head, at the last position, is the round's ι. -/
theorem iotaPart_64 (r : Nat) (C : Buf) (k : Nat) :
    iotaPart r 64 C k = ProverAsm.Model.KeccakGkr.Witness.iota r C k := by
  rw [show k = 8 * (k / 8) + k % 8 by omega, ProverAsm.Model.KeccakGkr.Witness.iota_at _ _
    (Nat.mod_lt _ (by decide)), iotaPart, rcBitOf]
  simp only [show (8 * (k / 8) + k % 8) / 8 = k / 8 by omega]

/-- A 64-bit comparison of two values below `2 ^ 64`. -/
theorem eval_cmp_eq2 {env : Env} {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 x y).eval env = decide (a = b) := by
  simp only [SBool.eval, CmpOp.apply, hx, hy, low_W64]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

theorem eval_cmp_ult {env : Env} {x y : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (hy : y.eval env = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .ult .W64 x y).eval env = decide (a < b) := by
  simp only [SBool.eval, CmpOp.apply, hx, hy, low_W64, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [Host] in
/-- A byte of a word apart from the state is not the state's. -/
theorem not_inRange_of_apart {st x : BitVec 64} (hap : Apart st 102400 x 8) (hnw : NoWrap st 102400)
    (hx : NoWrap x 8) {t : Nat} (ht : t < 8) : ¬ InRange st 102400 (x + BitVec.ofNat 64 t) := by
  unfold Apart NoWrap at *
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **ι's loop's head again**, at position `a'`: the memory outside the state as it was, the
registers RAX, RCX, R13 and RSP, the state's words. -/
theorem IotaOk.next {m d : MachineData} {st f : BitVec 64} {r a a' : Nat} {C : Buf}
    (h : IotaOk m st f r a C) (ha' : a' ≤ 64) (hs : SameOutside m.dmem d.dmem (InRange st 102400))
    (hk : Kept m.dmem d.dmem) (hrax : reg d .rax = BitVec.ofNat 64 a') (hrcx : reg d .rcx = 64#64)
    (h13 : reg d .r13 = reg m .r13) (hsp : rspOf d = rspOf m)
    (hw : ∀ k < 12800, WordBytes d.dmem (st + BitVec.ofNat 64 (8 * k)) (iotaPart r a' C k).toBitVec) :
    IotaOk d st f r a' C where
  ha := ha'
  hr1 := h.hr1
  hr := h.hr
  rax := hrax
  rcx := hrcx
  r13 := h13.trans h.r13
  rsp := hsp.trans h.rsp
  frame := h.frame.congr fun _ ht ↦ hs _ (not_inRange_of_apart h.apartF h.stNw h.frameNw ht)
  frameNw := h.frameNw
  rc := h.rc.congr fun _ ht ↦ hs _ (not_inRange_of_apart h.apartRc h.stNw h.rcNw ht)
  rcNw := h.rcNw
  stMap i hi := hk _ (h.stMap i hi)
  stNw := h.stNw
  apartF := h.apartF
  apartRc := h.apartRc
  words := hw

theorem iota_entry (hp : Placed code k) {m : MachineData} {r : Nat} (hr : r ≤ 24)
    (h13 : reg m .r13 = BitVec.ofNat 64 r) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + iotaAt) ∧
      reg s.data .rax = 0#64 ∧ reg s.data .rcx = 64#64 ∧
      (∀ p, s.data.dmem.get? p = m.dmem.get? p) ∧ (∀ r, r ∉ iotaRegs → reg s.data r = reg m r) ∧
      s.data.df = m.df) ⟨m, Host.addrOf (k + iotaEntry)⟩ := by
  have hwf : (r0Env m r).WFRo :=
    Tpl.wf_of (fun e he ↦ by simp at he) (fun _ _ _ _ _ _ _ _ hb _ ↦ by simp at hb)
  have hv : (Sym.var 41).eval (r0Env m r) = BitVec.ofNat 64 r := rfl
  have hm0 : Match (r0Env m r) r0T.S m := by
    refine Tpl.match_of (by simp [RegionsOk, r0T]) (fun p hp ↦ ?_) (by simp [r0T]) (fun p hp ↦ ?_)
      (by simp [r0T]) (by simp [r0T]) (by simp [r0T])
    · simp only [r0T, List.mem_singleton] at hp
      subst hp
      exact h13
    · simp only [r0T, List.mem_singleton] at hp
      subst hp
      show (BitVec.ofNat 64 r).toNat < 25
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  refine walk_then hp wR0 hwf ⟨trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨_, hcs, _⟩ ↦ ?_, fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩, trivial⟩
  · -- The round is not 25.
    have hc : decide (r = 25) = true := by
      rw [← eval_cmp_eq2 hv (rfl : (Sym.lit 25).eval (r0Env m r) = BitVec.ofNat 64 25) (by omega)
        (by omega)]
      exact hcs.1
    simp only [decide_eq_true_eq] at hc
    omega
  · obtain ⟨hax, hcx, hmem, hk⟩ := wR0_regs
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) p (by simp)
    refine ⟨hm.regs .rax _ hax, hm.regs .rcx _ hcx, hsame, fun q hq ↦ ?_, hm.df⟩
    have := hm.regs q _ (hk q (mem_iotaKept hq))
    by_cases h13' : q = .r13
    · subst h13'
      rw [h13]
      exact this
    · simp only [h13', ↓reduceIte] at this
      exact this

theorem rl_rcAddr (m : MachineData) (st f : BitVec 64) {r : Nat} (a : Nat) (hr1 : 1 ≤ r) :
    rcAddr.eval (rlEnv m st f r a) = rcWordAddr r + BitVec.ofInt 64 0 := by
  simp only [rcAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, rcWordAddr, BitVec.ofInt_ofNat,
    BitVec.add_zero]
  rw [show (rlEnv m st f r a).vars 41 = BitVec.ofNat 64 r from rfl]
  apply BitVec.eq_of_toNat_eq
  -- Rewrites only: a `simp` with `BitVec.toNat_ofNat` here makes the kernel's check run out of memory.
  have h8 : (8#64).toNat = 8 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat r 64,
    BitVec.toNat_ofNat 18446744073709551608 64, BitVec.toNat_add, BitVec.toNat_ofNat (8 * (r - 1)) 64,
    h8]
  show (((Kraken.label! rcLabel).toBitVec.toNat + r % 2 ^ 64 * 8 % 2 ^ 64) % 2 ^ 64 +
      18446744073709551608 % 2 ^ 64) % 2 ^ 64 =
    ((Kraken.label! rcLabel).toBitVec.toNat + 8 * (r - 1) % 2 ^ 64) % 2 ^ 64
  have := (Kraken.label! rcLabel).toBitVec.isLt
  omega

theorem rl_posAddr (m : MachineData) (st f : BitVec 64) (r a : Nat) :
    posAddr.eval (rlEnv m st f r a) = (st + BitVec.ofNat 64 (64 * a)) + BitVec.ofInt 64 0 := by
  simp only [posAddr, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  rw [show (rlEnv m st f r a).vars 50 = st from rfl,
    show (rlEnv m st f r a).vars 40 = BitVec.ofNat 64 a from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show Width.W64.bits = 64 from rfl]
  omega

theorem rl_match {m : MachineData} {st f : BitVec 64} {r a : Nat} {C : Buf} (h : IotaOk m st f r a C) :
    Match (rlEnv m st f r a) rlT.S m := by
  refine Tpl.match_of (by simp [RegionsOk, rlRegions, rlT]) (fun p hp ↦ ?_) (by simp [rlT])
    (by simp [rlT]) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
  · simp only [rlT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf m = f + BitVec.ofInt 64 0
      rw [h.rsp]; simp
    · exact h.r13
    · exact h.rax
    · exact h.rcx
  · simp only [rlT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact rl_rcAddr m st f a h.hr1
    · exact rl_posAddr m st f r a
  · simp only [rlT, List.mem_singleton] at hw
    subst hw
    show m.dmem.get? (f + BitVec.ofNat 64 (0 + i)) = some (byteOf st i)
    rw [Nat.zero_add]
    exact h.frame i hi
  · simp only [rlT, List.mem_singleton] at hp
    subst hp
    intro j hj
    have : j < 8 := by change 64 * j < 512 at hj; omega
    simp only [vlaneAt, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range this,
      Option.map_some, Option.getD_some]
    rfl

theorem iota_step (hp : Placed code k) {m : MachineData} {st f : BitVec 64} {r a : Nat} {C : Buf}
    (h : IotaOk m st f r a C) :
    Eventually (step1 Host.exe) (fun s ↦ IotaFrame st m s.data ∧
      ((s.pc = Host.addrOf (k + iotaAt) ∧ a < 64 ∧ IotaOk s.data st f r (a + 1) C) ∨
        (s.pc = Host.addrOf (k + roundEnd) ∧ a = 64 ∧ IotaOk s.data st f r 64 C))) ⟨m, Host.addrOf (k + iotaAt)⟩ := by
  have ha := h.ha
  have hr := h.hr
  have hstnw := h.stNw
  unfold NoWrap at hstnw
  have e0 : (st + BitVec.ofNat 64 (64 * a)).toNat = st.toNat + 64 * a := toNat_add_ofNat _ _ (by omega)
  have hwf : (rlEnv m st f r a).WFRo := by
    refine Tpl.wf_of (fun e he ↦ ?_) (fun q q' b b' n n' hro hne hb hb' ↦ ?_)
    · simp only [rlRegions, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨fun i hi ↦ by rw [addr_add]; exact h.stMap _ (by omega),
          show (st + BitVec.ofNat 64 (64 * a)).toNat + 64 ≤ 2 ^ 64 by omega⟩
      · exact ⟨h.rc.mapped, h.rcNw⟩
      · exact ⟨h.frame.mapped, h.frameNw⟩
    · have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [rlRegions, List.length_cons, List.length_nil] at hlt
      have hq : q = 0 := by
        rcases q with _ | _ | _ | q
        · rfl
        all_goals first
          | omega
          | exact absurd (by simp [rlT]) hro
      subst hq
      simp only [rlRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have h1 := h.apartRc
      have h2 := h.apartF
      unfold Apart at h1 h2 ⊢
      rw [e0]
      rcases q' with _ | _ | _ | q'
      · exact absurd rfl hne
      all_goals simp only [rlRegions, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb'
      all_goals first
        | (obtain ⟨rfl, rfl⟩ := hb'; omega)
        | exact hb'.elim
  have hv40 : (Sym.var 40).eval (rlEnv m st f r a) = BitVec.ofNat 64 a := rfl
  have hv41 : (Sym.var 41).eval (rlEnv m st f r a) = BitVec.ofNat 64 r := rfl
  have hm0 := rl_match h
  -- The round constant's bit at position `a`.
  have hrc : (rlEnv m st f r a).load 1 0 8 = (keccakRC.getD (r - 1) 0).toBitVec :=
    load_of_wordBytes fun t ht ↦ by rw [Nat.zero_add]; exact h.rc t ht
  have hbit : a < 64 → (SBool.cmp .bit .W64 (.load 1 0 8) (.var 40)).eval (rlEnv m st f r a) =
      rcBitOf r a := fun ha' ↦ by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hrc, rcBitOf]
    show (keccakRC.getD (r - 1) 0).toBitVec.getLsbD ((BitVec.ofNat 64 a).toNat % 64) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (SBool.cmp .eq .W64 (.lit 64) (.var 40)).eval (rlEnv m st f r a) = decide (64 = a) :=
    eval_cmp_eq2 rfl hv40 (by omega) (by omega)
  have h1600 : (SBool.cmp .ult .W64 (.var 40) (.lit 1600)).eval (rlEnv m st f r a) = decide (a < 1600) :=
    eval_cmp_ult hv40 rfl (by omega) (by omega)
  obtain ⟨hax0, h130, hsp0, hcx0, hax1, hcx1, hax3, hcx3, hkept, hsp1, hsp3, h131, h133⟩ := wRL_regs
  -- The registers ι keeps, at a leaf.
  have keep : ∀ {S : SState} {d : MachineData}, Match (rlEnv m st f r a) S d →
      (∀ r ∈ iotaKept, r ≠ .rsp → r ≠ .r13 → S.reg r = some (.reg r)) →
      S.reg .rsp = some (.ptr 2 0) → S.reg .r13 = some (.var 41) →
      ∀ q, q ∉ iotaRegs → reg d q = reg m q := fun {S d} hm hk hsp h13 q hq ↦ by
    by_cases e1 : q = .rsp
    · subst e1; exact Match.reg_eq hm0 hm (rfl : rlT.S.reg .rsp = _) hsp
    by_cases e2 : q = .r13
    · subst e2; exact Match.reg_eq hm0 hm (rfl : rlT.S.reg .r13 = _) h13
    exact hm.regs q _ (hk q (mem_iotaKept hq) e1 e2)
  refine walk_then hp wRL hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨_, hcs, _⟩ ↦ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · -- Out: the last position.
    have hc : decide (64 = a) = true := by rw [← h64]; exact hcs.1
    simp only [decide_eq_true_eq] at hc
    subst hc
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, wRL_nil.1]) p (by simp)
    have hk := keep hm (fun q hq h1 h2 ↦ (hkept q hq h1 h2).1) hsp0 h130
    refine ⟨⟨fun p _ ↦ hsame p, hk, fun p hp ↦ by rw [hsame]; exact hp, hm.df⟩, .inr ⟨hpc, rfl, ?_⟩⟩
    exact h.next (Nat.le_refl _) (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      (hm.regs .rax _ hax0) (hm.regs .rcx _ hcx0) (hk .r13 (by simp [iotaRegs]))
      (hk .rsp (by simp [iotaRegs])) fun k hk' ↦ (h.words k hk').congr fun t _ ↦ hsame _
  · -- The bit is clear: the next position, nothing written.
    have hc64 : decide (64 = a) = false := by rw [← h64]; exact hcs.2.1
    simp only [decide_eq_false_iff_not] at hc64
    have hb : (!rcBitOf r a) = true := by rw [← hbit (by omega)]; exact hcs.1
    simp only [Bool.not_eq_true'] at hb
    have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
      hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, wRL_nil.2]) p (by simp)
    have hk := keep hm (fun q hq h1 h2 ↦ (hkept q hq h1 h2).2.1) hsp1 h131
    refine ⟨⟨fun p _ ↦ hsame p, hk, fun p hp ↦ by rw [hsame]; exact hp, hm.df⟩, .inl ⟨hpc, by omega, ?_⟩⟩
    refine h.next (by omega) (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      ((hm.regs .rax _ hax1).trans (eval_add_lit hv40 1)) (hm.regs .rcx _ hcx1)
      (hk .r13 (by simp [iotaRegs])) (hk .rsp (by simp [iotaRegs])) fun k hk' ↦ ?_
    have e : iotaPart r (a + 1) C k = iotaPart r a C k := by
      unfold iotaPart
      by_cases hka : k / 8 = a
      · rw [hka] at *; simp [hb]
      · simp only [show k / 8 < a + 1 ↔ k / 8 < a by omega]
    rw [e]
    exact (h.words k hk').congr fun t _ ↦ hsame _
  · -- The bounds check: the position is below 1600.
    have hc : (!decide (a < 1600)) = true := by rw [← h1600]; exact hcs.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    omega
  · -- The bit is set: the position's words inverted.
    have hc64 : decide (64 = a) = false := by rw [← h64]; exact hcs.2.2.1
    simp only [decide_eq_false_iff_not] at hc64
    have hb : (!rcBitOf r a) = false := by rw [← hbit (by omega)]; exact hcs.2.1
    simp only [Bool.not_eq_false'] at hb
    have hk := keep hm (fun q hq h1 h2 ↦ (hkept q hq h1 h2).2.2) hsp3 h133
    have hkept' : Kept m.dmem s.data.dmem := hm.kept_ro hwf
    -- The iteration writes only the position's 64 bytes.
    have hsame0 : SameOutside m.dmem s.data.dmem (InRange (st + BitVec.ofNat 64 (64 * a)) 64) := by
      refine (hm.sameOutside_within hwf wRL_within).mono fun x ⟨p, hp, b, sz, hb', h1, h2⟩ ↦ ?_
      simp only [List.mem_singleton] at hp
      subst hp
      simp only [rlEnv, Tpl.env, Env.ofMachine, rlRegions, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at h1 h2
      rw [inRange_iff (by omega)]
      omega
    have hsame : SameOutside m.dmem s.data.dmem (InRange st 102400) := hsame0.mono fun x hx ↦ by
      rw [inRange_iff (by omega)] at hx
      rw [inRange_iff hstnw]
      omega
    -- Byte `i` of the position, inverted.
    have hflip : ∀ i < 64, s.data.dmem.get? (st + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 i) =
        some (byteOf (~~~ iotaPart r a C (8 * a + i / 8)).toBitVec (i % 8)) := fun i hi ↦ by
      rw [hm.mem 0 _ 64 rfl i hi]
      unfold memByte
      rw [wRL_bytes i hi]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, onesLane_eval, BitVec.allOnes_xor]
      rw [load_of_wordBytes (x := (iotaPart r a C (8 * a + i / 8)).toBitVec) fun t ht ↦ by
        show m.dmem.get? (st + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 (8 * (i / 8) + t)) = _
        rw [addr_add]
        exact (h.words _ (by omega)).get (by omega) ht]
      rfl
    have hult65 := eval_cmp_ult (env := rlEnv m st f r a) (eval_add_lit hv40 1)
      (rfl : (Sym.lit 65).eval (rlEnv m st f r a) = BitVec.ofNat 64 65) (by omega) (by omega)
    refine ⟨⟨hsame, hk, hkept', hm.df⟩, .inl ⟨hpc, by omega, ?_⟩⟩
    refine h.next (by omega) hsame hkept' ((hm.regs .rax _ hax3).trans (eval_add_lit hv40 1)) ?_
      (hk .r13 (by simp [iotaRegs])) (hk .rsp (by simp [iotaRegs])) fun k hk' ↦ ?_
    · refine (hm.regs .rcx _ hcx3).trans ?_
      have hc : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var 40) (.lit 1)) (.lit 65))).eval
          (rlEnv m st f r a) = false := by
        show (!_) = false
        rw [hult65]
        simp only [Bool.not_eq_false', decide_eq_true_eq]
        omega
      simp only [Sym.eval, hc, Bool.false_eq_true, ↓reduceIte]
    · by_cases hka : k / 8 = a
      · have e : iotaPart r (a + 1) C k = ~~~ iotaPart r a C (8 * a + (k - 8 * a)) := by
          rw [show 8 * a + (k - 8 * a) = k by omega]
          unfold iotaPart
          simp [hka, hb]
        rw [e]
        intro t ht
        have := hflip (8 * (k - 8 * a) + t) (by omega)
        rw [show (8 * (k - 8 * a) + t) / 8 = k - 8 * a by omega,
          show (8 * (k - 8 * a) + t) % 8 = t by omega, addr_add] at this
        rw [addr_add, show 8 * k + t = 64 * a + (8 * (k - 8 * a) + t) by omega, this]
      · have e : iotaPart r (a + 1) C k = iotaPart r a C k := by
          unfold iotaPart
          simp only [show k / 8 < a + 1 ↔ k / 8 < a by omega]
        rw [e]
        refine (h.words k hk').congr fun t ht ↦ hsame0 _ fun hin ↦ ?_
        rw [inRange_iff (by omega), e0, addr_add, toNat_add_ofNat _ _ (by omega)] at hin
        omega

omit [Host] in
theorem IotaFrame.trans {st : BitVec 64} {m₁ m₂ m₃ : MachineData} (h₁ : IotaFrame st m₁ m₂)
    (h₂ : IotaFrame st m₂ m₃) : IotaFrame st m₁ m₃ :=
  ⟨(h₁.1.trans h₂.1).mono fun _ h ↦ h.elim id id, fun r hr ↦ (h₂.2.1 r hr).trans (h₁.2.1 r hr),
    fun p hp ↦ h₂.2.2.1 p (h₁.2.2.1 p hp), h₂.2.2.2.trans h₁.2.2.2⟩

/-- **ι's loop**, from position `a = 64 - n`: the machine reaches the round's end with ι's
words. -/
theorem iota_loop (hp : Placed code k) {st f : BitVec 64} {r : Nat} {C : Buf} : ∀ (n : Nat)
    {m : MachineData} {a : Nat}, a + n = 64 → IotaOk m st f r a C →
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + roundEnd) ∧
      IotaOk s.data st f r 64 C ∧ IotaFrame st m s.data) ⟨m, Host.addrOf (k + iotaAt)⟩ := by
  intro n
  induction n with
  | zero =>
    intro m a hn h
    refine (iota_step hp h).mono fun s ⟨hf, hs⟩ ↦ ?_
    rcases hs with ⟨-, ha, -⟩ | ⟨hpc, -, h'⟩
    · omega
    · exact ⟨hpc, h', hf⟩
  | succ n ih =>
    intro m a hn h
    refine (iota_step hp h).bind fun s ⟨hf, hs⟩ ↦ ?_
    obtain ⟨d, pc⟩ := s
    rcases hs with ⟨hpc, -, h'⟩ | ⟨-, ha, -⟩
    · simp only at hpc
      subst hpc
      exact (ih (by omega) h').mono fun s ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hf.trans h3⟩
    · omega

end

end ProverAsm.Witness.X64.Tramp.Round
