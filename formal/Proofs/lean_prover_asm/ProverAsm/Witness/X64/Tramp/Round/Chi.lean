module

public import ProverAsm.Witness.X64.Tramp.Round.Walks
public import ProverAsm.Witness.X64.Tramp.Round.Words
public meta import ProverAsm.Witness.X64.Tramp.Round.Walks

/-!
# χ of a round on the machine

After `linear`, `u` holds the round's linear map's words `U`; χ (directives `chiAt` to
`iotaEntry`) writes word `k` of the state as `chiWord U k`, lane by lane (RDX, the lane loop at
`chiAt`), 64 bytes at a time (R8, the word loop at `chiInner`): the lane's words of `u` (RCX), XOR the
complement of lane `L + 1` along the row (RSI) AND lane `L + 2` (RDI), into the state (RAX). The lane
loop's head computes RSI and RDI (`headWalk_ok`).

- `ChiMem d st u U n`: the state and `u` data memory, apart, `u` holding `U` and the state's first
  `n` words χ's;
- `HeadOk`, `InnerOk`: the machine at the lane loop's head, at the word loop's head;
- `head_step`: from the lane loop's head to the word loop's;
- `inner_step`: an iteration of the word loop, back to its head, to the lane loop's next lane, or
  out after the last;
- `chi_spec`: from the lane loop's first lane, the machine reaches ι's entry with every word of the
  state χ's, memory changed only in the state.
-/

namespace ProverAsm.Witness.X64.Tramp.Round

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Witness.X64.Lanes
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0
open ProverAsm.Model.KeccakGkr.Witness (Buf)
open LeanVM.Protocol.Verifier (keccakAlong)

@[expose] public section

/-- Word `k` of χ on the words `U`: the word, XOR the complement of the word of the position one
along the row AND the word two along. -/
def chiWord (U : Buf) (k : Nat) : UInt64 :=
  U k ^^^ (~~~ U (8 * keccakAlong (k / 8) 1 + k % 8) &&& U (8 * keccakAlong (k / 8) 2 + k % 8))

/-- The registers χ's loops change. -/
def chiRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rdi, .r8]

theorem mem_chiKept {r : Reg64} (h : r ∉ chiRegs) : r ∈ chiKept := by
  cases r <;> simp_all [chiRegs, chiKept]

/-- **χ's memory**: the state (`st`) and `u`, 102400 bytes each, apart, not wrapping, the state
data memory, `u` holding the words `U` and the state's first `n` words χ's. -/
structure ChiMem (d : DataMem) (st u : BitVec 64) (U : Buf) (n : Nat) : Prop where
  stMap : Mapped d st 102400
  stNw : NoWrap st 102400
  uNw : NoWrap u 102400
  apart : Apart st 102400 u 102400
  uw : ∀ k < 12800, WordBytes d (u + BitVec.ofNat 64 (8 * k)) (U k).toBitVec
  done : ∀ k < n, WordBytes d (st + BitVec.ofNat 64 (8 * k)) (chiWord U k).toBitVec

/-- **At the lane loop's head**, lane `L`: RAX and RCX the lane's words of the state and of `u`
plus 32, RDX the lane, R12 `u + 32`, R14 zero, the lanes before it done. -/
structure HeadOk (m : MachineData) (st u : BitVec 64) (U : Buf) (L : Nat) : Prop where
  hL : L < 25
  rax : reg m .rax = st + BitVec.ofNat 64 (32 + 4096 * L)
  rcx : reg m .rcx = u + BitVec.ofNat 64 (32 + 4096 * L)
  rdx : reg m .rdx = BitVec.ofNat 64 L
  r12 : reg m .r12 = u + 32#64
  r14 : reg m .r14 = 0
  mem : ChiMem m.dmem st u U (512 * L)

/-- **At the word loop's head**, lane `L`, offset `c`: as at the lane loop's head, RSI and RDI the
words of lanes `L + 1` and `L + 2` along the row plus 32, R8 the offset, the words before it done. -/
structure InnerOk (m : MachineData) (st u : BitVec 64) (U : Buf) (L c : Nat) : Prop where
  hL : L < 25
  hc : c < 4096
  hc64 : c % 64 = 0
  rax : reg m .rax = st + BitVec.ofNat 64 (32 + 4096 * L)
  rcx : reg m .rcx = u + BitVec.ofNat 64 (32 + 4096 * L)
  rsi : reg m .rsi = u + BitVec.ofNat 64 (32 + 4096 * alongLane L 1)
  rdi : reg m .rdi = u + BitVec.ofNat 64 (32 + 4096 * alongLane L 2)
  r8 : reg m .r8 = BitVec.ofNat 64 c
  rdx : reg m .rdx = BitVec.ofNat 64 L
  r12 : reg m .r12 = u + 32#64
  r14 : reg m .r14 = 0
  mem : ChiMem m.dmem st u U (512 * L + c / 8)

/-- What a piece of χ keeps of the state `m` it starts from: memory but the state's bytes, the
registers but `chiRegs`, the mapped bytes, the direction flag. -/
def ChiFrame (st : BitVec 64) (m d : MachineData) : Prop :=
  SameOutside m.dmem d.dmem (InRange st 102400) ∧ (∀ r, r ∉ chiRegs → reg d r = reg m r) ∧
    Kept m.dmem d.dmem ∧ d.df = m.df

section
variable [Kraken.Labels]

/-- The lane loop's head's environment: region 0 `u`. -/
def hEnv (m : MachineData) (u : BitVec 64) (L : Nat) : Env := (hT L).env m [(u, 102400)] fun _ ↦ 0

/-- The word loop's regions: the 64 bytes at offset `c` of lane `L` of the state, and of lanes `L`,
`L + 1`, `L + 2` along the row of `u`. -/
def iRegions (st u : BitVec 64) (L c : Nat) : List (BitVec 64 × Nat) :=
  [(st + BitVec.ofNat 64 (4096 * L + c), 64), (u + BitVec.ofNat 64 (4096 * L + c), 64),
    (u + BitVec.ofNat 64 (4096 * alongLane L 1 + c), 64),
    (u + BitVec.ofNat 64 (4096 * alongLane L 2 + c), 64)]

/-- The word loop's ghosts: RAX, RCX, RSI, RDI, the offset and the lane. -/
def iVars (m : MachineData) (L c : Nat) (j : Nat) : BitVec 64 :=
  if j = 30 then reg m .rax else if j = 31 then reg m .rcx else if j = 32 then reg m .rsi
  else if j = 33 then reg m .rdi else if j = 34 then BitVec.ofNat 64 c else BitVec.ofNat 64 L

/-- The word loop's environment. -/
def iEnv (m : MachineData) (st u : BitVec 64) (L c : Nat) : Env :=
  iT.env m (iRegions st u L c) (iVars m L c)

end

end

public section

/-! ## Addresses and memory -/

theorem addr_lit (x : BitVec 64) (a b : Nat) :
    BitVec.ofNat 64 a + (x + BitVec.ofNat 64 b) = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm b a]

/-- A byte of a word whose bytes are known, at an address computed another way. -/
theorem WordBytes.get {d : DataMem} {a x : BitVec 64} {N : Nat} (h : WordBytes d (a + BitVec.ofNat 64 N) x)
    {M t : Nat} (hM : M = N + t) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 M) = some (Sym.byteOf x t) := by
  subst hM
  rw [← addr_add]
  exact h t ht

theorem WordBytes.congr {d d' : DataMem} {a x : BitVec 64} (h : WordBytes d a x)
    (he : ∀ t < 8, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) :
    WordBytes d' a x := fun t ht ↦ (he t ht).trans (h t ht)

/-- The words of `u`, mapped. -/
theorem ChiMem.uMap {d : DataMem} {st u : BitVec 64} {U : Buf} {n : Nat} (h : ChiMem d st u U n) :
    Mapped d u 102400 := fun i hi ↦ by
  rw [(h.uw (i / 8) (by omega)).get (show i = 8 * (i / 8) + i % 8 by omega) (by omega)]
  rfl

/-- **χ's memory after a write in the state**: the bytes outside the state as they were, the
state's first `n` words χ's. -/
theorem ChiMem.of_same {d d' : DataMem} {st u : BitVec 64} {U : Buf} {n n' : Nat}
    (h : ChiMem d st u U n) (hs : SameOutside d d' (InRange st 102400)) (hk : Kept d d')
    (hdone : ∀ k < n', WordBytes d' (st + BitVec.ofNat 64 (8 * k)) (chiWord U k).toBitVec) :
    ChiMem d' st u U n' where
  stMap i hi := hk _ (h.stMap i hi)
  stNw := h.stNw
  uNw := h.uNw
  apart := h.apart
  uw k hk' := (h.uw k hk').congr fun t ht ↦ hs _ fun hin ↦ by
    have := h.apart
    have := h.stNw
    have := h.uNw
    unfold Apart NoWrap at *
    rw [inRange_iff (by omega), addr_add, toNat_add_ofNat _ _ (by omega)] at hin
    omega
  done := hdone

theorem ChiFrame.trans {st : BitVec 64} {m₁ m₂ m₃ : MachineData} (h₁ : ChiFrame st m₁ m₂)
    (h₂ : ChiFrame st m₂ m₃) : ChiFrame st m₁ m₃ :=
  ⟨(h₁.1.trans h₂.1).mono fun _ h ↦ h.elim id id, fun r hr ↦ (h₂.2.1 r hr).trans (h₁.2.1 r hr), fun p hp ↦ h₂.2.2.1 p (h₁.2.2.1 p hp),
    h₂.2.2.2.trans h₁.2.2.2⟩

end

/-! ## The lane loop's head -/

public section
variable [Host] {k : Nat}

omit [Host] in
theorem headOk_spec {L : Nat} {o : Option (List Leaf)} (h : headOk L o = true) :
    ∃ S, o = some [⟨[], S, .at 673⟩] ∧ S.mem = [] ∧
      S.reg .rsi = some (.ptr 0 ((32 + 4096 * alongLane L 1 : Nat) : Int)) ∧
      S.reg .rdi = some (.ptr 0 ((32 + 4096 * alongLane L 2 : Nat) : Int)) ∧
      S.reg .r8 = some (.lit 0) ∧
      ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → S.reg r = (hT L).S.reg r := by
  unfold headOk at h
  split at h
  · rename_i S
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨hm, hsi⟩, hdi⟩, h8⟩, hr⟩ := h
    refine ⟨S, rfl, hm, hsi, hdi, h8, fun r h1 h2 h3 ↦ ?_⟩
    have := hr r (mem_allRegs r)
    simp only [decide_eq_true_eq, h1, h2, h3, or_self, false_or] at this
    exact this
  · cases h

omit [Host] in
/-- The lane loop's head's template's registers. -/
theorem hT_reg (L : Nat) (r : Reg64) : (hT L).S.reg r = some (if r = .rdx then .lit L
    else if r = .r12 then .ptr 0 32 else if r = .r14 then .lit 0 else .reg r) := by
  cases r <;> rfl

omit [Host] in
theorem head_wf {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat} (h : HeadOk m st u U L) :
    (hEnv m u L).WFRo := by
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro _ hb _ ↦ ?_)
  · simp only [List.mem_singleton] at he
    subst he
    exact ⟨h.mem.uMap, h.mem.uNw⟩
  · have : r = 0 := by
      rcases r with _ | r
      · rfl
      · simp at hb
    subst this
    simp [hT] at hro

theorem head_match {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat} (h : HeadOk m st u U L) :
    Match (hEnv m u L) (hT L).S m := by
  refine Tpl.match_of (by simp [RegionsOk, hT]) (fun p hp ↦ ?_) (by simp [hT]) (by simp [hT])
    (by simp [hT]) (by simp [hT]) (by simp [hT])
  simp only [hT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact h.rdx
  · show reg m .r12 = _
    rw [h.r12]
    rfl
  · exact h.r14

/-- **The lane loop's head**: to the word loop's head, offset `0`, nothing written. -/
theorem head_step (hp : Placed code k) {m : MachineData} {st u : BitVec 64} {U : Buf} {L : Nat}
    (h : HeadOk m st u U L) :
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + chiInner) ∧
      InnerOk s.data st u U L 0 ∧ ChiFrame st m s.data) ⟨m, Host.addrOf (k + chiAt)⟩ := by
  obtain ⟨S, hw, hmem, hsi, hdi, h8, hr⟩ := headOk_spec (headWalk_ok L h.hL)
  have hwf := head_wf h
  have hm0 := head_match h
  refine walk_then hp hw hwf ⟨trivial, trivial⟩ rfl hm0 ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ⟨hpc, ?_⟩,
    trivial⟩
  -- Nothing written, the registers but RSI, RDI and R8 kept.
  have hsame : ∀ p, s.data.dmem.get? p = m.dmem.get? p := fun p ↦
    hm.sameOutside_within hwf (lim := []) (by simp [writesWithin, hmem]) p (by simp)
  have hkeep : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → reg s.data r = reg m r := fun r h1 h2 h3 ↦
    Match.reg_eq hm0 hm (hT_reg L r) ((hr r h1 h2 h3).trans (hT_reg L r))
  have hptr : ∀ N : Nat, (Sym.ptr 0 (N : Int)).eval (hEnv m u L) = u + BitVec.ofNat 64 N := fun N ↦ by
    show u + BitVec.ofInt 64 (N : Int) = _
    rw [BitVec.ofInt_natCast]
  refine ⟨⟨h.hL, by decide, rfl, (hkeep .rax (by decide) (by decide) (by decide)).trans h.rax,
    (hkeep .rcx (by decide) (by decide) (by decide)).trans h.rcx, ?_, ?_, ?_,
    (hkeep .rdx (by decide) (by decide) (by decide)).trans h.rdx,
    (hkeep .r12 (by decide) (by decide) (by decide)).trans h.r12,
    (hkeep .r14 (by decide) (by decide) (by decide)).trans h.r14, ?_⟩,
    (fun p _ ↦ hsame p), (fun r hr' ↦ hkeep r (fun e ↦ hr' (by simp [e, chiRegs]))
      (fun e ↦ hr' (by simp [e, chiRegs])) (fun e ↦ hr' (by simp [e, chiRegs]))),
    hm.kept_ro hwf, hm.df⟩
  · exact (hm.regs .rsi _ hsi).trans (hptr _)
  · exact (hm.regs .rdi _ hdi).trans (hptr _)
  · exact hm.regs .r8 _ h8
  · exact h.mem.of_same (fun p _ ↦ hsame p) (fun p hp ↦ by rw [hsame]; exact hp)
      fun k hk ↦ (h.mem.done k (by omega)).congr fun t _ ↦ hsame _

/-! ## The word loop -/

theorem chiSym_eval (env : Env) (o : Nat) :
    (chiSym o).eval env = (~~~ env.load 2 o 8 &&& env.load 3 o 8) ^^^ env.load 1 o 8 := by
  simp [chiSym, Sym.eval, BinOp.apply, UnOp.apply]

/-- A 64-bit equality of a value and a literal, both below `2 ^ 64`. -/
theorem eval_cmp_eq {env : Env} {x : Sym} {a b : Nat} (hx : x.eval env = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (SBool.cmp .eq .W64 x (.lit b)).eval env = decide (a = b) := by
  simp only [SBool.eval, CmpOp.apply, hx, Sym.eval, low_W64]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    exact h this

theorem eval_add_lit {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (b : Nat) :
    (Sym.bin .add .W64 x (.lit b)).eval env = BitVec.ofNat 64 (a + b) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.ofNat_add]

theorem eval_lit_add {env : Env} {x : Sym} {a : Nat} (hx : x.eval env = BitVec.ofNat 64 a) (b : Nat) :
    (Sym.bin .add .W64 (.lit b) x).eval env = BitVec.ofNat 64 (b + a) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.ofNat_add]

omit [Host] in
/-- The position `k` along the row from lane `L`, slice `z`. -/
theorem keccakAlong_lane {L z : Nat} (hz : z < 64) (k : Nat) :
    keccakAlong (64 * L + z) k = 64 * alongLane L k + z := by
  simp only [keccakAlong, alongLane]
  omega

omit [Host] in
theorem inner_wf {m : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat} (h : InnerOk m st u U L c) :
    (iEnv m st u L c).WFRo := by
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hm := h.mem
  have hA1 : alongLane L 1 < 25 := by simp only [alongLane]; omega
  have hA2 : alongLane L 2 < 25 := by simp only [alongLane]; omega
  have hst := hm.stNw
  have hu := hm.uNw
  have hap := hm.apart
  unfold NoWrap Apart at *
  -- A range of 64 bytes at offset `o` of the state or of `u`.
  have hsub : ∀ {a : BitVec 64} {o : Nat}, a.toNat + 102400 ≤ 2 ^ 64 → o + 64 ≤ 102400 →
      Mapped m.dmem a 102400 → Mapped m.dmem (a + BitVec.ofNat 64 o) 64 ∧
        NoWrap (a + BitVec.ofNat 64 o) 64 := fun ha ho hmap ↦
    ⟨fun i hi ↦ by rw [addr_add]; exact hmap _ (by omega),
      by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [iRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hsub hst (by omega) hm.stMap
    · exact hsub hu (by omega) hm.uMap
    · exact hsub hu (by omega) hm.uMap
    · exact hsub hu (by omega) hm.uMap
  · have hlt := (List.getElem?_eq_some_iff.mp hb).1
    simp only [iRegions, List.length_cons, List.length_nil] at hlt
    have hr : r = 0 := by
      rcases r with _ | _ | _ | _ | r
      · rfl
      all_goals first
        | omega
        | exact absurd (by simp [iT]) hro
    subst hr
    simp only [iRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    rcases r' with _ | _ | _ | _ | r'
    · exact absurd rfl hne
    all_goals simp only [iRegions, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at hb'
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := hb'; rw [toNat_add_ofNat _ _ (by omega)]; omega)
      | exact hb'.elim

theorem inner_match {m : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat} (h : InnerOk m st u U L c) :
    Match (iEnv m st u L c) iT.S m := by
  -- `x + 32 + 4096·L` and the offset `c`: the region at `4096·L + c`, plus 32.
  have hal : ∀ (x : BitVec 64) (B : Nat), x + BitVec.ofNat 64 (32 + B) + BitVec.ofNat 64 c =
      (x + BitVec.ofNat 64 (B + c)) + BitVec.ofInt 64 32 := fun x B ↦ by
    rw [addr_add, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, addr_add,
      show 32 + B + c = B + c + 32 by omega]
  refine Tpl.match_of (by simp [RegionsOk, iRegions, iT]) (fun p hp ↦ ?_) (by simp [iT])
    (by simp [iT]) (fun p hp ↦ ?_) (by simp [iT]) (by simp [iT])
  · simp only [iT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact h.r8
    · exact h.rdx
  · simp only [iT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show reg m .rax + BitVec.ofNat 64 c = _
      rw [h.rax]; exact hal st _
    · show reg m .rcx + BitVec.ofNat 64 c = _
      rw [h.rcx]; exact hal u _
    · show reg m .rsi + BitVec.ofNat 64 c = _
      rw [h.rsi]; exact hal u _
    · show reg m .rdi + BitVec.ofNat 64 c = _
      rw [h.rdi]; exact hal u _

omit [Host] in
/-- A word of `u` as the iteration loads it, from region `r` at `u + B`. -/
theorem inner_load {m : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat} (h : InnerOk m st u U L c)
    {r B k' : Nat} (hb : (iEnv m st u L c).base r = u + BitVec.ofNat 64 B) (q : Nat)
    (hk' : k' < 12800) (hB : B + 8 * q = 8 * k') :
    (iEnv m st u L c).load r (8 * q) 8 = (U k').toBitVec :=
  load_of_wordBytes fun t ht ↦ by
    rw [hb, addr_add]
    exact (h.mem.uw k' hk').get (by omega) ht

/-- **An iteration's bytes**: byte `i` of the 64 it writes is χ's. -/
theorem inner_byte {m d : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat} (h : InnerOk m st u U L c)
    {S : SState} (hm : Match (iEnv m st u L c) S d) (hS : S.mem = wI.S0.mem) {i : Nat} (hi : i < 64) :
    d.dmem.get? (st + BitVec.ofNat 64 (4096 * L + c) + BitVec.ofNat 64 i) =
      some (Sym.byteOf (chiWord U (512 * L + c / 8 + i / 8)).toBitVec (i % 8)) := by
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hA1 : alongLane L 1 < 25 := by simp only [alongLane]; omega
  have hA2 : alongLane L 2 < 25 := by simp only [alongLane]; omega
  rw [hm.mem 0 _ 64 rfl i hi]
  unfold memByte
  rw [hS, wI_bytes i hi]
  simp only
  -- Position `j = 64·L + c / 64`, word `q = i / 8`.
  have hj : (512 * L + c / 8 + i / 8) / 8 = 64 * L + c / 64 := by omega
  have hq : (512 * L + c / 8 + i / 8) % 8 = i / 8 := by omega
  rw [chiSym_eval, inner_load h (r := 1) rfl (i / 8) (by omega) (show 4096 * L + c + 8 * (i / 8) =
      8 * (512 * L + c / 8 + i / 8) by omega),
    inner_load h (r := 2) rfl (i / 8) (k' := 8 * keccakAlong (64 * L + c / 64) 1 + i / 8)
      (by rw [keccakAlong_lane (by omega)]; omega) (by rw [keccakAlong_lane (by omega)]; omega),
    inner_load h (r := 3) rfl (i / 8) (k' := 8 * keccakAlong (64 * L + c / 64) 2 + i / 8)
      (by rw [keccakAlong_lane (by omega)]; omega) (by rw [keccakAlong_lane (by omega)]; omega),
    chiWord, hj, hq]
  congr 2
  simp only [UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not]
  exact BitVec.xor_comm _ _

/-- **An iteration's memory**: the next 8 words of the state χ's, the rest as it was. -/
theorem inner_mem {m d : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat} (h : InnerOk m st u U L c)
    {S : SState} (hm : Match (iEnv m st u L c) S d) (hS : S.mem = wI.S0.mem) :
    ChiMem d.dmem st u U (512 * L + c / 8 + 8) ∧ SameOutside m.dmem d.dmem (InRange st 102400) ∧
      Kept m.dmem d.dmem ∧ d.df = m.df := by
  have hwf := inner_wf h
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hnw := h.mem.stNw
  unfold NoWrap at hnw
  have e0 : (st + BitVec.ofNat 64 (4096 * L + c)).toNat = st.toNat + (4096 * L + c) :=
    toNat_add_ofNat _ _ (by omega)
  -- The iteration writes only its 64 bytes of the state.
  have hsame0 : SameOutside m.dmem d.dmem (InRange (st + BitVec.ofNat 64 (4096 * L + c)) 64) := by
    have hw : writesWithin S [(0, 0, 64)] = true := by
      have := wI_within
      unfold writesWithin at this ⊢
      rwa [hS]
    refine (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [iEnv, Tpl.env, Env.ofMachine, iRegions, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    rw [inRange_iff (by omega)]
    omega
  have hsame : SameOutside m.dmem d.dmem (InRange st 102400) := hsame0.mono fun a ha ↦ by
    rw [inRange_iff (by omega)] at ha
    rw [inRange_iff hnw]
    omega
  have hkept : Kept m.dmem d.dmem := hm.kept_ro hwf
  refine ⟨h.mem.of_same hsame hkept fun k' hk' ↦ ?_, hsame, hkept, hm.df⟩
  by_cases hlt : k' < 512 * L + c / 8
  · refine (h.mem.done k' hlt).congr fun t ht ↦ hsame0 _ fun hin ↦ ?_
    have hk8 : 8 * k' + t < 102400 := by have := h.mem; omega
    rw [inRange_iff (by omega), addr_add, e0, toNat_add_ofNat st (8 * k' + t) (by omega)] at hin
    omega
  · intro t ht
    have hq := inner_byte h hm hS (i := 8 * (k' - (512 * L + c / 8)) + t) (by omega)
    rw [addr_add] at hq
    rw [addr_add, show 8 * k' + t = 4096 * L + c + (8 * (k' - (512 * L + c / 8)) + t) by omega, hq,
      show 512 * L + c / 8 + (8 * (k' - (512 * L + c / 8)) + t) / 8 = k' by omega,
      show (8 * (k' - (512 * L + c / 8)) + t) % 8 = t by omega]

/-- **An iteration of the word loop**: back to its head at the next offset; or, after the lane's
last, to the lane loop's head at the next lane; or, after the last lane's, to ι's entry. -/
theorem inner_step (hp : Placed code k) {m : MachineData} {st u : BitVec 64} {U : Buf} {L c : Nat}
    (h : InnerOk m st u U L c) :
    Eventually (step1 Host.exe) (fun s ↦ ChiFrame st m s.data ∧
      ((s.pc = Host.addrOf (k + chiInner) ∧ InnerOk s.data st u U L (c + 64)) ∨
        (s.pc = Host.addrOf (k + chiAt) ∧ c + 64 = 4096 ∧ HeadOk s.data st u U (L + 1)) ∨
        (s.pc = Host.addrOf (k + iotaEntry) ∧ L = 24 ∧ c + 64 = 4096 ∧
          ChiMem s.data.dmem st u U 12800)))
      ⟨m, Host.addrOf (k + chiInner)⟩ := by
  have hwf := inner_wf h
  have hm0 := inner_match h
  have hL := h.hL
  have hc := h.hc
  have hc64 := h.hc64
  have hv34 : (Sym.var 34).eval (iEnv m st u L c) = BitVec.ofNat 64 c := rfl
  have hv35 : (Sym.var 35).eval (iEnv m st u L c) = BitVec.ofNat 64 L := rfl
  -- The conditions: the word loop's end (`c + 64 = 4096`), the lane loop's (`L + 1 = 25`).
  have hc0 : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.var 34)) (.lit 4096)).eval
      (iEnv m st u L c) = decide (64 + c = 4096) :=
    eval_cmp_eq (eval_lit_add hv34 64) (by omega) (by omega)
  have hc1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 35) (.lit 1)) (.lit 25)).eval
      (iEnv m st u L c) = decide (L + 1 = 25) :=
    eval_cmp_eq (eval_add_lit hv35 1) (by omega) (by omega)
  -- At a leaf: the frame, the registers χ keeps, R8 the next offset.
  have leaf : ∀ (S : SState) (d : MachineData), Match (iEnv m st u L c) S d → S.mem = wI.S0.mem →
      (∀ r ∈ chiKept, S.reg r = some (.reg r)) →
      S.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) →
      ChiMem d.dmem st u U (512 * L + c / 8 + 8) ∧ ChiFrame st m d ∧
        reg d .r12 = u + 32#64 ∧ reg d .r14 = 0 ∧ reg d .r8 = BitVec.ofNat 64 (c + 64) :=
    fun S d hm hS hk h8 ↦ by
      obtain ⟨hmem, hsame, hkept, hdf⟩ := inner_mem h hm hS
      have hkeep : ∀ r, r ∉ chiRegs → reg d r = reg m r := fun r hr ↦
        hm.regs r _ (hk r (mem_chiKept hr))
      refine ⟨hmem, ⟨hsame, hkeep, hkept, hdf⟩, (hkeep .r12 (by simp [chiRegs])).trans h.r12,
        (hkeep .r14 (by simp [chiRegs])).trans h.r14, ?_⟩
      refine (hm.regs .r8 _ h8).trans ?_
      rw [eval_lit_add hv34 64, Nat.add_comm]
  have hS1 : ∀ r ∈ chiKept, wI.S1.reg r = some (.reg r) := wI_regs1.2.2.2.2
  have h81 : wI.S1.reg .r8 = some (.bin .add .W64 (.lit 64) (.var 34)) := wI_regs1.2.2.1
  have hadd : ∀ (x : BitVec 64) {d : MachineData} {S : SState} {r : Reg64} {j : Nat},
      Match (iEnv m st u L c) S d → S.reg r = some (.bin .add .W64 (.lit 4096) (.var j)) →
      (Sym.var j).eval (iEnv m st u L c) = x + BitVec.ofNat 64 (32 + 4096 * L) →
      reg d r = x + BitVec.ofNat 64 (32 + 4096 * (L + 1)) := fun x {d S r j} hm hr hj ↦ by
    refine (hm.regs r _ hr).trans ?_
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (Sym.var j).eval (iEnv m st u L c) = (iEnv m st u L c).vars j from rfl] at hj
    rw [hj, addr_lit, show 4096 + (32 + 4096 * L) = 32 + 4096 * (L + 1) by omega]
  refine walk_then hp wI hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm0
    ⟨fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_,
      fun s ⟨hm, hcs, hpc⟩ ↦ .done _ ?_, trivial⟩
  · -- Back to the word loop.
    have hce : (!decide (64 + c = 4096)) = true := by rw [← hc0]; exact hcs.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce
    obtain ⟨hmem, hf, h12, h14, h8⟩ := leaf _ _ hm rfl wI_regs0.2.2.2.2.2.2 wI_regs0.2.2.2.2.1
    refine ⟨hf, .inl ⟨hpc, ⟨hL, by omega, by omega, (hm.regs .rax _ wI_regs0.1).trans h.rax,
      (hm.regs .rcx _ wI_regs0.2.1).trans h.rcx, (hm.regs .rsi _ wI_regs0.2.2.1).trans h.rsi,
      (hm.regs .rdi _ wI_regs0.2.2.2.1).trans h.rdi, h8, hm.regs .rdx _ wI_regs0.2.2.2.2.2.1, h12, h14,
      by rwa [show 512 * L + (c + 64) / 8 = 512 * L + c / 8 + 8 by omega]⟩⟩⟩
  · -- To the lane loop's next lane.
    have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = true := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hce1
    obtain ⟨hmem, hf, h12, h14, -⟩ := leaf _ _ hm wI_mem hS1 h81
    refine ⟨hf, .inr (.inl ⟨hpc, by omega, ⟨by omega, hadd st hm wI_regs1.1 h.rax,
      hadd u hm wI_regs1.2.1 h.rcx, ?_, h12, h14,
      by rwa [show 512 * (L + 1) = 512 * L + c / 8 + 8 by omega]⟩⟩)⟩
    exact (hm.regs .rdx _ wI_regs1.2.2.2.1).trans (eval_add_lit hv35 1)
  · -- Out, after the last lane.
    have hce0 : (!decide (64 + c = 4096)) = false := by rw [← hc0]; exact hcs.2.1
    have hce1 : (!decide (L + 1 = 25)) = false := by rw [← hc1]; exact hcs.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hce0 hce1
    obtain ⟨hmem, hf, -⟩ := leaf _ _ hm wI_mem hS1 h81
    exact ⟨hf, .inr (.inr ⟨hpc, by omega, by omega,
      by rwa [show 12800 = 512 * L + c / 8 + 8 by omega]⟩)⟩

/-- χ from the word loop's head, `n` iterations before the last. -/
theorem chi_loop (hp : Placed code k) {st u : BitVec 64} {U : Buf} : ∀ (n : Nat) {m : MachineData}
    {L c : Nat}, 64 * L + c / 64 + n = 1599 → InnerOk m st u U L c →
    Eventually (step1 Host.exe) (fun s ↦ s.pc = Host.addrOf (k + iotaEntry) ∧
      ChiMem s.data.dmem st u U 12800 ∧ ChiFrame st m s.data) ⟨m, Host.addrOf (k + chiInner)⟩ := by
  intro n
  induction n with
  | zero =>
    intro m L c hn h
    refine (inner_step hp h).mono fun s ⟨hf, hs⟩ ↦ ?_
    have := h.hc
    have := h.hc64
    rcases hs with ⟨-, h'⟩ | ⟨-, -, h'⟩ | ⟨hpc, -, -, hmem⟩
    · exact absurd h'.hc (by omega)
    · exact absurd h'.hL (by omega)
    · exact ⟨hpc, hmem, hf⟩
  | succ n ih =>
    intro m L c hn h
    refine (inner_step hp h).bind fun s ⟨hf, hs⟩ ↦ ?_
    have := h.hc
    have := h.hc64
    obtain ⟨d, pc⟩ := s
    rcases hs with ⟨hpc, h'⟩ | ⟨hpc, hc, h'⟩ | ⟨-, hL, hc, -⟩
    · simp only at hpc
      subst hpc
      exact (ih (by omega) h').mono fun s ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hf.trans h3⟩
    · simp only at hpc
      subst hpc
      refine (head_step hp h').bind fun s ⟨hpc2, h2, hf2⟩ ↦ ?_
      obtain ⟨d2, pc2⟩ := s
      simp only at hpc2
      subst hpc2
      exact (ih (by omega) h2).mono fun s ⟨h1, h3, h4⟩ ↦ ⟨h1, h3, hf.trans (hf2.trans h4)⟩
    · omega

end

end ProverAsm.Witness.X64.Tramp.Round
