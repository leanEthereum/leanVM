module

public import Elf.X64.Sym.Sound

open Kraken.X64 (Operation)

/-!
# `rep movsq` with the direction flag clear

`SState.repMovsq` is the symbolic step of a `rep movsq` whose count RCX is a literal: the words
copied one at a time through the symbolic loads and stores, RSI and RDI advanced, RCX counted down.
`step1_rep_movsq`: from a state `S` describes, at a placed `rep movsq` and with the direction flag
clear, one step reaches the next directive in a state `S'` describes, with `zmms`, the direction
flag, the flags and every other register kept. The direction flag is not part of `Match`: the
`rep movsq` copies upward only while it is clear.
-/

namespace NativeRustcX64.Sym

public section

/-- `rep movsq`. -/
abbrev repMovsq : Directive := .instr (.regular .W64 .W64 (.movs true))

namespace SState

/-- One iteration of `rep movsq`: the word at RSI to RDI, both pointers 8 up, RCX one down. -/
@[expose] def movsqStep (S : SState) : Option SState := do
  let src ← S.reg .rsi
  let dst ← S.reg .rdi
  let cnt ← S.reg .rcx
  let v ← S.loadAt src 8
  let S' ← S.storeAt dst 8 v
  some (((S'.setReg .rsi (some (mkAdd64 src (.lit 8)))).setReg .rdi
    (some (mkAdd64 dst (.lit 8)))).setReg .rcx (some (mkSub64 cnt (.lit 1))))

/-- `n` iterations of `rep movsq`. -/
@[expose] def movsqIter : Nat → SState → Option SState
  | 0, S => some S
  | n + 1, S => S.movsqStep.bind (movsqIter n)

/-- **`rep movsq`** of the count RCX holds, a literal. -/
@[expose] def repMovsq (S : SState) : Option SState :=
  match S.reg .rcx with
  | some (.lit n) => if n < 2 ^ 64 then S.movsqIter n else none
  | _ => none

end SState

section Steps

variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- What `rep movsq` keeps: the direction flag, `zmms`, the flags and the registers other than
RSI, RDI and RCX. -/
def MovsKept (m m' : MachineData) : Prop :=
  m'.df = m.df ∧ m'.zmms = m.zmms ∧ m'.status = m.status ∧
    ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → m'.regs.get64 r = m.regs.get64 r

omit [Kraken.Labels] in
theorem MovsKept.refl (m : MachineData) : MovsKept m m := ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩

omit [Kraken.Labels] in
theorem MovsKept.trans {m₁ m₂ m₃ : MachineData} (h : MovsKept m₁ m₂) (h' : MovsKept m₂ m₃) :
    MovsKept m₁ m₃ :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1,
    fun r h1 h2 h3 => (h'.2.2.2 r h1 h2 h3).trans (h.2.2.2 r h1 h2 h3)⟩

omit [Kraken.Labels] in
/-- A string register of 64-bit addresses moves by `n`. -/
theorem stepString_W64 (m : MachineData) (r : Reg64) (n : Int) :
    m.stepString r n = { m with regs := m.regs.set64 r (m.regs.get64 r + BitVec.ofInt 64 n) } := by
  show { m with regs := m.regs.set (Reg.low r .W64) (m.regs.get (Reg.low r .W64) +
    BitVec.ofInt 64 n) } = _
  rw [get_low, low_W64]
  rfl

omit [Kraken.Labels] in
theorem stringPtr_W64 (m : MachineData) (r : Reg64) : m.stringPtr r = m.regs.get64 r := by
  show (m.regs.get (Reg.low r .W64)).zeroExtend 64 = _
  rw [get_low, low_W64]
  exact BitVec.setWidth_eq _

/-- One word of `rep movsq`, Kraken's step with the pointers moving by `delta`. -/
def movsStep (delta : Int) (s : MachineData) (next : MachineData → Effects) : Effects :=
  s.load (s.stringPtr .rsi) .W64 fun v s =>
    s.store (s.stringPtr .rdi) v fun s =>
      next ((s.stepString .rsi delta).stepString .rdi delta)

/-- A store Kraken performs where the symbolic executor stores `u`, as the memory it changes. -/
theorem store_All_dmem (hm : Match env S m) (hwf : env.WFRo) {w : Width} {A : BitVec 64}
    {a u : Sym} {S' : SState} (hA : a.eval env = A) (hs : S.storeAt a w.bytes u = some S')
    {x : w.type} (hx : low w (u.eval env) = x) {ret : MachineData → Effects}
    {post : MachineState → Prop}
    (hret : ∀ d, Match env S' { m with dmem := d } → (ret { m with dmem := d }).AllEnv env post) :
    (m.store A x ret).AllEnv env post := by
  obtain ⟨hl, hm'⟩ := hm.storeAt hwf hs (bytes_pos w) (bytes_le w) x.toInt
    (hx ▸ store_bytes w (u.eval env))
  have hwr := hm.storeAt_wr hwf hs
  rw [hA] at hl hm' hwr
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  unfold MachineData.store
  refine Kraken.Effects.AllAcc.write hwr ?_
  rw [hy]
  exact hret _ hm'

/-- One iteration: Kraken's word copy and count step is the symbolic iteration's. -/
theorem movsStep_All (hwf : env.WFRo) (hm : Match env S m) {S₁ : SState}
    (h : S.movsqStep = some S₁) {next : MachineData → Effects} {post : MachineState → Prop}
    (hnext : ∀ m₁, Match env S₁ m₁ → MovsKept m m₁ → (next m₁).AllEnv env post) :
    (movsStep 8 m fun s => next (s.stepString .rcx (-1))).AllEnv env post := by
  simp only [SState.movsqStep, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨src, hsrc, dst, hdst, cnt, hcnt, v, hv, S', hst, rfl⟩ := h
  unfold movsStep
  rw [stringPtr_W64]
  refine load_All hm hwf (w := .W64) (hm.regs _ _ hsrc).symm hv fun _ => ?_
  dsimp only
  rw [stringPtr_W64]
  refine store_All_dmem hm hwf (w := .W64) (hm.regs _ _ hdst).symm hst rfl fun d hm₂ => ?_
  have e1 : (mkAdd64 src (.lit 8)).eval env = m.regs.get64 .rsi + BitVec.ofInt 64 8 := by
    rw [eval_mkAdd64, hm.regs _ _ hsrc]
    rfl
  have e2 : (mkAdd64 dst (.lit 8)).eval env = m.regs.get64 .rdi + BitVec.ofInt 64 8 := by
    rw [eval_mkAdd64, hm.regs _ _ hdst]
    rfl
  have e3 : (mkSub64 cnt (.lit 1)).eval env = m.regs.get64 .rcx + BitVec.ofInt 64 (-1) := by
    rw [eval_mkSub64, hm.regs _ _ hcnt, BitVec.sub_eq_add_neg]
    rfl
  rw [stepString_W64, stepString_W64, stepString_W64]
  refine hnext _ ((((hm₂.set64 .rsi ?_).set64 .rdi ?_).set64 .rcx ?_)) ⟨rfl, rfl, rfl, ?_⟩
  · intro u hu
    cases hu
    exact e1
  · intro u hu
    cases hu
    exact e2
  · intro u hu
    cases hu
    exact e3
  · intro r h1 h2 h3
    dsimp only
    rw [get64_set64_ne _ _ h3.symm, get64_set64_ne _ _ h2.symm, get64_set64_ne _ _ h1.symm]

/-- `n` iterations of `rep movsq`. -/
theorem repeatString_movsq (hwf : env.WFRo) :
    ∀ (n : Nat) {S S' : SState} {m : MachineData} {next : MachineData → Effects}
      {post : MachineState → Prop},
      Match env S m → S.movsqIter n = some S' →
      (∀ m', Match env S' m' → MovsKept m m' → (next m').AllEnv env post) →
      (MachineData.repeatString (movsStep 8) n m next).AllEnv env post
  | 0, _, _, m, _, _, hm, h, hnext => by
    cases h
    exact hnext m hm (MovsKept.refl m)
  | n + 1, _, _, m, _, _, hm, h, hnext => by
    simp only [SState.movsqIter, Option.bind_eq_some_iff] at h
    obtain ⟨S₁, h1, h2⟩ := h
    unfold MachineData.repeatString
    exact movsStep_All hwf hm h1 fun m₁ hm₁ hk =>
      repeatString_movsq hwf n hm₁ h2 fun m' hm' hk' =>
        hnext m' hm' (hk.trans hk')

/-- **`rep movsq` is sound.** With the direction flag clear, the instruction's semantics end in a
state the symbolic step describes, keeping what `MovsKept` lists. -/
theorem ok_rep_movsq (hwf : env.WFRo) (hm : Match env S m) (hdf : m.df = false) {S' : SState}
    (h : S.repMovsq = some S') (p : Std.Rco Int64) {next : MachineData → Effects}
    {jmp : Int64 → MachineData → Effects} {post : MachineState → Prop}
    (hnext : ∀ m', Match env S' m' → MovsKept m m' → (next m').AllEnv env post) :
    ((Operation.movs true : Operation .W64).interp p m next jmp).AllEnv env post := by
  unfold SState.repMovsq at h
  split at h
  · rename_i n hn
    split at h
    · rename_i hlt
      unfold Operation.interp MachineData.repString
      simp only [hdf, Bool.false_eq_true, ↓reduceIte]
      have hc : ((m.regs.get (.low .rcx .W64))).toNat = n := by
        rw [get_low, low_W64, hm.regs _ _ hn]
        simp [Sym.eval, Nat.mod_eq_of_lt hlt]
      have hf : ((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 &&
          Width.W64 == Width.W32) = false := by
        rw [hc, show (Width.W64 == Width.W32) = false from rfl, Bool.and_false]
      show (if (((m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat == 0 &&
          Width.W64 == Width.W32) = true) then _ else
        MachineData.repeatString (movsStep 8) (m.regs.get (Reg.low Reg64.rcx Width.W64)).toNat m
          next).AllEnv env post
      rw [hf, hc]
      exact repeatString_movsq hwf n hm h hnext
    · cases h
  · cases h

end Steps

section
variable [Host]

/-- **A `rep movsq` step.** From a state `S` describes, at the placed `rep movsq` (directive `k`)
with the direction flag clear, one step reaches directive `k + 1` in a state `S.repMovsq` describes,
with `zmms`, the direction flag, the flags and every register but RSI, RDI and RCX kept. The
copy needs no more than the environment's regions: the symbolic loads and stores place each word,
in order, so overlapping ranges are followed too. -/
theorem step1_rep_movsq {env : Env} {k : Nat} {S S' : SState} {m : MachineData}
    (hk : [repMovsq].IsInfixAt Host.prog k) (hS : S.repMovsq = some S') (hwf : env.WFRo)
    (hm : Match env S m) (hdf : m.df = false) :
    Eventually (step1 Host.exe) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1) ∧
      MovsKept m st.data) ⟨m, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp hk
  exact Kraken.Effects.AllAcc.all (ok_rep_movsq hwf hm hdf hS _ fun m' hm' hk' => ⟨hm', rfl, hk'⟩)

end

end

end NativeRustcX64.Sym
