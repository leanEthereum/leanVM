module

public import NativeRustcX64.WotsLeaf.ChainBytes
public import NativeRustcX64.WotsLeaf.ChainSpec

/-!
# What the chains keep (x86-64)

Through the chain loop the codeword, the key's words, the output's, `PK.seed`'s and the
signature's addresses (`ChainKeep`), the chain's two spills and the ends so far at `1560`
(`SKeep`) stay. A block or a call that changes none of the kept ranges (`InKept`) keeps them
(`KeepsRange`). The running of a block of the function (`blk_c`), its exits' pcs (`pc_cond_c`,
`pc_true_c`, `pc_false_c`, `pc_at_c`), its labels (`labelAt_c`), the registers after it.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame's byte ranges the chain loop keeps: the layer and the digits, the chain, its
multiple and the key's words, the leaf and the addresses, the tree, the signature's address, the
ends. -/
def InKept (o n : Nat) : Prop :=
  (7 ≤ o ∧ o + n ≤ 48) ∨ (104 ≤ o ∧ o + n ≤ 112) ∨ (136 ≤ o ∧ o + n ≤ 168) ∨
    (172 ≤ o ∧ o + n ≤ 202) ∨ (224 ≤ o ∧ o + n ≤ 232) ∨ (352 ≤ o ∧ o + n ≤ 360) ∨
    (1560 ≤ o ∧ o + n ≤ 2360)

/-- The frame's byte range `a .. a + n` holds nothing the chain keeps. -/
def NotKept (a n : Nat) : Prop := ∀ o, a ≤ o → o < a + n → ¬InKept o 1

theorem length_be32_c (v : UInt32) : (be32 v).length = 4 := rfl
theorem length_be64_c (v : UInt64) : (be64 v).length = 8 := rfl

namespace Run

variable (r : Run)

/-- **`m'` keeps the frame's kept ranges of `m`.** -/
def KeepsRange (m m' : MachineData) : Prop :=
  ∀ (o : Nat) (bs : List UInt8), InKept o bs.length → BytesAt m.dmem (r.off o) bs →
    BytesAt m'.dmem (r.off o) bs

/-- The chain's spills and the ends: chain `i`, the ends `E` so far. -/
def SKeep (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.ChainKeep x m ∧ BytesAt m.dmem (r.off 1560) E ∧ r.WordAt m 104 i.toUInt64 ∧
    r.WordAt m 136 (5 * i).toUInt64

/-- What chain `i` keeps, with the frame's invariant. -/
def Keep [Kraken.Labels] (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.SKeep x i E m

/-- What chain `i` keeps at a call. -/
def KeepC [Kraken.Labels] (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.AtCall m ∧ r.SKeep x i E m

variable {r}

theorem SKeep.of_keeps {x : List UInt8} (hx : x.length = 40) {i : Nat} {E : List UInt8}
    (hE : E.length ≤ 800) {m m' : MachineData} (h : r.SKeep x i E m) (hk : r.KeepsRange m m') :
    r.SKeep x i E m' := by
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩, e, w1, w2⟩ := h
  have W : ∀ (o : Nat) (v : UInt64), (104 ≤ o ∧ o + 8 ≤ 112) ∨ (136 ≤ o ∧ o + 8 ≤ 168) ∨
      (172 ≤ o ∧ o + 8 ≤ 202) ∨ (224 ≤ o ∧ o + 8 ≤ 232) ∨ (352 ≤ o ∧ o + 8 ≤ 360) →
      r.WordAt m o v → r.WordAt m' o v := fun o v ho h ↦
    hk o (wordBytes v) (by unfold InKept; rw [NativeRustc.length_wordBytes]; omega) h
  refine ⟨⟨hk 8 x (by unfold InKept; omega) k1, W 352 _ (by omega) k2, W 184 _ (by omega) k3,
    W 192 _ (by omega) k4, hk 7 _ (by unfold InKept; simp) k5,
    hk 160 _ (by unfold InKept; simp) k6,
    hk 144 _ (by unfold InKept; simp [length_be32_c]) k7,
    hk 180 _ (by unfold InKept; simp [length_be32_c]) k8,
    hk 152 _ (by unfold InKept; simp [length_be64_c]) k9,
    hk 224 _ (by unfold InKept; simp [length_be64_c]) k10⟩,
    hk 1560 E (by unfold InKept; omega) e, W 104 _ (by omega) w1, W 136 _ (by omega) w2⟩

end Run

/-- A block's literal state keeps the kept ranges: its writes are in the frame below the saved
registers (or the slots below it) and miss them. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 7 41 && Run.noWriteIn S 104 8 && Run.noWriteIn S 136 32 &&
    Run.noWriteIn S 172 30 && Run.noWriteIn S 224 8 && Run.noWriteIn S 352 8 &&
    Run.noWriteIn S 1560 800

/-- A step's block's literal state also keeps the chain's word at `168`. -/
def restOK (S : SState) : Bool := keepOK S && Run.noWriteIn S 168 4

/-- The frame's scratch bytes the step's calls change. -/
def Scratch (a n : Nat) : Prop := 360 ≤ a ∧ a + n ≤ 1560

theorem noWriteIn_mono_c {S : SState} {o n o' n' : Nat} (h : Run.noWriteIn S o n = true)
    (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : Run.noWriteIn S o' n' = true := by
  simp only [Run.noWriteIn, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h ⊢
  intro w hw
  rcases h w hw with ⟨h0, h3⟩ | h3
  · exact Or.inl ⟨h0, by omega⟩
  · exact Or.inr h3

theorem keepOK_of_restOK {S : SState} (h : restOK S = true) : keepOK S = true := by
  simp only [restOK, Bool.and_eq_true] at h
  exact h.1

theorem n200_of_restOK {S : SState} (h : restOK S = true) : Run.noWriteIn S 168 4 = true := by
  simp only [restOK, Bool.and_eq_true] at h
  exact h.2

theorem frameWrites_of_keepOK {S : SState} (h : keepOK S = true) : Run.frameWrites S = true := by
  simp only [keepOK, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem frameWrites_of_restOK {S : SState} (h : restOK S = true) : Run.frameWrites S = true :=
  frameWrites_of_keepOK (keepOK_of_restOK h)

theorem InKept.cases {o n : Nat} (h : InKept o n) :
    (7 ≤ o ∧ o + n ≤ 7 + 41) ∨ (104 ≤ o ∧ o + n ≤ 104 + 8) ∨ (136 ≤ o ∧ o + n ≤ 136 + 32) ∨
      (172 ≤ o ∧ o + n ≤ 172 + 30) ∨ (224 ≤ o ∧ o + n ≤ 224 + 8) ∨ (352 ≤ o ∧ o + n ≤ 352 + 8) ∨
      (1560 ≤ o ∧ o + n ≤ 1560 + 800) := by
  unfold InKept at h
  omega

variable [Kraken.Labels]

/-- **A block whose writes miss the kept ranges keeps them.** -/
theorem Run.KeepsRange.of_blockS {r : Run} (hpre : r.Pre) {m m' : MachineData}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.envS m vars ret) S m') (hwf : (r.envS m vars ret).WF)
    (hok : keepOK S = true) : r.KeepsRange m m' := fun o bs hk h ↦ by
  simp only [keepOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨-, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩ := hok
  refine r.bytesAt_keptS hpre hm hwf (by unfold InKept at hk; omega) h ?_
  rcases hk.cases with ho | ho | ho | ho | ho | ho | ho
  · exact noWriteIn_mono_c n1 (by omega) (by omega)
  · exact noWriteIn_mono_c n2 (by omega) (by omega)
  · exact noWriteIn_mono_c n3 (by omega) (by omega)
  · exact noWriteIn_mono_c n4 (by omega) (by omega)
  · exact noWriteIn_mono_c n5 (by omega) (by omega)
  · exact noWriteIn_mono_c n6 (by omega) (by omega)
  · exact noWriteIn_mono_c n7 (by omega) (by omega)

/-- **A call changing scratch bytes** keeps the kept ranges. -/
theorem Run.KeepsRange.of_call {r : Run} (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m)
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : r.KeepsRange m m' :=
  fun o bs hk h ↦ r.bytesAt_of_call hpre hc (by unfold Scratch at ha; omega) hN hout
    (by unfold InKept at hk; omega) (by unfold InKept Scratch at *; omega) h

omit [Kraken.Labels] in
/-- **A change of the frame's bytes** that misses the kept ranges keeps them. -/
theorem Run.KeepsRange.of_sameOutside {r : Run} {m m' : MachineData} {R : BitVec 64 → Prop}
    (hout : SameOutside m.dmem m'.dmem R) (hR : ∀ o, o < 2408 → InKept o 1 → ¬R (r.off o)) :
    r.KeepsRange m m' := fun o bs hk h ↦
  bytesAt_of_sameOutside h hout fun i hi hp ↦ by
    rw [Run.off_add] at hp
    exact hR (o + i) (by unfold InKept at hk; omega) (by unfold InKept at hk ⊢; omega) hp

/-! ## Registers -/

theorem eval_ptr0S {r : Run} (m : MachineData) (vars : Nat → BitVec 64) (ret : BitVec 64) (o : Nat) :
    (Sym.ptr 0 o).eval (r.envS m vars ret) = r.off o := by
  simp only [Sym.eval, Run.off, BitVec.ofInt_natCast]
  rfl

/-- **A register a block sets to the frame's byte `o`.** -/
theorem regIs_ptrS {r : Run} {m m' : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (r.envS m vars ret) S m') {y : Reg64} {o : Nat}
    (h : S.reg y = some (.ptr 0 o)) : Run.RegIs m' y (r.off o) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h, eval_ptr0S]

/-- **A register a block sets to a literal.** -/
theorem regIs_lit_c {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) : Run.RegIs m' y (BitVec.ofNat 64 c) := by
  unfold Run.RegIs reg
  rw [hm.regs y _ h]
  rfl

/-- A register holding a raw indirect-call target. -/
theorem regIs_label_c {env : Env} {m : MachineData} {S : SState} (hm : Match env S m)
    {y : Reg64} {l : Label} (h : S.reg y = some (.label l)) :
    Run.RegIs m y (Kraken.Labels.label! l).toBitVec :=
  hm.regs y _ h

/-- **A register a block keeps.** -/
theorem regIs_reg_c {m m' : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64}
    (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hm.regs y _ h]
  exact hv

omit [Kraken.Labels] in
/-- **A callee-saved register after a call.** -/
theorem RegIs.of_saved_c {m m' : MachineData} (hS : Saved m m') {y : Reg64}
    (hy : calleeSaved y = true) {v : BitVec 64} (h : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hS.1 y hy]
  exact h

/-- A register set to a literal: its number. -/
theorem toNat_of_lit {env : Env} {m' : MachineData} {S : SState} (hm : Match env S m') {y : Reg64}
    {c : Nat} (h : S.reg y = some (.lit c)) (hc : c < 2 ^ 64) : (reg m' y).toNat = c := by
  have := hm.regs y _ h
  unfold reg
  rw [this]
  exact Nat.mod_eq_of_lt hc

theorem known_ptrS {r : Run} {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {y : Reg64} {o : Nat} (h : Run.RegIs m y (r.off o)) :
    m.regs.get64 y = (Sym.ptr 0 o).eval (r.envS m vars ret) := by
  rw [eval_ptr0S]
  exact h

theorem known_lit {env : Env} {m : MachineData} {y : Reg64} {c : Nat}
    (h : Run.RegIs m y (BitVec.ofNat 64 c)) : m.regs.get64 y = (Sym.lit c).eval env := h

/-! ## Running blocks -/

theorem pc_cond_c {env : Env} {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond c l) next st) : st.pc = if c.eval env then Kraken.Labels.label! l else next := h

theorem pc_true_c {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit true) l) next st) : st.pc = Kraken.Labels.label! l := h

theorem pc_false_c {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit false) l) next st) : st.pc = next := h

end

public section
variable [Host]

/-- The pc of the function's directive `j`. -/
@[expose] def Run.pcAt (r : Run) (j : Nat) : Int64 := Host.addrOf (r.k + j)

/-- **A block of the function** run from directive `j`, then `cont` from where it ends. -/
theorem blk_c (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) {ds : List Directive}
    {j : Nat} (hb : ds.IsInfixAt Sphincs.WotsLeaf.code j) (hne : ds ≠ []) {env : Env}
    {S S' : SState} {x : Exit} (hx : exec ds S = some (S', x)) (hwf : env.WF)
    (hret : ∀ l, x = .call l → env.ret = (r.pcAt (j + ds.length)).toBitVec) {m : MachineData}
    (hm : Match env S m) {R : MachineState → Prop}
    (cont : ∀ st, Match env S' st.data → PcOk env x (r.pcAt (j + ds.length)) st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, r.pcAt j⟩ :=
  exec_then (hb.trans hp.1 hne) hx hwf
    (fun l h ↦ (hret l h).trans (by rw [Run.pcAt, Nat.add_assoc])) hm fun st h1 h2 ↦
    cont st h1 (by rw [Run.pcAt, ← Nat.add_assoc]; exact h2)

/-- A state at a known pc. -/
theorem pc_at_c {R : MachineState → Prop} {st : MachineState} {a : Int64} (h : st.pc = a)
    (k : Eventually (step1 Host.exe) R ⟨st.data, a⟩) : Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  subst h
  exact k

/-- **A label of the function** is the address of the block it starts. -/
theorem labelAt_c (r : Run) (hp : Placed Sphincs.WotsLeaf.code r.k) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt Sphincs.WotsLeaf.code j) {l : Label} {b' : List Directive}
    (h : b = .label l :: b') : Kraken.Labels.label! l = r.pcAt j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

end

end NativeRustcX64.WotsLeafProof
