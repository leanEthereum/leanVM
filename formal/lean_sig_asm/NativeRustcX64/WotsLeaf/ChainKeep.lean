module

public import NativeRustcX64.WotsLeaf.ChainBytes
public import NativeRustcX64.WotsLeaf.ChainSpec

/-!
# What the chains keep (x86-64)

Through the chain loop the codeword, the key's words, the output's, `PK.seed`'s and the
signature's addresses (`ChainKeep`), the chain's two spills and the ends so far at `2344`
(`SKeep`) stay. A block or a call that changes none of the kept ranges (`InKept`) keeps them
(`KeepsRange`). The running of a block of the function (`blk_c`), its exits' pcs (`pc_cond_c`,
`pc_true_c`, `pc_false_c`, `pc_at_c`), its labels (`labelAt_c`), the registers after it.
-/

namespace NativeRustcX64.WotsLeafProof

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.Sphincs.WotsLeaf
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The frame's byte ranges the chain loop keeps: the layer and the digits, the spills and the
key's words, the tree, the signature's address, the ends. -/
def InKept (o n : Nat) : Prop :=
  (7 ≤ o ∧ o + n ≤ 80) ∨ (160 ≤ o ∧ o + n ≤ 200) ∨ (204 ≤ o ∧ o + n ≤ 234) ∨
    (256 ≤ o ∧ o + n ≤ 264) ∨ (640 ≤ o ∧ o + n ≤ 648) ∨ (2344 ≤ o ∧ o + n ≤ 3640)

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
  r.ChainKeep x m ∧ BytesAt m.dmem (r.off 2344) E ∧ r.WordAt m 160 i.toUInt64 ∧
    r.WordAt m 168 (9 * i).toUInt64

/-- What chain `i` keeps, with the frame's invariant. -/
def Keep [Labels] (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.Frame m ∧ r.SKeep x i E m

/-- What chain `i` keeps at a call. -/
def KeepC [Labels] (x : List UInt8) (i : Nat) (E : List UInt8) (m : MachineData) : Prop :=
  r.AtCall m ∧ r.SKeep x i E m

variable {r}

theorem SKeep.of_keeps {x : List UInt8} (hx : x.length = 72) {i : Nat} {E : List UInt8}
    (hE : E.length ≤ 1296) {m m' : MachineData} (h : r.SKeep x i E m) (hk : r.KeepsRange m m') :
    r.SKeep x i E m' := by
  obtain ⟨⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩, e, w1, w2⟩ := h
  have W : ∀ (o : Nat) (v : UInt64), (7 ≤ o ∧ o + 8 ≤ 80) ∨ (160 ≤ o ∧ o + 8 ≤ 200) ∨ (204 ≤ o ∧ o + 8 ≤ 234) ∨
      (256 ≤ o ∧ o + 8 ≤ 264) ∨ (640 ≤ o ∧ o + 8 ≤ 648) →
      r.WordAt m o v → r.WordAt m' o v := fun o v ho h ↦
    hk o (wordBytes v) (by unfold InKept; rw [NativeRustc.length_wordBytes]; omega) h
  refine ⟨⟨hk 8 x (by unfold InKept; omega) k1, W 640 _ (by omega) k2, W 216 _ (by omega) k3,
    W 224 _ (by omega) k4, hk 7 _ (by unfold InKept; simp) k5,
    hk 192 _ (by unfold InKept; simp) k6,
    hk 176 _ (by unfold InKept; simp [length_be32_c]) k7,
    hk 212 _ (by unfold InKept; simp [length_be32_c]) k8,
    hk 184 _ (by unfold InKept; simp [length_be64_c]) k9,
    hk 256 _ (by unfold InKept; simp [length_be64_c]) k10⟩,
    hk 2344 E (by unfold InKept; omega) e, W 160 _ (by omega) w1, W 168 _ (by omega) w2⟩

end Run

/-- A block's literal state keeps the kept ranges: its writes are in the frame below the saved
registers (or the slots below it) and miss them. -/
def keepOK (S : SState) : Bool :=
  Run.frameWrites S && Run.noWriteIn S 7 73 && Run.noWriteIn S 160 40 && Run.noWriteIn S 204 30 &&
    Run.noWriteIn S 256 8 && Run.noWriteIn S 640 8 && Run.noWriteIn S 2344 1296

/-- A step's block's literal state also keeps the chain's word at `200`. -/
def restOK (S : SState) : Bool := keepOK S && Run.noWriteIn S 200 4

/-- The frame's scratch bytes the step's calls change. -/
def Scratch (a n : Nat) : Prop := 648 ≤ a ∧ a + n ≤ 2344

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

theorem n200_of_restOK {S : SState} (h : restOK S = true) : Run.noWriteIn S 200 4 = true := by
  simp only [restOK, Bool.and_eq_true] at h
  exact h.2

theorem frameWrites_of_keepOK {S : SState} (h : keepOK S = true) : Run.frameWrites S = true := by
  simp only [keepOK, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1

theorem frameWrites_of_restOK {S : SState} (h : restOK S = true) : Run.frameWrites S = true :=
  frameWrites_of_keepOK (keepOK_of_restOK h)

theorem InKept.cases {o n : Nat} (h : InKept o n) :
    (7 ≤ o ∧ o + n ≤ 7 + 73) ∨ (160 ≤ o ∧ o + n ≤ 160 + 40) ∨ (204 ≤ o ∧ o + n ≤ 204 + 30) ∨
      (256 ≤ o ∧ o + n ≤ 256 + 8) ∨ (640 ≤ o ∧ o + n ≤ 640 + 8) ∨
      (2344 ≤ o ∧ o + n ≤ 2344 + 1296) := by
  unfold InKept at h
  omega

variable [Labels]

/-- **A block whose writes miss the kept ranges keeps them.** -/
theorem Run.KeepsRange.of_blockS {r : Run} (hpre : r.Pre) {m m' : MachineData}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (r.envS m vars ret) S m') (hwf : (r.envS m vars ret).WF)
    (hok : keepOK S = true) : r.KeepsRange m m' := fun o bs hk h ↦ by
  simp only [keepOK, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hok
  refine r.bytesAt_keptS hpre hm hwf (by unfold InKept at hk; omega) h ?_
  rcases hk.cases with ho | ho | ho | ho | ho | ho
  · exact noWriteIn_mono_c n1 (by omega) (by omega)
  · exact noWriteIn_mono_c n2 (by omega) (by omega)
  · exact noWriteIn_mono_c n3 (by omega) (by omega)
  · exact noWriteIn_mono_c n4 (by omega) (by omega)
  · exact noWriteIn_mono_c n5 (by omega) (by omega)
  · exact noWriteIn_mono_c n6 (by omega) (by omega)

/-- **A call changing scratch bytes** keeps the kept ranges. -/
theorem Run.KeepsRange.of_call {r : Run} (hpre : r.Pre) {m m' : MachineData} (hc : r.AtCall m)
    {a n N : Nat} (ha : Scratch a n) (hN : N ≤ finalizeStack)
    (hout : SameOutside m.dmem m'.dmem (r.CallOut m a n N)) : r.KeepsRange m m' :=
  fun o bs hk h ↦ r.bytesAt_of_call hpre hc (by unfold Scratch at ha; omega) hN hout
    (by unfold InKept at hk; omega) (by unfold InKept Scratch at *; omega) h

omit [Labels] in
/-- **A change of the frame's bytes** that misses the kept ranges keeps them. -/
theorem Run.KeepsRange.of_sameOutside {r : Run} {m m' : MachineData} {R : BitVec 64 → Prop}
    (hout : SameOutside m.dmem m'.dmem R) (hR : ∀ o, o < 3688 → InKept o 1 → ¬R (r.off o)) :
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
    Run.RegIs m y (Labels.label l).toBitVec :=
  hm.regs y _ h

/-- **A register a block keeps.** -/
theorem regIs_reg_c {m m' : MachineData} {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} (hm : Match (Env.ofMachine m regions vars ret) S m') {y : Reg64}
    (h : S.reg y = some (.reg y)) {v : BitVec 64} (hv : Run.RegIs m y v) : Run.RegIs m' y v := by
  unfold Run.RegIs reg at *
  rw [hm.regs y _ h]
  exact hv

omit [Labels] in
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
    (h : PcOk env (.cond c l) next st) : st.pc = if c.eval env then Labels.label l else next := h

theorem pc_true_c {env : Env} {l : Label} {next : Int64} {st : MachineState}
    (h : PcOk env (.cond (.lit true) l) next st) : st.pc = Labels.label l := h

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
    (h : b = .label l :: b') : Labels.label l = r.pcAt j := by
  subst h
  exact hp.label (List.IsInfixAt.cons hb).1

end

end NativeRustcX64.WotsLeafProof
