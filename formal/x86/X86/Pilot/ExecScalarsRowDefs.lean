module

public import X86.Pilot.ExecScalarsMvKeep4
public import X86.Pilot.ExecScalarsRowWalks2
public import X86.Pilot.ExecScalarsHead
public import X86.Pilot.GrowNNAmortized
public import X86.Pilot.Memcpy

/-!
# `cpu::execute::execute_scalars`: the row's cut and kit

`CpAt` (887, `_132`): the row's `3 + n` `u32`s at frame offset 512, the room for them in table `t`'s vector (grown if
it lacked it), R13 its length, R14 its header, R12 and R15 the row's `u32`s and bytes, RBP the next `fp`. The callees'
contracts in the program's labels (`GrowAmSpec`, `MemcpySpec`), the room check's value (`gC_eval`), the row's length
from the decoder (`len_dec`).
-/

namespace X86.Pilot.ExecScalarsRowDefs

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow

@[expose] public section

/-- `RawVecInner::grow_amortized`, `verifier`'s copy. -/
def growL : Label :=
  "_RNvMs8_NtCsaWpKMZoDXGk_5alloc7raw_vecNtB5_11RawVecInner14grow_amortizedCsfS5akGJsFWA_8verifier"

theorem rW_eq (t : Nat) : rW t = rowW t := rfl

theorem rowW_le (t : Nat) : rowW t ≤ 26 := by
  unfold rowW
  split
  · omega
  · split <;> omega

/-- The row: `[pc, fp] ++ counts ++ [bytecode read]`. -/
def rowL {S : Sem} (s : StW S.G) (r : ArmR S) : List Nat := [s.pc, s.fp] ++ r.2.1 ++ [s.tr.bc s.pc]

theorem rowL_len {S : Sem} (s : StW S.G) (r : ArmR S) : (rowL s r).length = 3 + r.2.1.length := by
  simp only [rowL, List.length_append, List.length_cons, List.length_nil]
  omega

/-- The room check `3 + n > cap - len` on the header's words. -/
theorem gC_eval [Labels] {E : Env} {t cap len : Nat} (hcap : E.load 0 (744 + 24 * t) 8 = BitVec.ofNat 64 cap)
    (hlen : E.load 0 (760 + 24 * t) 8 = BitVec.ofNat 64 len) (hle : len ≤ cap) (hc : cap < 2 ^ 64)
    (hn : 3 + rW t < 2 ^ 64) : (gC t).eval E = decide (cap - len < 3 + rW t) := by
  unfold gC
  simp only [SBool.eval, Sym.eval, hcap, hlen, X86.Pilot.GrowAmortized.ult_eq, X86.Pilot.GrowAmortized.eq_eq,
    BinOp.apply, low_W64, ext_W64]
  have e : (BitVec.ofNat 64 cap - BitVec.ofNat 64 len).toNat = cap - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have e2 : (BitVec.ofNat 64 (3 + rW t)).toNat = 3 + rW t := by rw [BitVec.toNat_ofNat]; omega
  rw [e, e2]
  by_cases h : cap - len < 3 + rW t
  · simp only [h, decide_true]
    have h1 : ¬3 + rW t < cap - len := by omega
    by_cases h2 : 3 + rW t = cap - len
    · omega
    · simp [h1, h2]
  · simp only [h, decide_false]
    by_cases h1 : 3 + rW t < cap - len
    · simp [h1]
    · have h2 : 3 + rW t = cap - len := by omega
      simp [h2]

variable [AllocModel]

omit [AllocModel] in
/-- A row's length, from the decoder. -/
theorem len_dec {d : DataMem} {F : BitVec 64} {tr : TrW} (h : trOf d (at' F 736) = tr) {t : Nat} (ht : t < 6) :
    lenAt d (tv F t) = (tr.rows t).length := by
  rw [← h]
  show _ = (if t < 6 then u32s d (ptrAt d (at' (at' F 736) (24 * t))) (lenAt d (at' (at' F 736) (24 * t)))
    else []).length
  simp only [ht, ↓reduceIte, u32s, List.length_map, List.length_range]
  rw [at_add]
  rfl

variable [XHostV]

/-- `grow_amortized`'s contract at its label. -/
def GrowAmSpec : Prop := Spec (Labels.label growL) GrowAmortized.PreNN GrowAmortized.PostNN

/-- `memcpy`'s contract at its label. -/
def MemcpySpec : Prop := Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post

section
variable {S : Sem} (GR : GRep S)

/-- **The copy** (887) of the step on `s` with the arm's result `r`: the row in the frame, room for it. -/
structure CpAt (k : Nat) (m : MachineData) (s : StW S.G) (r : ArmR S) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 887)
  bd : Body GR m st
  rbp : reg st.data .rbp = BitVec.ofNat 64 r.2.2.2.2.2
  r12 : reg st.data .r12 = BitVec.ofNat 64 (3 + rowW r.1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (s.tr.rows r.1).length
  r14 : reg st.data .r14 = at' (Fr m) (736 + 24 * r.1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (12 + 4 * rowW r.1)
  w60 : u32 st.data.dmem (at' (Fr m) 60) = r.2.2.2.2.1
  row : ∀ i < 3 + rowW r.1, u32 st.data.dmem (at' (Fr m) (512 + 4 * i)) = (rowL s r).getD i 0
  room : (s.tr.rows r.1).length + (3 + rowW r.1) ≤ capAt st.data.dmem (tv (Fr m) r.1)
  sv : Saved2 m s st.data.dmem
  dec : DecAt GR m st.data.dmem (r.2.2.1, r.2.2.2.1, s.adv) (trCounted s)
  ok : OkW s
  nxt : r.2.2.2.2.1 < 2 ^ 32 ∧ r.2.2.2.2.2 < 2 ^ 32
  fpc : r.2.2.2.2.2 < maxCells
  wid : r.1 < 6 ∧ r.2.1.length = rowW r.1
  lt : s.steps < maxSteps

end

/-- The row's walk's start. -/
theorem matchR1 {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st : MachineState}
    (hR : RowAt GR k m s r st) (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) ret) (SR1 r.1) st.data := by
  have bd := hR.bd
  have hs := bd.stk
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hw := hR.wid
  have hrax : st.data.regs.get64 .rax = F8 m + BitVec.ofNat 64 (520 + 4 * rW r.1) := by
    rw [rW_eq, ← hw.2, show 520 + 4 * r.2.1.length = 8 + (512 + 4 * r.2.1.length) by omega, f8_at hs]
    exact hR.rax
  have hr15 : st.data.regs.get64 .r15 = F8 m + BitVec.ofNat 64 (532 + 4 * rW r.1) := by
    rw [rW_eq, ← hw.2, show 532 + 4 * r.2.1.length = 8 + (524 + 4 * r.2.1.length) by omega, f8_at hs]
    exact hR.r15
  exact match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hrax.trans (eval_ptr rfl _).symm,
    hr15.trans (eval_ptr rfl _).symm, hR.rbx, trivial⟩ trivial trivial trivial

end

end X86.Pilot.ExecScalarsRowDefs
