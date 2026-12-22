module

public import ProverAsm.Witness.X64.Lanes.Swaps
public meta import ProverAsm.Witness.X64.Lanes.Swaps

/-!
# The transpose's gather

From the head of the `lanes` closure's word loop (`gatherAt`, `.LClosure1Closure1_3`), the closure
gathers the 64 rows of the lane and word (`state[64·lane + z][w]`, at `64 z` from `rows`, the
address `R14 + [RSP + 64] + 8·RAX`) into the 16 spilled registers (frame offsets `704` to `1216`),
by `vmovsd`/`vmovlhps` pairs and `transpose4`, and reaches the swap loop's head (`257`).

- `gS`: the walk's template: the stage template's frame and constants (`stageS`), and region 6 the
  64 rows, read only, at the address the code forms (an alias over ghosts 18, 19 and 27: RAX, R14 and
  the frame word at `64`);
- `GatherOk m`: the machine state `m` is what `gS` describes;
- `gather_spec`: the machine reaches the swap loop's head with the next stage's start
  (`StageOk _ 960 0`), where bit `c` of the frame word `z` at `704` is the source bit `gatherSrc z c`
  of the rows; RSP, RAX, R14 and the callee-saved rest are the start's, RSI is `RAX + 1`, and memory
  outside the frame's bytes `[96, 1216)` is the start's.

The template `gS`, the walk `wG` and its checks are in `Walks`.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

section
variable [Kraken.Labels]

/-- The rows' address at a machine state: `R14 + [RSP + 64] + 8·RAX`. -/
def rowsOf (m : MachineData) : BitVec 64 :=
  m.regs.get64 .r14 + (word m.dmem (rspOf m + 64#64) + m.regs.get64 .rax * 8#64)

/-- The gather's ghosts: RAX, R14 and the frame word at `64`. -/
def gVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 18 then m.regs.get64 .rax else if j = 19 then m.regs.get64 .r14
  else if j = 27 then word m.dmem (rspOf m + 64#64) else 0

/-- The gather's environment: the stage's, and the rows. -/
def gEnv (m : MachineData) : Env := lanesT.env m [(rowsOf m, rowsSize)] (gVars m)

/-- **The gather's start**: the stage's frame and constants, the rows mapped, not wrapping and apart
from the frame, YMM9 the mask. -/
structure GatherOk (m : MachineData) : Prop where
  align : (rspOf m).toNat % 32 = 0
  frame : Mapped m.dmem (rspOf m) frameSize
  noWrap : (rspOf m).toNat + frameSize ≤ 2 ^ 64
  consts : ConstsIn m.dmem (rspOf m)
  rows : Mapped m.dmem (rowsOf m) rowsSize
  rowsNoWrap : (rowsOf m).toNat + rowsSize ≤ 2 ^ 64
  rowsApart : (rspOf m).toNat + frameSize ≤ (rowsOf m).toNat ∨
    (rowsOf m).toNat + rowsSize ≤ (rspOf m).toNat
  ymm9 : ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 .mm9) j =
    if j < 4 then BitVec.ofNat 64 mask8 else 0

end

end

public section

variable [Kraken.Labels]

theorem GatherOk.frameOk {m : MachineData} (h : GatherOk m) : Transpose.FrameOk lanesT m :=
  ⟨h.align, h.frame, h.noWrap, h.consts⟩

theorem gEnv_rows (m : MachineData) : (gEnv m).regions[rowsRegion]? = some (rowsOf m, rowsSize) :=
  Transpose.env_regions_xs lanesT m 0

/-- **The gather's environment is well formed.** -/
theorem gather_wf {m : MachineData} (h : GatherOk m) : (gEnv m).WFRo :=
  Transpose.env_wf h.frameOk fun e he ↦ by
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨h.rows, h.rowsNoWrap, h.rowsApart⟩

/-- **The template describes the gather's start.** -/
theorem gather_match {m : MachineData} (h : GatherOk m) : Match (gEnv m) gS m := by
  refine Transpose.tpl_match h.frameOk (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
    (fun p hp ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · simp only [List.mem_singleton] at hp
    subst hp
    show rowsAddr.eval (gEnv m) = (gEnv m).base rowsRegion + BitVec.ofInt 64 0
    rw [Env.base_eq (gEnv_rows m)]
    simp [rowsAddr, Sym.eval, BinOp.apply, gEnv, Transpose.Setting.env, Lanes.Tpl.env,
      Env.ofMachine, gVars, rowsOf]
  · simp only [List.mem_singleton] at hw
    subst hw
    show m.dmem.get? ((gEnv m).base 0 + BitVec.ofNat 64 (64 + i)) =
      some (byteOf (word m.dmem (rspOf m + 64#64)) i)
    rw [show (gEnv m).base 0 = rspOf m from rfl, ← addr_add]
    exact get?_of_word (fun j hj ↦ by
      rw [addr_add]; exact h.frame (64 + j) (by simp only [frameSize]; omega)) hi
  · simp only [stageVregs, List.mem_singleton] at hp
    subst hp
    intro j hj
    rw [h.ymm9 j hj]
    rcases j with _ | _ | _ | _ | j
    all_goals first
      | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
      | (rw [ite_eq_right (by omega)]; rfl)

/-- **A gathered bit** is its row's bit at the start. -/
theorem gather_bit {m d : MachineData} (h : GatherOk m) (hm : Match (gEnv m) wG.S0 d) {z c : Nat}
    (hz : z < 64) (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * z))).getLsbD c =
      (word m.dmem (rowsOf m + BitVec.ofNat 64 (64 * (gatherSrc wG.S0 z c).1))).getLsbD
        (gatherSrc wG.S0 z c).2 := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp wG_src z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  have hwf := gather_wf h
  rw [Transpose.word_of_loadInt (hm.loadSym_ro hwf (r := 0) rfl
    (by simp only [lanesT, frameSize]; omega) (by decide)).1]
  unfold gatherSrc
  revert hall
  cases hs : srcOf wG.S0 (704 + 8 * z) c with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
    rw [show 64 * (o' / 64) = o' by omega]
    rw [Transpose.word_of_loadInt ((gather_match h).load_mem0_ro hwf (gEnv_rows m)
      (by simp only [rowsSize]; omega) (by decide) (fun _ _ _ ↦ rfl)).1]
    unfold srcOf at hs
    split at hs
    · rename_i r1 o1 n1 c1 he
      split at hs
      · rename_i hn
        subst hn
        cases hs
        have hb : bitIs (loadSym wG.S0.mem 0 (704 + 8 * z) 8) c (.load rowsRegion o' 8, c') = true := by
          unfold bitIs; rw [he]; exact beq_self_eq_true _
        rw [getLsbD_of_bitIs _ hc hb]
        rfl
      · cases hs
    · cases hs

end

section
variable [Host]

/-- **The gather**: from the word loop's head, the machine reaches the swap loop's head with the next
stage's start, where bit `c` of the frame word `z` at `704` is the source bit `gatherSrc wG.S0 z c`
of the rows at the start; RSP is the start's, memory outside the frame's bytes `[96, 1216)` the
start's. -/
public theorem gather_spec {k : Nat} (hp : Placed code k) {m : MachineData} (h : GatherOk m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 257) ∧
      Match (gEnv m) wG.S0 st.data ∧ StageOk st.data 960 0 ∧ rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * z))).getLsbD c =
        (word m.dmem (rowsOf m + BitVec.ofNat 64 (64 * (gatherSrc wG.S0 z c).1))).getLsbD
          (gatherSrc wG.S0 z c).2) ∧
      st.data.regs.get64 .rax = m.regs.get64 .rax ∧ st.data.regs.get64 .r14 = m.regs.get64 .r14 ∧
      st.data.regs.get64 .rsi = m.regs.get64 .rax + 1#64 ∧
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st.data.regs.get64 r = m.regs.get64 r) ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 96 1216) ∧
      Kept m.dmem st.data.dmem ∧ st.data.df = m.df)
      ⟨m, Host.addrOf (k + gatherAt)⟩ := by
  have hn := wG_next
  have he : EndOk wG.S0 96 1216 = true := by
    simp only [NextOk, Transpose.NextOk, Bool.and_eq_true] at hn; exact hn.1.1
  have hwf := gather_wf h
  refine walk_then hp wG hwf ⟨trivial, trivial⟩ rfl (gather_match h) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hs, hso⟩ := Transpose.end_of_leaf hwf hm he
  obtain ⟨hrax, hr14, hrsi, hkeep⟩ := wG_regs
  refine .done _ ⟨hpc, hm, Transpose.stageOk_of_leaf h.frameOk hwf hm hn (forms_ok 960 0), hs,
    fun z hz c hc ↦ gather_bit h hm hz hc, hm.regs _ _ hrax, hm.regs _ _ hr14, ?_,
    fun r hr ↦ hm.regs r _ (Transpose.keeps_get hkeep hr), hso, hm.kept_ro hwf, hm.df⟩
  rw [hm.regs _ _ hrsi]
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rfl

end

end ProverAsm.Witness.X64.Lanes
