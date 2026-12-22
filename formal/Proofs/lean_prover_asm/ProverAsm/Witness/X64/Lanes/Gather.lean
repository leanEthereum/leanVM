module

public import ProverAsm.Witness.X64.Lanes.Swaps
public meta import ProverAsm.Witness.X64.Lanes.Swaps

/-!
# The transpose's gather

From the head of the `lanes` closure's word loop (`gatherAt`, `.LClosure1Closure1_3`), the closure
gathers the 64 rows of the lane and word (`state[64·lane + z][w]`, at `64 z` from `rows`, the
address `R14 + [RSP + 64] + 8·RAX`) into the 16 spilled registers (frame offsets `704` to `1216`),
by `vmovsd`/`vmovlhps` pairs and `transpose4`, and reaches the swap loop's head (`257`).

- `gS`: the walk's template: the stage template's frame and constants (`stageS`), and region 5 the
  64 rows, read only, at the address the code forms (an alias over ghosts 18, 19 and 27: RAX, R14 and
  the frame word at `64`);
- `GatherOk m`: the machine state `m` is what `gS` describes;
- `gather_spec`: the machine reaches the swap loop's head with the next stage's start
  (`StageOk _ 960 0`), where bit `c` of the frame word `z` at `704` is the source bit `gatherSrc z c`
  of the rows; RSP is the start's, and memory outside the frame's bytes `[96, 1216)` is the start's.
-/

namespace ProverAsm.Witness.X64.Lanes

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.Closure1Closure1

@[expose] public section

/-- The rows' size: 64 rows of a word, `64` bytes apart. -/
def rowsSize : Nat := 4040

/-- **The gather's template.** -/
def gS : SState :=
  { initRo [1, 2, 3, 4, 5] [frameSize, 32, 8, 8, 8, rowsSize]
      [(.rsp, .ptr 0 0), (.rax, .var 18), (.r14, .var 19)] constLabels
      [alignFact 0 16, alignFact 0 32, alignFact 1 32] [(rowsAddr, 5, 0)] with
    known := ⟨0, 64, 8, .var 27⟩ :: constWords, vregs := [(.mm9, mask8Lanes)] }

section
variable [Kraken.Labels]

/-- The rows' address at a machine state: `R14 + [RSP + 64] + 8·RAX`. -/
def rowsOf (m : MachineData) : BitVec 64 :=
  m.regs.get64 .r14 + (word m.dmem (rspOf m + 64#64) + m.regs.get64 .rax * 8#64)

/-- The gather's ghosts: RAX, R14 and the frame word at `64`. -/
def gVars (m : MachineData) (j : Nat) : BitVec 64 :=
  if j = 18 then m.regs.get64 .rax else if j = 19 then m.regs.get64 .r14
  else if j = 27 then word m.dmem (rspOf m + 64#64) else 0

/-- The gather's environment. -/
def gEnv (m : MachineData) : Env :=
  { Env.ofMachine m (stageRegions m ++ [(rowsOf m, rowsSize)]) (gVars m) with
    roRegions := [1, 2, 3, 4, 5] }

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

/-- Every bit of the 64 frame words from `704` in the gather's leaf `S` has a source, a row. -/
@[expose] public def GSrcAll (S : SState) : Bool :=
  (List.range 64).all fun z ↦ (List.range 64).all fun c ↦
    match srcOf S (704 + 8 * z) c with
    | some (r, o', c') => r == 5 && o' % 64 == 0 && decide (o' < 4096) && decide (c' < 64)
    | none => false

/-- The gather's source of bit `c` of frame word `z` from `704`: a row and a bit. -/
@[expose] public def gatherSrc (S : SState) (z c : Nat) : Nat × Nat :=
  match srcOf S (704 + 8 * z) c with
  | some (_, o', c') => (o' / 64, c')
  | none => (0, 0)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wG := run code (jumpTable code) [257] 54 gS

end

theorem wG_next : NextOk wG.S0 960 0 96 1216 = true := by heavy_decide
theorem wG_src : GSrcAll wG.S0 = true := by heavy_decide

public section

variable [Kraken.Labels]

theorem gEnv_base (m : MachineData) (r : Nat) (hr : 1 ≤ r) (hr5 : r < 5) :
    (gEnv m).base r = constBase r := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rcases r with _ | _ | _ | _ | r
  all_goals first | rfl | omega

theorem gEnv_regions (m : MachineData) :
    (gEnv m).regions = (rspOf m, frameSize) :: constRegions ++ [(rowsOf m, rowsSize)] := rfl

/-- **The gather's environment is well formed.** -/
theorem gather_wf {m : MachineData} (h : GatherOk m) : (gEnv m).WFRo where
  noWrap r b n hb := by
    rw [gEnv_regions] at hb
    rcases r with _ | _ | _ | _ | _ | _ | r
    · cases hb; exact h.noWrap
    · exact h.consts.noWrap (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp)
    · exact h.consts.noWrap (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp)
    · exact h.consts.noWrap (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp)
    · exact h.consts.noWrap (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp)
    · cases hb; exact h.rowsNoWrap
    · simp [constRegions] at hb
  mapped r b n hb i hi := by
    rw [gEnv_regions] at hb
    rcases r with _ | _ | _ | _ | _ | _ | r
    · cases hb; exact h.frame i hi
    · exact h.consts.mapped (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp) i hi
    · exact h.consts.mapped (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp) i hi
    · exact h.consts.mapped (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp) i hi
    · exact h.consts.mapped (b, n) (by simp only [constRegions] at hb ⊢; cases hb; simp) i hi
    · cases hb; exact h.rows i hi
    · simp [constRegions] at hb
  disjointOf r r' b b' n n' hro hne hb hb' := by
    rw [gEnv_regions] at hb hb'
    have hr0 : r = 0 := by
      refine Classical.byContradiction fun h0 ↦ hro ?_
      have hlt := (List.getElem?_eq_some_iff.mp hb).1
      simp only [constRegions, List.length_cons, List.length_append, List.length_nil] at hlt
      show r ∈ [1, 2, 3, 4, 5]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    subst hr0
    cases hb
    rcases r' with _ | _ | _ | _ | _ | _ | r'
    · exact absurd rfl hne
    · exact h.consts.apart (b', n') (by simp only [constRegions] at hb' ⊢; cases hb'; simp)
    · exact h.consts.apart (b', n') (by simp only [constRegions] at hb' ⊢; cases hb'; simp)
    · exact h.consts.apart (b', n') (by simp only [constRegions] at hb' ⊢; cases hb'; simp)
    · exact h.consts.apart (b', n') (by simp only [constRegions] at hb' ⊢; cases hb'; simp)
    · cases hb'; exact h.rowsApart
    · simp [constRegions] at hb'

/-- **The template describes the gather's start.** -/
theorem gather_match {m : MachineData} (h : GatherOk m) : Match (gEnv m) gS m := by
  have h0 : Match (gEnv m) (initRo [1, 2, 3, 4, 5] [frameSize, 32, 8, 8, 8, rowsSize]
      [(.rsp, .ptr 0 0), (.rax, .var 18), (.r14, .var 19)] constLabels
      [alignFact 0 16, alignFact 0 32, alignFact 1 32] [(rowsAddr, 5, 0)]) m := by
    refine match_ofMachine_ro (by simp [RegionsOk, stageRegions, constRegions, frameSize, rowsSize])
      ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ ⟨?_, trivial⟩
    · show m.regs.get64 .rsp = (Sym.ptr 0 0).eval (gEnv m)
      simp [Sym.eval, Env.base, gEnv, stageRegions, Env.ofMachine, rspOf]
    · show m.regs.get64 .rax = (Sym.var 18).eval (gEnv m)
      rfl
    · show m.regs.get64 .r14 = (Sym.var 19).eval (gEnv m)
      rfl
    · refine align_bound (r := 0) (k := 4) (by decide) ?_
      show (rspOf m).toNat % 16 = 0
      have := h.align
      omega
    · refine align_bound (r := 0) (k := 5) (by decide) ?_
      show (rspOf m).toNat % 32 = 0
      exact h.align
    · refine align_bound (r := 1) (k := 5) (by decide) ?_
      exact h.consts.align
    · show rowsAddr.eval (gEnv m) = (gEnv m).base 5 + BitVec.ofInt 64 0
      simp [rowsAddr, Sym.eval, BinOp.apply, Env.base, gEnv, Env.ofMachine, gVars, rowsOf,
        stageRegions, constRegions]
  refine { h0 with known := ?_, vregs := ?_ }
  · intro w hw i hi
    simp only [gS, List.mem_cons] at hw
    rcases hw with rfl | hw
    · show m.dmem.get? ((gEnv m).base 0 + BitVec.ofNat 64 (64 + i)) =
        some (byteOf (word m.dmem (rspOf m + 64#64)) i)
      rw [show (gEnv m).base 0 = rspOf m from rfl, ← addr_add]
      exact get?_of_word (fun j hj ↦ by
        rw [addr_add]; exact h.frame (64 + j) (by simp only [frameSize]; omega)) hi
    · have hr : 1 ≤ w.r ∧ w.r < 5 := by
        simp only [constWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [gEnv_base m w.r hr.1 hr.2]
      have := h.consts.words w hw i hi
      have hv : w.v.eval (gEnv m) = BitVec.ofNat 64 (litVal w.v) := by
        simp only [constWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hv]
      exact this
  · intro r ls hl
    simp only [gS, SState.vreg, vlookup] at hl
    split at hl
    · rename_i hr
      subst hr
      cases hl
      intro j hj
      rw [h.ymm9 j hj]
      rcases j with _ | _ | _ | _ | j
      all_goals first
        | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
        | (rw [ite_eq_right (by omega)]; rfl)
    · cases hl

/-- **A gathered bit** is its row's bit at the start. -/
theorem gather_bit {m d : MachineData} (h : GatherOk m) (hm : Match (gEnv m) wG.S0 d) {z c : Nat}
    (hz : z < 64) (hc : c < 64) :
    (word d.dmem (rspOf m + BitVec.ofNat 64 (704 + 8 * z))).getLsbD c =
      (word m.dmem (rowsOf m + BitVec.ofNat 64 (64 * (gatherSrc wG.S0 z c).1))).getLsbD
        (gatherSrc wG.S0 z c).2 := by
  have hall := List.all_eq_true.mp (List.all_eq_true.mp wG_src z (List.mem_range.mpr hz)) c
    (List.mem_range.mpr hc)
  have hwf := gather_wf h
  rw [word_of_loadInt (hm.loadSym_ro hwf (r := 0) rfl (by simp only [frameSize]; omega)
    (by decide)).1]
  unfold gatherSrc
  revert hall
  cases hs : srcOf wG.S0 (704 + 8 * z) c with
  | none => simp
  | some t =>
    obtain ⟨r, o', c'⟩ := t
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    rintro ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩
    rw [show 64 * (o' / 64) = o' by omega]
    rw [word_of_loadInt ((gather_match h).load_mem0_ro hwf (r := 5) rfl
      (by simp only [rowsSize]; omega) (by decide) (fun _ _ _ ↦ rfl)).1]
    unfold srcOf at hs
    split at hs
    · rename_i r1 o1 n1 c1 he
      split at hs
      · rename_i hn
        subst hn
        cases hs
        have hb : bitIs (loadSym wG.S0.mem 0 (704 + 8 * z) 8) c (.load 5 o' 8, c') = true := by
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
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 96 1216))
      ⟨m, Host.addrOf (k + gatherAt)⟩ := by
  have hn := wG_next
  simp only [NextOk, EndOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
  obtain ⟨⟨⟨⟨⟨hrsp, hlim⟩, hhi⟩, hrcx⟩, hrdi⟩, hv⟩ := hn
  have hwf := gather_wf h
  refine walk_then hp wG hwf ⟨trivial, trivial⟩ rfl (gather_match h) ⟨fun st hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hs : rspOf st.data = rspOf m := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    simp [Sym.eval, Env.base, gEnv, stageRegions, Env.ofMachine]
  have hk : Kept m.dmem st.data.dmem := hm.kept_ro hwf
  have hso : SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 96 1216) :=
    (hm.sameOutside_within hwf hlim).mono fun a ⟨p, hp', b, sz, hb, h1, h2⟩ ↦ by
      simp only [List.mem_singleton] at hp'
      subst hp'
      cases hb
      exact ⟨h1, h2⟩
  refine .done _ ⟨hpc, hm, ⟨?_, fun i hi' ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩, hs,
    fun z hz c hc ↦ gather_bit h hm hz hc, hso⟩
  · rw [hs]; exact h.align
  · rw [hs]; exact hk _ (h.frame i hi')
  · rw [hs]; exact h.noWrap
  · rw [hs]; exact h.consts.of_frame hk hhi hso
  · rw [hm.regs .rcx _ hrcx, hs]
    simp [Sym.eval, Env.base, gEnv, stageRegions, Env.ofMachine]
  · rw [hm.regs .rdi _ hrdi]; rfl
  · intro j' hj
    rw [hm.vregs .mm9 _ hv j' hj]
    rcases j' with _ | _ | _ | _ | j'
    all_goals first
      | (simp [mask8Lanes, vlaneAt, Sym.eval]; done)
      | (rw [ite_eq_right (by omega)]; rfl)

end

end ProverAsm.Witness.X64.Lanes
