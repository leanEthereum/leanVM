module

public import ProverX64V3Clmul.Shim.DecodeOp.Keccak
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.DecodeOp.Cuts
public meta import ProverX64V3Clmul.Shim.DecodeOp.Leaf

/-!
# `decode_op`: the entry and the dispatch

`entry_at`: the caller's state is at `entry` (`entry_wf`, the four regions); `entry_final`: a tag
past `5` is an error, else RAX the tag at `disp`; `disp_final`: the jump through `.LJTI20_0`
(`jump_target`) to the tag's arm. `decode_op_spec`: from the entry, the return with
`decodeOp`'s result at RDI.
-/

namespace ProverX64V3Clmul.Shim.DecodeOp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.End
open ProverAsm.Runtime (wordOf wordAt_of_digits wordOf_congr)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp (code)
open ProverAsm.Model.Shim (decodeOp badInput)

set_option Elab.async false

/-! The walks this module's leaf checks read: a walk's states are its module's definitions, so
the kernel's checks on them stay here. -/

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wDisp := run code (jumpTable code) cuts disp.i disp.S

end

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev gE (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize [(tableLabel, 24)]

theorem entry_regions (m0 : MachineData) :
    entry.regions (gE m0) = [(fbase m0, frameSize + 8), (out m0, 48), (recA m0, 96), (tab, 24)] :=
  rfl

/-- **The entry's regions**: not wrapping, data memory, the frame and the result apart from the
others. -/
theorem entry_wf (h : Pre k m0) : (entry.envAt k (gE m0) m0).WFRo := by
  have hfb := h.fbase_toNat
  obtain ⟨hs1, hs2, hs3⟩ := h.stack
  have hreg : ∀ r b n, (entry.envAt k (gE m0) m0).regions[r]? = some (b, n) →
      r < 4 ∧ (entry.regions (gE m0))[r]?.getD (0, 0) = (b, n) := fun r b n hr ↦ by
    have h' : (entry.regions (gE m0))[r]? = some (b, n) := hr
    refine ⟨?_, by rw [h']; rfl⟩
    rw [entry_regions] at h'
    by_contra hr4
    rw [List.getElem?_eq_none (by simp; omega)] at h'
    cases h'
  refine ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
  · obtain ⟨hr4, he⟩ := hreg r b n hr
    rw [entry_regions] at he
    obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Prod.mk.injEq] at he
    all_goals obtain ⟨rfl, rfl⟩ := he
    · omega
    · exact h.outNw
    · exact h.recNw
    · exact h.table.2.1
  · obtain ⟨hr4, he⟩ := hreg r b n hr
    rw [entry_regions] at he
    show (m0.dmem.get? _).isSome
    obtain rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Prod.mk.injEq] at he
    all_goals obtain ⟨rfl, rfl⟩ := he
    · exact hs3 i hi
    · exact h.outMap i hi
    · exact h.recMap i hi
    · exact h.table.1 i hi
  · obtain ⟨hr4, he1⟩ := hreg r b n hr
    obtain ⟨hr4', he2⟩ := hreg r' b' n' hr'
    have hr2 : r < 2 := by
      by_contra h2
      apply hro
      show r ∈ [2, 3]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    rw [entry_regions] at he1 he2
    have hfo := h.frameOut
    have hfr := h.frameRec
    have hft := h.frameTab
    have hor := h.outRec
    have hot := h.outTab
    unfold Apart at hfo hfr hft hor hot
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : r' = 0 ∨ r' = 1 ∨ r' = 2 ∨ r' = 3 := by omega
    all_goals simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Prod.mk.injEq] at he1 he2
    all_goals obtain ⟨rfl, rfl⟩ := he1
    all_goals obtain ⟨rfl, rfl⟩ := he2
    all_goals first | exact absurd rfl hne | omega

/-- **The entry**: the caller's state at the function's address is at `entry`. -/
theorem entry_at (h : Pre k m0) :
    At2 k m0 frameSize NoOut NoH entry (fun _ _ ↦ True) (gE m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (entry_wf h) (fun _ hw ↦ (List.not_mem_nil hw).elim) (fun _ _ _ _ _ _ h ↦ h) trivial

/-- At the dispatch: RAX (ghost `20`) the record's tag, below `6`. -/
def DispP (m0 : MachineData) (g : Nat → BitVec 64) (_ : MachineData) : Prop :=
  g 20 = BitVec.ofNat 64 (w m0 0) ∧ w m0 0 < 6

omit [Host] in
/-- A 4-byte load is the word `wordOf` reads. -/
theorem load4 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 4 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 4) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, ProverAsm.Runtime.LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- **The jump table's target**: at the dispatch, RAX the tag `j` below `6`, the jump's address is
arm `j`'s. -/
theorem jump_target (h : Pre k m0) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {s : MachineState} (hA : At2 k m0 frameSize NoOut NoH disp P g s)
    {j : Nat} (hj : j < 6) (h20 : g 20 = BitVec.ofNat 64 j) :
    Int64.ofBitVec ((Sym.bin .add .W64 (.label ".LJTI20_0") (.un (.sext .W32) .W64
      (.loadx 3 0 (.bin .mul .W64 (.var 20) (.lit 4)) 4))).eval (disp.envAt k g s.data)) =
      Host.addrOf (k + armAt[j]) := by
  obtain ⟨-, -, hjt⟩ := h.table
  obtain ⟨v, hbytes, hv⟩ := hjt j hj
  have hb3 : (disp.envAt k g s.data).base 3 = tab := hA.m.labels tableLabel 3 rfl
  have hidx : ((Sym.bin .mul .W64 (.var 20) (.lit 4)).eval (disp.envAt k g s.data)).toNat =
      4 * j := by
    show (BinOp.apply .mul .W64 (g 20) (BitVec.ofNat 64 4)).toNat = _
    rw [h20]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- The four bytes at the table's entry are `v`'s.
  have hword : wordOf s.data.dmem (tab + BitVec.ofNat 64 (4 * j)) 4 = v.toNat := by
    have hw := wordAt_of_digits (d := m0.dmem) (a := tab + BitVec.ofNat 64 (4 * j)) (n := 4)
      (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)
    rw [← hw.2]
    exact wordOf_congr fun i hi ↦ by
      rw [addr_add, kept_of h rfl rfl hA h.frameTab h.table.2.1 h.table.1 (by omega)]
  have hload : (Sym.loadx 3 0 (.bin .mul .W64 (.var 20) (.lit 4)) 4).eval
      (disp.envAt k g s.data) = BitVec.ofNat 64 v.toNat := by
    show (disp.envAt k g s.data).load 3 (0 + _) 4 = _
    rw [hidx, load4, hb3, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 (Kraken.Labels.label! ".LJTI20_0").toBitVec
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec (tab + v.signExtend 64) = _
  rw [hv]
  rfl

/-- **The dispatch** to the tag's arm. -/
theorem disp_final (hp : Placed code k) (h : Pre k m0) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k m0 frameSize NoOut NoH disp (DispP m0) g s) :
    Eventually (step1 Host.exe) (Final m0) s := by
  obtain ⟨h20, hlt⟩ := hA.p
  refine At2.walk hp hA wDisp ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : s1.pc = Host.addrOf (k + armAt[w m0 0]) := hpc.trans (jump_target h hA hlt h20)
  have edge : ∀ i, s1.pc = Host.addrOf (k + (arm i).i) →
      edgeOk2 [] disp (arm i) 4 _ [] = true →
      (disp.dirty ++ []).all (covered [] [] disp (arm i)) = true →
      At2 k m0 frameSize NoOut NoH (arm i) (fun _ _ ↦ True) (gOf [] (disp.envAt k g s.data)) s1 :=
    fun i hpc hok hcv ↦ At2.next hA hm hpc hok (fresh2_none (Nat.le_refl _))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) trivial
  generalize hj : w m0 0 = j at hlt hpc'
  match j, hlt, hpc' with
  | 0, _, hpc' => exact xor_final hp h hj (edge 14 hpc' (by heavy_decide) (by heavy_decide))
  | 1, _, hpc' => exact mul_final hp h hj (edge 78 hpc' (by heavy_decide) (by heavy_decide))
  | 2, _, hpc' => exact set_final hp h hj (edge 44 hpc' (by heavy_decide) (by heavy_decide))
  | 3, _, hpc' => exact deref_final hp h hj (edge 59 hpc' (by heavy_decide) (by heavy_decide))
  | 4, _, hpc' => exact jump_final hp h hj (edge 30 hpc' (by heavy_decide) (by heavy_decide))
  | 5, _, hpc' => exact keccak_all hp h hj (edge 102 hpc' (by heavy_decide) (by heavy_decide))

/-- **`decode_op(out, rec)`**: from the entry, the return with `decodeOp` of the record's words at
`out` (`StatusOpAt`), memory changed only there and in the frame. -/
theorem decode_op_spec (hp : Placed code k) (h : Pre k m0) :
    Eventually (step1 Host.exe) (Final m0) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at h
  have hc0 : ∀ {b : Bool}, (SBool.and (.not (.cmp .ult .W64 (.load 2 0 8) (.lit 5)))
      (.not (.cmp .eq .W64 (.load 2 0 8) (.lit 5)))).eval (entry.envAt k (gE m0) m0) = b →
      (b = true ↔ 5 < w m0 0) := fun {b} hb ↦ by
    rw [← hb, eval_and, eval_not, eval_not, eval_ult _ _ (by decide), eval_eqn _ _ (by decide), toNat_rec h rfl rfl hA
      (o := 0) (by decide) (by decide)]
    simp only [Nat.reduceDiv, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  refine At2.walk hp hA wEntry ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- A tag past `5`.
    have h5 := (hc0 hc.1).mp rfl
    exact .done _ (exit_final h rfl rfl hA hm hpc (by heavy_decide)
      (err_post hm (base1 rfl hA.fixed _ _) (by heavy_decide) (by heavy_decide)
        (decodeOp_bad _ h5)))
  · -- The dispatch.
    have h5 : ¬ 5 < w m0 0 := fun h' ↦ by simpa using (hc0 hc.1).mpr h'
    have h20 : (Sym.load 2 0 8).eval (entry.envAt k (gE m0) m0) = BitVec.ofNat 64 (w m0 0) :=
      rec_load' h rfl rfl hA (o := 0) (by decide) (by decide)
    have hbd : ∀ q ∈ disp.bounds, (q.1.eval (disp.envAt k
        (gOf [(20, .load 2 0 8)] (entry.envAt k (gE m0) m0)) s1.data)).toNat < q.2 := by
      intro q hq
      simp only [disp, mk, List.mem_singleton] at hq
      subst hq
      show ((Sym.load 2 0 8).eval (entry.envAt k (gE m0) m0)).toNat < 6
      rw [h20, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w_lt _ _)]
      omega
    have hB : At2 k m0 frameSize NoOut NoH disp (DispP m0)
        (gOf [(20, .load 2 0 8)] (entry.envAt k (gE m0) m0)) s1 := by
      have hpc' : s1.pc = Host.addrOf (k + disp.i) := hpc
      have hcv : (entry.dirty ++ [(0, 0, frameSize)]).all
          (covered [(20, .load 2 0 8)] [] entry disp) = true := by heavy_decide
      exact At2.next (B := disp) hA hm hpc' (σ := [(20, .load 2 0 8)]) (p := 4) (lim := [(0, 0, frameSize)])
        (by heavy_decide) (fresh2_none (Nat.le_refl _)) (fun _ hq ↦ (List.not_mem_nil hq).elim) hbd
        (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ⟨h20, by omega⟩
    exact disp_final hp h hB
end

end ProverX64V3Clmul.Shim.DecodeOp
