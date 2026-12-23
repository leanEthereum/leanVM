module

public import ProverAsm.Keccak.X64.HashMany.BackBlock
public meta import ProverAsm.Keccak.X64.HashMany.BackBlock

/-!
# The tail of a group's inputs: its head

After a group's whole blocks (`.LBB203_34`, `tailC`, in `Blocks`) the states' lanes are the whole
blocks absorbed (`TailP`). The machine gets there from a group's head when `len < 136` (`group_tail`) and
from after the last whole block's 4-way Keccak-f (`back_tail`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

theorem sv_gt_low : ∀ j < 200, sv σgt j = .var j := by decide +kernel

theorem sv_gt_lane : ∀ q < 100, sv σgt (200 + q) = .var (100 + q / 4) := by decide +kernel

theorem sv_bt_low : ∀ j < 200, sv σbt j = .var j := by decide +kernel

theorem sv_bt_lane : ∀ q < 100, sv σbt (200 + q) = laneSym q := by decide +kernel

theorem sv_gb_30 : sv σgb 30 = .var 30 := by decide +kernel

theorem sv_bb_cnt2 : sv σbb 30 = .var 30 ∧ sv σbb 50 = .bin .add .W64 (.var 50) (.lit 1) := by
  decide +kernel

public section

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf at a cut over the frame's regions**: `B`'s first ten regions, dirty ranges and bounds
the frame's, from a cut `A` with the same first ten regions, under `σ` that keeps the ghosts below
50. -/
theorem next_frame {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {S' : SState}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 10 S' [(9, 0, 3136)] = true)
    (hrs : ∀ r < 10, A.rs[r]? = frameC.rs[r]?) (hdirty : A.dirty = [(0, 0, 48), (9, 0, 3136)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hlow : ∀ j < 50, sv σ j = .var j)
    (hBrs : ∀ r < 10, B.rs[r]? = frameC.rs[r]?) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136)])
    (hBb : B.bounds = frameC.bounds)
    (hfr : Fresh2 m0 st'.data (Out S m0) B (gOf σ (A.envAt k g st.data)) 10)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hg : ∀ j < 50, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, hlow j hj]; rfl
  have hreg : ∀ r < 10, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hrs r hr, hBrs r hr]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      simp only [frameC_rs, rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide)]
  refine hA.next (B := B) hm hpc hok hfr hal ?_ ?_ hP
  · intro q hq
    rw [hBb] at hq
    have hq' := hbd q hq
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ r < 10, alignFact r 32 ∈ A.S.bounds →
        ((alignFact r 32).1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat <
          (alignFact r 32).2 := by
      intro r hr hmem
      have h0 := hA.m.bounds _ _ hmem
      simp only [alignFact, Sym.eval] at h0 ⊢
      rw [show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r =
        (A.envAt k g st.data).base r by unfold Env.base; rw [hreg r hr]]
      exact h0
    rcases hq with rfl | rfl | rfl <;> exact key _ (by decide) hq'
  · rintro a (⟨q, hq, b', sz, hb', h1, h2⟩ | h)
    · rw [hdirty] at hq
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨(0, 0, 48), by simp [hBd], b', sz, by rw [hreg 0 (by decide)]; exact hb', h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [hBd], b', sz, by rw [hreg 9 (by decide)]; exact hb', h1,
          h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [hBd], b', sz, by rw [hreg 9 (by decide)]; exact hb', h1,
          h2⟩
    · exact .inr h

/-- **A leaf at the tail's head**, from a cut whose first ten regions are the frame's, under `σ`
that keeps the ghosts below 200. -/
theorem to_tail {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {S' : SState}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + tailC.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A tailC 10 S' [(9, 0, 3136)] = true)
    (hrs : ∀ r < 10, A.rs[r]? = frameC.rs[r]?) (hdirty : A.dirty = [(0, 0, 48), (9, 0, 3136)])
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hlow : ∀ j < 200, sv σ j = .var j)
    (hP : TailP m0 (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) (gOf σ (A.envAt k g st.data)) st' :=
  next_frame hA hm hpc hok hrs hdirty hbd (fun j hj => hlow j (by omega)) (fun _ _ => rfl) rfl rfl
    (fresh2_none (by decide)) (fun q hq => by cases hq) hP

/-- **From after the last whole block's 4-way Keccak-f to the tail's head.** -/
theorem back_tail (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) backC (BackP m0) g st)
    (hm : Match (backC.envAt k g st.data) wBack.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + tailC.i))
    (hc : (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1)) =
      BinOp.apply .shr .W64 (mhS.eval (backC.envAt k g st.data)) (BitVec.ofNat 64 7)) :
    At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) (gOf σbt (backC.envAt k g st.data)) st' := by
  obtain ⟨hdf, h40, hst, G, b, hG, hGA, hout, hb, hBA, hl⟩ := hA.p
  have hlow : ∀ j < 200, gOf σbt (backC.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, sv_bt_low j hj]; rfl
  have hreg9 : (backC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact block_region9
  have hso := hm.sameOutside_within hA.wf back_writes
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hnb : b + 1 = lenN m0 / 136 := by
    have hn := nblocks_eval (backC.envAt k g st.data)
    rw [show (backC.envAt k g st.data).vars 3 = g 3 from rfl, h3, ← hc, hBA.1] at hn
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat] at hn
    have : 4 * lenN m0 < 2 ^ 64 := by have := pre_arith hpre hG; have := (reg m0 .rsi).isLt; omega
    omega
  have h9 : (backC.envAt k g st.data).base 9 = g 40 := Env.base_eq (env := backC.envAt k g st.data)
    (block_region9 (g := g))
  refine to_tail hA hm hpc back_tail_ok (fun r hr => ?_) rfl (fun q hq => ?_) sv_bt_low ?_
  · show blockRs[r]? = _
    rw [blockRs, List.getElem?_append_left (by simp [frameC_rs, rsE]; omega)]
  · simpa [backC, frameC, Cut2.S, init] using hq
  · refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, fun i hi => ?_, G, hG, ?_,
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), fun i hi j hj => ?_⟩
    · rw [hlow _ (by omega)]; exact hst i hi
    · obtain ⟨h30, h33, h34, h35, h36, h37, h38, h39, h41, h31, h32'⟩ := hGA
      exact ⟨by rw [hlow 30 (by decide)]; exact h30, by rw [hlow 33 (by decide)]; exact h33,
        by rw [hlow 34 (by decide)]; exact h34, by rw [hlow 35 (by decide)]; exact h35,
        by rw [hlow 36 (by decide)]; exact h36, by rw [hlow 37 (by decide)]; exact h37,
        by rw [hlow 38 (by decide)]; exact h38, by rw [hlow 39 (by decide)]; exact h39,
        by rw [hlow 41 (by decide)]; exact h41, by rw [hlow 31 (by decide)]; exact h31,
        by rw [hlow 32 (by decide)]; exact h32'⟩
    · rw [show 200 + 4 * i + j = 200 + (4 * i + j) by omega]
      simp only [gOf, sv_bt_lane (4 * i + j) (by omega)]
      rw [laneSym_eval rfl (fun _ => rfl) hi hj, h9, ← hnb]
      exact hl ⟨i, hi⟩ j hj

/-- **From a group's head to the tail's head**, `len < 136`. -/
theorem group_tail (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) groupC (GroupP m0) g st)
    (hm : Match (groupC.envAt k g st.data) wGroup.S3 st'.data)
    (hpc : st'.pc = Host.addrOf (k + tailC.i)) (hlen : lenN m0 < 136) :
    At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) (gOf σgt (groupC.envAt k g st.data)) st' := by
  obtain ⟨hdf, h40, hst, G, hG, hGA, hout⟩ := hA.p
  have hlow : ∀ j < 200, gOf σgt (groupC.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, sv_gt_low j hj]; rfl
  have hreg9 : (groupC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (groupC.regions g)[9]? = _
    rw [Cut.regions_get, show groupC.rs = rsE ++ [(40, 3136)] from frameC_rs]
    simp [rsE, h40]
  have hso := hm.sameOutside_within hA.wf group_tail_writes
  refine to_tail hA hm hpc group_tail_ok (fun r hr => rfl) rfl (fun q hq => ?_) sv_gt_low ?_
  · simpa [groupC, frameC, Cut2.S, init] using hq
  · refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, fun i hi => ?_, G, hG, ?_,
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), fun i hi j hj => ?_⟩
    · rw [hlow _ (by omega)]; exact hst i hi
    · obtain ⟨h30, h33, h34, h35, h36, h37, h38, h39, h41, h31, h32'⟩ := hGA
      exact ⟨by rw [hlow 30 (by decide)]; exact h30, by rw [hlow 33 (by decide)]; exact h33,
        by rw [hlow 34 (by decide)]; exact h34, by rw [hlow 35 (by decide)]; exact h35,
        by rw [hlow 36 (by decide)]; exact h36, by rw [hlow 37 (by decide)]; exact h37,
        by rw [hlow 38 (by decide)]; exact h38, by rw [hlow 39 (by decide)]; exact h39,
        by rw [hlow 41 (by decide)]; exact h41, by rw [hlow 31 (by decide)]; exact h31,
        by rw [hlow 32 (by decide)]; exact h32'⟩
    · rw [show 200 + 4 * i + j = 200 + (4 * i + j) by omega]
      simp only [gOf, sv_gt_lane (4 * i + j) (by omega), show (4 * i + j) / 4 = i by omega,
        show lenN m0 / 136 = 0 by omega]
      show g (100 + i) = _
      rw [hst i hi]
      simp [laneAt, stW, absorbBlocks, hi]

/-- **From a group's head**: to its first whole block, or to the tail's head when `len < 136`; the
slice bounds checks hold (`pre_arith`). -/
theorem group_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) groupC (GroupP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st := by
  have hin := cut_in0 hpre hA rfl rfl (by decide) hA.p.2.1
  obtain ⟨-, -, -, G, hG, hGA, -⟩ := hA.p
  have ha := pre_arith hpre hG
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hsl := (reg m0 .rsi).isLt
  have hx : (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3)) (BitVec.ofNat 64 2)).toNat =
      4 * lenN m0 * G := by
    have hG' : (g 30).toNat = G := by
      rw [hGA.1, BitVec.toNat_ofNat]; unfold outLenN at hG; have := (reg m0 .r9).isLt; omega
    have e1 : 4 * lenN m0 * G = 4 * (G * lenN m0) := by
      rw [Nat.mul_assoc, Nat.mul_comm (lenN m0)]
    have e2 : G * lenN m0 * 2 ^ 2 = 4 * (G * lenN m0) := Nat.mul_comm _ _
    have hm : (g 30 * g 3).toNat = G * lenN m0 := by
      rw [BitVec.toNat_mul, hG', h3, Nat.mod_eq_of_lt (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 2) = 2 from rfl,
      BitVec.toNat_shiftLeft, hm, Nat.shiftLeft_eq, e2, e1]
    exact Nat.mod_eq_of_lt (by omega)
  refine At2.walkR hR.lift hp hA hin wGroup (allOf_retOk (by decide +kernel)) ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hc, -⟩
    exfalso
    have h1 : CmpOp.apply .ult .W64 (g 4)
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3)) (BitVec.ofNat 64 2)) = true :=
      hc.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h1
    rw [hx, h4] at h1
    omega
  · rintro st' ⟨-, hc, -⟩
    exfalso
    have h1 : (!(CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 4))
        (BinOp.apply .sub .W64 (g 4) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3))
          (BitVec.ofNat 64 2)))) &&
      !(CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 4))
        (BinOp.apply .sub .W64 (g 4) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3))
          (BitVec.ofNat 64 2))))) = true := hc.1
    have hm4 : (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 4)).toNat = 4 * lenN m0 := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, h3]
      omega
    have hd : (BinOp.apply .sub .W64 (g 4) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 30) (g 3))
        (BitVec.ofNat 64 2))).toNat = (reg m0 .rsi).toNat - 4 * lenN m0 * G := by
      have := hx
      simp only [BinOp.apply, low_W64, ext_W64] at this ⊢
      rw [BitVec.toNat_sub, this, h4]
      omega
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at h1
    rw [hm4, hd] at h1
    exact h1.2 (BitVec.eq_of_toNat_eq (by rw [hm4, hd]; omega))
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .ult .W64 (g 3) (BitVec.ofNat 64 136))) = true := hc.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    rw [show (BitVec.ofNat 64 136).toNat = 136 from rfl, h3] at h1
    exact .done _ (.inl ⟨_, group_block hpre hA hm hpc (by omega), hn.of_match hA.wf rfl hm,
      gOf_var sv_gb_30⟩)
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .ult .W64 (g 3) (BitVec.ofNat 64 136))) = false := hc.1
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq] at h1
    rw [show (BitVec.ofNat 64 136).toNat = 136 from rfl, h3] at h1
    exact .done _ (.inr ⟨_, group_tail hpre hA hm hpc (by omega), hn.of_match hA.wf rfl hm,
      gOf_var (sv_gt_low 30 (by decide))⟩)

/-- **From after the 4-way Keccak-f**: to the next whole block, or to the tail's head after the
last. -/
theorem back_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) backC (BackP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 30 = g 30 ∧ g' 50 = g 50 + 1#64) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) tailC (TailP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 30 = g 30) st := by
  obtain ⟨-, h40, -, G, b, hG, -, -, hb, hBA, -⟩ := hA.p
  refine At2.walkR hR.lift hp hA (block_in hpre hA rfl rfl rfl h40 hG hBA hb)
    wBack (allOf_retOk (by decide +kernel)) ⟨?_, ?_, trivial⟩
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1))
        (BinOp.apply .shr .W64 (mhS.eval (backC.envAt k g st.data)) (BitVec.ofNat 64 7)))) = true :=
      hc.1
    simp only [CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h1
    exact .done _ (.inl ⟨_, back_block hpre hA hm hpc h1, hn.of_match hA.wf rfl hm,
      gOf_var sv_bb_cnt2.1, by
        simp only [gOf, sv_bb_cnt2.2]
        show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
        simp only [BinOp.apply, low_W64, ext_W64]⟩)
  · rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1))
        (BinOp.apply .shr .W64 (mhS.eval (backC.envAt k g st.data)) (BitVec.ofNat 64 7)))) = false :=
      hc.1
    simp only [CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h1
    exact .done _ (.inr ⟨_, back_tail hpre hA hm hpc h1, hn.of_match hA.wf rfl hm,
      gOf_var (sv_bt_low 30 (by decide))⟩)

end

end

end ProverAsm.Keccak.X64.HashMany
