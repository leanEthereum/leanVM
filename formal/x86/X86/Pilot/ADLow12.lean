module

public import X86.Pilot.ADLow11
import all X86.Pilot.ADLowWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: the loop's foot (306 to 274 or 314)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADLowW X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The foot's test: the next claim's offset against the claims' end. -/
theorem c306 [Labels] (E : Env) {i c : Nat} (hc : 40 * c < 2 ^ 64) (hi : 40 * (i + 1) < 2 ^ 64)
    (h13 : E.regs .r13 = BitVec.ofNat 64 (40 * i)) (h32 : E.load 0 32 8 = BitVec.ofNat 64 (40 * c)) :
    CmpOp.apply .eq .W64 (E.load 0 32 8) (BinOp.apply .add .W64 (BitVec.ofNat 64 40) (E.regs .r13)) =
      decide (c = i + 1) := by
  rw [h13, h32, addN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  exact decide_eq_decide.mpr (by omega)

theorem addK (a b c : Nat) (h : a + b = c) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) =
    BitVec.ofNat 64 c := by rw [addN, h]

theorem addP (p : BitVec 64) (a b c : Nat) (h : a + b = c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (p + BitVec.ofNat 64 b) = p + BitVec.ofNat 64 c := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm, h]

theorem sub16 {c i : Nat} (hi : i < c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (BitVec.ofNat 64 (16 * (c - i))) =
      BitVec.ofNat 64 (16 * (c - (i + 1))) := by
  rw [addN]
  have hx : 18446744073709551600 + 16 * (c - i) = 16 * (c - (i + 1)) + 18446744073709551616 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [hx, Nat.add_mod_right]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The foot to the head** (another claim): `C3` at `i + 1` from the walk's facts. -/
theorem foot_next (hpre : Pre K Kc m) {k n i : Nat} {P : BitVec 64 × Nat} (hn : IsNonce (f1 (inOf m)) lamBits n)
    {st st1 : MachineState} (hA : A306 k K m n i P st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 16, 24)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = G m) (hpc1 : st1.pc = Host.addrOf (k + 274))
    (h13 : st1.data.regs.get64 .r13 = BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .r13))
    (hbp : st1.data.regs.get64 .rbp = BinOp.apply .add .W64 (BitVec.ofNat 64 1024) (st.data.regs.get64 .rbp))
    (h15 : st1.data.regs.get64 .r15 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15))
    (h14 : st1.data.regs.get64 .r14 =
      BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (st.data.regs.get64 .r14))
    (h8 : word st1.data.dmem (fa m 8) = BinOp.apply .add .W64 (BitVec.ofNat 64 16384) (word st.data.dmem (fa m 8)))
    (hne : nc m ≠ i + 1) : C3 k K m n (i + 1) P st1 := by
  obtain ⟨hB1, hH1, hsm1, hfs1, hvk, hpw1, hpm1, hwd⟩ := a306_walk hpre hA hf1 hk1 hdf1 hsp1
  have hi := hA.lt
  have hplw : ptrAt st1.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (.inr (by decide)) (by decide)
  refine ⟨hpc1, hB1, hn, by omega, ?_, ?_, ?_, ?_, fun q hq => ?_, hfs1, ⟨hA.pw.1, hpw1⟩, hH1, hA.pnw,
    hpm1, (hvk _ (by simp [hs3])).trans hA.ms, (hvk _ (by simp [hs3])).trans hA.cs,
    (hvk _ (by simp [hs3])).trans hA.lw, hsm1⟩
  · rw [h13, hA.r13]; exact addK _ _ _ (by omega)
  · rw [hbp, hA.rbp]; exact addK _ _ _ (by omega)
  · rw [h15, hA.r15]; exact addP _ _ _ _ (by omega)
  · rw [h14, hA.r14]; exact sub16 hi
  · rcases List.mem_cons.mp hq with rfl | hq
    · show word _ (fa m 0) = _
      rw [hwd 0 (.inl (by decide)) (by decide)]
      exact hA.ws _ (List.mem_cons_self ..)
    rcases List.mem_cons.mp hq with rfl | hq
    · have h8w : word st.data.dmem (fa m 8) = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) :=
        hA.ws _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      show word _ (fa m 8) = _
      rw [h8, h8w, hplw]
      exact addP _ _ _ _ (by omega)
    · have := wsR_le hq
      show word _ (fa m q.1) = q.2
      rw [hwd q.1 (.inr this.1) (by omega)]
      exact hA.ws q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))

/-- **The foot past the last claim**: `L314` from the walk's facts. -/
theorem foot_last (hpre : Pre K Kc m) {k n i : Nat} {P : BitVec 64 × Nat} {st st1 : MachineState}
    (hA : A306 k K m n i P st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 16, 24)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = G m)
    (hpc1 : st1.pc = Host.addrOf (k + 314)) (heq : nc m = i + 1) : L314 k K m n P 314 [(P.1, 16 * P.2)] st1 := by
  obtain ⟨hB1, hH1, hsm1, hfs1, hvk, -, hpm1, hwd⟩ := a306_walk hpre hA hf1 hk1 hdf1 hsp1
  refine ⟨hpc1, hB1, fun q hq => ?_, hfs1, hH1, hA.pnw, hpm1, by have := hA.pw.1; omega,
    (hvk _ (by simp [hs3])).trans hA.ms, (hvk _ (by simp [hs3])).trans hA.cs,
    by rw [heq]; exact (hvk _ (by simp [hs3])).trans hA.lw, hsm1⟩
  have hq' : q ∈ wsR m P := by
    simp only [wsR, wsT, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have := wsR_le hq'
  show word _ (fa m q.1) = q.2
  rw [hwd q.1 (.inr this.1) (by omega)]
  exact hA.ws q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq'))

/-- **The loop's foot** (306 to 274 or, past the last claim, 314). -/
theorem step306 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n i : Nat} {P : BitVec 64 × Nat}
    (hn : IsNonce (f1 (inOf m)) lamBits n) {st : MachineState} (hA : A306 k K m n i P st) :
    Eventually stepX (fun st' => C3 k K m n (i + 1) P st' ∨ L314 k K m n P 314 [(P.1, 16 * P.2)] st') st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 306)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S306 st.data := by match_with using [S306] [hrsp] []
  ok_split wl306_ok with k0 bp0 sp0 r130 r140 r150 m16 ww0 rg0
  have hi := hA.lt
  have hncl := nc_lt m
  have hnc := hpre.c2
  have hnp := hpre.n32
  have hl32 : E.load 0 32 8 = BitVec.ofNat 64 (40 * nc m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 24) rfl]
    exact hA.ws _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))
  have hcnd := c306 E (i := i) (c := nc m) (by omega) (by omega) hA.r13 hl32
  refine walk_then hp wl306 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩ <;>
  · have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 16, 24)]) :=
      frR hm1 hwf ww0 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
    have h := hc1.1
    simp only [SBool.eval, Sym.eval] at h
    rw [hcnd] at h
    first
    | exact .done _ (.inl (foot_next hpre hn hA hf1 hk1 hm1.df hsp1 hpc1 (reg_of hm1 r130) (reg_of hm1 bp0)
        (reg_of hm1 r150) (reg_of hm1 r140) (by
          rw [← r0_fa m rfl, hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg0]; rfl) rfl (by decide), m16]
          show BinOp.apply .add .W64 (BitVec.ofNat 64 16384) (E.load 0 16 8) = _
          rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 8) rfl]) (by simpa using h)))
    | exact .done _ (.inr (foot_last hpre hA hf1 hk1 hm1.df hsp1 hpc1 (by simpa using h)))

end

end

end X86.Pilot.ADLow
