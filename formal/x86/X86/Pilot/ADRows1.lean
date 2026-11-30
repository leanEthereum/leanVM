module

public import X86.Pilot.ADRows0
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the rows' vector (333 to 344)

`RC`: what every point of the rows keeps (the low rounds' vectors and transcript, the frame words). The walk `w333`
past the tenth round (the per-slot check refuted by `17 ≤ vars`) and `from_elem` into the rows' header: `B344`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The slot test `nW & 0x1C000` of a power of two from `2^17` up is zero. -/
theorem slot_zero : ∀ v < 41, 17 ≤ v → (2 ^ v % 2 ^ 32) &&& 114688 = 0 := by decide +kernel

theorem slot_cond [Labels] (E : Env) {v : Nat} (h17 : 17 ≤ v) (h40 : v ≤ 40)
    (hx : E.load 0 40 8 = BitVec.ofNat 64 (2 ^ v)) {b : Bool}
    (h : (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load 0 40 8) (.lit 114688)) (.lit 0))).eval E = b) :
    b = false := by
  rw [← h]
  have hz := slot_zero v (by omega) h17
  have hv : 2 ^ v < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [SBool.eval, Sym.eval, hx, CmpOp.apply, BinOp.apply, Bool.not_eq_false', beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  simp only [low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hv]
  rw [show 114688 % 2 ^ 64 % 2 ^ 32 = 114688 by decide, hz]

/-- `x >> s` of a word. -/
theorem shr_eval (x : BitVec 64) (s : Nat) (hsc : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 s)).toNat = x.toNat / 2 ^ s := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [hsc]
  show (x >>> s).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The frame bytes the rows keep: the claims' word (40), the slot and the table (152, 168), `vars` (160), the
transcript (488). -/
def InFr (m : MachineData) (q : BitVec 64) : Prop :=
  (R0 m).toNat + 48 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 56 ∨
    (R0 m).toNat + 160 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 184 ∨
    (R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728

/-- **What every point of the rows keeps**: the low rounds' transcript and vectors, the frame words. -/
structure RC (K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  us : vecV st.data.dmem (sv m) = (rlo gS (inOf m) n 10).2.2.2.1
  lw : vecV st.data.dmem (fa m 104) = (rlo gS (inOf m) n 10).2.2.2.2
  wu : WordsAt st.data.dmem (G m) ((160, BitVec.ofNat 64 (vars m)) :: wsU m)

/-- `RC` at another point: its `Body`, the round vectors and the kept frame bytes. -/
theorem RC.keep (hpre : Pre K Kc m) {n : Nat} {st st' : MachineState} (h : RC K m n st) (hB : Body K m st')
    (hv : ∀ v ∈ hs3 m, vecV st'.data.dmem v = vecV st.data.dmem v)
    (hfr : ∀ q, InFr m q → st'.data.dmem.get? q = st.data.dmem.get? q) : RC K m n st' := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, -, -, hg, -, -, -⟩ := geo hpre
  have hso : SameOutside st.data.dmem st'.data.dmem (fun q => ¬InFr m q) := fun q hq =>
    hfr q (Classical.byContradiction hq)
  refine ⟨hB, h.nonce, fsAt_keep h.fs hso fun i hi hx => hx ?_, ?_, ?_, ?_, ?_, h.wu.keep hso fun p hp i hi hx => hx ?_⟩
  · have e := fs_nat hpre hi
    unfold InFr; rw [e]; omega
  · rw [hv _ (by simp [hs3])]; exact h.ms
  · rw [hv _ (by simp [hs3])]; exact h.cs
  · rw [hv _ (by simp [hs3])]; exact h.us
  · rw [hv _ (by simp [hs3])]; exact h.lw
  · have ho : p.1 = 160 ∨ p.1 = 40 ∨ p.1 = 152 ∨ p.1 = 168 := by
      simp only [wsU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (R0 m).toNat + 8 + p.1 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (fa_nat hpre (o := p.1 + i) (by omega)).trans (by omega)
    unfold InFr; rw [e]; omega

/-- **The rows' vector** (344): `n` zeros of the rows, RBP `nW / 2^14`, R12 `nW`. -/
structure B344 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 344)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128]) []
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 232
  rbx : st.data.regs.get64 .rbx = fa m 488

omit [XHost] [AllocModel] in
/-- The table's length as a word. -/
theorem nW_word (m : MachineData) : reg m .rdx = BitVec.ofNat 64 (nW m) := by
  unfold nW; simp

/-- **Past the tenth round** (333 to 344): the walk, `from_elem` of the rows. -/
theorem step333r {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A333 k K m n 9 st) : Eventually stepX (B344 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.rd.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 344)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rd.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have h12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 64 := hA.r12.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S333 st.data := by match_with using [S333] [hrsp, hbx, h12, h13, h14] []
  ok_split w333_ok with k0 bx0 sp0 r120 r130 r140 r150 m0 rg0 k1 bx1 sp1 r121 r131 r141 r151 m1 rg1 k2 bx2 si2 di2
    bp2 sp2 r122 r132 r142 r152 ra2 ww2 rg2
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  have hpw := hpre.pow2
  have hl40 : E.load 0 40 8 = BitVec.ofNat 64 (nW m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 32) rfl]
    exact (hA.rd.ws (32, reg m .rdx) (by simp [wsT])).trans (nW_word m)
  have hl40' : E.load 0 40 8 = BitVec.ofNat 64 (2 ^ vars m) := by rw [hl40, hpw]
  have hcl : 10 - 9 < 2 ^ 64 := by decide
  have hcnd := fun {b : Bool} => c333 E (b := b) (c := 10 - 9) (by omega) hcl hA.r15
  refine walk_then hp w333 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have := hcnd hc1.1
    simp at this
  · exfalso
    have := slot_cond E hv17 hv40 hl40' hc1.1
    simp at this
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww2 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp2).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 128 := (reg_of hm1 di2).trans ((eval_ptr rfl 136).trans (r0_fa m rfl))
  have hnwlt : nW m < 2 ^ 64 := by rw [hpw]; exact Nat.pow_lt_pow_right (by decide) (by omega)
  have hsi1 : (reg st1.data .rsi).toNat = nW m / 2 ^ 10 := by
    rw [show reg st1.data .rsi = BinOp.apply .shr .W64 (E.load 0 40 8) (BitVec.ofNat 64 10) from reg_of hm1 si2,
      shr_eval _ 10 rfl, hl40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwlt]
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rd.bd.ko.trans hk1
  obtain ⟨hH1, hv1⟩ := walkL hpre hA.rd.hp hf1 hk1
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q =>
    live_eq hf1 (fun i hi hx => win_reg hpre (by have := hlim _ hx; omega) (by have := hlim _ hx; omega) i hi rfl) q
  have hn16 : 16 * (reg st1.data .rsi).toNat ≤ 9223372036854775800 := by
    rw [hsi1, hpw]
    have : 2 ^ vars m / 2 ^ 10 ≤ 2 ^ 40 := Nat.le_trans (Nat.div_le_self _ _)
      (Nat.pow_le_pow_right (by decide) hv40)
    omega
  refine call_leaf hpc1 hc.fe (fe_pre hpre (win_map hpre hko1) (by rw [hm1.df]; exact hA.rd.bd.df.trans hpre.df) hsp1
    (by decide) hdi1 hn16) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hlen2, hz2, hvs2, hfr2, hcs2, -⟩ := fe_gen hpre hA.rd.bd (o := 128) (by decide)
    (hs := hs3 m) (fun v hv => by
      simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr ⟨232, rfl, by decide, by decide⟩
      · exact .inr ⟨56, rfl, by decide, by decide⟩
      · exact .inr ⟨104, rfl, by decide, by decide⟩) hH1 hf1 (lim_lo hpre (by decide)) hk1 hm1.df hlv1 hsp1 hdi1
    hsp2 hq
  have hrc : RC K m n st2 := by
    refine RC.keep hpre ⟨hA.rd.bd, hA.nonce, hA.rd.fs, hA.rd.ms, hA.rd.cs, hA.rd.us, hA.rd.lw, fun p hp =>
      hA.rd.ws p (by
        simp only [wsU, wsT, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
        rcases hp with h | h | h | h <;> simp [h])⟩ hB2
      (fun v hv => (hvs2 v hv).trans (hv1 v hv)) fun q hq => ?_
    unfold InFr at hq
    rw [hfr2 q (by omega) (by omega) (by omega)]
    exact hf1 q fun hx => by have := hlim q hx; omega
  refine ⟨hpc2, hrc, hH2, by rw [hz2, hsi1], ?_, ?_, ?_, ?_, ?_⟩
  · refine (hcs2 .rbp rfl).trans ((reg_of hm1 bp2).trans ?_)
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .shr .W64 (E.load 0 40 8) (BitVec.ofNat 64 14)).toNat = _
    rw [shr_eval _ 14 rfl, hl40, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwlt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hnwlt)]
  · exact (hcs2 .r12 rfl).trans ((reg_of hm1 r122).trans hl40)
  · exact (hcs2 .r13 rfl).trans ((reg_of hm1 r132).trans ((eval_ptr rfl 112).trans (r0_fa m rfl)))
  · exact (hcs2 .r14 rfl).trans ((reg_of hm1 r142).trans ((eval_ptr rfl 240).trans (r0_fa m rfl)))
  · exact (hcs2 .rbx rfl).trans ((reg_of hm1 bx2).trans ((eval_ptr rfl 496).trans (r0_fa m rfl)))

end

end

end X86.Pilot.ADRows
