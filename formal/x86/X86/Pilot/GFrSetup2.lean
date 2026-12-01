module

public import X86.Pilot.GFrSetup
public import X86.Code.F.Absorb_b294ecf2
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: `(0, 0)` absorbed into the frame's copy, the lanes copied again

The copy's header (the challenge's tag, the count) and `absorb(copy, 0, 0, 4)` (`w23`, `setup2`, back at `A37`), then
`memcpy` of its lanes to 376 (`w37`, `setup3`, back at `A42`).
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- `absorb`'s label. -/
def absL : Label := X86.Code.F.Absorb_b294ecf2.sym

omit [XHostV] in
/-- `SFix` through writes in the stack window missing `bits`' byte and the entry's words. -/
theorem SFix.keep {K : Nat} {m d d' : MachineData} (hF : SFix K m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → InRange (W K m) (stack + K) q)
    (hX' : ∀ o, o = 36 ∨ (104 ≤ o ∧ o < 120) ∨ (576 ≤ o ∧ o < 632) → ¬X (G m + BitVec.ofNat 64 o))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) : SFix K m d' := by
  refine ⟨fun p hp => ?_, ?_, (hF.fr.trans hf).mono fun q hq => hq.elim id (hX q), hF.kept.trans hk,
    hdf.trans hF.df⟩
  · have ho : (104 ≤ p.1 ∧ p.1 + 8 ≤ 120) ∨ (576 ≤ p.1 ∧ p.1 + 8 ≤ 632) := by
      simp only [wsE, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (hf.word fun i hi => ?_).trans (hF.ws p hp)
    rw [← add_ofNat_add]
    exact hX' _ (by omega)
  · rw [hf.wordN fun i hi => by rw [← add_ofNat_add]; exact hX' _ (by omega)]
    exact hF.bt

/-- The state's word at `o` through `SFix`. -/
theorem SFix.self {K D : Nat} {m d : MachineData} (h : Pre K D m) (hF : SFix K m d) {o : Nat} (ho : o + 8 ≤ 232) :
    word d.dmem (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) := by
  obtain ⟨-, -, h0, -, ww, sN, sW, -, -, -⟩ := geo h
  refine hF.fr.word fun i hi hr => ?_
  rw [← add_ofNat_add, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
  omega

/-- The round constants through `SFix`. -/
theorem SFix.rc {K D : Nat} {m d : MachineData} (h : Pre K D m) (hF : SFix K m d) :
    BytesAt d.dmem (tbl rcL) rcBytes := by
  obtain ⟨-, -, h0, -, ww, -, -, -, -, -⟩ := geo h
  have rcW := h.gf.rcW
  have rcN := h.gf.rcNw
  unfold Apart at rcW
  unfold NoWrap at rcN
  refine h.gf.rcAt.of_sameOutside hF.fr fun i hi hr => ?_
  rw [rcBytes_length] at hi
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hr
  omega

/-- Back from `absorb` on the copy (37): the copy holds the state with `(0, 0)` absorbed. -/
structure A37 (K k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 37)
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rdx
  rbp : reg st.data .rbp = reg m .rbp
  r12 : reg st.data .r12 = G m + BitVec.ofNat 64 168
  r13 : reg st.data .r13 = BitVec.ofNat 64 (bitsOf m)
  r14 : reg st.data .r14 = G m + BitVec.ofNat 64 144
  r15 : reg st.data .r15 = selfOf m
  tAt : TAt st.data.dmem (G m + BitVec.ofNat 64 144) (tA (tIn m))
  fx : SFix K m st.data

/-- **The copy's header and `absorb(copy, 0, 0, 4)`.** -/
theorem setup2 {K D k : Nat} (hp : Placed code k) (hab : Spec (Labels.label absL) FsAbsorb.Pre FsAbsorb.Post)
    {m : MachineData} (h : Pre K D m) {st : MachineState} (hA : A23 K k m st) :
    Eventually stepX (A37 K k m) st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hA.fx.kept
  let E := Env.ofMachine st.data [(G m, 632), (selfOf m, 232)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, ⟨h.gf.sM.of_kept hk0, h.gf.sN⟩, trivial⟩
    (List.pairwise_pair.mpr (by show Apart (G m) 632 (selfOf m) 232; unfold Apart; omega))
  have hm : Match E S23 st.data := by
    have h0 : Match E (init [632, 232] [(.r12, .ptr 0 168), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨hA.r12.trans (eval_ptr rfl 168).symm, hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st.data .r15 = E.base 1 + BitVec.ofInt 64 0
    rw [hA.r15, Env.base_eq (b := selfOf m) (n := 232) rfl]
    exact (BitVec.add_zero _).symm
  ok_split w23_0 with hk hax hcx hdx hsi hdi hsp h12 h14 l0 l160 l152 l144 l368 hww hrg
  refine walk_then hp w23 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hW8 : ∀ o, o + 8 ≤ 632 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w23.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
  have hS : ∀ o, o + 8 ≤ 232 → E.load 1 o 8 = word m.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl (h.gf.sM.of_kept hk0) ho).trans (hA.fx.self h ho)
  have hf1 := X86.Match.sameOutside_lim hm1 hwf hww (r := 0) (b := G m) (sz := 632) rfl fN (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hsf : FsAbsorb.selfOf st1.data = G m + BitVec.ofNat 64 144 := (reg_of hm1 hdi).trans (eval_ptr rfl 144)
  have c0 : (G m + BitVec.ofNat 64 144).toNat = (G m).toNat + 144 := toNat_add_ofNat _ _ (by omega)
  have hin1 : ∀ q, (∃ p ∈ [(0, 0, 8), (0, 144, 168), (0, 368, 376)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) →
      (G m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat + 8 ∨
      (G m).toNat + 144 ≤ q.toNat ∧ q.toNat < (G m).toNat + 168 ∨
      (G m).toNat + 368 ≤ q.toNat ∧ q.toNat < (G m).toNat + 376 := by
    intro q ⟨p, hpl, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpl
    rcases hpl with rfl | rfl | rfl <;> simp only at hr <;>
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr <;>
      omega
  -- the copy as the entry's state
  have hT : TAt st1.data.dmem (FsAbsorb.selfOf st1.data) (tIn m) := by
    rw [hsf]
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← add_ofNat_add, show 144 + (24 + 8 * j) = 168 + 8 * j by omega]
      rw [hf1.word fun i hi hr => by
        rw [← add_ofNat_add] at hr
        have := hin1 _ hr
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega]
      refine (hA.ln j hj).trans ?_
      unfold tIn tCut
      simp only [hj, ite_true]
    · rw [← add_ofNat_add, show 144 + 224 = 368 from rfl, hW8 368 (by omega), l368]
      show E.load 1 224 8 = _
      rw [hS 224 (by omega)]
      unfold tIn tCut
      simp
  have n4 := h.gf.n4
  have hk01 : Kept m.dmem st1.data.dmem := hA.fx.kept.trans hk1
  have rcW := h.gf.rcW
  have rcN := h.gf.rcNw
  unfold Apart at rcW
  unfold NoWrap at rcN
  have hF1 : (FsAbsorb.F st1.data).toNat = (G m).toNat - 336 := by
    unfold FsAbsorb.F; rw [hsp1, toNat_below (by omega)]
  obtain ⟨cM, cN⟩ := part_ok fM fN hk01 (b := G m + BitVec.ofNat 64 144) (n := 232) (by omega) (by omega)
  obtain ⟨zM, zN⟩ := part_ok h.gf.stk.wMap h.gf.stk.wNw hk01 (b := FsAbsorb.F st1.data) (n := 344) (by omega)
    (by omega)
  have hrc1 : BytesAt st1.data.dmem (tbl rcL) rcBytes := (hA.fx.rc h).of_sameOutside hf1 fun i hi hr => by
    rw [rcBytes_length] at hi
    have := hin1 _ hr
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hP : FsAbsorb.Pre st1.data := by
    refine ⟨?_, ?_, by rw [hsf]; exact cM, by rw [hsf]; exact cN, by rw [hsp1]; omega, zM, zN,
      by rw [hsf]; unfold Apart; omega, hrc1, h.gf.rcNw, by rw [hsf]; unfold Apart; omega,
      by unfold Apart; omega⟩
    · rw [hsf, ← BitVec.add_zero (G m + _), ← add_ofNat_add, hW8 144 (by omega), l144]
      show E.load 1 0 8 = 0
      rw [hS 0 (by omega), BitVec.add_zero]
      exact h.gf.ground
    · unfold FsAbsorb.nOf
      rw [hT.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  refine call_leaf (env := E) hpc1 hab hP fun st2 hpc2 hsp2 hQ => .done _ ?_
  have hT2 := fsAbsorb_tAt hT n4 hQ
  have hc : FsAbsorb.c0Of st1.data = 0 ∧ FsAbsorb.c1Of st1.data = 0 ∧ FsAbsorb.tagOf st1.data = 4 :=
    ⟨reg_of hm1 hsi, reg_of hm1 hdx, reg_of hm1 hcx⟩
  rw [hc.1, hc.2.1, hc.2.2, hsf] at hT2
  obtain ⟨-, -, hfa, hcs, hka, hdfa⟩ := hQ
  rw [hsf] at hfa
  have hfx1 : SFix K m st1.data := hA.fx.keep hf1 (fun q hq => by
      have := hin1 _ hq
      rw [inRange_iff (by omega)]
      omega) (fun o ho hr => by
      have := hin1 _ hr
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega) hk1 hm1.df
  have hfx2 : SFix K m st2.data := hfx1.keep hfa (fun q hq => by
      rcases hq with hq | hq
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), ← add_ofNat_add,
          toNat_add_ofNat _ _ (by omega)] at hq
        rw [inRange_iff (by omega)]
        omega
      · rw [inRange_iff (by omega), hF1] at hq
        rw [inRange_iff (by omega)]
        omega) (fun o ho hr => by
      rcases hr with hr | hr
      · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), ← add_ofNat_add,
          toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hr
        omega
      · rw [inRange_iff (by omega), hF1, toNat_add_ofNat _ _ (by omega)] at hr
        omega) hka hdfa
  exact ⟨hpc2, by rw [hsp2, hsp1], (hcs .rbx rfl).trans ((keep_of hm1 hk (by simp)).trans hA.rbx),
    (hcs .rbp rfl).trans ((keep_of hm1 hk (by simp)).trans hA.rbp),
    (hcs .r12 rfl).trans ((reg_of hm1 h12).trans (eval_ptr rfl 168)),
    (hcs .r13 rfl).trans ((keep_of hm1 hk (by simp)).trans hA.r13),
    (hcs .r14 rfl).trans ((reg_of hm1 h14).trans (eval_ptr rfl 144)),
    (hcs .r15 rfl).trans ((keep_of hm1 hk (by simp)).trans hA.r15), hT2, hfx2⟩

end

end

end X86.Pilot.GFr
