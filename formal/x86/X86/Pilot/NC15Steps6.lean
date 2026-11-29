module

public import X86.Pilot.NC15Steps5

/-!
# `combine_rows`' fold block task: back from `block`

To the first row's head (`max(lo, weights.len())` and `hi` stored, the vector in RSI and RDI), or to the store of an
empty block (`bstep`).
-/

namespace X86.Pilot.NC15Steps6

open X86.Sym X86.Cfg X86.Code.F.New_call_15 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Pilot.NC15Steps3 X86.Pilot.NC15Steps5 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
/-- `max(lo, weights.len())` is `weights.len()` when `lo` is at most it. -/
theorem mx_eval [Labels] {E : Env} {x L : BitVec 64} (hx : E.regs .rax = x) (hL : E.load 1 8 8 = L)
    (h : x.toNat ≤ L.toNat) : mxS.eval E = L := by
  show (if (!(CmpOp.apply .ult .W64 (E.regs .rax) (E.load 1 8 8)) && !(CmpOp.apply .eq .W64 (E.regs .rax)
    (E.load 1 8 8))) = true then E.regs .rax else E.load 1 8 8) = _
  rw [hx, hL]
  rcases Nat.lt_or_eq_of_le h with h | h
  · have e : CmpOp.apply .ult .W64 x L = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
      exact h
    rw [e]
    rfl
  · have e : CmpOp.apply .eq .W64 x L = true := by
      simp only [CmpOp.apply, low_W64, beq_iff_eq]
      exact BitVec.eq_of_toNat_eq h
    rw [e, Bool.not_true, Bool.and_false]
    rfl

variable [Host]

/-- **Back from `block`**: the first row's head, or the store of an empty block. -/
theorem bstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64}
    (st : MachineState) (hA : A38 k m b p st) :
    Eventually (step1 Host.exe) (fun st' => I48 k m b (loT m b) p st' ∨ O107 k m b p st') st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hBk := hA.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmF := (ro_map hB hpre.fC).mono (show 16 ≤ 40 by decide)
  have a1 := (ro_apartG hpre hpre.fC).mono (Nat.le_refl 240) (show 16 ≤ 40 by decide)
  let E := Env.ofMachine st.data [(G m, 240), (fc m, 16)] (fun _ => 0) 0
  have hnF : NoWrap (fc m) 16 := hpre.fC.nw.mono (show 16 ≤ 40 by decide)
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmF, hnF⟩, trivial⟩ (List.pairwise_pair.mpr a1)
  have hm : Match E S38 st.data := by
    have h0 : Match E (init [240, 16] [(.r13, .ptr 0 160), (.r14, .ptr 0 112), (.r15, .ptr 0 128), (.rsp, .ptr 0
        16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hBk.rg.r13.trans (eval_ptr rfl 160).symm,
        hBk.rg.r14.trans (eval_ptr rfl 112).symm, hBk.rg.r15.trans (eval_ptr rfl 128).symm,
        hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := fc m) (n := 16) rfl, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl,
      load_eq (r := 0) rfl hmG (by decide), hB.cf.word_at (o := 16) (v := fc m) (by simp [ws])]
    simp
  have hld : ∀ o, o + 8 ≤ 240 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hcond : ∀ c : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.reg .rdx))).eval E = c →
      (c = true ↔ hiT m b ≤ loT m b) := by
    intro c hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hc
    rw [← hc, show (Sym.reg .rax).eval E = _ from hA.rax, show (Sym.reg .rdx).eval E = _ from hA.rdx]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  refine walk_then hp w38 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split w38_0 with hkp hpt hmi hww hrr
    have hle := (hcond _ hc1.1).mp rfl
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    refine ⟨hpc1, bk_keepF hpre hBk hf1 (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), ?_⟩
    have hv := vals_keepF hpre hBk.acc.blk hA.vals hf1 (by decide)
    rwa [show hiT m b - loT m b = 0 by omega]
  · ok_split w38_1 with hkp hpt hrg hmi hww hrr
    have hlt : loT m b < hiT m b := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hlw : loT m b ≤ wlen m := by
      have := (hpre.inb b hBk.ge hBk.lt hlt).1
      omega
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw : ∀ o, o + 8 ≤ 240 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w38.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 240) (by rw [hrr]; rfl) rfl ho
    have hL : E.load 1 8 8 = fw m 8 := by
      rw [load_eq (r := 1) rfl hmF (by decide), ro_wd hpre hb hB hpre.fC (o := 8) (by decide)]
      rfl
    have hrax : st1.data.regs.get64 .rax = loW m b := (hm1.regs .rax _ (kp_of hkp (by simp))).trans hA.rax
    refine ⟨hpc1, ⟨bk_keepF hpre hBk hf1 (by decide) (by decide) (by decide) (by decide) hm1.df hk1
      (rg_of hm1 rfl hpt), hlt, ?_, ?_, ?_, ?_⟩, Nat.le_refl _, hlt, hrax.trans (toN _), ?_⟩
    · rw [hw 72 (by decide), mem_of hmi (s := mxS) (by simp)]
      exact mx_eval hA.rax hL hlw
    · rw [hw 80 (by decide), mem_of hmi (s := .reg .rdx) (by simp)]
      exact hA.rdx
    · rw [hm1.regs .rsi _ (regs_of hrg (s := .load 0 96 8) (by simp))]
      exact (hld 96 (by decide)).trans hBk.acc.ptr
    · rw [hm1.regs .rdi _ (regs_of hrg (s := .load 0 104 8) (by simp))]
      exact (hld 104 (by decide)).trans hBk.acc.len
    · have hv := vals_keepF hpre hBk.acc.blk hA.vals hf1 (by decide)
      rwa [Nat.sub_self]

end

end X86.Pilot.NC15Steps6
