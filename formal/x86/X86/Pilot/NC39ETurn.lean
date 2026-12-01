module

public import X86.Pilot.NC39EKit2
public import X86.Pilot.NC39EVals

/-!
# `eq_sums`' fold block task: a term's turn

Term `j` of column `t`'s row `h` (walk `e160`): both limbs of `lo[j]` times the column word `z0 + j`, XORed into the
four accumulators; the next term's turn, or the reduction's head past the last (`tstep`).
-/

namespace X86.Pilot.NC39ETurn

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model X86.Pilot.NC39EKit
open X86.Pilot.NC39EWalks X86.Pilot.NC39EKit2 X86.Pilot.NC39EVals X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel] [XHostV]

/-- What a turn leaves, whichever way it exits. -/
structure After (k : Nat) (m : MachineData) (b i h t j : Nat) (p : BitVec 64) (st1 : MachineState) : Prop where
  hc : Hc m b i h p st1.data
  sv : Sv m h st1.data
  w216 : fwd m st1.data 216 = z0W m h <<< 3
  w256 : fwd m st1.data 256 = loP m
  rdi : st1.data.regs.get64 .rdi = cpt m t + (z0W m h <<< 3)
  rcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (cnt m h t)
  r10 : st1.data.regs.get64 .r10 = BitVec.ofNat 64 (j + 1)
  r15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 t
  rbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 (t + 1)
  rdx : st1.data.regs.get64 .rdx = uw m h t (j + 1) 0 0
  r9 : st1.data.regs.get64 .r9 = uw m h t (j + 1) 0 1
  rax : st1.data.regs.get64 .rax = uw m h t (j + 1) 1 0
  r8 : st1.data.regs.get64 .r8 = uw m h t (j + 1) 1 1
  vals : VT m b i h t p st1.data.dmem

/-- **A term's turn**: the next term's, or the reduction's head past the last. -/
theorem tstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b i h t j : Nat} {p : BitVec 64}
    (st : MachineState) (hT : T160 k m b i h t j p st) :
    Eventually (stepX) (fun st' => (T160 k m b i h t (j + 1) p st' ∨ R196 k m b i h t p st') ∧
      ∀ q, live st'.data.dmem q = live st.data.dmem q) st := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  have hH := hT.hc
  have hBk := hH.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hBk.lt
  have hB := hBk.bs
  have ht2 := hT.t2
  have hj2 := hT.j2
  have hit := hT.hit
  have htL : t < colL m := Nat.lt_of_lt_of_le ht2 (Nat.min_le_left _ _)
  have hjL : j < loL m := Nat.lt_of_lt_of_le hj2 (Nat.min_le_left _ _)
  have hjC : z0 m h + j < clt m t := by
    have := Nat.lt_of_lt_of_le hj2 (Nat.min_le_right _ _)
    omega
  have hcnt : cnt m h t < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (word m.dmem (lP m + BitVec.ofNat 64 16)).isLt
  have hcP : 0 < clt m t := by omega
  have hRc := hpre.colsC t htL hcP
  have hRl := hpre.loC
  have hlo : 16 * j + 16 ≤ 16 * loL m := by omega
  have hco : 8 * (z0 m h + j) + 8 ≤ 8 * clt m t := by omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hB.cf.kept
  have hmL : Mapped st.data.dmem (loP m + BitVec.ofNat 64 (16 * j)) 16 := (hRl.map.of_kept hB.cf.kept).shift hlo
  have hnL : NoWrap (loP m + BitVec.ofNat 64 (16 * j)) 16 := hRl.nw.shift hlo (by decide)
  have hmC : Mapped st.data.dmem (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (hRc.map.of_kept hB.cf.kept).shift hco
  have hnC : NoWrap (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 := hRc.nw.shift hco (by decide)
  have aGL : Apart (G m) 336 (loP m + BitVec.ofNat 64 (16 * j)) 16 :=
    (ro_apartG hpre hRl).part hnG hRl.nw hlo (by decide) (by decide)
  have aGC : Apart (G m) 336 (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (ro_apartG hpre hRc).part hnG hRc.nw hco (by decide) (by decide)
  have aLC : Apart (loP m + BitVec.ofNat 64 (16 * j)) 16 (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) 8 :=
    (hpre.loc t htL hcP).shift hRl.nw hRc.nw hlo hco (by decide) (by decide)
  let E := Env.ofMachine st.data [(G m, 336), (loP m + BitVec.ofNat 64 (16 * j), 16),
    (cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j)), 8)] (fun _ => 0) 0
  have hwf : E.WF :=
    Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmL, hnL⟩, ⟨hmC, hnC⟩, trivial⟩ (by simp [E, aGL, aGC, aLC])
  have hj64 : j < 2 ^ 64 := by omega
  have hm : Match E S160E st.data := by
    have h0 : Match E (init [336, 16, 8] ptrs) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hBk.rg.r12.trans (eval_ptr rfl 264).symm,
        hBk.rg.r13.trans (eval_ptr rfl 80).symm, hBk.rg.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 336) rfl]; omega)).withAlias
      ?_).withAlias ?_
    · rw [Env.base_eq (b := loP m + BitVec.ofNat 64 (16 * j)) (n := 16) rfl]
      show BinOp.apply .add .W64 (E.load 0 256 8) (BinOp.apply .shl .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 4)) = _
      rw [load_eq (r := 0) rfl hmG (by decide), hT.r10, shl4, add_eq, ofNat_toNat_lt hj64]
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      exact congrArg (· + _) hT.w256
    · rw [Env.base_eq (b := cpt m t + BitVec.ofNat 64 (8 * (z0 m h + j))) (n := 8) rfl]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .r10)
        (BitVec.ofNat 64 8)) = _
      simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [hT.rdi, hT.r10, add_eq]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [colA]
      rfl
  have hlo0 : (Sym.load 1 0 8).eval E = loW m j 0 := by
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hmL (by decide), add_off, ro_word hpre hb hB.frame hRl (by omega)]
    rfl
  have hlo1 : (Sym.load 1 8 8).eval E = loW m j 1 := by
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hmL (by decide), add_off, ro_word hpre hb hB.frame hRl (by omega)]
    rfl
  have hcw : (Sym.load 2 0 8).eval E = cwd m t (z0 m h + j) := by
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl hmC (by decide), BitVec.add_zero, ro_word hpre hb hB.frame hRc hco]
    rfl
  ok_split e160_reg with hrax hrdx hr8 hr9 hr10 hkp hsp h12 h13
  ok_split e160_mem with hww hrg
  have after : ∀ st1 : MachineState, Match E e160.S0 st1.data →
      After k m b i h t j p st1 ∧ ∀ q, live st1.data.dmem q = live st.data.dmem q := by
    intro st1 hm1
    have hf : SameOutside st.data.dmem st1.data.dmem (FrL m [(48, 64), (80, 96), (264, 280)]) :=
      frL_walk hm1 hwf hww rfl rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hrg1 : Rg m st1.data := ⟨(reg_of hm1 hsp).trans (eval_ptr rfl 16), (reg_of hm1 h12).trans (eval_ptr rfl 264),
      (reg_of hm1 h13).trans (eval_ptr rfl 80)⟩
    have kq : ∀ q ∈ [Reg64.rbx, .rcx, .rdi, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => reg_all hm1 hkp hq
    refine ⟨?_, live_frL hpre hf (by decide)⟩
    refine ⟨hc_keepF hpre hH hf (by decide) (by decide) (by decide) (by decide) hm1.df hk1 hrg1,
      sv_keepF hpre hT.sv hf (by decide), (fwd_keepF hpre hf (by decide) (by decide)).trans hT.w216,
      (fwd_keepF hpre hf (by decide) (by decide)).trans hT.w256, (kq .rdi (by simp)).trans hT.rdi,
      (kq .rcx (by simp)).trans hT.rcx, ?_, (kq .r15 (by simp)).trans hT.r15, (kq .rbx (by simp)).trans hT.rbx,
      ?_, ?_, ?_, ?_, vt_keepF hpre hBk.acc.blk hT.vals hf (by decide)⟩
    · rw [reg_of hm1 hr10]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BitVec.ofNat 64 1) = _
      rw [hT.r10, add_eq, ← BitVec.ofNat_add]
    · rw [reg_of hm1 hrdx, uw_succ, ← hT.rdx, ← hlo0, ← hcw]
      show st.data.regs.get64 .rdx ^^^ _ = _
      rw [clS_lane0]
      rfl
    · rw [reg_of hm1 hr9, uw_succ, ← hT.r9, ← hlo0, ← hcw]
      show st.data.regs.get64 .r9 ^^^ _ = _
      rw [clS_lane1]
      rfl
    · rw [reg_of hm1 hrax, uw_succ, ← hT.rax, ← hlo1, ← hcw]
      show st.data.regs.get64 .rax ^^^ _ = _
      rw [clS_lane0]
      rfl
    · rw [reg_of hm1 hr8, uw_succ, ← hT.r8, ← hlo1, ← hcw]
      show st.data.regs.get64 .r8 ^^^ _ = _
      rw [clS_lane1]
      rfl
  have hex : exitC.eval E = !decide (j + 1 = cnt m h t) := exitC_eval hT.r10 hT.rcx (by omega) hcnt
  refine walk_then hp e160 hwf (by walk_ret) hT.pc hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => .done _ ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have h1 : exitC.eval E = true := hc.1
    rw [hex] at h1
    have hne : j + 1 ≠ cnt m h t := by simpa using h1
    obtain ⟨hA, hl⟩ := after st1 hm1
    refine ⟨.inl ?_, hl⟩
    exact ⟨hpc1, hA.hc, hA.sv, hA.w216, hA.w256, ht2, hit, by omega, hA.rdi, hA.rcx, hA.r10, hA.r15, hA.rbx,
      hA.rdx, hA.r9, hA.rax, hA.r8, hA.vals⟩
  · have h1 : exitC.eval E = false := hc.1
    rw [hex] at h1
    have he : j + 1 = cnt m h t := by simpa using h1
    obtain ⟨hA, hl⟩ := after st1 hm1
    refine ⟨.inr ?_, hl⟩
    refine ⟨hpc1, hA.hc, hA.sv, hA.w216, ht2, hit, hA.r15, hA.rbx, ?_, ?_, ?_, ?_, hA.vals⟩
    · rw [← he]; exact hA.rdx
    · rw [← he]; exact hA.r9
    · rw [← he]; exact hA.rax
    · rw [← he]; exact hA.r8
  · exfalso
    have h : flagB.eval E = false := hc.2.1
    rw [flagB_set] at h
    exact absurd h (by decide)
  · exfalso
    have h : flagB.eval E = false := hc.2.1
    rw [flagB_set] at h
    exact absurd h (by decide)

end

end X86.Pilot.NC39ETurn
