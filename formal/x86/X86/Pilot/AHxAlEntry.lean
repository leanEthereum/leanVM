module

public import X86.Pilot.AHxAlKit

/-!
# `cpu::execute::alloc`: the entry

`entry`: `w0` pushes five registers; past `MAX_CELLS` for `fp + ptr` or for `nf` the box (`oomA`); else the point 28
(`H28`): the cell, the base and `nf` in R14, R12, R13, the caller's words in the frame.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

variable [AllocModel] [XHostV]

/-- The point 28: the cell, the base and `nf` (both within `MAX_CELLS`), the arguments, the caller's words. -/
structure H28 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 28)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = reg m .rbx
  rbp : reg st.data .rbp = reg m .rbp
  r15 : reg st.data .r15 = reg m .r15
  rdi : reg st.data .rdi = MOf m
  rsi : reg st.data .rsi = gOf m
  rdx : reg st.data .rdx = pOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bA m)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nfA m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (clA m)
  ws : WordsAt st.data.dmem (R 112 m) (ws m)
  df : st.data.df = m.df
  so : SameOutside m.dmem st.data.dmem (InRange (R 112 m) 120)
  kp : Kept m.dmem st.data.dmem
  clt : clA m < 2 ^ 28
  nfle : nfA m ≤ 2 ^ 28

theorem entry {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    (h28 : ∀ st, H28 k m st → Eventually (stepX) (Ret m) st) :
    Eventually (stepX) (Ret m) ⟨m, Host.addrOf k⟩ := by
  have hA := hpre.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hA
  have hNc : N = 4296 := rfl
  obtain ⟨fM, fN⟩ := fr_map hA (d := m.dmem) (fun q _ h => h)
  let E := Env.ofMachine m [(R 112 m, 120), (pOf m, 4)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨hpre.pM, hpre.pN⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact fr_slot hpre)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S0 m := by
    have h0 : Match E (init [120, 4] [(.rsp, .ptr 0 112)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨(r_add 112 m).symm.trans (eval_ptr rfl 112).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (by rw [Env.base_eq (b := pOf m) (n := 4) rfl]; exact (BitVec.add_zero _).symm)
  have hb32 : bA m < 2 ^ 32 := ApplyHint.Print.wordN4_lt hpre.pM
  have hcl : clS.eval E = BitVec.ofNat 64 (clA m) := by
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (reg m .rcx)) (UnOp.apply .trunc .W32 (reg m .r8)) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, trunc_nat, BitVec.toNat_ofNat]
    unfold clA fpA ptA
    omega
  have hbl : E.load 1 0 4 = BitVec.ofNat 64 (bA m) := by
    rw [load_eqN (r := 1) rfl hpre.pM (by decide), BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    unfold bA
    omega
  have hnf : nfS.eval E = BitVec.ofNat 64 (nfA m) := by
    show BinOp.apply .add .W64 (E.load 1 0 4) (UnOp.apply .trunc .W32 (reg m .r9)) = _
    rw [hbl]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, trunc_nat, BitVec.toNat_ofNat]
    unfold nfA szA
    omega
  have hcl64 : clA m < 2 ^ 64 := by unfold clA fpA ptA; omega
  have hnf64 : nfA m < 2 ^ 64 := by unfold nfA szA; omega
  -- the frame's facts at a leaf
  have leaf : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → S.regions = [120, 4] →
      (∀ lim, writesWithin S lim = true → lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) &&
        decide (p.2.2 ≤ 112)) = true → SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112)) := by
    intro S st1 hm1 _ lim hww hlim
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 120) (lo := 0) (hi := 112) rfl (fN.mono (by omega)) hlim
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have wsOf : ∀ {S : SState} {st1 : MachineState}, Match E S st1.data → S.regions = [120, 4] →
      SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) →
      loadSym S.mem 0 72 8 = .reg .rbx → loadSym S.mem 0 80 8 = .reg .r12 → loadSym S.mem 0 88 8 = .reg .r13 →
      loadSym S.mem 0 96 8 = .reg .r14 → loadSym S.mem 0 104 8 = .reg .r15 →
      WordsAt st1.data.dmem (R 112 m) (ws m) := by
    intro S st1 hm1 hreg hf p72 p80 p88 p96 p104 p hp
    have hW : ∀ o, o + 8 ≤ 120 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
        (loadSym S.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 120) (by rw [hreg]; rfl) rfl ho
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 72 (by decide), p72]; rfl
    · rw [hW 80 (by decide), p80]; rfl
    · rw [hW 88 (by decide), p88]; rfl
    · rw [hW 96 (by decide), p96]; rfl
    · rw [hW 104 (by decide), p104]; rfl
    · exact ret112 hpre hf
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · -- `fp + ptr` past `MAX_CELLS`
    have hge : 2 ^ 28 ≤ clA m := by
      have h : (!CmpOp.apply .ult .W64 (clS.eval E) (BitVec.ofNat 64 268435456)) = true := hc1.1
      rw [hcl, ult_ofNat hcl64 (by decide)] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at h
      omega
    ok_split w0_f0 with di sp bp t6 p72 p80 p88 p96 p104 ww rg
    have hf := leaf hm1 rg _ ww rfl
    have h1 := (hm1.loadSym hwf (r := 0) (o := 16) (n := 4) rfl (by decide) (by decide)).1
    rw [t6] at h1
    have htag : wordN st1.data.dmem (R 112 m + BitVec.ofNat 64 16) 4 = BitVec.ofNat 64 6 := by
      unfold wordN; rw [h1]; rfl
    refine (oomA hp hfault hpre hpc1 ((hm1.regs .rsp _ sp).trans (ptr0 rfl)) ((hm1.regs .rdi _ di).trans
      (eval_ptr rfl 16)) htag (wsOf hm1 rg hf p72 p80 p88 p96 p104) hm1.df (hm1.regs .rbp _ bp)
      (hf.mono fun q hq => by unfold InRange at hq ⊢; omega) (hm1.kept hwf)).mono fun s ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, fun _ => h3, fun h => absurd hge (by omega), fun h => absurd hge (by omega), h4⟩
  · -- the point 28
    have hlt : clA m < 2 ^ 28 := by
      have h : (!CmpOp.apply .ult .W64 (clS.eval E) (BitVec.ofNat 64 268435456)) = false := hc1.2.1
      rw [hcl, ult_ofNat hcl64 (by decide)] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    have hle : nfA m ≤ 2 ^ 28 := by
      have h : CmpOp.apply .ult .W64 (nfS.eval E) (BitVec.ofNat 64 268435457) = true := hc1.1
      rw [hnf, ult_ofNat hnf64 (by decide)] at h
      simp only [decide_eq_true_eq] at h
      omega
    ok_split w0_g with kp sp r12 r13 r14 p72 p80 p88 p96 p104 ww rg
    have hf := leaf hm1 rg _ ww rfl
    exact h28 st1 ⟨hpc1, (hm1.regs .rsp _ sp).trans (eval_ptr rfl 8), reg_all hm1 kp (q := .rbx) (by simp),
      reg_all hm1 kp (q := .rbp) (by simp), reg_all hm1 kp (q := .r15) (by simp),
      reg_all hm1 kp (q := .rdi) (by simp), reg_all hm1 kp (q := .rsi) (by simp),
      reg_all hm1 kp (q := .rdx) (by simp), (hm1.regs .r12 _ r12).trans hbl, (hm1.regs .r13 _ r13).trans hnf,
      (hm1.regs .r14 _ r14).trans hcl, wsOf hm1 rg hf p72 p80 p88 p96 p104, hm1.df,
      hf.mono fun q hq => by unfold InRange at hq ⊢; omega, hm1.kept hwf, hlt, hle⟩
  · -- `nf` past `MAX_CELLS`
    have hlt : clA m < 2 ^ 28 := by
      have h : (!CmpOp.apply .ult .W64 (clS.eval E) (BitVec.ofNat 64 268435456)) = false := hc1.2.1
      rw [hcl, ult_ofNat hcl64 (by decide)] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    have hgt : 2 ^ 28 < nfA m := by
      have h : CmpOp.apply .ult .W64 (nfS.eval E) (BitVec.ofNat 64 268435457) = false := hc1.1
      rw [hnf, ult_ofNat hnf64 (by decide)] at h
      simp only [decide_eq_false_iff_not, Nat.not_lt] at h
      omega
    ok_split w0_f2 with di sp bp t6 p72 p80 p88 p96 p104 ww rg
    have hf := leaf hm1 rg _ ww rfl
    have h1 := (hm1.loadSym hwf (r := 0) (o := 16) (n := 4) rfl (by decide) (by decide)).1
    rw [t6] at h1
    have htag : wordN st1.data.dmem (R 112 m + BitVec.ofNat 64 16) 4 = BitVec.ofNat 64 6 := by
      unfold wordN; rw [h1]; rfl
    refine (oomA hp hfault hpre hpc1 ((hm1.regs .rsp _ sp).trans (ptr0 rfl)) ((hm1.regs .rdi _ di).trans
      (eval_ptr rfl 16)) htag (wsOf hm1 rg hf p72 p80 p88 p96 p104) hm1.df (hm1.regs .rbp _ bp)
      (hf.mono fun q hq => by unfold InRange at hq ⊢; omega) (hm1.kept hwf)).mono fun s ⟨h1, h2, h3, h4⟩ =>
        ⟨h1, h2, fun h => absurd h (by omega), fun _ _ => h3, fun _ h => absurd hgt (by omega), h4⟩

end

end X86.Pilot.AHxAl
