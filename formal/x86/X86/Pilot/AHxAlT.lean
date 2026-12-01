module

public import X86.Pilot.AHxAlN

/-!
# `cpu::execute::alloc`: the tail jump to `put`

`L53 m e`: what holds at the calls' last memory `e`: the `Mem` (`MemAt N`, the model `mA`), `g^base` there outside the
window, `next_free = nf`, the calls (`XC`, `NC`, `GC`). `H53`: the point 53, the powers' pointer in RAX. `step53`:
`w53` reads `g^base` at `RAX + 8 R12` (an alias) and jumps to `put(m, fp + ptr, (g^base, 0))` (`AHx.tailPut` at the
machine of the jump, its effect composed with the window's from `e`).
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN memEff_trans winN_call)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

/-- The slot of `g^base`. -/
def slA (m : MachineData) (e : DataMem) : BitVec 64 := ptrW e (gOf m) + BitVec.ofNat 64 (8 * bA m)

variable [AllocModel]

/-- What holds at the calls' last memory `e`: see the module doc. -/
structure L53 (m : MachineData) (e : DataMem) : Prop where
  mem : MemAt N (withMem m e) (MOf m)
  mo : memOf e (MOf m) = mA m
  gM : Mapped e (gOf m) 24
  pM : Mapped e (slA m e) 8
  pN : NoWrap (slA m e) 8
  pW : ∀ i < 8, ¬WinN N m (slA m e + BitVec.ofNat 64 i)
  pv : word e (slA m e) = pv m
  nf : wordN e (pOf m) 4 = BitVec.ofNat 64 (nfA m)
  hist : ∃ d1 e1 d2 e2 d3 e3 : MachineData, XC m d1 e1 ∧ NC m e1 d2 e2 ∧ GC m e2 d3 e3 ∧ e3.dmem = e
  nfle : nfA m ≤ 2 ^ 28
  clt : clA m < 2 ^ 28

section
variable [XHostV]

/-- The point 53: the powers' pointer in RAX. -/
structure H53 (k : Nat) (m : MachineData) (e : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = MOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bA m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (clA m)
  rax : reg st.data .rax = ptrW e (gOf m)
  rbp : reg st.data .rbp = reg m .rbp
  ws : WordsAt st.data.dmem (R 112 m) (ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

theorem step53 {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {e : DataMem}
    (hL : L53 m e) {st : MachineState} (h : H53 k m e st) : Eventually (stepX) (Ret m) st := by
  have hA := hL.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre.mem
  have hNc : N = 4296 := rfl
  have fr : Mapped st.data.dmem (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := fr_map hA (fun q _ hs => h.kp q hs)
  obtain ⟨fM, fN⟩ := fr
  have sM : Mapped st.data.dmem (slA m e) 8 := hL.pM.of_kept h.kp
  have sK : ∀ i < 8, st.data.dmem.get? (slA m e + BitVec.ofNat 64 i) = e.get? (slA m e + BitVec.ofNat 64 i) :=
    fun i hi => h.so _ (hL.pW i hi)
  have sF : Apart (R 112 m) 120 (slA m e) 8 := by
    refine apart_symm (PushKit.apart_of_out hL.pN (by decide) (by decide) fun i hi hx => ?_)
    obtain ⟨j1, j2⟩ := inRange_eq hx
    have hw := fr_win hpre.mem hi
    rw [← j2] at hw
    exact hL.pW _ j1 hw
  let E := Env.ofMachine st.data [(R 112 m, 120), (slA m e, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨sM, hL.pN⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact sF)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hpS : (Sym.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r12) (.lit 8))).eval E = slA m e := by
    show BinOp.apply .add .W64 (reg st.data .rax) (BinOp.apply .mul .W64 (reg st.data .r12) (BitVec.ofNat 64 8))
      = _
    rw [h.rax, h.r12]
    unfold slA
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hm : Match E S53 st.data := by
    have h0 : Match E (init [120, 8] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlias (hpS.trans (by rw [Env.base_eq (b := slA m e) (n := 8) rfl]; exact (BitVec.add_zero _).symm))
  ok_split w53_ex with sp1 pop1 di1 si1 dx1 cx1 ww1 rg1
  walk_open hp w53 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
  have hfx : SameOutside e st1.data.dmem (WinN N m) := (h.so.trans hf1).mono fun q h => h.elim id False.elim
  have hkx : Kept e st1.data.dmem := h.kp.trans (hm1.kept hwf)
  have hpops : ∀ p ∈ pops, p.2 + 8 ≤ 120 ∧ word st.data.dmem (R 112 m + BitVec.ofNat 64 p.2) = reg m p.1 := by
    intro p hp
    simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, h.ws (72, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, h.ws (80, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, h.ws (88, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, h.ws (96, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, h.ws (104, reg m .r15) (by simp [ws])⟩
  have hkeep : ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → reg st.data q = reg m q := by
    intro q hq hn
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pops]) hn
    · exact h.rbp
    all_goals exact absurd (by simp [pops]) hn
  have hsp1 : rspOf st1.data = rspOf m := (hm1.regs .rsp _ sp1).trans ((eval_ptr rfl 112).trans (r_add 112 m))
  have hdi1 : reg st1.data .rdi = MOf m := (hm1.regs .rdi _ di1).trans h.rbx
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (clA m) := (hm1.regs .rsi _ si1).trans (by
    show UnOp.apply .trunc .W32 (reg st.data .r14) = _
    rw [h.r14, AHxLc.trunc_n (by have := hL.clt; omega)])
  have hdx1 : reg st1.data .rdx = pv m := (hm1.regs .rdx _ dx1).trans ((load_eq (r := 1) rfl sM (by decide)).trans
    (by rw [BitVec.add_zero]; exact (word_congr fun i hi => sK i hi).trans hL.pv))
  have hcx1 : reg st1.data .rcx = 0#64 := (hm1.regs .rcx _ cx1).trans rfl
  have he3 : MemEff e st1.data.dmem (MOf m) (WinN N m) (memOf e (MOf m)) := hA.walk hA.refl hfx (fun _ h => h) hkx
  have hM0 : MemAt (cStk - 8) (withMem m st1.data.dmem) (MOf m) :=
    hA.sub (d1 := withMem m st1.data.dmem) he3 rfl (BitVec.sub_zero _).symm (k := 0) (by unfold N cStk; omega)
      (by decide)
  have hmo : memOf st1.data.dmem (MOf m) = mA m := he3.dec.trans hL.mo
  have hn : (reg st1.data .rsi).toNat = clA m := by rw [hsi1, BitVec.toNat_ofNat]; have := hL.clt; omega
  have hv : (reg st1.data .rdx, reg st1.data .rcx) = xv m := by rw [hdx1, hcx1]; rfl
  have hret : word st1.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    rw [hf1.word fun _ _ h => h]
    have := h.ws (112, word m.dmem (rspOf m)) (by simp [ws])
    rwa [r_add 112 m] at this
  have hfit : putE (memOf st1.data.dmem (MOf m)) (reg st1.data .rsi).toNat (reg st1.data .rdx, reg st1.data .rcx)
      ≠ none := by
    rw [hn, hv, hmo]; exact hpre.fit hL.clt hL.nfle
  obtain ⟨d1, e1, d2, e2, d3, e3, hX, hNC, hGC, he⟩ := hL.hist
  refine (AHx.tailPut hput hM0 hpc1 hsp1 hdi1 (by rw [hn]; have := hL.clt; omega)
    (exit_saved hm1 rfl fM pop1 hpops hkeep) (hm1.df.trans h.df)
    rfl (fun _ _ => rfl) (Kept.refl _) hfit).mono fun s ⟨h1, h2, h3, h4⟩ =>
      ⟨?_, h2, fun h => absurd hL.clt (by omega), fun _ h => absurd hL.nfle (by omega),
        fun _ _ => ⟨d1, e1, d2, e2, d3, e3, hX, hNC, hGC, by rw [he]; exact hL.mo, by rw [he]; exact hL.nf,
          fun mw hpm => ?_⟩, h4⟩
  · rw [h1]
    show Int64.ofBitVec (word st1.data.dmem (rspOf m)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hret]
  · have hpm' : (memOf st1.data.dmem (MOf m)).put (reg st1.data .rsi).toNat (reg st1.data .rdx, reg st1.data .rcx)
        = .ok mw := by
      rw [hn, hv, hmo]; exact hpm
    obtain ⟨hax, he4⟩ := h3 mw hpm'
    rw [he]
    exact ⟨hax, memEff_trans (Y := Win (withMem m st1.data.dmem)) he3 he4 fun q hq =>
      hA.winSub (d1 := withMem m st1.data.dmem) (k := 0) (n' := cStk - 8) (BitVec.sub_zero _).symm
        (by unfold N; omega) (by rw [winN_call]; exact hq)⟩

end

end

end X86.Pilot.AHxAl
