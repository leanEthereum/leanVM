module

public import NativeRustcVmX64.KeccakGkr.LinearTranspose.Outs

/-!
# `linear_transpose`: an output element (x86-64)

A turn of the output loop (`b17`, `out_step`): region 0 `g`'s element `64 l + z`, region 1 column
`ca l`'s element `z`, region 2 column `cb l` (its element `(z + 1) % 64` loaded at R10's
position), region 3 the output's element `64 l + z`.
-/

namespace NativeRustcVmX64.KeccakGkr.LinearTranspose

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.LinearTranspose LeanVM.Parameters
open NativeRustcVm.Transcript (off off_zero off_off toNat_off inRange_iff' inRange_off_iff
  Mapped.keeps bytesAt_congr inRange_off_self)

public section

variable {ws : Array EW} {m0 : MachineData} [Host] {k : Nat}

/-- **A turn of the output loop**. -/
theorem out_step (hp : Placed code k) (h : PreOk m0 ws) {l z : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.LinearTranspose.b17Offset)) (hI : OutHead m0 ws l z st.data) :
    Eventually (step1 Host.exe) (fun s' ↦ (z + 1 < 64 ∧ s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.LinearTranspose.b17Offset) ∧
      OutHead m0 ws l (z + 1) s'.data) ∨ (z + 1 = 64 ∧ s'.pc = Host.addrOf (k + NativeRustcVmX64.Vm.LinearTranspose.b18Offset) ∧
      OutLane m0 ws l s'.data ∧ ElemsAt s'.data.dmem (oA m0) (oF ws) (64 * l + 64))) st := by
  have hl := hI.lane.regs.l_lt
  have hz := hI.z_lt
  have hca := ca_lt l
  have hcb := cb_lt l
  have hab := ca_ne_cb l
  have hgn := h.gn; have hcn := h.cn; have hon := h.on
  have hgc := h.gc; have hgo := h.go; have hco := h.co
  set ge := off (gA m0) (1536 * l + 24 * z) with hge
  set ae := off (cA m0) (1536 * ca l + 24 * z) with hae
  set bc := off (cA m0) (1536 * cb l) with hbc
  set oe := off (oA m0) (1536 * l + 24 * z) with hoe
  have hgen : ge.toNat = (gA m0).toNat + (1536 * l + 24 * z) := toNat_off (by omega)
  have haen : ae.toNat = (cA m0).toNat + (1536 * ca l + 24 * z) := toNat_off (by omega)
  have hbcn : bc.toNat = (cA m0).toNat + 1536 * cb l := toNat_off (by omega)
  have hoen : oe.toNat = (oA m0).toNat + (1536 * l + 24 * z) := toNat_off (by omega)
  have hk := hI.lane.regs.ctx.frame.kept
  have hwf : (Env.ofMachine st.data [(ge, 24), (ae, 24), (bc, 1536), (oe, 24)] (fun _ ↦ 0) 0).WF :=
    Env.wf_of ⟨⟨Mapped.keeps (mapped_off h.gM (by omega)) hk, by show ge.toNat + 24 ≤ _; omega⟩,
      ⟨Mapped.keeps (mapped_off h.cM (by omega)) hk, by show ae.toNat + 24 ≤ _; omega⟩,
      ⟨Mapped.keeps (mapped_off h.cM (by omega)) hk, by show bc.toNat + 1536 ≤ _; omega⟩,
      ⟨Mapped.keeps (mapped_off h.oM (by omega)) hk, by show oe.toNat + 24 ≤ _; omega⟩, trivial⟩
      (by
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_))
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · show ge.toNat + 24 ≤ ae.toNat ∨ ae.toNat + 24 ≤ ge.toNat; omega
          · show ge.toNat + 24 ≤ bc.toNat ∨ bc.toNat + 1536 ≤ ge.toNat; omega
          · show ge.toNat + 24 ≤ oe.toNat ∨ oe.toNat + 24 ≤ ge.toNat; omega
        · intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · show ae.toNat + 24 ≤ bc.toNat ∨ bc.toNat + 1536 ≤ ae.toNat; omega
          · show ae.toNat + 24 ≤ oe.toNat ∨ oe.toNat + 24 ≤ ae.toNat; omega
        · show bc.toNat + 1536 ≤ oe.toNat ∨ oe.toNat + 24 ≤ bc.toNat; omega)
  set env := Env.ofMachine st.data [(ge, 24), (ae, 24), (bc, 1536), (oe, 24)] (fun _ ↦ 0) 0
    with henv
  have hr9 : ((Sym.reg .r9).eval env).toNat = z + 1 := by
    show (reg st.data .r9).toNat = _; rw [hI.r9, toNat_ofNat_lt (by omega)]
  have hp3 := posS_eval env (.reg .r9) (by rw [hr9]; omega)
  have hb3 := bytePosS_eval env (.reg .r9) (by rw [hr9]; omega)
  rw [hr9] at hp3 hb3
  have hr8 : reg st.data .r8 = BitVec.ofNat 64 (16 + 24 * z) := hI.r8
  have hadj (a : BitVec 64) (n : Nat) :
      off a n + BitVec.ofNat 64 (16 + 24 * z) = off (off a (n + 24 * z)) 16 := by
    rw [NativeRustcVm.Transcript.off_add, off_off]; congr 1; omega
  have hm : Match env outS st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rax = bc + BitVec.ofInt 64 0
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hI.rax, trivial⟩
      trivial ⟨by show ((posS (.reg .r9)).eval env).toNat < 190; rw [hp3]; omega, trivial⟩
      ⟨by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .rbp = _ from hI.lane.regs.rbp, show env.regs .r8 = _ from hr8,
          show env.base 0 = ge from rfl, hge]; exact hadj _ _,
       by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .rdx = _ from hI.rdx, show env.regs .r8 = _ from hr8,
          show env.base 1 = ae from rfl, hae]; exact hadj _ _,
       by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show env.regs .rbx = _ from hI.lane.regs.rbx, show env.regs .r8 = _ from hr8,
          show env.base 3 = oe from rfl, hoe]; exact hadj _ _, trivial⟩
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) exit_b17 hwf nofun hpc hm
    fun st' hm' hpc' ↦ ?_
  obtain ⟨hrsp, hat, hrax', hr8', hr9', hws, hw⟩ := ok_b17
  have hso : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange oe 24) :=
    sameOutside_region hwf hm' (r := 3) rfl hws
  have hoeo : ∀ q, NativeRustcVm.InRange oe 24 q → NativeRustcVm.InRange (oA m0) 38400 q :=
    fun q hq ↦ off_in (by unfold NativeRustcVm.NoWrap; omega) (by omega) hq
  have hc : OCtx m0 st'.data :=
    ⟨Frame.keep hI.lane.regs.ctx.frame (hm'.kept hwf) (hm'.regs .rsp _ hrsp) hso
      (fun q hq ↦ not_frame h.st h.on h.oS (le_refl _) (hoeo q hq)) (frame_nw h),
      fun q hq ↦ by
        rw [hso q fun h' ↦ hq (Or.inr (Or.inr (Or.inl (hoeo q h'))))]
        exact hI.lane.regs.ctx.same q hq,
      (atoms_eq hm' hat (by simp)).trans hI.lane.regs.ctx.r14⟩
  -- the element
  let gv := gF ws (64 * l + z)
  let av := cF ws (64 * ca l + z)
  let bv := cF ws (64 * cb l + (z + 1) % 64)
  let word (d : Nat) (v : EW) : UInt64 := if d = 0 then v.c0 else if d = 1 then v.c1 else v.c2
  have load_limb {a : BitVec 64} {r p : Nat} {v : EW} (ha : env.base r = a)
      (hv : NativeRustcVm.EWAt st.data.dmem (off a p) v) (d : Nat) (hd : d < 3) :
      env.load r (8 * d + p) 8 = (word d v).toBitVec := by
    have he := NativeRustcVm.ewAt_iff.mp hv
    refine load_of_wordAt ?_
    change NativeRustcVm.WordAt st.data.dmem (off (env.base r) (8 * d + p)) _
    rw [ha, Nat.add_comm, ← off_off]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
    · simpa only [word, eq_self, ite_true, Nat.mul_zero, off_zero] using he.1
    · exact he.2.1
    · exact he.2.2
  have eg : NativeRustcVm.EWAt st.data.dmem (off ge 0) gv := by
    rw [off_zero, hge, show 1536 * l + 24 * z = 24 * (64 * l + z) by omega]
    exact hI.lane.g _ (by omega)
  have ea : NativeRustcVm.EWAt st.data.dmem (off ae 0) av := by
    rw [off_zero, hae, show 1536 * ca l + 24 * z = 24 * (64 * ca l + z) by omega]
    exact hI.lane.c _ (by omega)
  have eb : NativeRustcVm.EWAt st.data.dmem (off bc (24 * ((z + 1) % 64))) bv := by
    rw [hbc, off_off, show 1536 * cb l + 24 * ((z + 1) % 64) =
      24 * (64 * cb l + (z + 1) % 64) by omega]
    exact hI.lane.c _ (by have := Nat.mod_lt (z + 1) (show 64 > 0 by native_decide); omega)
  have hword (d : Nat) (hd : d < 3) : (outW (8 * d)).eval env =
      ((word d av).toBitVec ^^^ (word d gv).toBitVec) ^^^ (word d bv).toBitVec := by
    simp only [outW, Sym.eval, BinOp.apply, low_W64, ext_W64, hb3]
    rw [← Nat.add_zero (8 * d), load_limb (r := 0) rfl eg d hd,
      load_limb (r := 1) rfl ea d hd, Nat.add_zero, load_limb (r := 2) rfl eb d hd]
  have hel := Match.ewAt_write hm' (r := 3) (o := 0) (v0 := outW (8 * 0))
    (v1 := outW (8 * 1)) (v2 := outW (8 * 2)) rfl (by native_decide)
    (fun t ht ↦ by rw [Nat.zero_add]; exact (hw t ht).1)
    (fun t ht ↦ (hw t ht).2.1) (fun t ht ↦ (hw t ht).2.2)
  rw [off_zero, hword 0 (by native_decide), hword 1 (by native_decide), hword 2 (by native_decide)] at hel
  dsimp only [word] at hel
  simp only [ite_true, show (1 : Nat) ≠ 0 by native_decide, show (2 : Nat) ≠ 0 by native_decide,
    show (2 : Nat) ≠ 1 by native_decide, ite_false] at hel
  rw [out_ew gv av bv] at hel
  have hel' : NativeRustcVm.EWAt st'.data.dmem oe (oF ws (64 * l + z)) := by
    rw [oF_eq ws hz]; exact hel
  have ho' : ElemsAt st'.data.dmem (oA m0) (oF ws) (64 * l + (z + 1)) := by
    rw [show 64 * l + (z + 1) = (64 * l + z) + 1 by omega]
    refine ElemsAt.grow hI.o (by omega) (by
      rw [show 24 * (64 * l + z) = 1536 * l + 24 * z by omega, show 24 * 1 = 24 from rfl]
      exact hso) fun j hj ↦ ?_
    rw [show j = 0 by omega, Nat.add_zero, show 24 * (64 * l + z) = 1536 * l + 24 * z by omega]
    exact hel'
  have hkeep : ∀ {a : BitVec 64} {f : Nat → EW} {n : Nat},
      ElemsAt st.data.dmem a f n → a.toNat + 24 * n ≤ 2 ^ 64 →
      (a.toNat + 24 * n ≤ (oA m0).toNat ∨ (oA m0).toNat + 38400 ≤ a.toNat) →
      ElemsAt st'.data.dmem a f n := fun he han hap ↦
    he.keep hso (fun q hq hq' ↦ by
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega)] at hq
      rw [inRange_iff' (by unfold NativeRustcVm.NoWrap; omega), hoen] at hq'
      omega) (by unfold NativeRustcVm.NoWrap; omega)
  have hg' := hkeep hI.lane.g (by omega) (by omega)
  have hc' := hkeep hI.lane.c (by omega) (by omega)
  have hregs : OutRegs m0 l st'.data := hI.lane.regs.keep hc fun r hr ↦ atoms_eq hm' hat (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp)
  have hol : ElemsAt st'.data.dmem (oA m0) (oF ws) (64 * l) := fun i hi ↦ ho' i (by omega)
  simp only [PcOk, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hpc'
  rw [show env.regs .r8 = _ from hr8, add_ofNat', beq_ofNat (by omega) (by omega)] at hpc'
  by_cases hlast : z + 1 = 64
  · rw [decide_eq_true (show 24 + (16 + 24 * z) = 1552 by omega)] at hpc'
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hpc'
    refine .done _ (Or.inr ⟨hlast, hpc'.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.LinearTranspose.b17_next),
      ⟨hregs, hg', hc', hol⟩, ?_⟩)
    rw [show 64 * l + 64 = 64 * l + (z + 1) by omega]; exact ho'
  · rw [decide_eq_false (show ¬24 + (16 + 24 * z) = 1552 by omega)] at hpc'
    simp only [Bool.not_false, ite_true] at hpc'
    refine .done _ (Or.inl ⟨by omega, hpc'.trans (label_of_infix hp b17_in_code rfl),
      ⟨⟨hregs, hg', hc', hol⟩, by omega, ?_, ?_, (atoms_eq hm' hat (by simp)).trans hI.rdx,
        (hm'.regs .rax _ hrax').trans (by
          show bc + BitVec.ofInt 64 0 = _
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]), ho'⟩⟩)
    · rw [show reg st'.data .r9 = _ from hm'.regs .r9 _ hr9']
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show env.regs .r9 = _ from hI.r9, add_ofNat']
    · rw [show reg st'.data .r8 = _ from hm'.regs .r8 _ hr8']
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show env.regs .r8 = _ from hr8, add_ofNat']
      congr 1; omega

end

end NativeRustcVmX64.KeccakGkr.LinearTranspose
