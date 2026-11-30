module

public import X86.Pilot.IsaFromStore

/-!
# `Program::from`: the last store of an instruction

From the store loop's head at column 14: the last slot stored, then the next instruction's head, or after the last
instruction the call `malloc(9)` (`AtM`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From

@[expose] public section

section
variable [XHost]

/-- **The model's next instruction**: all thirteen slots of `pc` stored is instruction `pc + 1` begun. -/
theorem curF_next (m : MachineData) {pc i : Nat} (hi : i < 16 * nOf m) : curF m pc 13 i = curF m (pc + 1) 0 i := by
  have hn : 0 < nOf m := by omega
  have hd : i / nOf m < 16 := (Nat.div_lt_iff_lt_mul hn).mpr hi
  unfold curF
  have key : (i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + 13) ↔ i % nOf m < pc + 1 := by omega
  by_cases hA : i % nOf m < pc + 1
  · have hL := key.mpr hA
    have hR : i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0 := .inl hA
    simp only [hL, hR, ↓reduceIte]
  · have hL : ¬(i % nOf m < pc ∨ i % nOf m = pc ∧ i / nOf m < 3 + 13) := fun h => hA (key.mp h)
    simp only [hL, ↓reduceIte]
    by_cases hB : i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0
    · have hR : i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0 := .inr hB
      simp only [hR, ↓reduceIte]
      unfold stv
      have hS : ¬(3 ≤ i / nOf m ∧ i / nOf m < 16) := by omega
      simp only [hS, ↓reduceIte]
    · have hR : ¬(i % nOf m < pc + 1 ∨ i % nOf m = pc + 1 ∧ i / nOf m < 3 + 0) := by omega
      simp only [hR, ↓reduceIte]

end

section
variable [AllocModel] [XHost]

/-- **At the call `malloc(9)`**, `stacked` complete. -/
structure AtM (k : Nat) (m : MachineData) (P : BitVec 64) (st : MachineState) : Prop where
  ip : st.pc = Labels.label "malloc"
  ret : retOf st.data = Host.addrOf (k + 203)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 8
  rdi : reg st.data .rdi = BitVec.ofNat 64 9
  rbx : reg st.data .rbx = BitVec.ofNat 64 9
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  mid : M1 m P (curF m (nOf m) 0) st.data

/-- Instructions' addresses are distinct up to the end. -/
theorem opA_inj {m : MachineData} (hpre : Pre m) {a b : Nat} (ha : a ≤ nOf m) (hb : b ≤ nOf m)
    (h : opA m a = opA m b) : a = b := by
  have hn := hpre.nLe
  have h2 : BitVec.ofNat 64 (40 * a) = BitVec.ofNat 64 (40 * b) := by
    have := congrArg (fun x => x - progP m) h
    simpa only [opA, BitVec.add_comm (progP m), BitVec.add_sub_cancel] using this
  have h3 := congrArg BitVec.toNat h2
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [ha, hn]),
    Nat.mod_eq_of_lt (by omega_only [hb, hn])] at h3
  omega_only [h3]

/-- **The last store** of instruction `pc`. -/
theorem slast {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {pc : Nat}
    {st : MachineState} (hA : AtS k m P pc 14 st) :
    Eventually (stepX) (fun st' => AtH k m P (pc + 1) st' ∨ AtM k m P st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have b16 := g.b16
  have hlt := hA.lt
  have hrow : 3 * nOf m + pc + (14 - 2) * nOf m = pc + (3 + 12) * nOf m := idx_eq _ _ _
  have hlt16 : pc + (3 + 12) * nOf m < 16 * nOf m := by omega
  generalize hidx : pc + (3 + 12) * nOf m = idx at hrow hlt16
  obtain ⟨fnw, ffr, fmap, fg⟩ := hA.mid.fresh
  have pn := fnw
  unfold NoWrap at pn
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre hA.mid.cf.kept
  obtain ⟨fM0, -, -⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have aM : Mapped st.data.dmem (P + BitVec.ofNat 64 (8 * idx)) 8 := fmap.shift (by omega)
  have aN : NoWrap (P + BitVec.ofNat 64 (8 * idx)) 8 := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have aF : ∀ i < 8, m.dmem.get? (P + BitVec.ofNat 64 (8 * idx) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [← add_ofNat_add]
    exact ffr _ (by omega)
  have hap : Apart (B G m) 464 (P + BitVec.ofNat 64 (8 * idx)) 8 :=
    (fresh_apart aF aN fM0 (by decide) (by decide)).symm
  let E := Env.ofMachine st.data [(B G m, 464), (P + BitVec.ofNat 64 (8 * idx), 8)] (fun _ => 0)
    (Host.addrOf (k + 203)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨aM, aN⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E (SS 14) st.data := by
    match_with using [SS] [hA.rsp, hA.rax] [b16]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14)
      (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)) =
        (P + BitVec.ofNat 64 (8 * idx)) + BitVec.ofInt 64 0
    rw [show st.data.regs.get64 .r14 = P from hA.r14, show st.data.regs.get64 .rcx = _ from hA.rcx, hrow]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  ok_split w14_ok with v1 c1 k1 g1 s1 i1 ww1 v2 k2 g2 s2 d2 b2 ww2
  -- The slot and the frame.
  have hv : ∀ {d : MachineData} {S : SState}, Match E S d → S.regions = [464, 8] →
      loadSym S.mem 1 0 8 = .load 0 392 8 →
      _root_.X86.word d.dmem (P + BitVec.ofNat 64 (8 * idx)) = (tupM m pc).getD 12 0 := by
    intro d S hmd hrg hl
    have h := hmd.word hwf (r := 1) (sz := 8) (o := 0) (by rw [hrg]; rfl) rfl (by decide)
    rw [BitVec.add_zero] at h
    rw [h, hl, show (Sym.load 0 392 8).eval E = E.load 0 392 8 from rfl, load_eq (r := 0) rfl fM (by omega),
      show 392 = 296 + 8 * 12 from rfl, hA.cp _ (by omega)]
  have hcur : ∀ i < 16 * nOf m,
      curF m (pc + 1) 0 i = if i = idx then (tupM m pc).getD 12 0 else curF m pc (14 - 2) i := fun i hi => by
    rw [← curF_next m hi, curF_store m hlt (w := 12) (by omega) i, hidx]
  have hend : _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 128) = opA m (nOf m) :=
    hA.mid.cf.words (128, opA m (nOf m)) (by simp [ws1])
  have hE : E.load 0 128 8 = opA m (nOf m) := (load_eq (r := 0) rfl fM (by omega)).trans hend
  refine walk_then hp w14' hwf ⟨trivial, trivial, rfl, trivial⟩ hA.ip hm
    ⟨fun st0 ⟨_, hc0, _⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
      fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_), trivial⟩
  · exfalso
    have h := hc0.1
    simp only [bC, SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    rw [show E.regs .rcx = st.data.regs.get64 .rcx from rfl, show E.regs .r15 = st.data.regs.get64 .r15 from rfl,
      show st.data.regs.get64 .rcx = _ from hA.rcx, show st.data.regs.get64 .r15 = _ from hA.r15, hrow,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
    simp only [Width.bits] at h
    have := hpre.nLe
    omega_only [h, this, hlt16]
  · -- The next instruction.
    have h := hc1.1
    simp only [eC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    rw [show E.regs .r13 = st.data.regs.get64 .r13 from rfl, show st.data.regs.get64 .r13 = _ from hA.r13, hE] at h
    have hnx : pc + 1 < nOf m := by
      have : pc + 1 ≠ nOf m := fun he => h (by rw [he])
      omega_only [this, hlt]
    have hf := frR hm1 hwf ww1 (r := 1) rfl (by decide)
    have hfE : SameOutside st.data.dmem st1.data.dmem (ER P idx) := hf.mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      exact ⟨by omega, by omega⟩
    refine ⟨hpc1, hnx, (reg_of hm1 s1).trans (eval_ptr rfl 16), (reg_all hm1 k1 (q := .r12) (by simp)).trans hA.r12,
      (reg_all hm1 k1 (q := .r13) (by simp)).trans hA.r13, (reg_all hm1 k1 (q := .r14) (by simp)).trans hA.r14,
      (reg_all hm1 k1 (q := .r15) (by simp)).trans hA.r15, ?_,
      hA.mid.storeP hpre hlt16 (X := fun _ => False) (hfE.mono fun q hq => .inr hq) (fun _ h => h.elim)
        (hA.mid.cf.keep hfE (ws_notER hpre hA.mid hlt16) hm1.df (hm1.kept hwf)) (hm1.kept hwf) (hv hm1 g1 v1)
        hcur⟩
    refine (reg_of hm1 i1).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 1) = _
    rw [show st.data.regs.get64 .rsi = _ from hA.rsi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add_ofNat, Nat.add_assoc]
  · -- After the last instruction.
    have h := hc2.1
    simp only [eC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, Bool.not_eq_false', beq_iff_eq] at h
    rw [show E.regs .r13 = st.data.regs.get64 .r13 from rfl, show st.data.regs.get64 .r13 = _ from hA.r13, hE] at h
    have hlast : pc + 1 = nOf m := opA_inj hpre (by omega_only [hlt]) (Nat.le_refl _) h
    have hf := hm2.sameOutside_within hwf ww2
    have hX : SameOutside st.data.dmem st2.data.dmem
        (fun q => ((B G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B G m).toNat + 16) ∨ ER P idx q) :=
      hf.mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp at hb
          obtain ⟨rfl, -⟩ := hb
          exact .inl ⟨by omega, by omega⟩
        · simp at hb
          obtain ⟨rfl, -⟩ := hb
          exact .inr ⟨by omega, by omega⟩
    have hK := g.hK
    have hB := g.hB
    have h0 := g.h0
    obtain ⟨hpc2a, hret2⟩ := hpc2
    refine ⟨hpc2a, hret2, (reg_of hm2 s2).trans (eval_ptr rfl 8), reg_of hm2 d2, reg_of hm2 b2,
      (reg_all hm2 k2 (q := .r14) (by simp)).trans hA.r14, (reg_all hm2 k2 (q := .r15) (by simp)).trans hA.r15, ?_⟩
    rw [← hlast]
    refine hA.mid.storeP hpre hlt16 hX (fun q hq => by rw [inK_iff hpre]; omega)
      (hA.mid.cf.walk hm2 hwf ww2 (r := 0) rfl (by simp [wordsAvoid, ws1, pushW, hdrW]) fun q hq hne b sz hb => ?_)
      (hm2.kept hwf) (hv hm2 g2 v2) hcur
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hne
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      exact hap.symm

end

end

end X86.Pilot.IsaFrom
