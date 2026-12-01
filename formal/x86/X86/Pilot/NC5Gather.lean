module

public import X86.Pilot.NC5Calls
public import X86.Pilot.NC5Trans

/-!
# `keccak_gkr::open::slices`' pool task: the gathered words

Word `t` of an instance: at its head (`wA t`) the index `1024 c + i + 16 t` against `n`, a zero past it, else its
read (`wB t`, the word a region of its own); after word 63 the first copy (`mc_step`), back at 123.
-/

namespace X86.Pilot.NC5Model

open X86.Sym X86.Code.F.New_call_a0181791 X86.Pilot.NC5Walks X86.Pilot.Transpose64 X86.Cfg

@[expose] public section

theorem lt_eval [Labels] {E : Env} {x : Nat} {w : BitVec 64} (hx : x < 2 ^ 64)
    (ha : (Sym.reg .rax).eval E = BitVec.ofNat 64 x) (hb : (Sym.reg .rbx).eval E = w) :
    ltS.eval E = decide (x < w.toNat) := by
  simp only [ltS, SBool.eval, CmpOp.apply, low_W64, ha, hb, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

theorem ax_eval (x : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x + 16) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, ← BitVec.ofNat_add]

theorem cx_eval (b : BitVec 64) (x : Nat) :
    BinOp.apply .sub .W64 (b + BitVec.ofNat 64 (8 * x)) (BitVec.ofNat 64 18446744073709551488) =
      b + BitVec.ofNat 64 (8 * (x + 16)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show 8 * (x + 16) = 8 * x + 128 by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  generalize b + BitVec.ofNat 64 (8 * x) = y
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

section
variable [XHostV]

/-- **After a gathered word's walk**: what the instance keeps, the words before and word `t` gathered. -/
theorem gwalk {m : MachineData} (hpre : Pre m) {j c i t : Nat} (ht : t < 64) {st st1 : MachineState}
    (hI : In m j c i st) (hg : ∀ t' < t, word st.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t')) = gw m j c i t')
    {R : List (BitVec 64 × Nat)} {ret : BitVec 64} (hr : R[0]? = some (Fb m, 1256))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) ret).WF) {S : SState} (hsr : S.regions[0]? = some 1256)
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) ret) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hww : writesWithin S lim = true) (hav : wordsAvoid (wsC m j c) 0 1256 lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 8 ∨ (q.2.1 = 128 + 8 * t ∧ q.2.2 = 136 + 8 * t)))
    (hkp : kept S [.rbx, .rbp, .r13, .r15] = true)
    (hv : (loadSym S.mem 0 (128 + 8 * t) 8).eval (Env.ofMachine st.data R (fun _ => 0) ret) = gw m j c i t) :
    CallFrame m (Fb m) (wsC m j c) st1.data ∧ In m j c i st1 ∧
      (∀ c' i' r', Cur m st.data.dmem j c' i' r' → Cur m st1.data.dmem j c' i' r') ∧
      ∀ t' < t + 1, word st1.data.dmem (Fb m + BitVec.ofNat 64 (128 + 8 * t')) = gw m j c i t' := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  unfold NoWrap at hnF
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hcf : CallFrame m (Fb m) (wsC m j c) st1.data :=
    CallFrame.walk hI.cf hm1 hwf hww hr hav fun q hq hne => absurd (hl q hq).1 hne
  have hf : SameOutside st.data.dmem st1.data.dmem (fun a => ((Fb m).toNat ≤ a.toNat ∧ a.toNat < (Fb m).toNat + 8) ∨
      ((Fb m).toNat + 128 + 8 * t ≤ a.toNat ∧ a.toNat < (Fb m).toNat + 136 + 8 * t)) :=
    (hm1.sameOutside_within hwf hww).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
      obtain ⟨h0, h3⟩ := hl q hq
      simp only [Env.ofMachine_regions, h0, hr, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      omega
  obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
    (hkr .r15 (by simp)) hf fun p hp => by omega
  refine ⟨hcf, hI1, hC1, fun t' ht' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with h | rfl
  · rw [hf.word fun b hb hx => by rw [fw_nat (by omega) (by omega) hb] at hx; omega]
    exact hg t' h
  · rw [hm1.word hwf (r := 0) (o := 128 + 8 * t') (sz := 1256) hsr hr (by omega)]
    exact hv

omit [XHostV] in
/-- A gathered word misses the frame's words. -/
theorem wavoid {m : MachineData} {j c t : Nat} (ht : t < 64) :
    wordsAvoid (wsC m j c) 0 1256 [(0, 128 + 8 * t, 136 + 8 * t)] = true := by
  simp [wordsAvoid, wsC, wsJ, wsS, wsK, wsX]
  omega

/-- The index's bound. -/
theorem idx_lt {m : MachineData} (hpre : Pre m) {c i t : Nat} (hc : c < fN m) (hi : i < 16) (ht : t < 64) :
    1024 * c + i + 16 * t < 2 ^ 64 := by
  have a1 := hpre.fB
  have : c + 1 ≤ fN m := hc
  have : 1024 * (c + 1) ≤ 1024 * (fN m + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **A word's head, before the last**: past `n` a zero gathered, else its read. -/
theorem sA {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j c i t : Nat} (ht : t < 63)
    (st : MachineState) (hP : P111 k m j c i t st) :
    Eventually (stepX) (fun st' => P111 k m j c i (t + 1) st' ∨ P102 k m j c i t st') st := by
  obtain ⟨l0, l1, hw, hok⟩ := wA_some (t := t) (by omega)
  simp only [ht, ↓reduceIte] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hok, hl1⟩ := hok
  unfold nextLeaf at hl1
  ok_split hok with s0 c0 c1 k0 dx0 sp0 m0 r0 r1
  ok_split hl1 with s1 k1 ax1 cx1 dx1 sp1 v1 ww1
  have hI := hP.inn
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.cf.kept
  have hx := idx_lt hpre hI.hc hI.hi hP.ht
  let E := Env.ofMachine st.data [(Fb m, 1256)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SA t) st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hP.rsp.trans (eval_ptr rfl 8).symm, hP.rdx, trivial⟩ trivial trivial trivial
  have hlt := lt_eval (E := E) hx hP.rax hI.rbx
  refine walk_then hp hw hwf (by simp only [AllOf, s0, s1, Stop.RetOk, and_self]) hP.pc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨hm1, hc, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · -- The read.
    rw [c0] at hc
    rw [s0] at hpc1
    have hin : 1024 * c + i + 16 * t < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = true := hc.1
      rw [hlt] at h
      exact of_decide_eq_true h
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf m0
    have hkr : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rbp, .r12, .r13, .r14, .r15],
        st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp k0 q hq))
    have hcf : CallFrame m (Fb m) (wsC m j c) st1.data := hI.cf.keep (SameOutside.of_eq hd (fun _ => False))
      (fun _ _ _ _ h => h) hm1.df (hm1.kept hwf)
    obtain ⟨hI1, hC1⟩ := In.after hpre hI hcf (hkr .rbx (by simp)) (hkr .rbp (by simp)) (hkr .r13 (by simp))
      (hkr .r15 (by simp)) (SameOutside.of_eq hd (fun _ => False)) fun p hp => hp.elim
    exact ⟨hpc1, (hm1.regs .rsp _ sp0).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, hP.ht, hin,
      hm1.regs .rdx _ dx0, (hkr .rax (by simp)).trans hP.rax, (hkr .rcx (by simp)).trans hP.rcx, hd ▸ hP.gath⟩
  · -- Past `n`.
    rw [c1] at hc
    rw [s1] at hpc1
    have hout : ¬1024 * c + i + 16 * t < (word m.dmem (cw m 16)).toNat := by
      have h : ltS.eval E = false := hc.1
      rw [hlt] at h
      exact of_decide_eq_false h
    have hz : gw m j c i t = 0 := by
      unfold gw nN
      simp only [show ¬16 * (64 * c + t) + i < (word m.dmem (cw m 16)).toNat by omega, ↓reduceIte]
    obtain ⟨hcf, hI1, hC1, hg1⟩ := gwalk hpre hP.ht hI hP.gath rfl hwf (by rw [r1]; rfl) hm1 ww1
      (wavoid hP.ht) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩)
      (by simp only [kept] at k1 ⊢; simp_all)
      (by rw [v1, hz]; rfl)
    refine ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8), hI1, hC1 _ _ _ hP.cur, by omega,
      hm1.regs .rdx _ dx1, (hm1.regs .rax _ ax1).trans ?_, (hm1.regs .rcx _ cx1).trans ?_, hg1⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      rw [hP.rax, ax_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]
    · show BinOp.apply .sub .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hP.rcx, cx_eval, show 1024 * c + i + 16 * t + 16 = 1024 * c + i + 16 * (t + 1) by omega]

end

end

end X86.Pilot.NC5Model
