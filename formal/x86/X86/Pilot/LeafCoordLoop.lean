module

public import X86.Pilot.LeafCoordRec

/-!
# `leaf::coord_at`, `Sum`'s loop: a turn

From the head of turn `j`: `wL` to the recursive call on element `j` (`recPre`), the call by the contract below the
measure, `wC` back to the head of turn `j + 1` or to the return with the whole sum.
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Cfg

@[expose] public section

variable [XHostV]

theorem envR {m : MachineData} (hpre : Pre m) {d : MachineData} (hcf : CallFrame m (B m) (ws m) d) (ret : BitVec 64) :
    (Env.ofMachine d [(B m, 72)] (fun _ => 0) ret).WF := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hkm := kmap hpre hcf.kept
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  clear g1 g2 hpre_kNw
  env_auto

omit [XHostV] in
theorem sub1 {n : Nat} (h : n < 2 ^ 64) (h1 : 1 ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem add32 (q : BitVec 64) (j : Nat) :
    BitVec.ofNat 64 32 + (q + BitVec.ofNat 64 (32 * j)) = q + BitVec.ofNat 64 (32 * (j + 1)) := by
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **A turn**: to the head of the next, or the return with the sum. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m)
    (hself : Spec (Labels.label selfL) (fun m' => Pre m' ∧ dOf m' < dOf m) Post) {q : BitVec 64} {cs : List Coord}
    (hs : SumOk m q cs) {j : Nat} {st : MachineState} (hH : Head k m q cs j st) :
    Eventually (stepX) (fun st' => Head k m q cs (j + 1) st' ∨ RetV m (val m) st') st := by
  have hwf := envR hpre hH.cf (Host.addrOf (k + 28)).toBitVec
  have hm : Match (Env.ofMachine st.data [(B m, 72)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec) SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with hcx hdx hsi hdi hsp hcs hww hr
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  have hcf1 : CallFrame m (B m) (ws m) st1.data := by cf_walk hH.cf hm1 hwf hww
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (add_ofNat_zero _))
  have hfr1 : SameOutside m.dmem st1.data.dmem (InRange (F m) (nF m)) := by
    refine (hH.frame.trans (frR hm1 hwf hww (r := 0) rfl rfl)).mono fun p h => h.elim id fun ⟨q', hq, h1, h2⟩ => ?_
    simp only [List.mem_singleton] at hq
    subst hq
    simp only at h1 h2
    rw [inRange_iff (hpre.kNw.mono (by omega))]
    omega
  have hdi1 : pOf st1.data = q + BitVec.ofNat 64 (32 * j) := (hm1.regs .rdi _ hdi).trans hH.r13
  have hsi1 : rowOf st1.data = rowOf m := (hm1.regs .rsi _ hsi).trans hH.rbx
  have hdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := (hm1.regs .rdx _ hdx).trans hH.r14
  have hcx1 : baseOf st1.data = baseOf m := (hm1.regs .rcx _ hcx).trans hH.r15
  obtain ⟨hc, hdd, hP⟩ := recPre hpre hs hH.lt hdi1 hsi1 hdx1 hcx1 hsp1 hcf1.kept hfr1
  have hFn : (F st1.data).toNat + nF st1.data = (B m).toNat := by
    rw [show F st1.data = rspOf st1.data - BitVec.ofNat 64 (nF st1.data) from rfl, toNat_below hP.kLo, hsp1]
    have := hP.kLo
    rw [hsp1] at this
    omega
  have hFw := hP.kNw
  unfold NoWrap at hFw
  have hX : ∀ p ∈ ws m, ∀ i < 8,
      ¬InRange (F st1.data) (nF st1.data) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi h
    rw [inRange_iff (by first | omega | (unfold NoWrap; omega))] at h
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only at h; rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h; omega)
  refine CallFrame.step (env := Env.ofMachine st.data [(B m, 72)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec)
    hcf1 hpc1 hself ⟨hP, hdd⟩ (X := InRange (F st1.data) (nF st1.data))
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  obtain ⟨hax, hf2, -⟩ := hq
  have hj := hH.lt
  have hax2 : st2.data.regs.get64 .rax = coordAt (gpw m) (rowAt m) (baseOf m) cs[j] :=
    hax.trans (recVal hpre hs hH.lt hc hsi1 hcx1 hfr1)
  have hFd : (F m).toNat ≤ (F st1.data).toNat := by
    have e : (F st1.data).toNat = (rspOf st1.data).toNat - nF st1.data := toNat_below hP.kLo
    have hn1 : nF st1.data = 64 * dOf st1.data + 168 := rfl
    rw [hsp1] at e
    omega
  have hfr2 : SameOutside m.dmem st2.data.dmem (InRange (F m) (nF m)) :=
    (hfr1.trans hf2).mono fun p h => h.elim id fun h => by
      rw [inRange_iff (by first | omega | (unfold NoWrap; omega))] at h
      rw [inRange_iff (hpre.kNw.mono (by omega))]
      omega
  have rsp2 : rspOf st2.data = B m + BitVec.ofNat 64 8 := rsp_back (o := 0) (by rw [hsp1, add_ofNat_zero]) hsp2
  have hk : ∀ q', calleeSaved q' = true → st2.data.regs.get64 q' = st.data.regs.get64 q' := fun q' hq' =>
    (hcs2 q' hq').trans (reg_cs hm1 hcs hq')
  have hwf2 := envR hpre hcf2 0
  have hm2 : Match (Env.ofMachine st2.data [(B m, 72)] (fun _ => 0) 0) SL st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨rsp2.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with cbp c12 c13 csp ckp cmem cr rax rsp rpo rmem rr
  have hlt := hs.lt
  have hbp2 : st2.data.regs.get64 .rbp = BitVec.ofNat 64 (cs.length - j) := (hk .rbp rfl).trans hH.rbp
  have hs1 : BitVec.ofNat 64 (cs.length - j) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (cs.length - (j + 1)) := by
    rw [sub1 (by omega) (by omega)]; congr 1
  have hn1 : (BitVec.ofNat 64 (cs.length - (j + 1))).toNat = cs.length - (j + 1) := lt64 (by omega)
  have hp1 : (BitVec.ofNat 64 (cs.length - j) - 1#64).toNat = cs.length - (j + 1) := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hacc : st2.data.regs.get64 .r12 ^^^ st2.data.regs.get64 .rax =
      sumAt (gpw m) (rowAt m) (baseOf m) 0 (cs.take (j + 1)) := by
    rw [hk .r12 rfl, hH.r12, hax2, sumAt_take _ _ _ cs j hj]
  walk_leaves hp wC hwf2 hpc2 hm2 [hbp2, hs1, hn1, hp1] as st3 hm3 hc3 hpc3
  · have hj1 : j + 1 < cs.length := by leaf_nat hc3 [hbp2, hs1, hn1, hp1]
    have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 cmem
    refine .done _ (.inl ⟨hpc3, hj1, (hm3.regs .rbp _ cbp).trans ?_, (hm3.regs .r12 _ c12).trans hacc,
      (hm3.regs .r13 _ c13).trans ?_, (reg_all hm3 ckp (q := .rbx) (by simp)).trans ((hk .rbx rfl).trans hH.rbx),
      (reg_all hm3 ckp (q := .r14) (by simp)).trans ((hk .r14 rfl).trans hH.r14),
      (reg_all hm3 ckp (q := .r15) (by simp)).trans ((hk .r15 rfl).trans hH.r15),
      (hm3.regs .rsp _ csp).trans (eval_ptr rfl 8), ⟨hd ▸ hcf2.words, hm3.df.trans hcf2.df, hd ▸ hcf2.kept⟩,
      hd ▸ hfr2⟩)
    · show BinOp.apply .sub .W64 (st2.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, hbp2, hs1]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (st2.data.regs.get64 .r13) = _
      simp only [BinOp.apply, low_W64, ext_W64, (hk .r13 rfl).trans hH.r13, add32]
  · have hj1 : j + 1 = cs.length := by leaf_nat hc3 [hbp2, hs1, hn1, hp1]
    refine .done _ (.inr ?_)
    obtain ⟨h1, h2, h3, h4⟩ := exitM hpre hwf2 hcf2 hfr2 hm3 rmem rsp rpo hpc3
    refine ⟨h1, h2, (hm3.regs .rax _ rax).trans ?_, h3, h4⟩
    show st2.data.regs.get64 .r12 ^^^ st2.data.regs.get64 .rax = _
    rw [hacc, hj1, List.take_length]
    unfold val
    rw [hs.c]
    rfl

end

end X86.Pilot.LeafCoord
