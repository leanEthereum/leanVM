module

public import X86.Pilot.DRdTurn
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`'s loop: the turn

`turn`: from the head with pairs `0..i` summed, the head with `0..i+1`, or after the last pair `absorb(g1)` returned
(`A124`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

theorem alias_eq (p : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 (12 + 16 * i)) (BitVec.ofNat 64 2)) =
      p + BitVec.ofNat 64 (32 * i) + BitVec.ofInt 64 24 := by
  have e : BitVec.ofInt 64 24 = BitVec.ofNat 64 24 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, e]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  omega

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

/-- The turn's environment. -/
abbrev ET (k : Nat) (m : MachineData) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m, 160), (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i), 32),
    (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i), 32)] (fun _ => 0) (Host.addrOf (k + 124)).toBitVec

omit [XHost] [AllocModel] in
/-- The vectors' lengths. -/
theorem vecV_length (d : DataMem) (v : BitVec 64) : (vecV d v).length = lenAt d v := by
  simp [vecV, elV]

/-- **A turn.** -/
theorem turn {k : Nat} (hp : Placed code k) (hcl : Calls) (hpre : Pre K m) {i : Nat} {st : MachineState}
    (hL : L31 k K m i st) : Eventually stepX (fun s => A124 k K m s ∨ L31 k K m (i + 1) s) st := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hbu, hbm, hn2, hnu, hlm, hnm, hcu, hcm⟩ := um_blk hpre
  have hk := hL.cf.kept
  have hL0 := lay0 hpre
  lay_ap hL0 5 9 as a59
  lay_ap hL0 5 10 as a510
  lay_ap hL0 9 10 as a910
  rw [hbu] at a59 a910
  rw [hbm] at a510 a910
  dsimp only at a59 a510 a910
  have a59' := a59 (by omega) (by omega)
  have a510' := a510 (by omega) (by omega)
  have a910' := a910 (by omega) (by omega)
  have ou := (hpre.rd.vec (uOf m) (by simp [hdrs])).own (by omega)
  have om := (hpre.rd.vec (mOf m) (by simp [hdrs])).own (by omega)
  obtain ⟨-, -, huM, huN, -, -⟩ := ou
  obtain ⟨-, -, hmM, hmN, -, -⟩ := om
  have hlt := hL.lt
  unfold Apart at a59' a510' a910'
  unfold NoWrap at huN hmN
  have hi32 : 32 * i + 32 ≤ capAt m.dmem (uOf m) * 16 := by omega
  have hj32 : 32 * i + 32 ≤ capAt m.dmem (mOf m) * 16 := by omega
  have hU : (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i)).toNat = (ptrAt m.dmem (uOf m)).toNat + 32 * i :=
    toNat_add_ofNat _ _ (by omega)
  have hM : (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i)).toNat = (ptrAt m.dmem (mOf m)).toNat + 32 * i :=
    toNat_add_ofNat _ _ (by omega)
  have hUm : Mapped st.data.dmem (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i)) 32 :=
    (huM.shift (o := 32 * i) (n' := 32) hi32).of_kept hk
  have hMm : Mapped st.data.dmem (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i)) 32 :=
    (hmM.shift (o := 32 * i) (n' := 32) hj32).of_kept hk
  obtain ⟨hBm, hBn⟩ := frameB hpre
  have hBm' := hBm.of_kept hk
  unfold NoWrap at hBn
  have hwf : (ET k m i st.data).WF := by env_auto
  have hm : Match (ET k m i st.data) S31 st.data := by
    have h0 : Match (ET k m i st.data) (init [160, 32, 32] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hL.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    refine (((h0.withAlign ?_).withAlias ?_).withAlias ?_).withVReg .mm0 (hL.mm0.trans (tV_val _).symm)
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show BinOp.apply .add .W64 (reg st.data .rcx) (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 2)) =
        (ET k m i st.data).base 1 + BitVec.ofInt 64 24
      rw [Env.base_eq (b := ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i)) (n := 32) rfl, hL.rcx, hL.r9]
      exact alias_eq _ _
    · show BinOp.apply .add .W64 (reg st.data .rdx) (BinOp.apply .mul .W64 (reg st.data .r9) (BitVec.ofNat 64 2)) =
        (ET k m i st.data).base 2 + BitVec.ofInt 64 24
      rw [Env.base_eq (b := ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i)) (n := 32) rfl, hL.rdx, hL.r9]
      exact alias_eq _ _
  have hdi : (st.data.regs.get64 .rdi).toNat = 2 * ((lenAt m.dmem (uOf m) + 1) / 2) := hL.rdi
  have hax : (st.data.regs.get64 .rax).toNat = 2 * (lenAt m.dmem (uOf m) / 2) := hL.rax
  have hr8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 (2 * i) := hL.r8
  have hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (lenAt m.dmem (mOf m)) := by
    rw [show st.data.regs.get64 .rsi = _ from hL.rsi]; unfold lenAt; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  ok_split w31_ok with t3 h3sp h3mem h3rg h4r15 h4bx h4r14 h4r12 h4si h4dx h4ax h4r8 h4cx h4di h4sp h4r13 h4ra
    h4ww h4rg
  have hp1 : (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 * i)) 1#64).toNat = 2 * i + 1 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hp2 : (BinOp.apply .add .W64 2#64 (BitVec.ofNat 64 (2 * i))).toNat = 2 * i + 2 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlm' : (BitVec.ofNat 64 (lenAt m.dmem (mOf m))).toNat = lenAt m.dmem (mOf m) := by
    rw [BitVec.toNat_ofNat]; omega
  -- Pair `i`'s words.
  have hBu : ∀ q, InRange (B m) 152 q → ∀ o, o + 8 ≤ 32 →
      q.toNat < (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i + o)).toNat ∨
        (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i + o)).toNat + 8 ≤ q.toNat := by
    intro q hq o ho
    rw [inRange_iff (by omega)] at hq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hBm2 : ∀ q, InRange (B m) 152 q → ∀ o, o + 8 ≤ 32 →
      q.toNat < (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i + o)).toNat ∨
        (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i + o)).toNat + 8 ≤ q.toNat := by
    intro q hq o ho
    rw [inRange_iff (by omega)] at hq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have ldu : ∀ o, o + 8 ≤ 32 → (ET k m i st.data).load 1 o 8 =
      word m.dmem (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i + o)) := fun o ho => by
    rw [load_eq rfl hUm ho, ← add_ofNat_add]
    exact keepW hL.ut (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => hBu q hq o ho
  have ldm : ∀ o, o + 8 ≤ 32 → (ET k m i st.data).load 2 o 8 =
      word m.dmem (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i + o)) := fun o ho => by
    rw [load_eq rfl hMm ho, ← add_ofNat_add]
    exact keepW hL.ut (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => hBm2 q hq o ho
  have gU : ∀ j o, j < lenAt m.dmem (uOf m) → 16 * j = 32 * i + o → (vecV m.dmem (uOf m)).getD j 0 =
      pair (word m.dmem (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i + o + 8)))
        (word m.dmem (ptrAt m.dmem (uOf m) + BitVec.ofNat 64 (32 * i + o))) := fun j o hj he => by
    rw [vecV_getD _ _ hj, he, word128, add_ofNat_add _ (32 * i + o) 8]
  have gM : ∀ j o, j < lenAt m.dmem (mOf m) → 16 * j = 32 * i + o → (vecV m.dmem (mOf m)).getD j 0 =
      pair (word m.dmem (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i + o + 8)))
        (word m.dmem (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 (32 * i + o))) := fun j o hj he => by
    rw [vecV_getD _ _ hj, he, word128, add_ofNat_add _ (32 * i + o) 8]
  have hacc := acc_turn (ET k m i st.data) gS rfl (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i
    (gU (2 * i) 0 (by omega) (by omega)) (gU (2 * i + 1) 16 (by omega) (by omega))
    (gM (2 * i) 0 (by omega) (by omega)) (gM (2 * i + 1) 16 (by omega) (by omega))
    (ldu 0 (by decide)) (ldu 8 (by decide)) (ldu 16 (by decide)) (ldu 24 (by decide))
    (ldm 0 (by decide)) (ldm 8 (by decide)) (ldm 16 (by decide)) (ldm 24 (by decide))
    hL.r15 hL.rbx hL.r14 hL.r12
  walk_leaves hp w31 hwf hL.pc hm [hdi, hax, hr8, hsi, hp1, hp2, hlm']
  · -- The next head.
    refine .done _ (.inr ?_)
    have hww : writesWithin w31.S3 [] = true := by rw [writesWithin, h3mem]; rfl
    have hf := hm'.sameOutside_within hwf hww
    have hf' : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := fun q _ =>
      hf q fun ⟨p, hp, _⟩ => by simp at hp
    unfold turnKeeps at t3
    simp only [DRdWalks.keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq,
      and_assoc] at t3
    obtain ⟨kax, kcx, kdx, ksi, kdi, k8, k9, k15, kbx, k14, k12, kv⟩ := t3
    have hut : SameOutside m.dmem st'.data.dmem (InRange (B m) 152) :=
      (hL.ut.trans hf').mono fun q h => h.elim id False.elim
    have hlt' : i + 1 < lenAt m.dmem (uOf m) / 2 := by leaf_nat hc [hdi, hax, hr8, hsi, hp1, hp2, hlm']
    refine ⟨hpc', hlt', (reg_of hm' h3sp).trans (eval_ptr rfl 16),
      hL.cf.keep hf' (fun _ _ _ _ h => h) hm'.df (hm'.kept hwf), hut,
      (reg_of hm' kcx).trans hL.rcx, (reg_of hm' kdx).trans hL.rdx, (reg_of hm' ksi).trans hL.rsi,
      by rw [show reg st'.data .rdi = _ from reg_of hm' kdi]; exact hL.rdi,
      by rw [show reg st'.data .rax = _ from reg_of hm' kax]; exact hL.rax, ?_, ?_,
      by rw [hm'.vregs .mm0 tV kv]; exact tV_val _,
      (reg_of hm' k15).trans hacc.1, (reg_of hm' kbx).trans hacc.2.1, (reg_of hm' k14).trans hacc.2.2.1,
      (reg_of hm' k12).trans hacc.2.2.2⟩
    · refine (reg_of hm' k8).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 2) (reg st.data .r8) = _
      rw [hL.r8]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · refine (reg_of hm' k9).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .r9) = _
      rw [hL.r9]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
  · -- After the last pair: `absorb(g1)`.
    have hlast : i + 1 = lenAt m.dmem (uOf m) / 2 := by leaf_nat hc [hdi, hax, hr8, hsi, hp1, hp2, hlm']
    have hmsg : accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) (i + 1) = msg m := by
      rw [hlast, msg, roundMsg_eq, vecV_length]
    have hf4 := frR hm' hwf h4ww (r := 0) rfl (by decide)
    have hX4 : ∀ q : BitVec 64,
        (∃ p ∈ [(0, 8, 16)], (B m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B m).toNat + p.2.2) →
        (B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16 := fun q h => inLim (by decide) h
    have cf4 : CallFrame m (B m) (ws m) st'.data := hL.cf.keep hf4 (fun p hp j hj hx => by
      have := hX4 _ hx
      have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega) hm'.df (hm'.kept hwf)
    have ut4 : SameOutside m.dmem st'.data.dmem (InRange (B m) 152) := (hL.ut.trans hf4).mono fun q h => by
      rcases h with h | h
      · exact h
      · have := hX4 _ h; rw [inRange_iff (by omega)]; omega
    obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
    have hself : ∀ j < 232, st'.data.dmem.get? (selfOf m + BitVec.ofNat 64 j) =
        m.dmem.get? (selfOf m + BitVec.ofNat 64 j) := fun j hj => ut4 _ fun h => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega
    have hp1' : P1 K m st'.data.dmem := ut4.mono fun q h => by
      right; rw [inRange_iff (by omega)] at h ⊢; omega
    have hsp4 : rspOf st'.data = B m + BitVec.ofNat 64 8 := (reg_of hm' h4sp).trans (eval_ptr rfl 8)
    have hl32 : (ET k m i st.data).load 0 32 8 = selfOf m :=
      (load_eq rfl hBm' (by decide)).trans (hL.cf.words (32, reg m .rdi) (by simp [ws]))
    have hdi4 : reg st'.data .rdi = selfOf m := (reg_of hm' h4di).trans hl32
    have hg4 : word st'.data.dmem (selfOf m) = 0 :=
      (word_congr fun j hj => hself j (by omega)).trans hpre.g0
    have hn4 : (word st'.data.dmem (selfOf m + BitVec.ofNat 64 224)).toNat ≤ 4 := by
      have e : word st'.data.dmem (selfOf m + BitVec.ofNat 64 224) = word m.dmem (selfOf m + BitVec.ofNat 64 224) :=
        word_congr fun j hj => by rw [← add_ofNat_add]; exact hself _ (by omega)
      rw [e]
      exact hpre.rd.pend
    have hP := ab_pre hpre hsp4 hdi4 cf4.kept hp1' hg4 hn4
    refine call_leaf (env := ET k m i st.data) hpc' hcl.ab hP fun st2 hpc2 hsp2 hq => .done _ (.inl ?_)
    have hsv := hq.2.2.2
    have hfr := hq.2.2.1
    have hXa : ∀ q, (InRange (FsAbsorb.selfOf st'.data + BitVec.ofNat 64 24) 208 q ∨
        InRange (FsAbsorb.F st'.data) 336 q) →
        InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) :=
      fun q h => ab_frame hpre hsp4 hdi4 h
    have hfs := ADAbsorb.absorb_fs hP hq
    have hS : FsAbsorb.selfOf st'.data = selfOf m := hdi4
    rw [hS] at hfs
    refine ⟨hpc2, by rw [hsp2, hsp4, ← add_ofNat_add], cf4.call hsv hfr (p1_words hpre hXa),
      p1_step hpre hp1' hfr hXa, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show reg st2.data .r13 = _ from hsv.1 .r13 rfl]; exact (reg_of hm' h4r13).trans hl32
    · rw [show reg st2.data .r15 = _ from hsv.1 .r15 rfl, ← hmsg]; exact (reg_of hm' h4r15).trans hacc.1
    · rw [show reg st2.data .rbx = _ from hsv.1 .rbx rfl, ← hmsg]; exact (reg_of hm' h4bx).trans hacc.2.1
    · rw [show reg st2.data .r14 = _ from hsv.1 .r14 rfl, ← hmsg]; exact (reg_of hm' h4r14).trans hacc.2.2.1
    · rw [show reg st2.data .r12 = _ from hsv.1 .r12 rfl, ← hmsg]; exact (reg_of hm' h4r12).trans hacc.2.2.2
    · rw [hfs, fsOf_congr hself, obs, ← hmsg]
      have h0 : FsAbsorb.c0Of st'.data = _ := (reg_of hm' h4si).trans hacc.1
      have h1 : FsAbsorb.c1Of st'.data = _ := (reg_of hm' h4dx).trans hacc.2.1
      have h2 : FsAbsorb.tagOf st'.data = 1 := reg_of hm' h4cx
      rw [h0, h1, h2]
    · have hF : (FsAbsorb.F st'.data).toNat = (B m).toNat + 8 - 336 := by
        unfold FsAbsorb.F
        rw [toNat_below (by rw [hsp4, toNat_add_ofNat _ _ (by omega)]; omega), hsp4,
          toNat_add_ofNat _ _ (by omega)]
      rw [keepW hfr (by omega) fun q h => by
        rcases h with h | h
        · rw [hS, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
            at h
          omega
        · rw [inRange_iff (by omega), hF] at h; omega]
      exact hg4


/-- **The loop**: from the entry to `absorb(g1)` returned. -/
theorem toA124 {k : Nat} (hp : Placed code k) (hcl : Calls) (hpre : Pre K m) :
    Eventually stepX (A124 k K m) ⟨m, Host.addrOf k⟩ :=
  eventually_trans _ _ _ _ (entry hp hpre) fun st h0 =>
    Sym.loop (fun n s => ∃ i, n = lenAt m.dmem (uOf m) / 2 - i ∧ L31 k K m i s)
      (fun n s ⟨i, hn, hL⟩ => (turn hp hcl hpre hL).mono fun s' h => by
        rcases h with h | h
        · exact .inl h
        · exact .inr ⟨_, by have := hL.lt; omega, i + 1, rfl, h⟩)
      ⟨0, rfl, h0⟩
end

end

end X86.Pilot.DRd
