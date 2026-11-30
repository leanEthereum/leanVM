module

public import X86.Pilot.ADGrind2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s grind: the clone, its zero nonce, the search's head

The clone at 720 (the lanes copied, the held challenge's word, the count: `fs_clone`), `(0, 0)` absorbed into it with
tag four (`step168`), the search's registers (`step183`): the head `L187` of the batches' loop.
-/

namespace X86.Pilot.ADGrind

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem fa_off (m : MachineData) (o x : Nat) : fa m o + BitVec.ofNat 64 x = fa m (o + x) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A copy of a transcript**: the lanes, the count, a zero held challenge's word. -/
theorem fs_clone {m : MachineData} {d : DataMem} {f : Fs} {o o' : Nat} (hf : FsAtO m d o f)
    (hM : Mapped d (fa m o) 8) (hM' : Mapped d (fa m o') 8) (h0 : word d (fa m o') = 0)
    (hl : ∀ j < 25, word d (fa m (o' + 24 + 8 * j)) = word d (fa m (o + 24 + 8 * j)))
    (hp : word d (fa m (o' + 224)) = word d (fa m (o + 224))) : FsAtO m d o' f := by
  obtain ⟨h1, h2⟩ := hf
  have hg : f.ground = none := by
    rw [← h1]
    show (if ((d.get? (fa m o)).getD 0).toNat % 2 = 1 then _ else none) = none
    exact ite_eq_right (by have := SpongeModel.byte_even_of_word hM h2; omega)
  refine ⟨(fsOf_mk (S := f.state) (n := f.pend) (fun j hj => ?_) (SpongeModel.byte_even_of_word hM' h0) ?_).trans
    (Fs.ext rfl hg.symm rfl), h0⟩
  · have e := ADAbsorb.lane_lanesAt d (fa m o + BitVec.ofNat 64 24) hj
    rw [fa_off, ← Nat.add_assoc, hl j hj, show fa m (o + 24 + 8 * j) =
      fa m o + BitVec.ofNat 64 24 + BitVec.ofNat 64 (8 * j) by rw [fa_off, fa_off], ← e, ← h1]
    rfl
  · rw [fa_off, hp, show fa m (o + 224) = fa m o + BitVec.ofNat 64 224 from (fa_off m o 224).symm, ← h1]
    rfl

/-- The nonce's lane as the binary computes it, `4 n - 4`. -/
theorem lane_eval {p : BitVec 64} (h1 : 1 ≤ p.toNat) (h5 : p.toNat ≤ 5) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 p (BitVec.ofNat 64 4)) (BitVec.ofNat 64 18446744073709551612) =
      BitVec.ofNat 64 (4 * p.toNat - 4) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  generalize p.toNat = x at h1 h5
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl <;> decide

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The grind's base: the transcript with `(0, 0)` absorbed, tag four. -/
def fB (m : MachineData) : Fs := ADModel.fsAbsorb (f1 (inOf m)) 0 0 4

/-- The nonce's lane. -/
def lnB (m : MachineData) : Nat := 4 * (fB m).pend.toNat - 4

omit [AllocModel] in
theorem f1_pend (m : MachineData) : (f1 (inOf m)).pend.toNat ≤ 4 := pend_ok m (cells (inOf m))

omit [AllocModel] in
theorem fB_pend (m : MachineData) : 1 ≤ (fB m).pend.toNat ∧ (fB m).pend.toNat ≤ 5 := by
  unfold fB
  rw [pend_fsA (f1_pend m)]
  have := f1_pend m
  split <;> omega

/-- After `absorb` on the clone (183). -/
structure A183 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 183)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  cl : FsAtO m st.data.dmem 720 (fB m)
  rbx : st.data.regs.get64 .rbx = fa m 512
  r12 : st.data.regs.get64 .r12 = fa m 720
  r13 : st.data.regs.get64 .r13 = fa m 744
  r14 : st.data.regs.get64 .r14 = 0

/-- **The clone completed, `(0, 0)` absorbed into it** (168 to 183). -/
theorem step168 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : A168 k K m st) : Eventually stepX (A183 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 183)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 520 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S168 st.data := by match_with using [S168] [hrsp, hr13, hrbx] []
  ok_split w168_ok with k168 hax hbx hcx hdx hsi hdi hsp h12 h13 h14 r0 w744 w736 w728 w952 hww hrg
  walk_open hp w168 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 728, 752), (0, 952, 960)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 720 := (reg_of hm1 hdi).trans ((eval_ptr rfl 728).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = 0 := reg_of hm1 hsi
  have hdx1 : reg st1.data .rdx = 0 := reg_of hm1 hdx
  have hcx1 : reg st1.data .rcx = 4 := reg_of hm1 hcx
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w168.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho
  have hk : ∀ o, (o + 16 ≤ 728 ∨ 744 ≤ o ∧ o + 16 ≤ 952) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho => by
    rw [← r0_add]
    exact lim_word hf1 (by omega) (by omega) (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega)
  have hl0 : ∀ o, o + 8 ≤ 1032 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hR.1 ho
  have hfs1 : FsAt m st1.data.dmem (f1 (inOf m)) :=
    fsAt_keep hA.fs hf1 fun i hi ⟨p, hp, a, b⟩ => by
      rw [fs_nat hpre hi] at a b
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (dsimp only at a b; omega)
  have hM : ∀ o, o + 8 ≤ 1000 → Mapped st1.data.dmem (fa m o) 8 := fun o ho => by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := o) (n := 8) ho
    exact (win_part hpre hE1.win a1 a2).1
  have hcl1 : FsAtO m st1.data.dmem 720 (f1 (inOf m)) := by
    refine fs_clone hfs1 (hM 488 (by decide)) (hM 720 (by decide)) ?_ (fun j hj => ?_) ?_
    · rw [← r0_add, hw1 _ (by decide), w728, hl0 _ (by decide), r0_add]; exact hA.fs.2
    · rw [show 720 + 24 + 8 * j = 744 + 8 * j by omega, show 488 + 24 + 8 * j = 512 + 8 * j by omega,
        hk _ (by omega), hk _ (by omega), ← fa_off, ← fa_off]
      exact hA.cp (8 * j) (by omega)
    · rw [show 720 + 224 = 944 from rfl, show 488 + 224 = 712 from rfl, ← r0_add, hw1 _ (by decide), w952,
        hl0 _ (by decide), r0_add, hk 712 (by decide)]
  have hP := ab_preO hpre hE1 hsp1 (o := 720) (by decide) hdi1 hcl1 (f1_pend m)
  refine call_leaf hpc1 hc.ab hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have hcl2 := ab_fsO hpre hsp1 (o := 720) (by decide) hdi1 hP hq hcl1
  rw [hsi1, hdx1, hcx1] at hcl2
  obtain ⟨-, -, hf2, hsv2⟩ := hq
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hY : ∀ q, (InRange (FsAbsorb.selfOf st1.data + BitVec.ofNat 64 24) 208 q ∨
      InRange (FsAbsorb.F st1.data) 336 q) →
      ((R0 m).toNat + 752 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 960) ∨
        ((R0 m).toNat - 336 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => ab_frO hpre hsp1 (by decide) hdi1 h
  refine ⟨gb_call hpre hA.toGB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2', hpc2,
    fsAt_keep hfs1 hf2 fun i hi hx => ?_, hcl2, ?_, ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact lim_off hpre h (by decide)
    · rcases hY q h with h | h <;> exact off_nat hpre (by omega) (by omega) (by omega)
  · have := hY _ hx
    rw [fs_nat hpre hi] at this
    omega
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 520).trans (r0_fa m rfl)
  · rw [hsv2.1 .r12 rfl, reg_of hm1 h12]; exact (eval_ptr rfl 728).trans (r0_fa m rfl)
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
  · rw [hsv2.1 .r14 rfl, reg_of hm1 h14]; rfl

/-- **The batches' loop** (187) at batch `b`, below the nonce `n`'s. -/
structure L187 (k K : Nat) (m : MachineData) (n b : Nat) (st : MachineState) : Prop extends GB K m st where
  pc : st.pc = Host.addrOf (k + 187)
  fs : FsAt m st.data.dmem (f1 (inOf m))
  cl : FsAtO m st.data.dmem 720 (fB m)
  le : b ≤ n / 64
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (lnB m)
  r13 : st.data.regs.get64 .r13 = fa m 744
  r15 : st.data.regs.get64 .r15 = BitVec.allOnes 64
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (64 * b)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (64 * b)

/-- **The search's registers** (183 to 187). -/
theorem step183 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : A183 k K m st) : Eventually stepX (L187 k K m n 0) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 187)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 728 := hA.r12.trans (r0_fa m rfl).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 752 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 520 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S183 st.data := by match_with using [S183] [hrsp, hr12, hr13, hrbx] []
  ok_split w183_ok with k183 hax hbx hsp h12 h13 h15 hmem hrg
  walk_open hp w183 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem
  have hpn : word st.data.dmem (R0 m + BitVec.ofNat 64 952) = (fB m).pend := by
    rw [show R0 m + BitVec.ofNat 64 952 = fa m 720 + BitVec.ofNat 64 224 by rw [fa_off, r0_add]]
    rw [← hA.cl.1]
    rfl
  refine .done _ ⟨gb_keep hpre hA.toGB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hm1.df ((reg_of hm1 hsp).trans ((eval_ptr rfl 8).trans (r0_8 m))), hpc1,
    by rw [hd]; exact hA.fs, by rw [hd]; exact hA.cl, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reg_of hm1 h12]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 0 952 8) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709551612) = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), hpn]
    exact lane_eval (fB_pend m).1 (fB_pend m).2
  · rw [reg_of hm1 h13]; exact (eval_ptr rfl 752).trans (r0_fa m rfl)
  · rw [reg_of hm1 h15]; exact (by decide : BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64)
  · rw [reg_of hm1 hbx]; rfl
  · rw [reg_all hm1 k183 (by simp)]
    show st.data.regs.get64 .r14 = _
    rw [hA.r14]; rfl

end

end

end X86.Pilot.ADGrind
