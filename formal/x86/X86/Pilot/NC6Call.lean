module

public import X86.Pilot.NC6CallKit

/-!
# `New_call_6`: pair `i`'s `pair_values`

`w77` from pair `i`'s head: the view's bound (`i < count`, the pair's chunk), `eq`'s bound (`eq[i]`, a trap the
precondition excludes), the accumulator moved to callee-saved registers and the frame, `eq[i]` on the stack, then
`pair_values` (`callStep`), its contract from `Pre.pv`, to directive 118.
-/

namespace X86.Pilot.NC6Model

open X86.Sym X86.Cfg X86.Code.F.New_call_2f8a699f X86.Pilot.NC6Walks

@[expose] public section

theorem apart_elem {a e : BitVec 64} {n N i : Nat} (h : Apart a n e (16 * N)) (he : NoWrap e (16 * N)) (hi : i < N) :
    Apart a n (e + BitVec.ofNat 64 (16 * i)) 16 := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHostV] {P : PV}

theorem ro_frame {m : MachineData} (hpre : Pre P m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) :
    Apart (B m) 312 a n := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have h := hr.k
  unfold Apart at h ⊢
  omega

/-- **Pair `i`**: from its head through the bounds and `pair_values` to directive 118. -/
theorem callStep {k : Nat} (hp : Placed code k)
    (hpv : Spec (Labels.label pvL) PairValuesModel.Pre PairValuesModel.Post) {m : MachineData} (hpre : Pre P m)
    {b i : Nat} (st : MachineState) (hI : I77 k P m b i st) : Eventually (stepX) (A118 k P m b i) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hB := hI.bs
  have hk := hB.cf.kept
  have hbe : b ≤ eOf m := Nat.le_of_lt hI.lt
  have hiE : i < lo m (eOf m) := Nat.lt_of_lt_of_le hI.i2 (lo_mono m hI.lt)
  have hiS : lo m (sOf m) ≤ i := Nat.le_trans (lo_mono m hI.ge) hI.i1
  have hiN : i < eqN m := Nat.lt_of_lt_of_le hiE hpre.hiE
  have hiC : i < cnt m := Nat.lt_of_lt_of_le hiE hpre.hiC
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have en := hpre.eC.nw
  unfold NoWrap at en
  have eA : (eqP m + BitVec.ofNat 64 (16 * i)).toNat = (eqP m).toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨em, enw⟩ := part_ok hpre.eC.map hpre.eC.nw hk (b := eqP m + BitVec.ofNat 64 (16 * i)) (n := 16)
    (by omega) (by omega)
  let E := Env.ofMachine st.data [(B m, 312), (fc m, 16), (vP m, 32), (cP m, 32),
    (eqP m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0) (Host.addrOf (k + 118)).toBitVec
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨fm, fn⟩, ⟨hpre.fC.map.of_kept hk, hpre.fC.nw⟩, ⟨hpre.vC.map.of_kept hk, hpre.vC.nw⟩,
      ⟨hpre.cC.map.of_kept hk, hpre.cC.nw⟩, ⟨em, enw⟩, trivial⟩ ?_
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_pair.mpr ?_)))
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ro_frame hpre hpre.fC
      · exact ro_frame hpre hpre.vC
      · exact ro_frame hpre hpre.cC
      · exact apart_elem (ro_frame hpre hpre.eC) hpre.eC.nw hiN
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hpre.fv
      · exact hpre.fk
      · exact apart_elem hpre.fe hpre.eC.nw hiN
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact hpre.vk
      · exact apart_elem hpre.ve hpre.eC.nw hiN
    · exact apart_elem hpre.ke hpre.eC.nw hiN
  have hro : ∀ {a : BitVec 64} {n : Nat}, Ro m a n → ∀ o, o + 8 ≤ n →
      word st.data.dmem (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
    fun hr o ho => hr.word hpre hB.fr ho
  have hl1 : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (fc m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl (hpre.fC.map.of_kept hk) ho).trans (hro hpre.fC o ho)
  have hl2 : ∀ o, o + 8 ≤ 32 → E.load 2 o 8 = vw m o := fun o ho =>
    (load_eq (r := 2) rfl (hpre.vC.map.of_kept hk) ho).trans (hro hpre.vC o ho)
  have hl3 : ∀ o, o + 8 ≤ 32 → E.load 3 o 8 = kw m o := fun o ho =>
    (load_eq (r := 3) rfl (hpre.cC.map.of_kept hk) ho).trans (hro hpre.cC o ho)
  have hm : Match E S77 st.data := by
    have h0 : Match E (init [312, 16, 32, 32, 16] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial
        trivial trivial
    refine (((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := fc m) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show (Sym.load 0 136 8).eval E = E.load 0 136 8 from rfl, load_eq (r := 0) rfl fm (by decide)]
      exact hB.cf.word_at (o := 136) (v := fc m) (by simp [ws])
    · rw [Env.base_eq (b := vP m) (n := 32) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, hl1 0 (by decide), BitVec.add_zero]
      rfl
    · rw [Env.base_eq (b := cP m) (n := 32) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show (Sym.load 1 8 8).eval E = E.load 1 8 8 from rfl, hl1 8 (by decide)]
      rfl
    · rw [Env.base_eq (b := eqP m + BitVec.ofNat 64 (16 * i)) (n := 16) rfl]
      show BinOp.apply .add .W64 (E.load 3 16 8) (st.data.regs.get64 .r13) = _
      rw [hl3 16 (by decide), hI.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, show BitVec.ofInt 64 (8 : Int) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      rfl
  have hcx : E.regs .rcx = BitVec.ofNat 64 i := hI.rcx
  have hil : i < 2 ^ 64 := by omega
  have hcnt : E.load 2 24 8 = BitVec.ofNat 64 (cnt m) := (hl2 24 (by decide)).trans (word_ofNat _ _)
  have heqn : E.load 3 24 8 = BitVec.ofNat 64 (eqN m) := (hl3 24 (by decide)).trans (word_ofNat _ _)
  have hcnt' : ((Sym.load 2 24 8).eval E).toNat = cnt m := by
    show (E.load 2 24 8).toNat = _; rw [hcnt]; exact lt64 (vw m 24).isLt
  have heqn' : ((Sym.load 3 24 8).eval E).toNat = eqN m := by
    show (E.load 3 24 8).toNat = _; rw [heqn]; exact lt64 (kw m 24).isLt
  have hcx' : ((Sym.reg .rcx).eval E).toNat = i := by show (E.regs .rcx).toNat = i; rw [hcx]; exact lt64 hil
  ok_split w77_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18
    b19 b20 b21 b22 b23 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 k3 ax3 bx3 dx3 si3 di3 bp3 sp3 r83 r123 r133 r143 r153
    ra3 m160 m168 m16 m8 m152 m176 ww3 rg3
  refine walk_then hp w77 hwf ?_ hI.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun _ ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  · exfalso
    have h := (nult hc.2.1).mp rfl
    rw [hcnt', hcx'] at h
    omega
  · exfalso
    have h := (nult hc.2.1).mp rfl
    rw [hcnt', hcx'] at h
    omega
  · exfalso
    have h := (nult hc.1).mp rfl
    rw [heqn', hcx'] at h
    omega
  -- the call
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hf1 := stackW hpre hm1 hwf ww3 rfl (by decide)
  have hfr1 : SameOutside m.dmem st1.data.dmem (XT m) := fr_keepK hB.fr hf1
  have hcf1 : CallFrame m (B m) (ws m) st1.data :=
    CallFrame.walk1 hB.cf hm1 hwf ww3 (r := 0) rfl (by simp [wordsAvoid, ws]) (by decide)
  have hsp1 : rspOf st1.data = B m := (hm1.regs .rsp _ sp3).trans (ptr0 rfl)
  have hW : ∀ o, o + 8 ≤ 312 → word st1.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w77.S3.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 312) (by rw [rg3]; rfl) rfl ho
  have hl4 : ∀ o, o + 8 ≤ 16 → E.load 4 o 8 = word m.dmem (eqP m + BitVec.ofNat 64 (16 * i + o)) := fun o ho => by
    rw [load_eq (r := 4) rfl em ho, ← add_ofNat_add]
    exact hpre.eC.word hpre hB.fr (by omega)
  have hw8 : wd m * i ≤ oLen m := Nat.le_of_lt (hpre.rw i hiE)
  have hsh : Shape m i st1.data := by
    refine ⟨hsp1, (hm1.regs .rdi _ di3).trans (eval_ptr rfl 184), (hm1.regs .rsi _ si3).trans (hl3 0 (by decide)),
      (hm1.regs .rdx _ dx3).trans (hl3 8 (by decide)), (reg_all hm1 k3 (q := .rcx) (by simp)).trans hcx,
      (hm1.regs .r8 _ r83).trans (r8_eval ((hl2 0 (by decide)).trans rfl)
        ((hl2 8 (by decide)).trans (word_ofNat _ _)) hcx),
      (hm1.regs .r9 _ (beq_iff_eq.mp w77_r9)).trans (r9_eval ((hl2 8 (by decide)).trans (word_ofNat _ _))
        ((hl2 16 (by decide)).trans (word_ofNat _ _)) hcx hw8), ?_, ?_, hm1.df.trans (hB.cf.df.trans hpre.df)⟩
    · rw [hW 8 (by decide), m8]
      exact (hl4 0 (by decide)).trans (by unfold eqw; rfl)
    · rw [hW 16 (by decide), m16]
      exact (hl4 8 (by decide)).trans (by unfold eqw; rfl)
  obtain ⟨hPre, hPost⟩ := hpre.pv i hiS hiE st1.data hsh hk1 hfr1
  have hX : ∀ p ∈ ws m, ∀ j < 8, ¬PairValuesModel.Wr st1.data (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj
    have ho : p.1 + 8 ≤ 184 ∨ 256 ≤ p.1 ∧ p.1 + 8 ≤ 312 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine notWr hpre hiS hiE hsh ?_ ?_ ?_ <;> rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] <;> omega
  refine CallFrame.step hcf1 hpc1 hpv hPre (X := PairValuesModel.Wr st1.data) (fun _ hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hval, hrows⟩ := hPost st2.data hq
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (PairValuesModel.Wr st1.data) := hq.2.2.1
  have hwp : ∀ o, o + 8 ≤ 312 → (o + 8 ≤ 184 ∨ 248 ≤ o) →
      word st2.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w77.S3.mem 0 o 8).eval E := fun o ho ho' =>
    (word_pv hpre hiS hiE hsh hf2 ho ho').trans (hW o ho)
  have hkp := List.all_eq_true.mp w77_keep
  have l0 : ∀ o, o + 8 ≤ 312 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fm ho
  refine ⟨hpc2, hI.ge, hI.lt, hI.i1, hI.i2, ⟨hcf2, done_pv hpre hbe hiE hsh (hB.done.keepK hpre hbe
      (Nat.le_of_lt hiE) hf1) hf2 hrows, fr_pv hpre hiS hiE hsh hfr1 hf2,
      rsp_back (o := 0) (by rw [hsp1, BitVec.add_zero]) hsp2⟩,
    (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ r123).trans hI.r13), ?_, ?_, ?_,
    (hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx3).trans hI.r10),
    (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ bp3).trans hI.r11),
    by rw [hwp 168 (by decide) (by decide), m168]; exact hI.r12,
    (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r133).trans hI.r14),
    by rw [hwp 176 (by decide) (by decide), m176]; exact hI.r8,
    by rw [hwp 160 (by decide) (by decide), m160]; exact hI.rdi,
    (hcs2 .r14 rfl).trans ((hm1.regs .r14 _ r143).trans hI.r15),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ r153).trans hI.rbx), hval⟩
  · rw [hwp 128 (by decide) (by decide), beq_iff_eq.mp (hkp (128, .load 0 128 8) (by simp)),
      show (Sym.load 0 128 8).eval E = E.load 0 128 8 from rfl, l0 128 (by decide)]
    exact hI.w128
  · rw [hwp 144 (by decide) (by decide), beq_iff_eq.mp (hkp (144, .load 0 144 8) (by simp)),
      show (Sym.load 0 144 8).eval E = E.load 0 144 8 from rfl, l0 144 (by decide)]
    exact hI.w144
  · rw [hwp 152 (by decide) (by decide), m152]
    show BinOp.apply .add .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
    rw [hcx, addN]

end

end

end X86.Pilot.NC6Model
