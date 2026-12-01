module

public import X86.Pilot.GFrStates
public meta import X86.Code.F.Grind_from_836b3d50
public meta import X86.Sym

/-!
# `grind_from`: the captures and the branch on ten bits

`w42`: the lane `4 n - 4`, the captures `&base`, `&lane`, `&from`, `&bits`; below ten bits the batch loop's head at
`from / 64` (`LHead`), else the first window's `fold_reduce` (`HF0`). `fix42`: what every later point keeps.
-/

namespace X86.Pilot.GFr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Model.Keccak X86.Pilot.ProverTr
  X86.Pilot.GrindN X86.Pilot.GFrWalks X86.Code.F.Grind_from_836b3d50
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.AddScalar (selfOf keep_of)

@[expose] public section

theorem mask_tab : ∀ b : Fin 64, UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
    (BitVec.ofNat 64 b.val)) = (1 : BitVec 64) <<< b.val - 1 := by
  decide +kernel

theorem ult10_tab : ∀ b : Fin 64,
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 b.val) (BitVec.ofNat 64 10) = decide (b.val < 10) := by
  decide +kernel

theorem shr6 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 6) = BitVec.ofNat 64 (x.toNat / 64) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, h6, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt (by omega), BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

section
variable [AllocModel] [XHostV]

/-- **What every later point keeps**, after a walk from `A42` writing the captures and the lane. -/
theorem fix42 {K D k : Nat} {m : MachineData} (h : Pre K D m) {st : MachineState} (hA : A42 K k m st)
    {r : BitVec 64} {S : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(G m, 632)] (fun _ => 0) r) S st1.data)
    (hwf : (Env.ofMachine st.data [(G m, 632)] (fun _ => 0) r).WF) (hrg : S.regions = [632])
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl1 : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 632)) = true)
    (hl2 : lim.all (fun p => decide (p.2.1 ≤ p.2.2) && decide (p.2.2 ≤ 168) &&
      (decide (p.2.2 ≤ 36) || decide (37 ≤ p.2.1)) && (decide (p.2.2 ≤ 104) || decide (120 ≤ p.2.1))) = true)
    (l40 : loadSym S.mem 0 40 8 = .ptr 0 376) (l48 : loadSym S.mem 0 48 8 = .ptr 0 136)
    (l56 : loadSym S.mem 0 56 8 = .ptr 0 112) (l64 : loadSym S.mem 0 64 8 = .ptr 0 36)
    (l136 : loadSym S.mem 0 136 8 = laneS) : Fix K m st1.data := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hk0 := hA.fx.kept
  have hf1 := X86.Match.sameOutside_lim hm1 hwf hww (r := 0) (b := G m) (sz := 632) rfl fN hl1
  have hp : ∀ p ∈ lim, p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 168 ∧ (p.2.2 ≤ 36 ∨ 37 ≤ p.2.1) ∧
      (p.2.2 ≤ 104 ∨ 120 ≤ p.2.1) :=
    fun p hpl => by
      have := List.all_eq_true.mp hl2 p hpl
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hin : ∀ q, (∃ p ∈ lim, InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) →
      ∃ p ∈ lim, (G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (G m).toNat + p.2.2 := fun q ⟨p, hpl, hr⟩ => by
    obtain ⟨a1, a2, -, -⟩ := hp p hpl
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hr
    exact ⟨p, hpl, by omega, by omega⟩
  have hkeep : ∀ o n, (o = 36 ∧ n = 1) ∨ (104 ≤ o ∧ o + n ≤ 120) ∨ (168 ≤ o ∧ o + n ≤ 632) →
      ∀ i < n, ¬(∃ p ∈ lim, InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1)
        (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := fun o n h1 i hi hr => by
    rw [← add_ofNat_add] at hr
    obtain ⟨p, hpl, c1, c2⟩ := hin _ hr
    obtain ⟨a1, a2, a3, a4⟩ := hp p hpl
    rw [toNat_add_ofNat _ _ (by omega)] at c1 c2
    omega
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) r
  have hW8 : ∀ o, o + 8 ≤ 632 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
  have hn := tA_n h.gf.n4
  have hlane : laneS.eval E = BitVec.ofNat 64 (laneN (tIn m)) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 0 368 8) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709551612) = _
    rw [load_eq (r := 0) rfl (fM.of_kept hk0) (by omega), show 368 = 144 + 224 from rfl, add_ofNat_add, hA.tAt.2]
    exact lane_tab ⟨(tA (tIn m)).n, by omega⟩ hn.1
  have hkw : ∀ o, (104 ≤ o ∧ o + 8 ≤ 120) ∨ (168 ≤ o ∧ o + 8 ≤ 632) →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => hf1.word (hkeep o 8 (by omega))
  have hws : WordsAt st1.data.dmem (G m) (wsF m) := by
    intro p hp
    have hE : ∀ q ∈ wsE m, word st1.data.dmem (G m + BitVec.ofNat 64 q.1) = q.2 := fun q hq => by
      have ho : (104 ≤ q.1 ∧ q.1 + 8 ≤ 120) ∨ (576 ≤ q.1 ∧ q.1 + 8 ≤ 632) := by
        simp only [wsE, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact (hkw q.1 (by omega)).trans (hA.fx.ws q hq)
    simp only [wsF, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW8 40 (by omega)).trans (by rw [l40]; exact eval_ptr rfl 376)
    · exact (hW8 48 (by omega)).trans (by rw [l48]; exact eval_ptr rfl 136)
    · exact (hW8 56 (by omega)).trans (by rw [l56]; exact eval_ptr rfl 112)
    · exact (hW8 64 (by omega)).trans (by rw [l64]; exact eval_ptr rfl 36)
    · exact hE _ (by simp [wsE])
    · exact hE _ (by simp [wsE])
    · exact (hW8 136 (by omega)).trans (by rw [l136]; exact hlane)
    all_goals exact hE _ (by simp [wsE])
  have hlan : ∀ p : BitVec 64, ∀ o, 168 ≤ o → o + 200 ≤ 632 → p = G m + BitVec.ofNat 64 o →
      lanesAt st1.data.dmem p = lanesAt st.data.dmem p := fun p o h1 h2 hp => by
    subst hp
    exact lanesAt_congr fun j hj => by rw [← add_ofNat_add]; exact hkw _ (by omega)
  refine ⟨hws, ?_, ?_, ?_, ?_, ?_, hk0.trans (hm1.kept hwf), hm1.df.trans hA.fx.df⟩
  · rw [hf1.wordN (hkeep 36 1 (by omega))]
    exact hA.fx.bt
  · rw [hlan _ 168 (by omega) (by omega) rfl]
    unfold L stT lanesAt
    refine congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec ?_)
    rw [← add_ofNat_add, show 168 + 8 * j.val = 144 + (24 + 8 * j.val) by omega, add_ofNat_add]
    exact hA.tAt.1 j.val j.isLt
  · rw [hlan _ 376 (by omega) (by omega) rfl]
    exact hA.cpy
  · refine (hA.fx.fr.trans hf1).mono fun q hq => ?_
    rcases hq with hq | hq
    · exact .inl hq
    · obtain ⟨p, hpl, c1, c2⟩ := hin _ hq
      obtain ⟨a1, a2, -, -⟩ := hp p hpl
      exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · intro q
    refine live_eq (hA.fx.fr.trans hf1) (fun i hi hr => ?_) q
    have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    rcases hr with hr | hr
    · rw [inRange_iff (by omega), hb] at hr
      omega
    · obtain ⟨p, hpl, c1, c2⟩ := hin _ hr
      obtain ⟨a1, a2, -, -⟩ := hp p hpl
      rw [hb] at c1 c2
      omega

/-- **The captures and the branch**: the batch loop's head at `from / 64`, or the first window's `fold_reduce`. -/
theorem setup4 {K D k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre K D m) {n0 : Nat}
    (hl : IsNonce (tIn m) (bitsOf m) (frmOf m) n0) {st : MachineState} (hA : A42 K k m st) :
    Eventually stepX (fun st' => LHead K k m n0 (frmOf m / 64) st' ∨ HF0 K k m st') st := by
  obtain ⟨hG, hW, h0, k6, ww, sN, sW, wG, sG, b0⟩ := geo h
  obtain ⟨fM, fN⟩ := frm_ok h
  have hb64 := bits64 h
  have hk0 := hA.fx.kept
  let E := Env.ofMachine st.data [(G m, 632)] (fun _ => 0) (Host.addrOf (k + 133)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM.of_kept hk0, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S42 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.r12.trans (eval_ptr rfl 168).symm, hA.r14.trans (eval_ptr rfl 144).symm,
      hA.rsp.trans (eval_ptr rfl 8).symm, hA.rbp.trans (eval_ptr rfl 376).symm, trivial⟩ trivial trivial trivial
  have hr13 : E.regs .r13 = BitVec.ofNat 64 (bitsOf m) := hA.r13
  have hu : ∀ c : Bool, (SBool.cmp .ult .W32 (.reg .r13) (.lit 10)).not.eval E = c →
      decide (bitsOf m < 10) = !c := fun c hc => by
    have : CmpOp.apply .ult .W32 (E.regs .r13) (BitVec.ofNat 64 10) = !c := by
      rw [← hc]; simp [SBool.eval, Sym.eval]
    rw [hr13, ult10_tab ⟨bitsOf m, hb64⟩] at this
    exact this
  refine walk_then hp w42 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm1, hc, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have c2 := hu true hc.2.1
    simp only [Bool.not_true, decide_eq_false_iff_not] at c2
    have hw := win_tab ⟨bitsOf m, hb64⟩ (by show 10 ≤ bitsOf m; omega)
    simp only at hw
    have c1 : CmpOp.apply .eq .W64 (winF (E.regs .r13)) (BitVec.ofNat 64 0) = true := hc.1
    rw [hr13, hw.1] at c1
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at c1
    have := congrArg BitVec.toNat c1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hw.2.2.2.2; omega)] at this
    have := hw.2.2.2.1
    omega
  · have c2 := hu true hc.2.1
    simp only [Bool.not_true, decide_eq_false_iff_not] at c2
    have hw := win_tab ⟨bitsOf m, hb64⟩ (by show 10 ≤ bitsOf m; omega)
    simp only at hw
    ok_split w42_1 with hk hax hbx hcx hsi hbp hsp l0 l128 l120 l16 l64 l56 l48 l40 l136 hww hrg hdi h12 h13 h14
    have hW8 : ∀ o, o + 8 ≤ 632 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w42.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
    have hrbx : (E.regs .rbx).toNat / 64 = frmOf m / 64 := by
      show (reg st.data .rbx).toNat / 64 = _; rw [hA.rbx]; rfl
    have hsh : (Sym.bin .shr .W64 (.reg .rbx) (.lit 6)).eval E = BitVec.ofNat 64 (frmOf m / 64) := by
      show BinOp.apply .shr .W64 (E.regs .rbx) (BitVec.ofNat 64 6) = _
      rw [shr6, hrbx]
    refine .done _ (.inr ⟨hpc1.1, hpc1.2, by omega, (reg_of hm1 hsp).trans (ptr0 rfl),
      (reg_of hm1 hdi).trans (show winF (E.regs .r13) = _ by rw [hr13]; exact hw.1),
      (reg_of hm1 hsi).trans (eval_ptr rfl 120), (reg_of hm1 hbx).trans hsh,
      (reg_of hm1 h12).trans (show winF (E.regs .r13) = _ by rw [hr13]; exact hw.1),
      (reg_of hm1 h13).trans (show flagF (E.regs .r13) = _ by rw [hr13]; exact hw.2.1),
      (reg_of hm1 h14).trans (show qF (E.regs .r13) = _ by rw [hr13]; exact hw.2.2.1),
      (keep_of hm1 hk (by simp)).trans hA.r15, (reg_of hm1 hbp).trans (eval_ptr rfl 376),
      (hW8 16 (by omega)).trans (by rw [l16]; exact hsh),
      (hW8 120 (by omega)).trans (by rw [l120]; exact eval_ptr rfl 40),
      (hW8 128 (by omega)).trans (by rw [l128]; exact eval_ptr rfl 16),
      fix42 h hA hm1 hwf hrg hww (by decide) (by decide) l40 l48 l56 l64 l136⟩)
  · have c2 := hu false hc.1
    simp only [Bool.not_false, decide_eq_true_eq] at c2
    ok_split w42_2 with hk hax hbp hsp h12 h13 h14 h15 l24 l64 l56 l48 l40 l136 hww hrg
    have hW8 : ∀ o, o + 8 ≤ 632 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w42.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 632) (by rw [hrg]; rfl) rfl ho
    have hf0 := hl.1
    refine .done _ (.inl ⟨hpc1, Nat.le_refl _, Nat.div_le_div_right hf0, (reg_of hm1 hsp).trans (eval_ptr rfl 8),
      (reg_of hm1 h15).trans ?_, keep_of hm1 hk (by simp) |>.trans hA.rbx,
      (reg_of hm1 h14).trans ?_, (reg_of hm1 h13).trans ?_, (reg_of hm1 h12).trans
        (show BitVec.ofNat 64 18446744073709551615 = BitVec.allOnes 64 by decide),
      (reg_of hm1 hbp).trans (eval_ptr rfl 376), (hW8 24 (by omega)).trans (by rw [l24]; exact hA.r15),
      fix42 h hA hm1 hwf hrg hww (by decide) (by decide) l40 l48 l56 l64 l136⟩)
    · show BinOp.apply .and .W64 (E.regs .rbx) (BitVec.ofNat 64 18446744073709551552) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [and64]
      show BitVec.ofNat 64 (64 * ((reg st.data .rbx).toNat / 64)) = _
      rw [hA.rbx]
      rfl
    · have hn := tA_n h.gf.n4
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 0 368 8) (BitVec.ofNat 64 4))
        (BitVec.ofNat 64 18446744073709551612) = _
      rw [load_eq (r := 0) rfl (fM.of_kept hk0) (by omega), show 368 = 144 + 224 from rfl, add_ofNat_add, hA.tAt.2]
      exact lane_tab ⟨(tA (tIn m)).n, by omega⟩ hn.1
    · show UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (E.regs .r13)) = _
      rw [hr13]
      exact mask_tab ⟨bitsOf m, hb64⟩

end

end

end X86.Pilot.GFr
