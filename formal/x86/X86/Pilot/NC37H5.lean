module

public import X86.Pilot.NC37H4

/-!
# `induce_basis`' tables task: the products loop's turn, and `free` of the second tensor

`w209b` back from `try_map`: `high[j]` stored; the next turn while `t` has elements left, else (the second tensor's
capacity nonzero) `free` of its block (`fromC209`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem tbH_le {m : MachineData} {i cL : Nat} {pL : BitVec 64} {c2 : Nat} {p2 pH : BitVec 64} :
    ∀ q ∈ tbH m i cL pL c2 p2 pH, 8 ≤ q.1 ∧ q.1 + 8 ≤ 384 := by
  intro q hq'
  simp only [tbH, tb167, vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with (((rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- **`free` of the second tensor**, `high` done. -/
theorem freeTen {k : Nat} (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData}
    (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {c2 : Nat} {p2 pH : BitVec 64} {env : Env}
    {st1 : MachineState} (hpc1 : Stop.Ok env k st1 (.call "free" 228)) (hsi : sOf m ≤ i) (hie : i < eOf m)
    (hbs1 : Bs m i st1.data) (hfb1 : FB m i (bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)]) st1.data.dmem)
    (htw1 : WordsAt st1.data.dmem (B m) (tbH m i cL pL c2 p2 pH)) (hlh1 : LH m i cL pL c2 p2 st1.data.dmem)
    (hpw1 : ∀ j < nH m, ∀ h < 2, word st1.data.dmem (pH + BitVec.ofNat 64 (16 * j + 8 * h)) = hiW m i j h)
    (hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8) (hdi1 : reg st1.data .rdi = p2)
    (h12 : reg st1.data .r12 = B m + BitVec.ofNat 64 288) (h15 : reg st1.data .r15 = BitVec.ofNat 64 (nH m))
    (hbp : reg st1.data .rbp = p) : Eventually (stepX) (A228 k m i p cL pL c2 p2 pH) st1 := by
  have hle2 := hlh1.le2
  have hn1 := nH_pos m
  have m2 : (p2, c2 * 8) ∈ bl3 m p cL pL c2 p2 ++ [(pH, nH m * 16)] := by simp [bl3]
  have hcf1 := hbs1.cf
  have hkm1 := hcf1.kept
  have hdf1 : st1.data.df = false := hcf1.df.trans hpre.stk.df
  have hB2 := hfb1.blk _ m2
  have hp2 : 0 < c2 * 8 := by omega
  have hP := preFree hpre hkm1 hsp1 hdf1 hB2 hp2 hdi1
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (c2 * 8) := by rw [hdi1]; exact hB2.lv
  have hne : reg st1.data .rdi ≠ 0 := by rw [hdi1]; exact hB2.ne
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun a => InRange (reg st1.data .rdi) (c2 * 8) a ∨
    InRange base size a ∨ InRange (Alloc.win st1.data) stack a) (Rf := InRange (reg st1.data .rdi) (c2 * 8))
    (fun d' hq' => ⟨(hq'.2 _ hlv hne).2.2.2.1, (hq'.2 _ hlv hne).2.2.2.2⟩) (fun q hq' j' hj hx => ?_)
    fun st2 hpc2 hsp2 hq2 hcfo hcs2 => .done _ ?_
  · have hpl := ws_le q hq'
    obtain ⟨h1, -, -⟩ := frame_byte hpre hkm1 (o := q.1) (j := j') (by omega)
    rcases hx with h | h | h
    · rw [hdi1] at h
      rw [blk_none hB2 h] at h1
      exact absurd h1 (by decide)
    · exact fr_notCall hpre hkm1 (o := q.1) (by omega) hpl.2 hj (.inr (.inl h))
    · exact fr_notCall hpre hkm1 (o := q.1) (by omega) hpl.2 hj (.inr (.inr (freeW hpre hsp1 h)))
  obtain ⟨-, -, hlq, hfr2, hsav⟩ := hq2.2 _ hlv hne
  rw [hdi1] at hlq hfr2 hsav hcfo
  have hpw : List.Pairwise (fun x y : BitVec 64 × Nat => Apart x.1 x.2 y.1 y.2)
      [(p, 8 * (mu m + 1)), (pL, cL * 8), (p2, c2 * 8), (pH, nH m * 16)] := hfb1.pw
  obtain ⟨ha, hpw2⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hb, hpw3⟩ := List.pairwise_cons.mp hpw2
  obtain ⟨hc, -⟩ := List.pairwise_cons.mp hpw3
  obtain ⟨hbs2, hfb2, htw2, hbw2⟩ := after_free hpre hbs1 hie hfb1 m2
    (hfr2.mono fun a h => h.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h =>
      .inr (.inr (freeW hpre hsp1 h))) hcfo hsav.2.1 hlq
    (bl' := [(p, 8 * (mu m + 1)), (pL, cL * 8), (pH, nH m * 16)])
    (by
      simp only [bl3, List.cons_append, List.nil_append]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons_cons _ .slnil))))
    (fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact ha _ (by simp)
      · exact hb _ (by simp)
      · exact Or.symm (hc _ (by simp))) htw1 tbH_le
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hcs2
  refine ⟨hpc2, ⟨hsi, hie, hbs2, by rw [hsp2, hsp1, BitVec.add_assoc]; rfl, (hcs .r12 rfl).trans h12, hfb2, htw2⟩,
    (hcs .r15 rfl).trans h15, (hcs .rbp rfl).trans hbp, hlh1.c63, hlh1.le, ?_, fun j' hj' h hh => ?_⟩
  · rw [vals_of (hbw2 (pL, cL * 8) (by simp)) (by have := hlh1.le; dsimp only; omega)]
    exact hlh1.lv
  · rw [hbw2 (pH, nH m * 16) (by simp) _ (by dsimp only; omega)]
    exact hpw1 j' hj' h hh


/-- **The products loop's turn** from `try_map`'s return: the next head, or `high` done and the second tensor
freed. -/
theorem fromC209 {k : Nat} (hp : Placed code k)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData} (hpre : Pre m) {i : Nat}
    {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {c2 : Nat} {p2 pH : BitVec 64} {j : Nat} (st : MachineState)
    (hC : C209 k m i p cL pL c2 p2 pH j st) :
    Eventually (stepX) (fun s => L180 k m i p cL pL c2 p2 pH (j + 1) s ∨ A228 k m i p cL pL c2 p2 pH s) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hq := hC.q
  have hk := hq.bs.cf.kept
  have hie := hq.ie
  have hjn := hC.jn
  have hle2 := hC.lh.le2
  have hc63 := hC.lh.c63'
  have hn1 := nH_pos m
  obtain ⟨hwf, hm, hap1⟩ := e209 hpre hC (Host.addrOf (k + 228)).toBitVec
  obtain ⟨hFm, -⟩ := frame_ok hpre hk
  have hld : ∀ o, o + 8 ≤ 384 → (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).load 0 o 8 =
      word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hFm ho
  have l200 : (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).load 0 200 8 =
      p2 + BitVec.ofNat 64 (8 * nH m) :=
    (hld 200 (by decide)).trans (hq.tw (200, p2 + BitVec.ofNat 64 (8 * nH m)) (by simp [tbH]))
  have l144 : (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).load 0 144 8 = BitVec.ofNat 64 c2 :=
    (hld 144 (by decide)).trans (hq.tw (144, BitVec.ofNat 64 c2) (by simp [tbH, tb167]))
  have l128 : (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).load 0 128 8 = p2 :=
    (hld 128 (by decide)).trans (hq.tw (128, p2) (by simp [tbH, tb167]))
  have hend : (SBool.cmp .eq .W64 (.reg .r13) (.load 0 200 8)).eval
      (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec) = decide (j + 1 = nH m) := by
    rw [ev_cmp, ev_reg, ev_load, show (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).regs .r13 =
      p2 + BitVec.ofNat 64 (8 * (j + 1)) from hC.r13, l200, eqN]
    refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => by rw [h]⟩
    have h3 := congrArg BitVec.toNat ((BitVec.add_right_inj p2).mp (BitVec.eq_of_toNat_eq h))
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hjn, hle2, hc63]),
      Nat.mod_eq_of_lt (by omega_only [hle2, hc63])] at h3
    omega_only [h3]
  refine walk_then hp w209b hwf ?_ hC.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w209b_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have c := hl.2.1.1
    dsimp only at c
    rw [ev_not, hend] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    have hm1 : Match (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec) w209b.S0 st1.data := hl.1
    obtain ⟨hbs1, hfb1, htw1, hlh1, hpw1⟩ := s209 hpre hC hwf hap1 hm1 w209b_ww o8 o5 o6
    refine .done _ (.inl ⟨hl.2.2, ⟨hq.si, hie, hbs1, (hm1.regs .rsp _ o2).trans (eval_ptr rfl 16),
      (hm1.regs .r12 _ o3).trans (eval_ptr rfl 288), hfb1, htw1⟩, by omega_only [c, hjn],
      (hm1.regs .rbx (.reg .rbx) (keeps_reg o1 (by simp))).trans hC.rbx,
      (hm1.regs .r13 (.reg .r13) (keeps_reg o1 (by simp))).trans hC.r13,
      (hm1.regs .r14 (.reg .r14) (keeps_reg o1 (by simp))).trans hC.r14, ?_,
      (hm1.regs .rbp (.reg .rbp) (keeps_reg o1 (by simp))).trans hC.rbp, hlh1, hpw1⟩)
    refine (hm1.regs .r15 _ o4).trans ?_
    rw [ev_bin, ev_reg, ev_lit, show (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).regs .r15 =
      BitVec.ofNat 64 j from hC.r15, addN]
  · exfalso
    have c := hl.2.1.1
    dsimp only at c
    rw [ev_cmp, ev_load, ev_lit, l144, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show c2 < 2 ^ 64 by omega_only [hc63])] at c
    simp only [decide_eq_true_eq] at c
    omega_only [c, hle2, hn1]
  have c := hl.2.1.2.1
  dsimp only at c
  rw [ev_not, hend] at c
  simp only [Bool.not_eq_false', decide_eq_true_eq] at c
  have hm1 : Match (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec) w209b.S2 st1.data := hl.1
  have hpc1 := hl.2.2
  obtain ⟨hbs1, hfb1, htw1, hlh1, hpw1⟩ := s209 hpre hC hwf hap1 hm1 o17 o18 o15 o16
  refine (freeTen hfree hpre hpc1 hq.si hie hbs1 hfb1 htw1 hlh1 (fun j' hj' => hpw1 j' (by omega))
    ((hm1.regs .rsp _ o11).trans (eval_ptr rfl 8)) ((hm1.regs .rdi _ o10).trans l128)
    ((hm1.regs .r12 _ o12).trans (eval_ptr rfl 288))
    ((hm1.regs .r15 _ o13).trans (by
      rw [ev_bin, ev_reg, ev_lit, show (E209 m st.data pH j (Host.addrOf (k + 228)).toBitVec).regs .r15 =
        BitVec.ofNat 64 j from hC.r15, addN, c]))
    ((hm1.regs .rbp (.reg .rbp) (keeps_reg o9 (by simp))).trans hC.rbp)).mono fun _ h => .inr h

end

end

end X86.Pilot.NC37Model
