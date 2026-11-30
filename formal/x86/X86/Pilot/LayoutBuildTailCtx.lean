module

public import X86.Pilot.LayoutBuildTailCopy
public import X86.Pilot.LayoutBuildTailWin

/-!
# `cpu::layout::build`: `FillCtx` and the tables' loop entry (`CtxOk`)

`wT6` from 293: `FillCtx` at 656 (the trace, the execution, `g_powers`' slice, the program), the table order's bytes
(132, 152), its last two at 584, 6 at 144, table 0 at 160, the layout at 200, `nrows` at 32; then the tables' loop at
table 0 (`AtL`), no column written yet.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildTWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

/-- The words `wT6` writes. -/
def LC (m : MachineData) (G : BitVec 64) : List (Nat × BitVec 64) :=
  [(32, BitVec.ofNat 64 (nrows m)), (200, layP m), (584, 1284#64), (656, execP m + 56#64), (664, execP m), (672, G),
    (680, BitVec.ofNat 64 (gpn m)), (688, progP m), (144, 6#64), (160, BitVec.ofNat 64 0)]

theorem t32_byte {i : Nat} (hi : i < 4) :
    byteOf (UnOp.apply .trunc .W32 5514788471040#64) i = UInt8.ofNat i := by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals decide +kernel

theorem lit_byte {i : Nat} (hi : i < 2) : byteOf (BitVec.ofNat 64 1284) i = UInt8.ofNat (i + 4) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals decide +kernel

theorem findAll {S : SState} {o n : Nat} {v : Sym}
    (h : ((List.range n).all fun i => findWrite 0 (o + i) S.mem == some (v, i)) = true) :
    ∀ i < n, findWrite 0 (o + i) S.mem = some (v, i) := fun i hi =>
  beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

section
variable [AllocModel] [XHost]

/-- **`CtxOk`**: 293 to the tables' loop at table 0. -/
theorem ctxOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) : CtxOk D TP V k := by
  intro m G Q Wp P cap I O st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.tk
  have hk0 := hT.kk.cf.kept
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildTWalks.ST st.data := by
    match_with using [LayoutBuildTWalks.ST] [hrsp] []
  ok_split wT6_ok with a_k a_ax a_di a_r8 a_r9 a_sp a_40 a_208 a_592 a_168 a_152 a_696 a_688 a_680 a_672 a_664
    a_b160 a_b140 a_b164 a_ww a_rg
  walk_open hp wT6 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrg : wT6.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ LO m I O)) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (hT.fw p), hT.kk.cf.df, hT.kk.cf.kept⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw, LO]) (by decide)
  have fw0 : ∀ o v, (o, v) ∈ LV m G Q Wp P cap → o + 16 ≤ 760 →
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0).load 0 (o + 8) 8 = v := by
    intro o v hov ho
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hT.fw _ (List.mem_append_left _ hov)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wT6.S0.mem 0 (o + 8) 8).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) :=
    fun o ho => fword hm1 hwf rfl hrg ho
  have hrbx : reg st.data .rbx = 5514788471040#64 := hA.rbx
  have hnew : WordsAt st1.data.dmem (F m) (LC m G) := by
    intro p hp
    simp only [LC, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wd 32 (by decide), a_40]; exact hA.r15
    · rw [wd 200 (by decide), a_208]; exact hA.r13
    · rw [wd 584 (by decide), a_592]
      show BinOp.apply .shr .W64 (reg st.data .rbx) (BitVec.ofNat 64 32) = _
      rw [hrbx]
      decide +kernel
    · rw [wd 656 (by decide), a_664]; exact fw0 208 _ (by simp [LV, LOw]) (by decide)
    · rw [wd 664 (by decide), a_672]; exact fw0 64 _ (by simp [LV, L14w]) (by decide)
    · rw [wd 672 (by decide), a_680]; exact fw0 376 _ (by simp [LV, L14w]) (by decide)
    · rw [wd 680 (by decide), a_688]; exact fw0 384 _ (by simp [LV, L14w]) (by decide)
    · rw [wd 688 (by decide), a_696]; exact hA.r12
    · rw [wd 144 (by decide), a_152]; rfl
    · rw [wd 160 (by decide), a_168]; rfl
  have hall : WordsAt st1.data.dmem (F m) (ws m ++ (LV m G Q Wp P cap ++ LO m I O) ++ LC m G) := fun p hp =>
    (List.mem_append.mp hp).elim (cf1.words p) (hnew p)
  have hT1 : TK D m G Q Wp P cap (LO m I O ++ LC m G) [(I, 200 * nrows m), (O, 200 * nrows m)] st1.data :=
    TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 fun p hp => by
      refine hall p ?_
      simp only [List.mem_append] at hp ⊢
      rcases hp with h1 | h1 | h1
      · exact .inl (.inr (.inl h1))
      · exact .inl (.inr (.inr h1))
      · exact .inr h1
  have inp1 := inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp))
  have out1 : OutAt V m st1.data.dmem O := by
    have hk := TK.stepBuf h hT hf1 (b := O) (nb := 200 * nrows m) (by simp)
    intro x hx l hl
    rw [show 200 * x + 8 * l = 8 * (25 * x + l) by omega, hk _ (by unfold lanes at hl; omega),
      ← show 200 * x + 8 * l = 8 * (25 * x + l) by omega]
    exact hA.out x hx l hl
  -- The table order's bytes.
  have bAt : ∀ o n (v : Sym), o + n ≤ 760 → (∀ i < n, findWrite 0 (o + i) wT6.S0.mem = some (v, i)) →
      BytesAt st1.data.dmem (B0 m + BitVec.ofNat 64 o)
        ((List.range n).map (byteOf (v.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0)))) :=
    fun o n v hle hw => hm1.bytesAt_write (r := 0) rfl hle hw
  have e32 : t32.eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) =
      UnOp.apply .trunc .W32 5514788471040#64 := by
    show UnOp.apply .trunc .W32 (reg st.data .rbx) = _
    rw [hrbx]
  have b160 := bAt 160 4 t32 (by decide) (findAll a_b160)
  have b140 := bAt 140 4 t32 (by decide) (findAll a_b140)
  have b164 := bAt 164 2 (.lit 1284) (by decide) (findAll a_b164)
  rw [e32] at b160 b140
  have fb : ∀ o, F m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 8) := f_b0 m
  have ord : (∀ i < 6, st1.data.dmem.get? (F m + BitVec.ofNat 64 (152 + i)) = some (UInt8.ofNat i)) ∧
      ∀ i < 4, st1.data.dmem.get? (F m + BitVec.ofNat 64 (132 + i)) = some (UInt8.ofNat i) := by
    have ea : ∀ o b, F m + BitVec.ofNat 64 (o + b) = B0 m + BitVec.ofNat 64 (o + 8) + BitVec.ofNat 64 b :=
      fun o b => by rw [addr_add, fb, show o + b + 8 = o + 8 + b by omega]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_cases h4 : i < 4
      · rw [ea 152 i, b160 i (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        rw [t32_byte h4]
      · rw [show 152 + i = 156 + (i - 4) by omega, ea 156 (i - 4), b164 (i - 4) (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range]
        rw [show (Sym.lit 1284).eval (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) 0) = BitVec.ofNat 64 1284
          from rfl, lit_byte (by omega), show i - 4 + 4 = i by omega]
    · rw [ea 132 i, b140 i (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range]
      rw [t32_byte hi]
  have hst : 0 < steps m := Nat.two_pow_pos _
  refine .done _ ⟨⟨G, Q, Wp, P, I, O, cap⟩, rfl, rfl, hpc1, by decide,
    (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)), hm1.regs .rax _ a_ax, hm1.regs .rdi _ a_di,
    hm1.regs .r8 _ a_r8, hm1.regs .r9 _ a_r9, (keepR' hm1 a_k (by simp)).trans hA.r13, fun p hp => ?_, ord, out1,
    ⟨fun c _ hd => hd.elim fun _ h => absurd h.1 (Nat.not_lt_zero _), fun j hj _ => hT1.kk.qZ j hj, fun l hl x hx =>
      ⟨fun hd => hd.elim fun _ h => absurd h.1 (Nat.not_lt_zero _), fun _ => hT1.pZ _ (by
        have := Nat.mul_le_mul_right (steps m) (show l + 1 ≤ lanes from hl)
        rw [Nat.succ_mul] at this
        omega)⟩⟩,
    ⟨hT1.kk.cf, fun b hb => hT1.kk.own b hb, hT1.kk.dj, hT1.kk.gV, winsAt_of hT1.win, inp1, hT1.kk.kp,
      hT1.capB⟩⟩
  refine hall p ?_
  simp only [fws, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [ws, LV, LO, LC, L14w, LOw, LSw, LPw]

end

end

end X86.Pilot.LayoutBuild
