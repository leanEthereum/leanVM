module

public import X86.Pilot.MessageSteps3
public import X86.Pilot.LayerMulAdd
public import X86.Pilot.XmulXAt

/-!
# The pool task of `constraints::message_joined`: a task's sums

`Acc8::sum` of each accumulator added to the item's sums: the binary XORs an accumulator's four registers and the two
128-bit lanes, then reduces into the old sum (`sumS_eval`, `lane_sum`); from past the task's vectors to the next
task or past the item (`sstep`).
-/

namespace X86.Pilot.MessageSteps4

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3
open X86.Pilot.ReduceMap (red64 vS add_self_shl mul8_shl)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)
open X86.Pilot.XmulXAt (redX redX_eval)

@[expose] public section

theorem sumS_eval [Labels] (E : Env) (lo hi old : Sym) :
    (sumS lo hi old).eval E = old.eval E ^^^ red64 (lo.eval E) (hi.eval E) := by
  rw [← redX_eval]
  simp only [sumS, redX, Sym.eval, BinOp.apply, low_W64, ext_W64]
  ac_rfl

theorem lane_gen [Labels] (E : Env) {f : Nat → BitVec 64} {e c i : Nat}
    (hL : ∀ el < 8, E.load 0 (1344 + 256 * e + accOff el c i) 8 = f el) :
    (yP e c (2 + i)).eval E ^^^ (yP e c i).eval E = xs 8 f := by
  have g : ∀ el < 8, ∀ o, o = 1344 + 256 * e + accOff el c i → E.load 0 o 8 = f el :=
    fun el he o ho => by rw [ho]; exact hL el he
  simp only [yP, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [g 0 (by decide) (1344 + 256 * e + 32 * c + 8 * i) (by unfold accOff; omega),
    g 2 (by decide) (1344 + 256 * e + 32 * c + 8 * i + 64) (by unfold accOff; omega),
    g 4 (by decide) (1344 + 256 * e + 32 * c + 8 * i + 128) (by unfold accOff; omega),
    g 6 (by decide) (1344 + 256 * e + 32 * c + 8 * i + 192) (by unfold accOff; omega),
    g 1 (by decide) (1344 + 256 * e + 32 * c + 8 * (2 + i)) (by unfold accOff; omega),
    g 3 (by decide) (1344 + 256 * e + 32 * c + 8 * (2 + i) + 64) (by unfold accOff; omega),
    g 5 (by decide) (1344 + 256 * e + 32 * c + 8 * (2 + i) + 128) (by unfold accOff; omega),
    g 7 (by decide) (1344 + 256 * e + 32 * c + 8 * (2 + i) + 192) (by unfold accOff; omega)]
  simp only [xs]
  ac_rfl

theorem lane_sum [Labels] (E : Env) {f : Nat → BitVec 64} {e c i : Nat} (hi : i < 2)
    (hL : ∀ el < 8, E.load 0 (1344 + 256 * e + accOff el c i) 8 = f el) :
    (Sym.vlane (vP e c) i).eval E = xs 8 f := by
  rw [← lane_gen E hL]
  show ((vP e c).eval E).extractLsb' (64 * i) 64 = _
  rw [vP, xor128 E _ _ hi, lanes4_lane E _ _ _ _ (by omega), lanes4_lane E _ _ _ _ (by omega)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

theorem ofNat64 (x : BitVec 64) : BitVec.ofNat 64 (64 * x.toNat) = BitVec.ofNat 64 64 * x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]

/-- `64 chunk t + 64 chunk = 64 chunk (t + 1)`, wrapping. -/
theorem bS_succ (t : Nat) (c : BitVec 64) : BinOp.apply .add .W64 (BitVec.ofNat 64 (64 * c.toNat))
    (BitVec.ofNat 64 (64 * (BitVec.ofNat 64 t * c).toNat)) = BitVec.ofNat 64 (64 * (BitVec.ofNat 64
        (t + 1) * c).toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ofNat64, ofNat64, ofNat64, ← BitVec.mul_add, BitVec.ofNat_add, BitVec.add_mul, BitVec.add_comm
      (BitVec.ofNat 64 t * c)]
  simp

/-- A sum's new word: the old one plus the reduced lanes' sums of accumulator `e`. -/
theorem sum_word [Labels] (E : Env) {e c : Nat} {f : Nat → Nat → BitVec 64}
    (hL : ∀ el < 8, ∀ q < 2, E.load 0 (1344 + 256 * e + accOff el c q) 8 = f el q) :
    (sumW e c).eval E = E.load 0 (384 + 16 * e + 8 * c) 8 ^^^ red64 (xs 8 fun el => f el 0)
        (xs 8 fun el => f el 1) := by
  rw [sumW, sumS_eval, lane_sum E (by decide) (f := fun el => f el 0) fun el hel => hL el hel 0 (by decide),
    lane_sum E (by decide) (f := fun el => f el 1) fun el hel => hL el hel 1 (by decide)]
  rfl

section
variable [Host]

/-- The sums' new words over the frame's environment. -/
theorem sums_next {k : Nat} {m : MachineData} {i t : Nat} {st : MachineState} (hS : S402 k m i t st)
    (hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0) =
      word st.data.dmem (G m + BitVec.ofNat 64 o)) :
    ∀ e < 3, ∀ c < 2, (sumW e c).eval (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0) =
      isum m i (t + 1 - loT m i) e c := by
  have hK := hS.tk
  intro e he c hc
  rw [sum_word _ (f := fun el q => accN m t e (bE m t - bS m t) el c q) fun el hel q hq => by
      have := accOff_lt hel hc hq
      rw [show Env.load _ 0 _ 8 = _ from hld _ (by omega)]; exact hS.acc e he el hel c hc q hq,
    show Env.load _ 0 _ 8 = _ from hld _ (by omega), hK.sums e he c hc]
  have ht1 := hK.t1
  rw [show t + 1 - loT m i = (t - loT m i) + 1 by omega]
  simp only [isum, xs, tsum]
  rw [show loT m i + (t - loT m i) = t by omega]

/-- **Past a task's vectors**: its accumulators' sums into the item's; the next task, or past the item. -/
theorem sstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t : Nat} (st : MachineState)
    (hS : S402 k m i t st) :
    Eventually (step1 Host.exe) (fun st' => T52 k m i (t + 1) st' ∨ O467 k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hS.tk
  obtain ⟨hmG, hnG⟩ := mapG hpre hK.bs.cf.kept
  obtain ⟨hwf, hm⟩ := envF hpre hK.bs.cf.kept hS.rsp 0
  let E := Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h336 : (Sym.load 0 336 8).eval E = BitVec.ofNat 64 (t + 1) := (hld 336 (by decide)).trans (hS.tw (336,
      BitVec.ofNat 64 (t + 1)) (by simp [tkW]))
  have h328 : (Sym.load 0 328 8).eval E = hiW m i := (hld 328 (by decide)).trans (hK.it (328, hiW m i) (by simp [itW]))
  have ht2 := hK.t2
  have hh64 : hiT m i < 2 ^ 64 := (hiW m i).isLt
  have hcond : ∀ b : Bool, cS.eval E = b → (b = true ↔ t + 1 ≠ hiT m i) := by
    intro b hb
    simp only [cS, SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, h336, h328]
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    rw [ofN_eq' (by omega)]
    rfl
  have hsum := sums_next hS hld
  have hax := wS_rax
  have hsp := wS_rsp
  have hbp := wS_rbp
  have h208 := wS_208
  have hww := wS_ww
  have hrg := wS_rg
  have hf1 : ∀ st1 : MachineState, Match E wS.S0 st1.data →
      SameOutside st.data.dmem st1.data.dmem (FrL m [(208, 216), (384, 432)]) :=
    fun st1 hm1 => frL_walk hm1 hwf hww (m := m) rfl rfl
  have hw : ∀ st1 : MachineState, Match E wS.S0 st1.data → ∀ o, o + 8 ≤ 2144 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wS.S0.mem 0 o 8).eval E :=
    fun st1 hm1 o ho => hm1.word hwf (r := 0) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsums : ∀ st1 : MachineState, Match E wS.S0 st1.data → SumsAt m i (t + 1 - loT m i) st1.data.dmem := by
    intro st1 hm1 e he c hc
    rw [hw st1 hm1 _ (by omega), wS_sums e he c hc]
    exact hsum e he c hc
  have hB1 : ∀ st1 : MachineState, Match E wS.S0 st1.data → Bs m i st1.data := fun st1 hm1 =>
    bs_keep hpre (Nat.le_of_lt hK.lt) hK.bs (hf1 st1 hm1) (by decide) (by decide) (hm1.regs .rbp _ hbp)
      hm1.df (hm1.kept hwf)
  have hit : ∀ st1 : MachineState, Match E wS.S0 st1.data → WordsAt st1.data.dmem (G m) (itW m i) := fun st1 hm1 =>
    words_keepL (by omega) hK.it (hf1 st1 hm1)
      (by rw [show (itW m i).map Prod.fst = [296, 328, 304, 312, 320] from rfl]; decide) (by simp [itW])
  refine walk_then hp wS hwf (by walk_ret) hS.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hne := (hcond _ hc1.1).mp rfl
    refine ⟨hpc1, ⟨hK.ge, hK.lt, hB1 st1 hm1, by have := hK.t1; omega, by omega, hit st1 hm1, ?_, hsums st1 hm1⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), (hm1.regs .rax _ hax).trans h336⟩
    rw [hw st1 hm1 208 (by decide), h208]
    show BinOp.apply .add .W64 ((Sym.load 0 304 8).eval E) ((Sym.load 0 208 8).eval E) = _
    rw [hld 304 (by decide), hld 208 (by decide), hK.it (304, BitVec.ofNat 64 (64 * (chunkW m).toNat))
        (by simp [itW]), hK.w208]
    exact bS_succ t (chunkW m)
  · have he : t + 1 = hiT m i := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    refine ⟨hpc1, hK.ge, hK.lt, hB1 st1 hm1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160),
      hit st1 hm1 (296, BitVec.ofNat 64 i) (by simp [itW]), ?_⟩
    rw [← he]
    exact hsums st1 hm1

end

end

end X86.Pilot.MessageSteps4
