module

public import X86.Pilot.ConstraintsProveFreeKit
public import X86.Pilot.ConstraintsProveRoundHead
public import X86.Pilot.ImageFacts

/-!
# `constraints::prove`: a table's message accumulated, the kit

`field::mul` called from the frame (`mul_call`); what the rounds keep through a `free` (`inRounds_keepB`); the
messages' fold one table further (`accOf_succ`, `acc_u`, `acc_e`, `acc_q`); limbs (`lo_xor`, `orz`).
-/

namespace X86.Pilot.ConstraintsProveKit

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProvePs
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

theorem lo_xor (x y : V) : FieldPowers.lo (x ^^^ y) = FieldPowers.lo x ^^^ FieldPowers.lo y :=
  BitVec.extractLsb'_xor

theorem hi_xor (x y : V) : FieldPowers.hi (x ^^^ y) = FieldPowers.hi x ^^^ FieldPowers.hi y :=
  BitVec.extractLsb'_xor

theorem pair_xor' (a b c d : BitVec 64) : pair (a ^^^ b) (c ^^^ d) = pair a c ^^^ pair b d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [pair, BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

/-- An `E` value is zero iff its limbs or'ed are. -/
theorem orz (v : V) : (FieldPowers.lo v ||| FieldPowers.hi v = 0) ↔ v = 0 := by
  constructor
  · intro h
    have h1 : FieldPowers.lo v = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp at this
      simp [this.1]
    have h2 : FieldPowers.hi v = 0 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp at this
      simp [this.2]
    rw [← FieldPowers.pair_split v, h1, h2]
    rfl
  · rintro rfl
    rfl

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`field::mul` called from the frame** after writes below the saves (RSP 8 below the frame): its precondition;
after it memory as it was, the product of RSI:RDI by RCX:RDX in RDX:RAX, the callee-saved registers and DF kept. -/
theorem mul_call (hpre : Pre K Kc D m) {st : MachineState} (hB : Body K m st) {d1 : MachineData}
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d1.dmem X) (hX : ∀ q, X q → Lo K m q)
    (hk1 : Kept st.data.dmem d1.dmem) (hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24) :
    FieldMul.Pre d1 ∧ ∀ d2, FieldMul.Post d1 d2 → d2.dmem = d1.dmem ∧
      reg d2 .rax = FieldPowers.lo (mulE (pair (reg d1 .rsi) (reg d1 .rdi)) (pair (reg d1 .rcx) (reg d1 .rdx))) ∧
      reg d2 .rdx = FieldPowers.hi (mulE (pair (reg d1 .rsi) (reg d1 .rdi)) (pair (reg d1 .rcx) (reg d1 .rdx))) ∧
      Saved d1 d2 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hA : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hk1
  obtain ⟨tM, tN⟩ := ro_map hpre hko1 hA (o := 0) (n := 16) (by decide) (by simp)
  rw [add_ofNat_zero] at tM tN
  obtain ⟨m0, n0⟩ := r0_map hpre hko1
  have hS : Apart FieldMul.tableAddr 16 (W K m) (stack + K + 8) :=
    hpre.roSep _ hA (Stack K m) (by simp [wrL]) (by simp) (by show stack + K + 8 ≠ 0; omega)
  have e24 : (R0 m + BitVec.ofNat 64 24).toNat = (R0 m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨sM, sN⟩ := part_ok (B := R0 m) (N := 832) (b := R0 m + BitVec.ofNat 64 24) (n := 8) m0 n0
    (Kept.refl _) (by omega) (by omega)
  have hfr := fr_lo hpre hB hf1 hX
  have tN' : FieldMul.tableAddr.toNat + 16 ≤ 2 ^ 64 := tN
  have htb : word128 d1.dmem FieldMul.tableAddr = StackOpenModel.gS := by
    rw [word128_congr fun i hi => ro_keep hpre hfr hA (q := FieldMul.tableAddr + BitVec.ofNat 64 i) (by
      show InRange FieldMul.tableAddr 16 _
      rw [inRange_iff tN', toNat_add_ofNat _ _ (by omega)]; omega)]
    exact (ImageFacts.fieldMul_table hpre.img).2
  refine ⟨⟨tM, tN, by rw [show (2 : Nat) ^ 4 = 16 from rfl]; exact hpre.tAl, by rw [hsp1]; exact sM,
    by rw [hsp1]; exact sN, ?_⟩, fun d2 hq => ?_⟩
  · rw [hsp1]; unfold Apart at hS ⊢; rw [e24]; omega
  · obtain ⟨hax, hdx, hd, hsv⟩ := hq
    have hp : FieldMul.prod d1 = mulE (pair (reg d1 .rsi) (reg d1 .rdi)) (pair (reg d1 .rcx) (reg d1 .rdx)) := by
      unfold FieldMul.prod FieldMul.a FieldMul.b mulE; rw [htb]
    exact ⟨hd, by rw [hax, hp]; rfl, by rw [hdx, hp]; rfl, hsv⟩

omit [XHostV] in
/-- **What the rounds keep through a `free`** off their blocks: the protected frame words, the bytes and registry
entries of their blocks, the owned blocks after it. -/
theorem inRounds_keepB {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat} {eqr chi : List V}
    (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) (hfw : FrameKept m d d')
    (hb : ∀ r ∈ blks m d tp, KeepB d d' r) (hlv : ∀ r ∈ blks m d tp, r.2 ≠ 0 → live d' r.1 = live d r.1)
    (hp : Heap K m d' (blks m d tp)) : InRounds K m tp d' ts kj rows eqr chi := by
  have hoffs : ∀ p ∈ wsS m tp, p.1 ∈ [72, 168, 176, 184, 280, 312, 608, 616] := by
    intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hd : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616], ∃ r ∈ protR, r.1 ≤ o ∧ o + 8 ≤ r.2 := by decide
  have hv : ∀ o, (∃ r ∈ protR, r.1 ≤ o ∧ o + 24 ≤ r.2) → blkR d (fa m o) 16 ∈ blks m d tp →
      ∀ {xs : List V}, VecAt d (fa m o) 16 ∧ vecV d (fa m o) = xs →
        VecAt d' (fa m o) 16 ∧ vecV d' (fa m o) = xs := by
    intro o ho hmem xs hx
    obtain ⟨r, hr, a, b⟩ := ho
    have hcb : capAt d (fa m o) ≠ 0 → blkAt d (fa m o) 16 ≠ 0 := fun hc0 => by
      simp only [blkAt, hc0, ↓reduceIte]
      have := Nat.pos_of_ne_zero hc0
      omega
    refine (vec_keepB hx (hfw o ⟨r, hr, a, by omega⟩) (by rw [fa_add]; exact hfw _ ⟨r, hr, by omega, by omega⟩)
      (by rw [fa_add]; exact hfw _ ⟨r, hr, by omega, by omega⟩) (hb _ hmem) fun hc0 => hlv _ hmem (hcb hc0)).1
  refine ⟨fun p hp => (hfw p.1 (hd _ (hoffs p hp))).trans (hR.ws p hp),
    TabsAt.keep hR.tabs hR.hp (hb _ (by simp [blks])) (fun r hr => hb r (List.mem_append_right _ hr)) h8, ?_,
    hv 472 (by decide) (by simp [blks]) hR.eqV, hv 584 (by decide) (by simp [blks]) hR.chiV, hR.chiL⟩
  rw [blks_keep hR.hp (hb _ (by simp [blks])) hfw]
  exact hp

end

/-! ## The messages' fold, one table further -/

/-- Table `t`'s message's results from its sums: the endpoint, the quadratic coefficient, `u` after it. -/
theorem msg_vals (m : MachineData) (j : Nat) (s : RS) (t : Nat) (u : V) :
    let tb := s.tabs.getD t tab0
    let S := sumsOf m j s t
    let c := tb.air.form.constant
    let zm := (zetaOf m).getD (mOf m j) 0
    tb.message s.eqr (mOf m j) zm u = ((if zm = 0 then S.2.1 ^^^ c else S.1 ^^^ c, S.2.2),
      { tb with state := some (tb.state.getD (expand tb.air.form tb.air.cols (2 * 2 ^ mOf m j))) },
      if tb.state = none then u ^^^ mulE tb.weight ((S.1 ^^^ c) ^^^ mulE zm ((S.1 ^^^ c) ^^^ (S.2.1 ^^^ c)))
        else u) := by
  intro tb S c zm
  have hf : ∀ o : Option State, (o.isNone = true) = (o = none) := fun o => by cases o <;> simp
  simp only [Tab.message, tb, S, c, zm, sumsOf, decide_eq_true_eq, hf]

/-- The fold one table further, the table joining this round. -/
theorem accOf_succ (m : MachineData) (j : Nat) (s : RS) (t : Nat)
    (hj : mOf m j < (s.tabs.getD t tab0).air.tau) :
    accOf m j s (t + 1) = msgStep s.eqr (mOf m j) ((zetaOf m).getD (mOf m j) 0) (accOf m j s t)
      (s.tabs.getD t tab0) := by
  unfold accOf
  rw [List.take_add_one, List.foldl_append]
  cases h : s.tabs[t]? with
  | none =>
    simp only [List.getD_eq_getElem?_getD, h, Option.getD_none] at hj
    exact absurd hj (Nat.not_lt_zero _)
  | some x =>
    simp only [List.getD_eq_getElem?_getD, h, Option.getD_some, Option.toList_some, List.foldl_cons,
      List.foldl_nil]

end

end X86.Pilot.ConstraintsProveKit
