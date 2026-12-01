module

public import X86.Pilot.WhirCommitPDTKit3

/-!
# `commit_words`: the block loop's facts through a change

`tbl_keep`: a frame table through a change off its words. `CwP.keep`, `RunsAt.keep`, `Slots.keep`: the codeword's,
the runs' and the slabs' words through a change off their blocks. `LB.keep`, `LN.keep`: the block and run loops' cut
facts through a change in `Xf`, off `TQ`'s, the loop's frame words (`lbW`, `lnW`) and the blocks they read.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- The block loop's frame words (`tL`'s and the runs' length). -/
def lbW : List Nat := [16, 24, 32, 152, 248, 256, 240, 232, 216, 80, 160]

/-- A block's frame words (`tN`'s). -/
def lnW : List Nat := [224, 64, 96, 40, 88]

section
variable [XHostV] [AllocModel]

/-- **A frame table through a change** off its words. -/
theorem tbl_keep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 16 ≤ SX) {l : List Nat}
    (hl : l.all (fun o => decide (o + 8 ≤ 864)) = true) {tbl : List (Nat × BitVec 64)}
    (htb : tbl.all (fun e => decide (16 ≤ e.1) && l.contains (e.1 - 16)) = true) {d d' : DataMem}
    (h : WordsAt d (B0 m) tbl) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ x, X x → NotW l m d x) :
    WordsAt d' (B0 m) tbl := by
  obtain ⟨-, hBn⟩ := frame_ok hpre hSX (Kept.refl _)
  refine h.keep hf fun e he j hj hx => ?_
  have h1 := List.all_eq_true.mp htb e he
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
  have ho : wO l (e.1 - 16) := .inl h1.2
  have hol := wO_le hl ho
  refine (hX _ hx).fws _ ho ?_
  rw [← add_ofNat_add, frame_nat hBn (by omega)]
  omega

omit [XHostV] [AllocModel] in
/-- A word of a range through a change off it. -/
theorem rng_word {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64} {N o : Nat}
    (hn : NoWrap a N) (ho : o + 8 ≤ N) (hX : ∀ x, X x → ¬InRange a N x) :
    word d' (a + BitVec.ofNat 64 o) = word d (a + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => hX _ hx (by rw [← add_ofNat_add]; exact inRange_add hn (by omega))

theorem CwP.keep {SX : Nat} {m : MachineData} (hpre : Pre SX m) {p : BitVec 64} {d d' : DataMem}
    {f : Nat → BitVec 64} (h : CwP m p d f) (hn : NoWrap p (32768 * (argsOf m).items)) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ x, X x → ¬InRange p (32768 * (argsOf m).items) x) : CwP m p d' f :=
  fun w hw => by
    have := (cwN hpre).it
    rw [rng_word hf hn (by omega) hX]; exact h w hw

omit [XHostV] [AllocModel] in
theorem RunsAt.keep {a : Args} {p q : BitVec 64} {n N : Nat} {d d' : DataMem} (h : RunsAt a p q n d)
    (hnN : 16 * n ≤ N) (hnw : NoWrap q N) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → ¬InRange q N x) : RunsAt a p q n d' := fun e he => by
  rw [rng_word hf hnw (by omega) hX, show 16 * e + 8 = 16 * e + 8 from rfl, rng_word hf hnw (by omega) hX]
  exact h e he

omit [XHostV] [AllocModel] in
theorem Slots.keep {a : Args} {p sb : BitVec 64} {b n N : Nat} {f : Nat → Nat} {d d' : DataMem}
    (h : Slots a p sb b n f d) (hnN : 24 * n ≤ N) (hnw : NoWrap sb N) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ x, X x → ¬InRange sb N x) : Slots a p sb b n f d' := fun s hs => by
  rw [rng_word hf hnw (by omega) hX, rng_word hf hnw (by omega) hX, rng_word hf hnw (by omega) hX]
  exact h s hs

/-- **`LB` through a change** in `Xf`, off `TQ`'s and the block loop's frame words, the codeword's and the runs'
blocks, the caller's words and the live blocks kept. -/
theorem LB.keep {SX : Nat} {m : MachineData} {p q : BitVec 64} {b len : Nat} {d d' : MachineData} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : LB SX m p q b len d) (hcf : CallFrame m (G m) (ws m) d') {X : BitVec 64 → Prop}
    (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x) (hrsp : rspOf d' = G m)
    (hlen : len ≤ (argsOf m).rc)
    (hX : ∀ x, X x → Xf SX m x ∧ NotW (tqW ++ lbW) m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x) (hrg : RegInv d.dmem → RegInv d'.dmem) : LB SX m p q b len d' := by
  have hX1 : ∀ x, X x → Xf SX m x ∧ NotTQ m d.dmem x := fun x hx =>
    ⟨(hX x hx).1, (hX x hx).2.1.sub fun _ ho => List.mem_append_left _ ho⟩
  refine ⟨h.tb.keep hpre hSX hcf hf hk hlv hX1 hrg, hrsp, h.cw.keep hpre h.tb.cb.db.nw hf fun x hx => (hX x hx).2.2.2,
    h.lt, tbl_keep hpre hSX (by decide) (by rfl) h.tl hf fun x hx => (hX x hx).2.1, ?_,
    h.runs.keep (by omega) h.tb.qb.nw hf fun x hx => (hX x hx).2.2.1⟩
  rw [tq_fw hpre hSX (l := tqW ++ lbW) (by decide) hf (fun x hx => (hX x hx).2.1) (.inl (by simp [lbW]))]
  exact h.ln

/-- **`SB` through a change** off `TQ`'s frame words, the live blocks kept. -/
theorem SB.keep {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {d d' : DataMem} (hpre : Pre SX m)
    (hSX : 16 ≤ SX) (h : SB m p q sb d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ x, (d.get? x).isSome → live d' x = live d x) (hX : ∀ x, X x → NotTQ m d x) : SB m p q sb d' := by
  have e : ∀ o, o ∈ tqW → fw m d' o = fw m d o := fun o ho => tq_fw hpre hSX (by decide) hf hX (.inl ho)
  have hm0 := h.bk.map 0 (by have := Nat.two_pow_pos (argsOf m).tg; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
  refine ⟨h.bk.keep hk (hlv _ hm0), h.sp, h.sq, ?_, fun h0 => ?_⟩
  · rw [e 176 (by simp [tqW, tq0W])]; exact h.sL
  · rw [e 112 (by simp [tqW, tq0W])] at h0
    rw [e 120 (by simp [tqW, tq0W]), e 112 (by simp [tqW, tq0W])]; exact h.sR h0

/-- **`LN` through a change** in `Xf`, off `TQ`'s, the block and run loops' frame words, the codeword's and the runs'
blocks, the caller's words and the live blocks kept. -/
theorem LN.keep {SX : Nat} {m : MachineData} {p q sb : BitVec 64} {b len : Nat} {d d' : MachineData}
    (hpre : Pre SX m) (hSX : 16 ≤ SX) (h : LN SX m p q b sb len d) (hcf : CallFrame m (G m) (ws m) d')
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hk : Kept d.dmem d'.dmem)
    (hlv : ∀ x, (d.dmem.get? x).isSome → live d'.dmem x = live d.dmem x) (hrsp : rspOf d' = G m)
    (hlen : len ≤ (argsOf m).rc)
    (hX : ∀ x, X x → Xf SX m x ∧ NotW (tqW ++ lbW ++ lnW) m d.dmem x ∧ ¬InRange q (16 * (argsOf m).rc) x ∧
      ¬InRange p (32768 * (argsOf m).items) x) (hrg : RegInv d.dmem → RegInv d'.dmem) :
    LN SX m p q b sb len d' := by
  refine ⟨h.lb.keep hpre hSX hcf hf hk hlv hrsp hlen (fun x hx => ⟨(hX x hx).1,
      (hX x hx).2.1.sub fun _ ho => List.mem_append_left _ ho, (hX x hx).2.2⟩) hrg,
    h.sk.keep hpre hSX hf hk hlv fun x hx => (hX x hx).2.1.sub fun _ ho =>
      List.mem_append_left _ (List.mem_append_left _ ho),
    tbl_keep hpre hSX (by decide) (by rfl) h.tn hf fun x hx => (hX x hx).2.1⟩

end

end

end X86.Pilot.WhirCommit
