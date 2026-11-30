module

public import X86.Pilot.ConstraintsProveMax
public import X86.Pilot.ConstraintsProveKit2
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the tables' loop (`InitOk`)

Walk `w54`: table `i` (region 2, 72 bytes of the tables' block at `tp + 72 i`) written from air `i` (region 1, its 88
bytes): no state (`-1`), the air's address, its columns' slice and `tau`, the weight one; RAX and R14 moved on; to 54
while RAX misses `72 nA`, else to 71 with the count in RAX and `n` in RBX.
-/

namespace X86.Pilot.ConstraintsProveInit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveWalksA X86.Code.F.Constraints_prove
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Parts of apart ranges are apart. -/
theorem Apart.sub {a b a' b' : BitVec 64} {n k n' k' : Nat} (h : Apart a n b k) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) (h3 : b.toNat ≤ b'.toNat) (h4 : b'.toNat + k' ≤ b.toNat + k) :
    Apart a' n' b' k' := by
  unfold Apart
  rcases h with h' | h' <;> omega

theorem addB (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem addNN (a b : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [addB, BitVec.ofNat_add]

theorem at_at (a : BitVec 64) (o o' : Nat) : at' (at' a o) o' = at' a (o + o') := by
  simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A table without a state, through writes missing its 72 bytes.** -/
theorem tabAt_keep {d0 d d' : DataMem} {p a : BitVec 64} {t : Tab} {rows : Nat} (h : TabAt d0 d p a t rows)
    (hs : t.state = none) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hn : p.toNat + 72 ≤ 2 ^ 64)
    (hX : ∀ q, X q → q.toNat < p.toNat ∨ p.toNat + 72 ≤ q.toNat) : TabAt d0 d' p a t rows := by
  have hw : ∀ o, o + 8 ≤ 72 → word d' (at' p o) = word d (at' p o) := fun o ho =>
    keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := hX q hq; omega
  have hst := h.state
  rw [hs] at hst
  refine ⟨h.air, (hw 24 (by decide)).trans h.form, ⟨(hw 32 (by decide)).trans h.cols.1,
    (hw 40 (by decide)).trans h.cols.2⟩, (hw 48 (by decide)).trans h.tau, ?_, ?_⟩
  · have e : at' p 56 + 8#64 = at' p 64 := at_at p 56 8
    have hwt := h.weight
    unfold word128 at hwt ⊢
    rw [e] at hwt ⊢
    rw [hw 64 (by decide), hw 56 (by decide)]
    exact hwt
  · have h0 := hw 0 (by decide)
    simp only [at', BitVec.add_zero] at h0
    rw [hs]
    exact h0.trans hst

section
variable [XHost] [AllocModel]

/-- The frame's words lie in the stack. -/
theorem fa_stack {K Kc D : Nat} {m : MachineData} (hpre : Pre K Kc D m) {o : Nat} (ho : o + 8 ≤ 800) {i : Nat}
    (hi : i < 8) : InRange (W K m) (stack + K + 8) (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, -⟩ := geo hpre
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The frame's words, through writes inside an owned block.** -/
theorem ws_blk {K Kc D : Nat} {m : MachineData} (hpre : Pre K Kc D m) {d d' : DataMem}
    {bs : List (BitVec 64 × Nat)} (hH : Heap K m d bs) {r : BitVec 64 × Nat} (hr : r ∈ bs)
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) (hws : ∀ p ∈ ws, p.1 + 8 ≤ 800) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange r.1 r.2 q) : WordsAt d' (G m) ws := by
  have hst : (W K m).toNat + (stack + K + 8) ≤ 2 ^ 64 := (hpre.wMap (Stack K m) (by simp)).2
  have hnw := (hH.map r hr).2
  unfold NoWrap at hnw
  refine h.keep hf fun p hp i hi hx => ?_
  have hq := hX _ hx
  have hs := fa_stack hpre (hws p hp) hi
  have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
  have hA := ConstraintsProveKit.blk_wr hH hr (w := Stack K m) (by simp [wrL]) hr0 (by show stack + K + 8 ≠ 0; omega)
  unfold Apart at hA
  rw [inRange_iff (by omega)] at hq
  rw [inRange_iff hst] at hs
  simp only [Stack] at hA
  omega

omit [XHost] [AllocModel] in
/-- The table air `t` gives, without a state. -/
theorem tab_new (m : MachineData) {t : Nat} (ht : t < nA m) :
    (Tab.new ((airsOf m).getD t tab0.air)).air = airAt m.dmem (airA m t) := by
  simp only [Tab.new, airsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht,
    Option.map_some, Option.getD_some]

/-- **A table built** (54 to 54 or 71). -/
theorem initOk {k K Kc D : Nat} : InitOk k K Kc D := by
  intro hp _ m hpre tp i st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hlt := h.lt
  have hn32 := hpre.n32
  have hA : (airP m, 88 * nA m) ∈ roL m := by simp [roL]
  have hro : (airP m).toNat + 88 * nA m ≤ 2 ^ 64 := (hpre.roMap _ hA).2
  have hT : (tp, 72 * nA m) ∈ [(tp, 72 * nA m)] := List.mem_singleton_self _
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (h.hp.map _ hT).2
  have e1 : (airA m i).toNat = (airP m).toNat + 88 * i := toNat_add_ofNat _ _ (by omega)
  have e2 : (tabA tp i).toNat = tp.toNat + 72 * i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := ro_map hpre hB.ko hA (o := 88 * i) (n := 88) (by decide) (by omega)
  obtain ⟨m2, n2⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp i) (n := 72) (h.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS : Apart (airP m) (88 * nA m) (W K m) (stack + K + 8) :=
    hpre.roSep _ hA (Stack K m) (by simp [wrL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    ConstraintsProveKit.blk_wr h.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have hS12 : Apart tp (72 * nA m) (airP m) (88 * nA m) :=
    ConstraintsProveKit.apart_old (h.hp.new _ hT) htn (hpre.roMap _ hA).1
      (fun q hq hp => (hpre.psBlk q hp).2 _ hA hq) (by show 72 * nA m ≠ 0; omega) (by omega)
  have a01 : Apart (R0 m) 832 (airA m i) 88 := by unfold Apart at hS ⊢; rw [e1]; omega
  have a02 : Apart (R0 m) 832 (tabA tp i) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  have a12 : Apart (airA m i) 88 (tabA tp i) 72 := by unfold Apart at hS12 ⊢; rw [e1, e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (airA m i, 88), (tabA tp i, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, ⟨m2, n2⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact a01
        · exact a02)
      (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a12)
        (List.pairwise_singleton _ _)))
  have hm : Match E S54 st.data := by
    have h0 : Match E (init [832, 88, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine ((h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := airA m i) (n := 88) rfl]; exact h.r14.trans (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := tabA tp i) (n := 72) rfl]
      show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .rax) = _
      rw [h.r13, h.rax, addB]
      exact (BitVec.add_zero _).symm
  -- The air's words, as the entry's.
  have hld : ∀ o, o + 8 ≤ 88 → (Sym.load 1 o 8).eval E = word m.dmem (airA m i + BitVec.ofNat 64 o) :=
    fun o ho => by
      have h1 := load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := 0)
        (R := [(R0 m, 832), (airA m i, 88), (tabA tp i, 72)]) rfl m1 ho
      refine h1.trans ?_
      have h2 := ro_word hpre hB.fr hA (o := 88 * i + o) (by omega)
      rw [show airA m i + BitVec.ofNat 64 o = (airP m, 88 * nA m).1 + BitVec.ofNat 64 (88 * i + o) by
        simp only [airA, at', BitVec.add_assoc, ← BitVec.ofNat_add]]
      exact h2
  ok_split w54_ok with kA aA cA dA sA pA fA uA64 uA56 uA48 uA40 uA32 uA24 uA0 wwA rgA kB aB bB cB dB sB pB fB
    uB64 uB56 uB48 uB40 uB32 uB24 uB0 wwB rgB
  -- What both leaves share: the table written, the rest kept.
  have common : ∀ (S : SState) (d1 : MachineData) (pc : Int64), Match E S d1 →
      loadSym S.mem 2 64 8 = .lit 0 → loadSym S.mem 2 56 8 = .lit 1 → loadSym S.mem 2 48 8 = .load 1 80 8 →
      loadSym S.mem 2 40 8 = .load 1 72 8 → loadSym S.mem 2 32 8 = .load 1 64 8 →
      loadSym S.mem 2 24 8 = .reg .r14 → loadSym S.mem 2 0 8 = .lit 18446744073709551615 →
      writesWithin S [(2, 0, 8), (2, 24, 72)] = true → S.regions = [832, 88, 72] → S.reg .rsp = some (.ptr 0 32) →
      d1.regs.get64 .rbp = st.data.regs.get64 .rbp →
      Body K m ⟨d1, pc⟩ ∧ WordsAt d1.dmem (G m) (ws0 m) ∧ Heap K m d1.dmem [(tp, 72 * nA m)] ∧
        (∀ t < i + 1, TabAt m.dmem d1.dmem (tabA tp t) (airA m t) (Tab.new ((airsOf m).getD t tab0.air)) 0) ∧
        psAt m d1.dmem = s0 m := by
    intro S d1 pc hm1 u64 u56 u48 u40 u32 u24 u0 hww hrg hsp hbp
    have hX : ∀ q, (∃ p ∈ [(2, 0, 8), (2, 24, 72)], (tabA tp i).toNat + p.2.1 ≤ q.toNat ∧
        q.toNat < (tabA tp i).toNat + p.2.2) → InRange (tabA tp i) 72 q := fun q hq => by
      have := inLim (lo := 0) (hi := 72) (by decide) hq
      rw [inRange_iff (by omega)]
      omega
    have hf0 := frR hm1 hwf hww (r := 2) rfl (by decide)
    have hf1 : SameOutside st.data.dmem d1.dmem (InRange (tabA tp i) 72) := hf0.mono hX
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ hsp).trans ((eval_ptr rfl 32).trans (r0_32 m))
    have hin : ∀ q, InRange (tabA tp i) 72 q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
      rw [inRange_iff (by omega)] at hq
      show InRange tp (72 * nA m) q
      rw [inRange_iff htn]
      omega
    have hwd : ∀ o, o + 8 ≤ 72 → word d1.dmem (tabA tp i + BitVec.ofNat 64 o) = (loadSym S.mem 2 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 2) (sz := 72) (by rw [hrg]; rfl) rfl ho
    refine ⟨body_blk hpre hB h.hp hT hf1 hin hk1 hm1.df hsp1 (hbp.trans hB.rbp),
      ws_blk hpre h.hp hT h.ws (by simp [ws0]) hf1 hin, heap_blk h.hp hT hf1 hin hk1, fun t ht => ?_,
      (X86.Pilot.StackOpenPs.psOf_congr fun q hq => hf1 q fun hx => h.hp.ps _ hT q hq (hin q hx)).trans h.ps⟩
    by_cases hti : t < i
    · refine tabAt_keep (h.tabs t hti) rfl hf1 ?_ fun q hq => ?_
      · show (at' tp (72 * t)).toNat + 72 ≤ 2 ^ 64
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      · rw [inRange_iff (by omega), e2] at hq
        show q.toNat < (at' tp (72 * t)).toNat ∨ (at' tp (72 * t)).toNat + 72 ≤ q.toNat
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    have hti : t = i := by omega
    subst hti
    refine ⟨tab_new m hlt, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hwd 24 (by decide), u24]; exact h.r14
    · rw [hwd 32 (by decide), u32, hld 64 (by decide)]
    · rw [hwd 40 (by decide), u40, hld 72 (by decide)]
    · rw [hwd 48 (by decide), u48, hld 80 (by decide)]
    · show word d1.dmem (at' (tabA tp t) 56 + 8#64) ++ word d1.dmem (at' (tabA tp t) 56) = oneE
      rw [show at' (tabA tp t) 56 + 8#64 = tabA tp t + BitVec.ofNat 64 64 from at_at _ 56 8, hwd 64 (by decide), u64,
        hwd 56 (by decide), u56]
      rfl
    · show word d1.dmem (tabA tp t) = BitVec.allOnes 64
      have h0 := hwd 0 (by decide)
      rw [BitVec.add_zero, u0] at h0
      rw [h0]
      rfl
  have kpA : ∀ q ∈ [Reg64.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], ∀ d1, Match E w54.S0 d1 →
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq d1 hm1 =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kA q hq))
  have kpB : ∀ q ∈ [Reg64.rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], ∀ d1, Match E w54.S1 d1 →
      d1.regs.get64 q = st.data.regs.get64 q := fun q hq d1 hm1 =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kB q hq))
  have hax : BinOp.apply .add .W64 (BitVec.ofNat 64 72) (reg st.data .rax) = BitVec.ofNat 64 (72 * (i + 1)) := by
    rw [h.rax, addNN]; congr 1; omega
  refine walk_then hp w54 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, w1, p1, t1, ps1⟩ := common _ d1 pc1 hm1 uA64 uA56 uA48 uA40 uA32 uA24 uA0 wwA rgA pA
      (kpA .rbp (by simp) d1 hm1)
    have hc : (!(CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 72)
        (reg st.data .rax)))) = true := hc1.1
    rw [hax, h.rbx, eqN (a := 72 * nA m) (b := 72 * (i + 1)) (by omega) (by omega)] at hc
    have h2 : i + 1 < nA m := by simp at hc; omega
    refine .done _ (.inl ⟨hpc1, b1, h2, (hm1.regs .rax _ aA).trans hax, (kpA .rbx (by simp) d1 hm1).trans h.rbx,
      (kpA .r12 (by simp) d1 hm1).trans h.r12, (kpA .r13 (by simp) d1 hm1).trans h.r13, ?_,
      (kpA .r15 (by simp) d1 hm1).trans h.r15, w1, t1, p1, ps1⟩)
    rw [show reg d1 .r14 = d1.regs.get64 .r14 from rfl, hm1.regs .r14 _ fA]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (reg st.data .r14) = _
    rw [h.r14, airA, airA, at', ConstraintsProveMax.addN]
    congr 2
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, w1, p1, t1, ps1⟩ := common _ d1 pc1 hm1 uB64 uB56 uB48 uB40 uB32 uB24 uB0 wwB rgB pB
      (kpB .rbp (by simp) d1 hm1)
    have hc : (!(CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 72)
        (reg st.data .rax)))) = false := hc1.1
    rw [hax, h.rbx, eqN (a := 72 * nA m) (b := 72 * (i + 1)) (by omega) (by omega)] at hc
    have h2 : i + 1 = nA m := by simp at hc; omega
    refine .done _ (.inr ⟨hpc1, b1, ?_, ?_, (kpB .r13 (by simp) d1 hm1).trans h.r13,
      (kpB .r15 (by simp) d1 hm1).trans h.r15, w1, ⟨by simp [airsOf], fun t ht => ?_, fun t ht => ?_⟩, p1, ps1⟩)
    · exact (hm1.regs .rax _ aB).trans h.r15
    · exact (hm1.regs .rbx _ bB).trans (h.r12.trans rfl)
    · have hlen : t < (airsOf m).length := by simp [airsOf]; omega
      have e : ((airsOf m).map Tab.new).getD t tab0 = Tab.new ((airsOf m).getD t tab0.air) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
          Option.getD_some]
      rw [e]
      exact t1 t (by omega)
    · have hlen : t < (airsOf m).length := by simp [airsOf]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen, Option.map_some,
        Option.getD_some, Tab.new, Option.isSome_none, Bool.false_eq_true, false_iff, Nat.not_lt]
      exact le_maxTau (List.getElem_mem hlen)

end

end

end X86.Pilot.ConstraintsProveInit
