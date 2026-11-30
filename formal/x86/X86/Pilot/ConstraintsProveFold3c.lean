module

public import X86.Pilot.ConstraintsProveFold3b
public import X86.Pilot.ConstraintsProveFoldTail1
import all X86.Pilot.ConstraintsProveWalksG
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the unpacked state's header copied (722 to 735)

Walk `w722`: `unpack`'s vector (frame 320 to 344) copied into table `t`'s first 24 bytes, then the weight and
`1 + zeta_m + r` to `field::mul`. The write splits in two (`midM`): the header (table `t` bound at eight rows, the
rounds by `inRounds_swap`, the owned blocks permuted into `blks`), then the return address.
-/

namespace X86.Pilot.ConstraintsProveFold3c

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs
open X86.Pilot.ConstraintsProveFoldKit X86.Pilot.ConstraintsProveFold3Kit X86.Pilot.ConstraintsProveFold3Defs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksG (w722 w722_ok S722)
open X86.Pilot.ConstraintsProveFoldTail1 (rows_h8 rowsB_h8)
open X86.Pilot.ConstraintsProveAccum2 (pair_lohi)
open X86.Pilot.ConstraintsProveAccumDefs (after_mul)
open X86.Pilot.ConstraintsProveInit (addB)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- A table's width is at most `2^50`. -/
theorem width_le {K Kc D : Nat} [XHost] [AllocModel] {m : MachineData} (hpre : Pre K Kc D m) {t : Nat}
    (ht : t < nA m) : (airAt m.dmem (airA m t)).form.width ≤ 2 ^ 50 := by
  have ha : airAt m.dmem (airA m t) ∈ airsOf m := List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  have h := (hpre.airs _ ha).sz
  have := Nat.one_le_two_pow (n := (airAt m.dmem (airA m t)).tau)
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) h

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **From the old state's `free`** (722 to 735). -/
theorem from722Ok {k : Nat} : From722Ok k K Kc D := by
  intro hp hc m hpre tp j s r t d0 st0 st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hn32 := hpre.n32
  have htl := h.g.tl
  have hlt := h.g.lt
  have hH := h.hp
  have hTm : (tp, 72 * nA m) ∈ (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) :: restB m d0 tp t := by
    simp [restB]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hH.map _ hTm).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hH.map _ hTm).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hH hTm (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) (Host.addrOf (k + 735)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hld : ∀ o, o + 8 ≤ 72 → (Sym.load 1 o 8).eval E = word st.data.dmem (at' (tabA tp t) o) := fun o ho =>
    load_eq (m := st.data) (r := 1) (off := o) (vars := fun _ => 0) (ret := (Host.addrOf (k + 735)).toBitVec)
      rfl m1 ho
  have hl0 : ∀ o, o + 8 ≤ 832 → (Sym.load 0 o 8).eval E = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (m := st.data) (r := 0) (off := o) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 735)).toBitVec) rfl m0 ho
  have hm : Match E S722 st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  -- Table `t` at `d0`.
  have hTw := wrF_tab hpre h.g.rd0 htl h.g.ne0 h.g.bo0 h.fr
  have hgt : ((l656 m j s r t).set t (tabH r (tbOf m j s t))).getD t tab0 = tabH r (tbOf m j s t) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [l656_len m j s r htl h.g.sl]; exact htl),
      Option.getD_some]
  have hT0 := h.g.rd0.tabs.tab t htl
  rw [hgt] at hT0
  have hrow : rows656 m j t t = 2 ^ (mOf m j + 1) := by
    unfold rows656 mOf
    simp only [Nat.lt_irrefl, ↓reduceIte]
    congr 1
    omega
  rw [hrow] at hT0
  have e1 : (tabH r (tbOf m j s t)).state = some (halfSt r st0) := by simp [tabH, h.g.hs0]
  obtain ⟨-, -, -, n3⟩ : word d0 (tabA tp t) ≠ BitVec.allOnes 64 ∧ lenAt d0 (tabA tp t) ≤ capAt d0 (tabA tp t) ∧
      (ptrAt d0 (tabA tp t)).toNat % 32 = 0 ∧ StateAt d0 (ptrAt d0 (tabA tp t)) (lenAt d0 (tabA tp t))
        (tbOf m j s t).air.form.width (2 ^ (mOf m j + 1)) (halfSt r st0) := by
    have := hT0.state
    rw [e1] at this
    exact this
  have hW : wOf m j s t ≤ 2 ^ 50 := by
    have ha : (tbOf m j s t).air = airAt m.dmem (airA m t) := hT0.air
    unfold wOf; rw [ha]; exact width_le hpre htl
  have hW1 : 1 ≤ wOf m j s t := by unfold wOf Form.width; omega
  ok_split w722_ok with kp1 ax1 cx1 dx1 si1 di1 sp1 r141 _ra1 m8 m0' m16 ww1 rg1
  refine walk_then hp w722 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have kp : ∀ q ∈ [Reg64.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], reg d1 q = reg st.data q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp1 q hq))
  let XT : BitVec 64 → Prop := fun q => (tabA tp t).toNat ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24
  have hf : SameOutside st.data.dmem d1.dmem fun q => XT q ∨ Xof m [(0, 24, 32)] q :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        exact .inr ⟨(0, 24, 32), List.mem_singleton_self _, h1, h2⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        exact .inl ⟨by omega, h2⟩
  have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
  obtain ⟨hfa, hfb⟩ := so_split hf
  obtain ⟨hka, hkb⟩ := kept_split (X := XT) hk
  have hXT : ∀ q, XT q → InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    have hq' : (tabA tp t).toNat ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24 := hq
    rw [e2] at hq'
    rw [inRange_iff htn]
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    exact ⟨by omega, by omega⟩
  let dm := midM st.data.dmem d1.dmem XT
  have hBm : Body K m ⟨{ st.data with dmem := dm }, st.pc⟩ :=
    body_blk hpre hB hH hTm hfa hXT hka rfl hB.rsp hB.rbp
  -- Table `t`'s words at `dm`.
  have hwlo : ∀ o, o + 8 ≤ 24 → word dm (at' (tabA tp t) o) = word d1.dmem (at' (tabA tp t) o) := fun o ho =>
    word_congr fun i hi => midM_in (X := XT) ⟨by
      rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega, by
      rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hwhi : ∀ o, o + 8 ≤ 72 → 24 ≤ o → word dm (at' (tabA tp t) o) = word d0 (at' (tabA tp t) o) :=
    fun o ho h24 => (word_congr fun i hi => midM_out (X := XT) fun hx => by
      have hx' : (tabA tp t).toNat ≤ _ ∧ _ < (tabA tp t).toNat + 24 := hx
      rw [at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at hx'
      omega).trans (hTw t htl o ho (.inr h24))
  have hd1 : ∀ o, o + 8 ≤ 24 → (loadSym w722.S0.mem 1 o 8).eval E = word d1.dmem (at' (tabA tp t) o) :=
    fun o ho => (hm1.word hwf (r := 1) (sz := 72) (by rw [rg1]; rfl) rfl (by omega)).symm
  have hcap : word dm (tabA tp t) = BitVec.ofNat 64 (8 * wOf m j s t) := by
    rw [show tabA tp t = at' (tabA tp t) 0 from (add_ofNat_zero _).symm, hwlo 0 (by decide), ← hd1 0 (by decide),
      m0', hl0 352 (by decide), show R0 m + BitVec.ofNat 64 352 = fa m 320 from r0_add m 320]
    exact h.vcap
  have hptr : ptrAt dm (tabA tp t) = ptrAt st.data.dmem (fa m 320) := by
    show word dm (at' (tabA tp t) 8) = word st.data.dmem (fa m 320 + BitVec.ofNat 64 8)
    rw [hwlo 8 (by decide), ← hd1 8 (by decide), m8, hl0 360 (by decide), fa_add,
      show R0 m + BitVec.ofNat 64 360 = fa m 328 from r0_add m 328]
  have hlen : lenAt dm (tabA tp t) = 8 * wOf m j s t := by
    show (word dm (at' (tabA tp t) 16)).toNat = _
    rw [hwlo 16 (by decide), ← hd1 16 (by decide), m16, hl0 368 (by decide),
      show R0 m + BitVec.ofNat 64 368 = fa m 336 from r0_add m 336, h.vlen, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  -- Table `t` bound at eight rows.
  have hP := h.nal
  have hcap0 : capAt dm (tabA tp t) = 8 * wOf m j s t := by
    unfold capAt; rw [hcap, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hl0' : (st0.map (foldCol r)).length = wOf m j s t := by
    have := n3.1
    unfold halfSt at this
    rw [List.length_map] at this
    rw [List.length_map]; exact this
  have hst0l : st0.length = wOf m j s t := by have := hl0'; rwa [List.length_map] at this
  have hcl : ∀ c < wOf m j s t, (st0.getD c []).length = 16 := by
    intro c hcw
    have := n3.2.1 c hcw
    unfold halfSt at this
    rw [getD_map_lt (l := st0) (f := halfCol r) (c := c) (by omega) [] [], halfCol_len] at this
    rw [this, show mOf m j + 1 = 4 by rw [h.g.h3]]
  have hBn : ∀ c < wOf m j s t, ∀ i < 8, word128 dm (at' (ptrAt st.data.dmem (fa m 320))
      (128 * (i * wOf m j s t + c))) = stAt (st0.map (foldCol r)) c i := by
    intro c hcw i hi
    have hs := hH.sep
    unfold ADCallees.Sep at hs
    have hA := (List.pairwise_cons.mp hs).1 (tp, 72 * nA m) (List.mem_append_left _ (by simp [restB]))
    have hnb := (hH.map _ List.mem_cons_self).2
    have e1 : (i + 1) * wOf m j s t ≤ 8 * wOf m j s t := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at e1
    have hkb : KeepB st.data.dmem dm (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) :=
      keepB_apart hfa hXT htn hnb fun a b => hA a b
    rw [show at' (ptrAt st.data.dmem (fa m 320)) (128 * (i * wOf m j s t + c)) =
      (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)).1 + BitVec.ofNat 64 (128 * (i * wOf m j s t + c))
      from rfl, keepB_word128 hnb hkb (by simp only; omega)]
    exact h.vals c hcw i hi
  have hTb : TabAt m.dmem dm (tabA tp t) (airA m t) ((tbOf m j s t).bind r) (2 ^ mOf m j) := by
    have w128 : word128 dm (at' (tabA tp t) 56) = word128 d0 (at' (tabA tp t) 56) := by
      unfold word128
      have e : at' (tabA tp t) 56 + BitVec.ofNat 64 8 = at' (tabA tp t) 64 := by
        simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e, hwhi 56 (by decide) (by decide), hwhi 64 (by decide) (by decide)]
    have e3 : ((tbOf m j s t).bind r).state = some (st0.map (foldCol r)) := by simp [Tab.bind, h.g.hs0]
    refine ⟨hT0.air, (hwhi 24 (by decide) (by decide)).trans hT0.form,
      ⟨(hwhi 32 (by decide) (by decide)).trans hT0.cols.1, (hwhi 40 (by decide) (by decide)).trans hT0.cols.2⟩,
      (hwhi 48 (by decide) (by decide)).trans hT0.tau, w128.trans hT0.weight, ?_⟩
    rw [e3]
    refine ⟨fun he => ?_, by rw [hlen, hcap0]; exact Nat.le_refl _, by rw [hptr]; exact hP, ?_⟩
    · rw [hcap] at he
      have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)] at this
      omega
    · rw [hptr, hlen, h.g.h3]
      refine ⟨hl0', fun c hcw => ?_, ?_⟩
      · have hcw' : c < wOf m j s t := hcw
        rw [getD_map_lt (l := st0) (f := foldCol r) (c := c) (by omega) [] [], foldCol_len, hcl c hcw']
      · simp only [show (2 : Nat) ^ 3 = 8 from rfl, Nat.lt_irrefl, ↓reduceIte]
        exact ⟨rfl, fun c hcw i hi => hBn c hcw i hi⟩
  -- The rounds at `dm`.
  have hf0 : SameOutside d0 dm (WrF K m tp t d0) := (h.fr.trans hfa).mono fun q hq => hq.elim id fun hx => .inl hx
  have hfw := wrF_frame hpre h.g.rd0 h.g.ko0 htl h.g.ne0 hf0
  have hTw' := wrF_tab hpre h.g.rd0 htl h.g.ne0 h.g.bo0 hf0
  have hne' : word dm (tabA tp t) ≠ BitVec.allOnes 64 := fun he => by
    rw [hcap] at he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_allOnes, Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hw08 : ∀ i, i < nA m → i ≠ t → word dm (tabA tp i) = word d0 (tabA tp i) ∧
      word dm (tabA tp i + BitVec.ofNat 64 8) = word d0 (tabA tp i + BitVec.ofNat 64 8) := fun i hi hit => by
    have h0 := hTw' i hi 0 (by decide) (.inl hit)
    rw [at', add_ofNat_zero] at h0
    exact ⟨h0, hTw' i hi 8 (by decide) (.inl hit)⟩
  have hL1 : stBlksIn dm tp 0 t = stBlksIn d0 tp 0 t :=
    stBlksIn_congr fun i _ h2 => hw08 i (by omega) (by omega)
  have hL2 : stBlksIn dm tp (t + 1) (nA m) = stBlksIn d0 tp (t + 1) (nA m) :=
    stBlksIn_congr fun i h1 h2 => hw08 i h2 (by omega)
  have hbv : ∀ o, (o = 472 ∨ o = 584) → blkR dm (fa m o) 16 = blkR d0 (fa m o) 16 := by
    intro o ho
    have hp : ∃ r ∈ protR, r.1 ≤ o ∧ o + 16 ≤ r.2 := by rcases ho with rfl | rfl <;> decide
    obtain ⟨rr, hrr, a, b⟩ := hp
    have hc : capAt dm (fa m o) = capAt d0 (fa m o) := congrArg BitVec.toNat (hfw o ⟨rr, hrr, a, by omega⟩)
    have hp' : ptrAt dm (fa m o) = ptrAt d0 (fa m o) := by
      unfold ptrAt; rw [fa_add]; exact hfw _ ⟨rr, hrr, by omega, by omega⟩
    unfold blkR blkAt
    rw [hc, hp']
  have hbt : blkR dm (tabA tp t) 128 = (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)) := by
    have hc0 : 8 * wOf m j s t ≠ 0 := by omega
    unfold blkR blkAt
    rw [hptr, hcap0]
    simp only [hc0, ↓reduceIte, Nat.mul_comm]
  have hHm : Heap K m dm (blks m dm tp) := by
    have h1 := heap_blk hH hTm hfa hXT hka
    rw [blks_split (m := m) htl hne', hL1, hL2, hbv 472 (.inl rfl), hbv 584 (.inr rfl), hbt]
    refine heap_perm h1 ?_
    have := (List.perm_middle (a := (ptrAt st.data.dmem (fa m 320), 128 * (8 * wOf m j s t)))
      (l₁ := [(tp, 72 * nA m), blkR d0 (fa m 472) 16, blkR d0 (fa m 584) 16] ++ stBlksIn d0 tp 0 t)
      (l₂ := stBlksIn d0 tp (t + 1) (nA m))).symm
    simp only [List.append_assoc] at this
    exact this
  have hlvm : ∀ q, (d0.get? q).isSome → q ≠ (blkR d0 (tabA tp t) 128).1 → live dm q = live d0 q := by
    intro q hq hne
    refine Eq.trans ?_ (h.lv q hq hne)
    exact live_eq hfa (fun i hi hx => blk_reg hH hTm (hXT _ hx)
      (by rw [inRange_iff AllocModel.base_nw]; have := AllocModel.base_nw; unfold NoWrap at this
          rw [toNat_add_ofNat _ _ (by omega)]; omega)) q
  have hjb : ((tbOf m j s t).bind r).state.isSome ↔ mOf m j < ((tbOf m j s t).bind r).air.tau :=
    ⟨fun _ => h.g.joins, fun _ => by simp [Tab.bind, h.g.hs0]⟩
  have hrw : ∀ i, i ≠ t → (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i = rows656 m j t i := by
    intro i hi
    unfold rows656
    by_cases h1 : i < t
    · simp only [h1, show i ≤ t by omega, ↓reduceIte]
    · simp only [h1, show ¬ i ≤ t by omega, ↓reduceIte]
  have hRm := inRounds_swap hpre h.g.rd0 h.g.ko0 (rows_h8 m j t) htl h.g.ne0 h.g.bo0 hf0 hlvm
    (rows' := fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) (by simpa using hTb) hjb hrw hHm
  have hbt' : boundTab (mOf m j) r (tbOf m j s t) = (tbOf m j s t).bind r := by
    simp only [boundTab, h.g.joins, ↓reduceIte]
  rw [List.set_set, ← hbt', ← eTabs_eq m j s r htl h.g.sl] at hRm
  -- `field::mul`.
  have hsp1 : rspOf d1 = R0 m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 24)
  have hXl : ∀ q, Xof m [(0, 24, 32)] q → Lo K m q := fun q hq => xof_lo hpre (by decide) hq
  obtain ⟨hP1, hQ⟩ := mul_call hpre hBm hfb hXl hkb hsp1
  have hTwt : word128 st.data.dmem (at' (tabA tp t) 56) = (tbOf m j s t).weight := by
    have e : at' (tabA tp t) 56 + BitVec.ofNat 64 8 = at' (tabA tp t) 64 := by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold word128
    rw [e, hTw t htl 56 (by decide) (.inr (by decide)), hTw t htl 64 (by decide) (.inr (by decide)), ← e]
    exact hT0.weight
  have pa : pair (reg d1 .rsi) (reg d1 .rdi) = (tbOf m j s t).weight := by
    rw [show reg d1 .rsi = _ from hm1.regs .rsi _ si1, show reg d1 .rdi = _ from hm1.regs .rdi _ di1,
      hld 64 (by decide), hld 56 (by decide), ← hTwt]
    show _ = pair (word st.data.dmem (at' (tabA tp t) 56 + BitVec.ofNat 64 8))
      (word st.data.dmem (at' (tabA tp t) 56))
    simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfac : facOf m j r (tbOf m j s t) = oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r := by
    simp only [facOf, h.g.joins, ↓reduceIte]
  have pb : pair (reg d1 .rcx) (reg d1 .rdx) = facOf m j r (tbOf m j s t) := by
    rw [show reg d1 .rcx = _ from hm1.regs .rcx _ cx1, show reg d1 .rdx = _ from hm1.regs .rdx _ dx1,
      hl0 56 (by decide), hl0 96 (by decide), show R0 m + BitVec.ofNat 64 56 = G m + BitVec.ofNat 64 24 from
      r0_add m 24, show R0 m + BitVec.ofNat 64 96 = G m + BitVec.ofNat 64 64 from r0_add m 64,
      h.ws (24, FieldPowers.hi (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r)) (by simp [wsB, eW]),
      h.ws (64, FieldPowers.lo (oneE ^^^ (zetaOf m).getD (mOf m j) 0 ^^^ r)) (by simp [wsB, eW]), pair_lohi, hfac]
  refine call_leaf hpc1 hc.mul hP1 fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hd2, hax, hdx, hsv⟩ := hQ st2.data hq2
  rw [pa, pb] at hax hdx
  obtain ⟨hB2, hf2, hk2⟩ := after_mul (pc := st2.pc) hpre hBm (by decide) hfb hkb hm1.df hsp1 (kp .rbp (by simp))
    hd2 hsv hsp2
  have cs : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv.1
  have hR2 := inRounds_walk hpre hRm (rowsB_h8 m j t) (by decide) hf2 hk2 hBm.psSt
  have hwm : WordsAt dm (G m) (wsB m tp j s r) :=
    ConstraintsProveInit.ws_blk hpre hH hTm h.ws (by simp [wsB, wsN, eW]) hfa hXT
  refine .done _ ⟨hpc2, hB2, h.g.lt, htl, h.g.sl, ?_, ?_, ?_, ?_, ?_, hax, hdx,
    wordsAt_miss hpre hwm hf2 (os := [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32]) rfl
      (by decide), hR2, ?_⟩
  · rw [cs .r13 rfl, kp .r13 (by simp)]; exact h.r13
  · rw [cs .r14 rfl, show reg d1 .r14 = _ from hm1.regs .r14 _ r141]
    show BinOp.apply .add .W64 (reg st.data .r13) (BitVec.ofNat 64 72) = _
    rw [addB, h.r13]
    simp only [tabA, at', BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, Nat.mul_one]
  · rw [cs .rbx rfl, kp .rbx (by simp)]; exact h.rbx
  · rw [cs .r15 rfl, kp .r15 (by simp)]; exact h.r15
  · rw [cs .r12 rfl, kp .r12 (by simp)]; exact h.r12
  · show Cont _ _ _ (psAt m st2.data.dmem)
    rw [ps_lo hBm hf2 hXl, show psAt m dm = psAt m st.data.dmem from
      StackOpenPs.psOf_congr fun q hq => hfa q fun hx => hH.ps _ hTm q hq (hXT q hx)]
    exact h.cont

end

end

end X86.Pilot.ConstraintsProveFold3c
