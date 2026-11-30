module

public import X86.Pilot.ConstraintsProveTailKit
import all X86.Pilot.ConstraintsProveWalksW
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: a table's new weight stored (735 to 737)

Walk `w735t`: the weight's product (RAX, RDX) to table `t`'s words 56 and 64, so table `t` is bound (`bindStep`): `T737`
with the tables `< t + 1` bound.
-/

namespace X86.Pilot.ConstraintsProveTail1

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProvePolyKit X86.Pilot.ConstraintsProveBindDefs
open X86.Code.F.Constraints_prove
open X86.Pilot.ConstraintsProveWalksW (w735t w735t_ok S735t)
open X86.Pilot.ConstraintsProveAccum2 (pair_lohi)
open X86.Pilot.ConstraintsProveRoundHead (pow_dvd8)
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- Table `t`'s new weight binds it. -/
theorem eTabs_set (m : MachineData) (j : Nat) (s : RS) (r : V) {t : Nat} (ht : t < nA m)
    (hs : s.tabs.length = nA m) :
    (eTabs m j s r t).set t { List.getD (eTabs m j s r t) t tab0 with
      weight := mulE ((tabsAt m j s (nA m)).getD t tab0).weight (facOf m j r ((tabsAt m j s (nA m)).getD t tab0)) } =
      (nextOf m j s r).tabs.take (t + 1) ++ (tabsAt m j s (nA m)).drop (t + 1) := by
  have hN : (nextOf m j s r).tabs.length = nA m := by
    rw [next_tabs m j s r hs, List.length_map, tabsAt_len m j s hs]
  have hl : ((nextOf m j s r).tabs.take t).length = t := by rw [List.length_take]; omega
  have hT : t < (tabsAt m j s (nA m)).length := by rw [tabsAt_len m j s hs]; exact ht
  have hg : (eTabs m j s r t).getD t tab0 = boundTab (mOf m j) r ((tabsAt m j s (nA m)).getD t tab0) := by
    unfold eTabs
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
    rfl
  have hn : (nextOf m j s r).tabs[t]? = some (bindStep (mOf m j) ((zetaOf m).getD (mOf m j) 0) r
      ((tabsAt m j s (nA m)).getD t tab0)) := by
    simp only [next_tabs m j s r hs, List.getElem?_map, List.getElem?_eq_getElem hT, Option.map_some,
      List.getD_eq_getElem?_getD, Option.getD_some]
  rw [bindStep_eq] at hn
  rw [hg]
  unfold eTabs
  rw [List.set_append_right _ _ (by omega), hl, Nat.sub_self, List.set_cons_zero, List.take_add_one, hn,
    Option.toList_some, List.append_assoc, List.singleton_append]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The weight stored** (737): the next table at R14, `72 (nA - t)` in RBX, the variable in R15, `r`'s high limb in
R12; tables `< t + 1` bound. -/
structure T737 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (r : V) (t : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 737)
  bd : Body K m st
  lt : j < nOf m
  tl : t < nA m
  sl : s.tabs.length = nA m
  r14 : reg st.data .r14 = tabA tp (t + 1)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (72 * (nA m - t))
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  r12 : reg st.data .r12 = FieldPowers.hi r
  ws : WordsAt st.data.dmem (G m) (wsB m tp j s r)
  rd : InRounds K m tp st.data.dmem ((nextOf m j s r).tabs.take (t + 1) ++ (tabsAt m j s (nA m)).drop (t + 1))
    (fun _ => mOf m j) (fun i => if i < t + 1 then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) (nextOf m j s r).eqr
    (nextOf m j s r).chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j - 1) (nextOf m j s r)) (psAt m st.data.dmem)

/-- **735 to 737**: the weight stored. -/
theorem to737 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc D m) {tp : BitVec 64} {j : Nat} {s : RS} {r : V}
    {t : Nat} {st : MachineState} (h : E735 k K m tp j s r t st) : Eventually stepX (T737 k K m tp j s r t) st := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hR := h.rd
  have htl := h.tl
  have hT : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hR.hp.map _ hT).2
  have e2 : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := part_ok (B := tp) (N := 72 * nA m) (b := tabA tp t) (n := 72) (hR.hp.map _ hT).1 htn
    (Kept.refl _) (by omega) (by omega)
  have hS2 : Apart tp (72 * nA m) (W K m) (stack + K + 8) :=
    blk_wr hR.hp hT (w := Stack K m) (by simp [wrL]) (by show 72 * nA m ≠ 0; omega)
      (by show stack + K + 8 ≠ 0; omega)
  have a01 : Apart (R0 m) 832 (tabA tp t) 72 := by unfold Apart at hS2 ⊢; rw [e2]; omega
  let E := Env.ofMachine st.data [(R0 m, 832), (tabA tp t, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact a01)
      (List.pairwise_singleton _ _))
  have hm : Match E S735t st.data := by
    have h0 : Match E (init [832, 72] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := tabA tp t) (n := 72) rfl]; exact h.r13.trans (BitVec.add_zero _).symm
  ok_split w735t_ok with kp sp m56 m64 ww rg
  refine walk_then hp w735t hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  have kp' : ∀ q ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15],
      reg d1 q = reg st.data q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kp q hq))
  have hf : SameOutside st.data.dmem d1.dmem
      (fun q => (tabA tp t).toNat + 56 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 72) :=
    (frR hm1 hwf ww (r := 1) rfl (by decide)).mono fun q ⟨p, hp, a, b⟩ => by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨a, b⟩
  have hX : ∀ q, (tabA tp t).toNat + 56 ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 72 →
      InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hq => by
    rw [e2] at hq
    rw [inRange_iff htn]
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    exact ⟨by omega, by omega⟩
  have hk : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hsp : rspOf d1 = G m := (hm1.regs .rsp _ sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
  have hwd : ∀ o, o + 8 ≤ 72 → word d1.dmem (tabA tp t + BitVec.ofNat 64 o) = (loadSym w735t.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 72) (by rw [rg]; rfl) rfl ho
  have hv : word128 d1.dmem (at' (tabA tp t) 56) =
      mulE ((tabsAt m j s (nA m)).getD t tab0).weight (facOf m j r ((tabsAt m j s (nA m)).getD t tab0)) := by
    show pair (word d1.dmem (at' (tabA tp t) 56 + BitVec.ofNat 64 8)) (word d1.dmem (at' (tabA tp t) 56)) = _
    rw [show at' (tabA tp t) 56 + BitVec.ofNat 64 8 = tabA tp t + BitVec.ofNat 64 64 by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add], show at' (tabA tp t) 56 = tabA tp t + BitVec.ofNat 64 56
      from rfl, hwd 64 (by decide), hwd 56 (by decide), m56, m64]
    show pair (reg st.data .rdx) (reg st.data .rax) = _
    rw [h.rdx, h.rax, pair_lohi]
  have h8 : ∀ i, 8 < (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i →
      8 ∣ (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) i := fun i hr => by
    by_cases hi : i ≤ t <;> simp only [hi, ↓reduceIte] at hr ⊢ <;> exact pow_dvd8 hr
  have hR1 := inRounds_tw hpre hR h8 htl hf (fun q hq => hq) hk hv
  rw [eTabs_set m j s r htl h.sl] at hR1
  have e3 : (fun i => if i ≤ t then 2 ^ (mOf m j) else 2 ^ (nOf m - j)) =
      fun i => if i < t + 1 then 2 ^ (mOf m j) else 2 ^ (nOf m - j) :=
    funext fun i => by simp only [Nat.lt_add_one_iff]
  rw [e3] at hR1
  refine .done _ ⟨hpc1, body_blk hpre hB hR.hp hT hf hX hk hm1.df hsp ((kp' .rbp (by simp)).trans hB.rbp), h.lt,
    htl, h.sl, (kp' .r14 (by simp)).trans h.r14, (kp' .rbx (by simp)).trans h.rbx,
    (kp' .r15 (by simp)).trans h.r15, (kp' .r12 (by simp)).trans h.r12,
    ConstraintsProveInit.ws_blk hpre hR.hp hT h.ws (by simp [wsB, wsN, eW]) hf hX, hR1, ?_⟩
  show Cont _ _ _ (psAt m d1.dmem)
  rw [show psAt m d1.dmem = psAt m st.data.dmem from
    StackOpenPs.psOf_congr fun q hq => hf q fun hx => hR.hp.ps _ hT q hq (hX q hx)]
  exact h.cont

end

end

end X86.Pilot.ConstraintsProveTail1
