module

public import X86.Pilot.ConstraintsProveKit
public import X86.Pilot.ConstraintsProveWalksA
import all X86.Pilot.ConstraintsProveWalksA
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: `n`'s loop (`MaxOk`)

Walk `w36`: the next air's `tau` loaded through RCX (region 1, a word of the airs), the maximum kept in R12 by a
`cmova`, RCX past the air, the count in RAX decremented; to 36 while it is nonzero, else to 44. Nothing is written.
-/

namespace X86.Pilot.ConstraintsProveMax

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs X86.Pilot.ConstraintsProveCuts
open X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveWalksA
open X86.Code.F.Constraints_prove
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

/-- The maximum's step: one more air. -/
theorem maxTau_take_succ (l : List Air) {i : Nat} (hi : i < l.length) :
    maxTau (l.take (i + 1)) = max (maxTau (l.take i)) (l.getD i ⟨0, [], ⟨0, [], []⟩⟩).tau := by
  unfold maxTau
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.foldl_append]
  simp [List.getElem?_eq_getElem hi]

/-- `cmova`'s maximum of two numbers below `2 ^ 64`. -/
theorem cmovaMax {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))) = true then BitVec.ofNat 64 a
      else BitVec.ofNat 64 b) = BitVec.ofNat 64 (max a b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp [h, Nat.max_eq_right (Nat.le_of_lt h)]
  · by_cases h' : a = b
    · subst h'; simp
    · have : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = false := by
        rw [beq_eq_false_iff_ne]
        intro he
        have := congrArg BitVec.toNat he
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact h' this
      simp [h, this, Nat.max_eq_left (by omega : b ≤ a)]

/-- `x - b` without borrow. -/
theorem subN {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
  omega

/-- An equality test of two numbers below `2 ^ 64`. -/
theorem eqN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A pointer moved on by `c`. -/
theorem addN (a : BitVec 64) (c o : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (a + BitVec.ofNat 64 o) = a + BitVec.ofNat 64 (o + c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem foldl_max_le {xs : List Nat} {acc B : Nat} (h0 : acc ≤ B) (h : ∀ x ∈ xs, x ≤ B) : xs.foldl max acc ≤ B := by
  induction xs generalizing acc with
  | nil => exact h0
  | cons x xs ih => exact ih (Nat.max_le.mpr ⟨h0, h x (by simp)⟩) fun y hy => h y (by simp [hy])

theorem maxTau_le {l : List Air} {B : Nat} (h : ∀ a ∈ l, a.tau ≤ B) : maxTau l ≤ B :=
  foldl_max_le (Nat.zero_le _) fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Air `j`'s `tau`, as the entry's word. -/
theorem tau_word (m : MachineData) {j : Nat} (hj : j < nA m) :
    ((airsOf m).getD j ⟨0, [], ⟨0, [], []⟩⟩).tau = (word m.dmem (airP m + BitVec.ofNat 64 (88 * j + 80))).toNat := by
  simp only [airsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, airAt, airA, at', BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [XHost] [AllocModel]

/-- **`n`'s loop** (36 to 36 or 44). -/
theorem maxOk {k K Kc D : Nat} : MaxOk k K Kc D := by
  intro hp _ m hpre i st h
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  obtain ⟨r1, r2⟩ := r0_in hpre
  have hB := h.bd
  have hlt := h.lt
  have hA : (airP m, 88 * nA m) ∈ roL m := by simp [roL]
  have hro : (airP m).toNat + 88 * nA m ≤ 2 ^ 64 := (hpre.roMap _ hA).2
  obtain ⟨m0, n0⟩ := r0_map hpre hB.ko
  obtain ⟨m1, n1⟩ := ro_map hpre hB.ko hA (o := 88 * (i + 1) + 80) (n := 8) (by decide) (by omega)
  have hS : Apart (airP m) (88 * nA m) (W K m) (stack + K + 8) :=
    hpre.roSep _ hA (Stack K m) (by simp [wrL]) (by omega) (by show stack + K + 8 ≠ 0; omega)
  have e1 : (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80)).toNat = (airP m).toNat + (88 * (i + 1) + 80) :=
    toNat_add_ofNat _ _ (by omega)
  have a01 : Apart (R0 m) 832 (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80)) 8 := by
    unfold Apart at hS ⊢
    rw [e1]
    omega
  let E := Env.ofMachine st.data [(R0 m, 832), (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80), 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩
    (List.Pairwise.cons (fun _ h => by rw [List.mem_singleton] at h; subst h; exact a01) (List.pairwise_singleton _ _))
  have hm : Match E S36 st.data := by
    have h0 : Match E (init [832, 8] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans ((eval_ptr rfl 32).trans (r0_32 m)).symm, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := R0 m) (n := 832) rfl]; omega
    · rw [Env.base_eq (b := airP m + BitVec.ofNat 64 (88 * (i + 1) + 80)) (n := 8) rfl]
      exact h.rcx.trans (BitVec.add_zero _).symm
  -- The loaded `tau`: air `i + 1`'s, kept since the entry.
  have hfr := hB.fr
  have hld : (Sym.load 1 0 8).eval E = word m.dmem (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80)) := by
    have h1 := load_eq (m := st.data) (r := 1) (off := 0) (vars := fun _ => 0) (ret := 0)
      (R := [(R0 m, 832), (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80), 8)]) rfl m1 (by decide)
    rw [BitVec.add_zero] at h1
    refine h1.trans ?_
    have h2 := ro_word hpre hfr hA (o := 88 * (i + 1) + 80) (by omega)
    exact h2
  ok_split w36_ok with h_kp h_ax h_cx h_dx h_sp h_12 h_mem h_rg
  have hw : writesWithin w36.S0 [] = true := by simp [writesWithin, h_mem]
  have hL : (word m.dmem (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80))).toNat < 2 ^ 64 := BitVec.isLt _
  have hT : tauMax m (i + 1) < 2 ^ 64 := by
    have : tauMax m (i + 1) ≤ 40 :=
      maxTau_le fun a ha => (hpre.airs a (List.mem_of_mem_take ha)).tau
    omega
  have hmax : tauMax m (i + 2) =
      max (tauMax m (i + 1)) (word m.dmem (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80))).toNat := by
    unfold tauMax
    rw [maxTau_take_succ _ (by simp [airsOf]; omega), tau_word m (by omega)]
  -- What both leaves share.
  have leaf : ∀ (d1 : MachineData) (pc : Int64), Match E w36.S0 d1 →
      Body K m ⟨d1, pc⟩ ∧ WordsAt d1.dmem (G m) (ws0 m) ∧ Heap K m d1.dmem [] ∧
      reg d1 .rax = BinOp.apply .sub .W64 (BitVec.ofNat 64 (nA m - 1 - i)) (BitVec.ofNat 64 1) ∧
      reg d1 .rcx = at' (airP m) (88 * (i + 1 + 1) + 80) ∧ reg d1 .r12 = BitVec.ofNat 64 (tauMax m (i + 2)) ∧
      reg d1 .r14 = airP m ∧ reg d1 .r15 = BitVec.ofNat 64 (nA m) ∧ psAt m d1.dmem = s0 m := by
    intro d1 pc hm1
    have hf1 : SameOutside st.data.dmem d1.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf hw).mono fun _ ⟨_, hp, _⟩ => absurd hp List.not_mem_nil
    have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
    have kp : ∀ q ∈ [Reg64.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15],
        d1.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h_kp q hq))
    have hsp1 : rspOf d1 = G m := (hm1.regs .rsp _ h_sp).trans ((eval_ptr rfl 32).trans (r0_32 m))
    refine ⟨body_lo hpre hB hf1 (fun _ h => h.elim) hk1 hm1.df hsp1 ((kp .rbp (by simp)).trans hB.rbp),
      h.ws.keep hf1 (fun _ _ _ _ h => h), heap_lo hpre h.hp hf1 (fun _ h => h.elim) hk1 hB.psSt, ?_, ?_, ?_,
      (kp .r14 (by simp)).trans h.r14, (kp .r15 (by simp)).trans h.r15,
      (ps_lo hB hf1 (fun _ h => h.elim)).trans h.ps⟩
    · rw [show reg d1 .rax = d1.regs.get64 .rax from rfl, hm1.regs .rax _ h_ax]
      show BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 1) = _
      rw [h.rax]
    · rw [show reg d1 .rcx = d1.regs.get64 .rcx from rfl, hm1.regs .rcx _ h_cx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (reg st.data .rcx) = _
      rw [h.rcx, at', addN]
      congr 2
    · rw [show reg d1 .r12 = d1.regs.get64 .r12 from rfl, hm1.regs .r12 _ h_12]
      show (if (!(CmpOp.apply .ult .W64 (reg st.data .r12) ((Sym.load 1 0 8).eval E)) &&
        !(CmpOp.apply .eq .W64 (reg st.data .r12) ((Sym.load 1 0 8).eval E))) = true then reg st.data .r12
        else (Sym.load 1 0 8).eval E) = _
      rw [h.r12, hld, toN (word m.dmem (airP m + BitVec.ofNat 64 (88 * (i + 1) + 80))), cmovaMax hT hL, hmax]
  refine walk_then hp w36 hwf (by walk_ret) h.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_,
    fun ⟨d1, pc1⟩ ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, w1, p1, ax1, cx1, r121, r141, r151, ps1⟩ := leaf d1 pc1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = true := hc1.1
    rw [h.rax, subN (by omega) (by omega), eqN (by omega) (by omega)] at hc
    have h2 : i + 2 < nA m := by simp at hc; omega
    refine .done _ (.inl ⟨hpc1, b1, by omega, ?_, cx1, r121, r141, r151, w1, p1, ps1⟩)
    rw [ax1, subN (by omega) (by omega)]
    congr 1
  · simp only [Stop.Ok] at hpc1
    obtain ⟨b1, w1, p1, -, -, r121, r141, r151, ps1⟩ := leaf d1 pc1 hm1
    have hc : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc1.1
    rw [h.rax, subN (by omega) (by omega), eqN (by omega) (by omega)] at hc
    have h2 : i + 2 = nA m := by simp at hc; omega
    refine .done _ (.inr ⟨hpc1, b1, by omega, ?_, r141, r151, w1, p1, ps1⟩)
    rw [r121]
    congr 1
    unfold nOf tauMax
    rw [show i + 2 = nA m from h2, List.take_of_length_le (by simp [airsOf])]

end

end

end X86.Pilot.ConstraintsProveMax
