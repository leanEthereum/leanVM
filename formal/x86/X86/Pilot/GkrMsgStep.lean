module

public import X86.Pilot.GkrMsgModel
public import X86.Spec.CallStep
public import X86.Code.F.Gkr_add_message_d8ca4e3e

/-!
# `gkr::add_message`: one step, a walk and its call

The frame's geometry (`gp`), the walks' environment (`env_ok`, the inputs' loads `ld1` to `ld3`), a walk's word as
a frame value (`wv_sound`), a point's walk start (`matchSW`), and the two steps every call takes: a walk to
`mul_unreduced` and its contract (`stepMul`), a walk to `reduce` and its contract (`stepRed`), each from a decided check
on the walk's leaf (`mulOk`, `redOk`).
-/

namespace X86.Pilot.GkrMsgStep

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

/-! ## Geometry -/

theorem geo {m : MachineData} (h : 4896 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 4800 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

theorem R_get (m : MachineData) {r : Nat} (hr : r < 5) :
    ∃ sz, (R m)[r]? = some (baseR m r, sz) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl⟩

theorem baseR0 (m : MachineData) : baseR m 0 = G m := rfl
theorem baseR1 (m : MachineData) : baseR m 1 = eqP m := rfl
theorem baseR2 (m : MachineData) : baseR m 2 = accP m := rfl
theorem baseR4 (m : MachineData) : baseR m 4 = SA m := rfl

section
variable [XHostV]

/-- The places as numbers. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (G m).toNat + 4800 ≤ (SA m).toNat ∧ (SA m).toNat + 48 = (rspOf m).toNat ∧
      (SA m).toNat + 56 ≤ (G m).toNat + 4896 ∧ (G m).toNat + 4896 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

/-- The inputs' places as numbers. -/
theorem nums {m : MachineData} (hpre : Pre m) :
    (eqP m).toNat + 128 ≤ 2 ^ 64 ∧ (accP m).toNat + 1024 ≤ 2 ^ 64 ∧ (grpP m).toNat + 1024 ≤ 2 ^ 64 ∧
      ((eqP m).toNat + 128 ≤ (G m).toNat ∨ (G m).toNat + 4896 ≤ (eqP m).toNat) ∧
      ((accP m).toNat + 1024 ≤ (G m).toNat ∨ (G m).toNat + 4896 ≤ (accP m).toNat) ∧
      ((grpP m).toNat + 1024 ≤ (G m).toNat ∨ (G m).toNat + 4896 ≤ (grpP m).toNat) ∧
      ((eqP m).toNat + 128 ≤ (accP m).toNat ∨ (accP m).toNat + 1024 ≤ (eqP m).toNat) ∧
      ((eqP m).toNat + 128 ≤ (grpP m).toNat ∨ (grpP m).toNat + 1024 ≤ (eqP m).toNat) ∧
      ((accP m).toNat + 1024 ≤ (grpP m).toNat ∨ (grpP m).toNat + 1024 ≤ (accP m).toNat) :=
  ⟨hpre.eNw, hpre.aNw, hpre.gNw, hpre.eK, hpre.aK, hpre.gK, hpre.ea, hpre.eg, hpre.ag⟩

/-! ## The environment -/

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 4800 ∧ NoWrap (G m) 4800 := by
  obtain ⟨_, _, _, _, g5⟩ := gp hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem mapS {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨_, g2, _, g4, g5⟩ := gp hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem env_ok {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (ret : BitVec 64) :
    (Env.ofMachine d (R m) (fun _ => 0) ret).WF := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := nums hpre
  refine Env.wf_of ⟨mapF hpre hk, ⟨hpre.eMap.of_kept hk, hpre.eNw⟩, ⟨hpre.aMap.of_kept hk, hpre.aNw⟩,
    ⟨hpre.gMap.of_kept hk, hpre.gNw⟩, mapS hpre hk, trivial⟩ ?_
  simp only [R]
  pairwise_apart

/-- A byte of a range apart from the stack is neither the frame's nor the pushes'. -/
theorem notFr {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hA : Apart a n (G m) 4896)
    (hn : NoWrap a n) {o : Nat} (ho : o + 8 ≤ n) : ∀ i < 8, ¬Fr m (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  unfold Apart at hA
  unfold NoWrap at hn
  intro i hi hf
  have ha : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = a.toNat + o + i := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hf with h | h
  · rw [inRange_iff (by omega), ha] at h; omega
  · rw [inRange_iff (by omega), ha] at h; omega

theorem ld0 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64} {o : Nat}
    (ho : o + 8 ≤ 4800) :
    (Env.ofMachine d (R m) (fun _ => 0) ret).load 0 o 8 = word d.dmem (G m + BitVec.ofNat 64 o) :=
  load_eq (r := 0) rfl (mapF hpre hk).1 ho

theorem ld1 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (Fr m)) {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ 128) :
    (Env.ofMachine d (R m) (fun _ => 0) ret).load 1 o 8 = word m.dmem (eqP m + BitVec.ofNat 64 o) := by
  rw [load_eq (r := 1) rfl (hpre.eMap.of_kept hk) ho]
  exact hs.word (notFr hpre hpre.eK hpre.eNw ho)

theorem ld2 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (Fr m)) {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ 1024) :
    (Env.ofMachine d (R m) (fun _ => 0) ret).load 2 o 8 = word m.dmem (accP m + BitVec.ofNat 64 o) := by
  rw [load_eq (r := 2) rfl (hpre.aMap.of_kept hk) ho]
  exact hs.word (notFr hpre hpre.aK hpre.aNw ho)

theorem ld3 {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hs : SameOutside m.dmem d.dmem (Fr m)) {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ 1024) :
    (Env.ofMachine d (R m) (fun _ => 0) ret).load 3 o 8 = word m.dmem (grpP m + BitVec.ofNat 64 o) := by
  rw [load_eq (r := 3) rfl (hpre.gMap.of_kept hk) ho]
  exact hs.word (notFr hpre hpre.gK hpre.gNw ho)

end

/-! ## A walk's word as a frame value -/

theorem eval_load [Labels] (E : Env) (r o n : Nat) : (Sym.load r o n).eval E = E.load r o n := rfl

theorem eval_xor [Labels] (E : Env) (a b : Sym) : (Sym.bin .xor .W64 a b).eval E = a.eval E ^^^ b.eval E := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem leaf_sound [Labels] {E : Env} {m : MachineData}
    (h1 : ∀ o, o + 8 ≤ 128 → E.load 1 o 8 = word m.dmem (eqP m + BitVec.ofNat 64 o))
    (h2 : ∀ o, o + 8 ≤ 1024 → E.load 2 o 8 = word m.dmem (accP m + BitVec.ofNat 64 o))
    (h3 : ∀ o, o + 8 ≤ 1024 → E.load 3 o 8 = word m.dmem (grpP m + BitVec.ofNat 64 o))
    {r o n : Nat} {v : Val} {k w : Nat} (h : leafOk v k w (.load r o n) = true) :
    (Sym.load r o n).eval E = v.ev m k w := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [eval_load]
  cases v with
  | eq =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
    exact h1 _ hb
  | acc i =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
    exact h2 _ hb
  | g j =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, hb⟩ := h
    exact h3 _ hb
  | add _ _ => simp at h
  | mul _ _ => simp at h
  | mulU _ _ => simp at h

/-- **A walk's word as a frame value**: what `wv` decides, over the frame's chunks and the inputs. -/
theorem wv_sound [Labels] {E : Env} {m : MachineData} {L : List Chunk} {d : DataMem}
    (h0 : ∀ o, o + 8 ≤ 4800 → E.load 0 o 8 = word d (G m + BitVec.ofNat 64 o)) (hL : Live m L d)
    (h1 : ∀ o, o + 8 ≤ 128 → E.load 1 o 8 = word m.dmem (eqP m + BitVec.ofNat 64 o))
    (h2 : ∀ o, o + 8 ≤ 1024 → E.load 2 o 8 = word m.dmem (accP m + BitVec.ofNat 64 o))
    (h3 : ∀ o, o + 8 ≤ 1024 → E.load 3 o 8 = word m.dmem (grpP m + BitVec.ofNat 64 o)) :
    ∀ (s : Sym) (v : Val) (k w : Nat), wv L s v k w = true → s.eval E = v.ev m k w
  | .bin op wd a b, v, k, w, h => by
    cases v with
    | add va vb =>
      simp only [wv, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, hwd⟩, h⟩ := h
      have hw64 : wd = .W64 := by cases wd <;> first | rfl | exact absurd hwd (by decide)
      subst hw64
      rw [eval_xor]
      show _ = va.ev m k w ^^^ vb.ev m k w
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [wv_sound h0 hL h1 h2 h3 a va k w ha, wv_sound h0 hL h1 h2 h3 b vb k w hb]
      · rw [wv_sound h0 hL h1 h2 h3 a vb k w ha, wv_sound h0 hL h1 h2 h3 b va k w hb, BitVec.xor_comm]
    | _ => simp [wv] at h
  | .load r o n, v, k, w, h => by
    simp only [wv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hw⟩, ho⟩, c, hc, hco⟩ | h
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hco
      rw [eval_load, h0 _ ho]
      exact hL c hc w hw
    · exact leaf_sound h1 h2 h3 h
  | .lit _, _, _, _, h => by simp [wv] at h
  | .reg _, _, _, _, h => by simp [wv] at h
  | .var _, _, _, _, h => by simp [wv] at h
  | .ptr _ _, _, _, _, h => by simp [wv] at h
  | .label _, _, _, _, h => by simp [wv] at h
  | .gotSlot _, _, _, _, h => by simp [wv] at h
  | .loadx _ _ _ _, _, _, _, h => by simp [wv] at h
  | .retAddr, _, _, _, h => by simp [wv] at h
  | .un _ _ _, _, _, _, h => by simp [wv] at h
  | .tern _ _ _ _ _, _, _, _, h => by simp [wv] at h
  | .ite _ _ _, _, _, _, h => by simp [wv] at h
  | .vlane _ _, _, _, _, h => by simp [wv] at h

end

end X86.Pilot.GkrMsgStep
