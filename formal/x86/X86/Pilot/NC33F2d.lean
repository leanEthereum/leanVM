module

public import X86.Pilot.NC33F2c

/-!
# `Lanes::fold`'s pool task, the `F128` arm: `G`'s loop and the store

`sA2`, `sB2`: a turn of `G`'s loop at index `j < 7`; `sA2L`, `sB2L`: the last turn, the store of chunk `i` (`outVal2`,
`close`), then the next chunk's head (`H23`) or the exit (`EX`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks

@[expose] public section

section
variable [XHostV]

/-- The loop's environment: the frame and chunk `i` (and `G`'s element). -/
theorem wfA2 {m : MachineData} (hpre : Pre m) {i : Nat} {st : MachineState} (hB : Bs m i st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret).WF := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  obtain ⟨hon, hom, hnw⟩ := outC hpre hB.ge hB.lt
  have oK := hpre.oK
  have hlt := hB.lt
  have hge := hB.ge
  unfold Apart oN at oK
  have a1 : Apart (Fb m) 1280 (outE m i) 128 := by unfold Apart; omega
  exact Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hom.of_kept hB.fix.kept, hnw⟩, trivial⟩ (by simp [a1])

theorem wfB2 {m : MachineData} (hpre : Pre m) {i x : Nat} {st : MachineState} (hB : Bs m i st) (hs : stk m = false)
    (hin : x < (gl m i).2.toNat) (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * x), 16), (outE m i, 128)] (fun _ => 0)
      ret).WF := by
  obtain ⟨_, h1, h2, h3, h4, h5, _⟩ := gp hpre
  obtain ⟨hmF, hnF⟩ := mapF hpre hB.fix.kept
  obtain ⟨hon, hom, hnw⟩ := outC hpre hB.ge hB.lt
  obtain ⟨e1, e2, a2, hn⟩ := elemG hpre hs hin
  have oK := hpre.oK
  have oV := hpre.oV
  have hlt := hB.lt
  have hge := hB.ge
  unfold Apart oN at oK oV
  have a1 : Apart (Fb m) 1280 (outE m i) 128 := by unfold Apart; omega
  have a3 : Apart ((gl m i).1 + BitVec.ofNat 64 (16 * x)) 16 (outE m i) 128 := by unfold Apart; omega
  exact Env.wf_of ⟨⟨hmF, hnF⟩, ⟨(mapped_sub hpre.vMap hpre.vNw e1 e2).of_kept hB.fix.kept, hn⟩,
    ⟨hom.of_kept hB.fix.kept, hnw⟩, trivial⟩ (by simp [a1, a2, a3])

/-- The output's address the binary forms: chunk `i`. -/
theorem oA2_eval {m : MachineData} {i : Nat} {E : Env} (hB192 : (Sym.load 0 192 8).eval E = outP m)
    (h184 : (Sym.load 0 184 8).eval E = BitVec.ofNat 64 i) : oA2.eval E = outE m i := by
  show BinOp.apply .add .W64 ((Sym.load 0 192 8).eval E) (BinOp.apply .shl .W64 ((Sym.load 0 184 8).eval E)
    (BitVec.ofNat 64 7)) = _
  rw [hB192, h184, shl7]
  rfl

theorem matchA2 {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : AF m i st)
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)) (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j)
    (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret) (SA2 j) st.data := by
  obtain ⟨hmF, -⟩ := mapF hpre hA.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)]
      (fun _ => 0) ret) = word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmF ho
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret)
      (init [1280, 128] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rcx, .lit j)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm, hax, hcx, trivial⟩ trivial trivial
      trivial
  have h1 := h0.withAlias (x := oA2) (r := 1) (o := 0) (by
    rw [oA2_eval ((hl 192 (by decide)).trans hA.bs.cst.c192) ((hl 184 (by decide)).trans hA.bs.w184),
      Env.base_eq (b := outE m i) (n := 128) rfl]
    simp)
  exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)

theorem matchB2 {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : AF m i st)
    (hbx : st.data.regs.get64 .rbx = (gl m i).1) (hsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (cI m i + j))
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (16 * j)) (hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j)
    (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16),
      (outE m i, 128)] (fun _ => 0) ret) (SB2 j) st.data := by
  obtain ⟨hmF, -⟩ := mapF hpre hA.bs.fix.kept
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(Fb m, 1280),
      ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16), (outE m i, 128)] (fun _ => 0) ret) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hmF ho
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)), 16),
      (outE m i, 128)] (fun _ => 0) ret)
      (init [1280, 16, 128] [(.rsp, .ptr 0 128), (.rax, .lit (16 * j)), (.rcx, .lit j)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm, hax, hcx, trivial⟩ trivial
      trivial trivial
  have h1 := h0.withAlias (x := bA) (r := 1) (o := 0) (by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rsi) (BitVec.ofNat 64 4)) = _
    rw [hbx, hsi, shl4, Env.base_eq (b := (gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))) (n := 16) rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp)
  have h2 := h1.withAlias (x := oA2) (r := 2) (o := 0) (by
    rw [oA2_eval ((hl 192 (by decide)).trans hA.bs.cst.c192) ((hl 184 (by decide)).trans hA.bs.w184),
      Env.base_eq (b := outE m i) (n := 128) rfl]
    simp)
  exact h2.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)

/-- `G`'s element words. -/
theorem elemWG {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : AF m i st)
    (hin : cI m i + j < (gl m i).2.toNat) (ret : BitVec 64) :
    (Sym.load 1 0 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)),
      16), (outE m i, 128)] (fun _ => 0) ret) = (gE m i j).1 ∧
    (Sym.load 1 8 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j)),
      16), (outE m i, 128)] (fun _ => 0) ret) = (gE m i j).2 := by
  obtain ⟨h1, h2, a1, hn⟩ := elemG hpre hA.nstk hin
  have hk := hA.bs.fix.kept
  have hmel := (mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hk
  have hie : i ≤ eOf m := Nat.le_of_lt hA.bs.lt
  unfold NoWrap at hn
  rw [gE_in hin]
  constructor
  · show Env.load _ 1 0 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_zero,
      roX hpre hie hA.bs.frame hpre.vNw hpre.oV.symm hpre.vK h1 (by omega)]
  · show Env.load _ 1 8 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j) + 8)).toNat =
        ((gl m i).1 + BitVec.ofNat 64 (16 * (cI m i + j))).toNat + 8 := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, toNat_add_ofNat _ _ (by omega)]
    rw [roX hpre hie hA.bs.frame hpre.vNw hpre.oV.symm hpre.vK (by omega) (by omega)]

omit [XHostV] in
/-- A walk's frame in the frame (at 0) and the region at `r`. -/
theorem fr_out {m : MachineData} {R : List (BitVec 64 × Nat)} {a o : BitVec 64} {lo hi r : Nat}
    (h0 : R[0]? = some (Fb m, 1280)) (hr : R[r]? = some (o, 128)) (hnw : NoWrap o 128)
    (h : ∃ p ∈ [(0, lo, hi), (r, 0, 128)], ∃ b sz, R[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧
      a.toNat < b.toNat + p.2.2) : FR m lo hi a ∨ InRange o 128 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [h0] at hb
    cases hb
    exact .inl ⟨h1, h2⟩
  · rw [hr] at hb
    cases hb
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩)

/-- The stored chunk over `F128`: the reduced sum plus `G`, the last coefficient `v0`, `v1`. -/
theorem outVal2 {m : MachineData} {i : Nat} (hs : stk m = false) {E : Env} {d d' : DataMem} {v0 v1 : Sym}
    (hw : ∀ w < 16, word d' (outE m i + BitVec.ofNat 64 (8 * w)) = (out2 v0 v1 w).eval E)
    (hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word d (Fb m + BitVec.ofNat 64 o))
    (hrd : RD m i d) (hgs : GS m i 7 d) (hv0 : v0.eval E = (gE m i 7).1) (hv1 : v1.eval E = (gE m i 7).2) :
    ∀ e < 8, ∀ c < 2, word d' (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c := by
  intro e he c hc
  rw [outV_F hs, show 16 * e + 8 * c = 8 * (2 * e + c) by omega, hw _ (by omega)]
  unfold out2 gS
  show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval E) _ = _
  rw [hl _ (by omega), show 480 + 8 * (2 * e + c) = 480 + (16 * e + 8 * c) by omega, hrd e he c hc]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · by_cases h7 : e = 7
    · subst h7
      simp only [show 2 * 7 + 0 = 14 from rfl, ↓reduceIte, hv0]
      rfl
    · have h14 : ¬(2 * e + 0 = 14) := by omega
      have h15 : ¬(2 * e + 0 = 15) := by omega
      simp only [h14, h15, ↓reduceIte]
      rw [hl _ (by omega), show 224 + 8 * (2 * e + 0) = 224 + 16 * e by omega, (hgs e (by omega)).1]
      rfl
  · by_cases h7 : e = 7
    · subst h7
      simp only [show 2 * 7 + 1 = 15 from rfl, show ¬((15 : Nat) = 14) by decide, ↓reduceIte, hv1]
      rfl
    · have h14 : ¬(2 * e + 1 = 14) := by omega
      have h15 : ¬(2 * e + 1 = 15) := by omega
      simp only [h14, h15, ↓reduceIte]
      rw [hl _ (by omega), show 224 + 8 * (2 * e + 1) = 232 + 16 * e by omega, (hgs e (by omega)).2]
      rfl

end

end

end X86.Pilot.NC33Model
