module

public import X86.Pilot.NC33S2b

/-!
# `Lanes::fold`'s pool task, the `F64` arm: `G`'s loop and the store

`G`'s words into the frame at 736 (`sA4`, `sB4`); the last turn widens them to `F128` at 224 and stores chunk `i`
(`tail4`, `outVal4`), then the next chunk's head or the exit (`sA4L`, `sB4L`).
-/

namespace X86.Pilot.NC33Model

open X86.Sym X86.Code.F.New_call_e2812849 X86.Pilot.NC33Walks
open X86.Pilot.XmulXAt (hAt)

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
theorem g8_oor {m : MachineData} {i j : Nat} (h : (gl8 m i).2.toNat ≤ cI m i + j) : g8 m i j = 0 := by
  unfold g8 hAt
  split
  · omega
  · rfl

omit [XHostV] in
theorem g8_in {m : MachineData} {i j : Nat} (h : cI m i + j < (gl8 m i).2.toNat) :
    g8 m i j = word m.dmem ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j))) := by
  unfold g8 hAt
  split
  · rfl
  · omega

/-- At the read of `G`'s word `c + j`, inside the lane. -/
structure P249 (k : Nat) (m : MachineData) (i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 249)
  as : AS m i st
  rbx : st.data.regs.get64 .rbx = (gl8 m i).1
  r15 : st.data.regs.get64 .r15 = (gl8 m i).2
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 j
  rdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = lnP m
  rcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (cI m i + j)
  hin : cI m i + j < (gl8 m i).2.toNat
  rd : RD8 m i st.data.dmem
  gs : GS8 m i j st.data.dmem

theorem oA4_eval {m : MachineData} {i : Nat} {E : Env} (h192 : (Sym.load 0 192 8).eval E = outP m)
    (hdx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 i) : oA4.eval E = outE m i := by
  show BinOp.apply .add .W64 ((Sym.load 0 192 8).eval E) (BinOp.apply .shl .W64 ((Sym.reg .rdx).eval E)
    (BitVec.ofNat 64 7)) = _
  rw [h192, hdx, shl7]
  rfl

theorem matchA4 {m : MachineData} (hpre : Pre m) {i j : Nat} {st : MachineState} (hA : AS m i st)
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 j) (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 i)
    (ret : BitVec 64) :
    Match (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret) (SA4 j) st.data := by
  obtain ⟨hmF, -⟩ := mapF hpre hA.bs.fix.kept
  have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), (outE m i, 128)] (fun _ => 0) ret)
      (init [1280, 128] [(.rsp, .ptr 0 128), (.rax, .lit j)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 128).symm, hax, trivial⟩ trivial trivial trivial
  have h1 := h0.withAlias (x := oA4) (r := 1) (o := 0) (by
    rw [oA4_eval ((load_eq (r := 0) rfl hmF (by decide)).trans hA.bs.cst.c192) hdx,
      Env.base_eq (b := outE m i) (n := 128) rfl]
    simp)
  exact h1.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)

/-- `G`'s element's environment, match and word at `P249 j`. -/
theorem envB4 {m : MachineData} (hpre : Pre m) {k i j : Nat} {st : MachineState} (hP : P249 k m i j st)
    (ret : BitVec 64) :
    (Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8), (outE m i, 128)]
      (fun _ => 0) ret).WF ∧
    Match (Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8),
      (outE m i, 128)] (fun _ => 0) ret) (SB4 j) st.data ∧
    (Sym.load 1 0 8).eval (Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)),
      8), (outE m i, 128)] (fun _ => 0) ret) = g8 m i j := by
  obtain ⟨_, g1, g2, g3, g4, g5, _⟩ := gp hpre
  have hk := hP.as.bs.fix.kept
  obtain ⟨h1, h2, a2, hn⟩ := elem8 (P := (gl8 m i).1) (len := (gl8 m i).2) hpre (fl8_sub hpre hP.as.isStk _) hP.hin
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hon, hom, hnw⟩ := outC hpre hP.as.bs.ge hP.as.bs.lt
  have hmel := (mapped_sub hpre.vMap hpre.vNw h1 h2).of_kept hk
  have oK := hpre.oK
  have oV := hpre.oV
  have hlt := hP.as.bs.lt
  have hge := hP.as.bs.ge
  unfold Apart oN at oK oV
  have a1 : Apart (Fb m) 1280 (outE m i) 128 := by unfold Apart; omega
  have a3 : Apart ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j))) 8 (outE m i) 128 := by unfold Apart; omega
  refine ⟨Env.wf_of ⟨⟨hmF, hnF⟩, ⟨hmel, hn⟩, ⟨hom.of_kept hk, hnw⟩, trivial⟩ (by simp [a1, a2, a3]), ?_, ?_⟩
  · have h0 : Match (Env.ofMachine st.data [(Fb m, 1280), ((gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j)), 8),
        (outE m i, 128)] (fun _ => 0) ret) (init [1280, 8, 128] [(.rsp, .ptr 0 128), (.rax, .lit j)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hP.as.rsp.trans (eval_ptr rfl 128).symm, hP.rax, trivial⟩ trivial
        trivial trivial
    have h1 := h0.withAlias (x := bA8) (r := 1) (o := 0) (by
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 8)) = _
      rw [hP.rbx, hP.rcx, mul8N, Env.base_eq (b := (gl8 m i).1 + BitVec.ofNat 64 (8 * (cI m i + j))) (n := 8) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      simp)
    have h2 := h1.withAlias (x := oA4) (r := 2) (o := 0) (by
      rw [oA4_eval ((load_eq (r := 0) rfl hmF (by decide)).trans hP.as.bs.cst.c192) hP.rdx,
        Env.base_eq (b := outE m i) (n := 128) rfl]
      simp)
    exact h2.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := Fb m) (n := 1280) rfl]; exact (gp hpre).1)
  · unfold NoWrap at hn
    show Env.load _ 1 0 8 = _
    rw [load_eq (r := 1) rfl hmel (by decide), BitVec.add_zero, g8_in hP.hin,
      roX hpre (Nat.le_of_lt hP.as.bs.lt) hP.as.bs.frame hpre.vNw hpre.oV.symm hpre.vK h1 (by omega)]

omit [XHostV] in
theorem fr_out3 {m : MachineData} {R : List (BitVec 64 × Nat)} {a o : BitVec 64} {r : Nat}
    (h0 : R[0]? = some (Fb m, 1280)) (hr : R[r]? = some (o, 128)) (hnw : NoWrap o 128)
    (h : ∃ p ∈ [(0, 224, 352), (0, 792, 800), (r, 0, 128)], ∃ b sz, R[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) : FR m 224 800 a ∨ InRange o 128 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [h0] at hb
    cases hb
    exact .inl ⟨by simp only at h1; omega, by simp only at h2; omega⟩
  · rw [h0] at hb
    cases hb
    exact .inl ⟨by simp only at h1; omega, by simp only at h2; omega⟩
  · rw [hr] at hb
    cases hb
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩)

/-- The stored chunk over `F64`: the reduced sum plus `G` widened, the last word `v`. -/
theorem outVal4 {m : MachineData} {i : Nat} (hs : stk m = true) {E : Env} {d d' : DataMem} {v : Sym}
    (hw : ∀ w < 16, word d' (outE m i + BitVec.ofNat 64 (8 * w)) = (out4 v w).eval E)
    (hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word d (Fb m + BitVec.ofNat 64 o))
    (hrd : RD8 m i d) (hgs : GS8 m i 7 d) (hv : v.eval E = g8 m i 7) :
    ∀ e < 8, ∀ c < 2, word d' (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c := by
  intro e he c hc
  rw [outV_S hs, show 16 * e + 8 * c = 8 * (2 * e + c) by omega, hw _ (by omega)]
  unfold out4
  show BinOp.apply .xor .W64 ((Sym.load 0 _ 8).eval E) _ = _
  rw [hl _ (by omega), show 480 + 8 * (2 * e + c) = 480 + (16 * e + 8 * c) by omega, hrd e he c hc]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · have h1 : ¬((2 * e + 0) % 2 = 1) := by omega
    by_cases h7 : e = 7
    · subst h7
      simp only [h1, show 2 * 7 + 0 = 14 from rfl, ↓reduceIte, hv]
    · have h14 : ¬(2 * e + 0 = 14) := by omega
      simp only [h1, h14, ↓reduceIte]
      rw [hl _ (by omega), show 736 + 4 * (2 * e + 0) = 736 + 8 * e by omega, hgs e (by omega)]
  · have h1 : (2 * e + 1) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte, show (1 : Nat) ≠ 0 by decide]
    rfl

/-- **The `F64` chunk's store**: from a store leaf, the next head or the exit. -/
theorem tail4 {k : Nat} {m : MachineData} (hpre : Pre m) {i : Nat} {st st' : MachineState} (hA : AS m i st)
    (hrd : RD8 m i st.data.dmem) (hgs : GS8 m i 7 st.data.dmem) (hr8 : st.data.regs.get64 .r8 = lnP m)
    (hdx : st.data.regs.get64 .rdx = BitVec.ofNat 64 i)
    {R : List (BitVec 64 × Nat)} {o : Nat} (hR0 : R[0]? = some (Fb m, 1280)) (hRo : R[o]? = some (outE m i, 128))
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S : SState}
    (hm : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st'.data) {v : Sym}
    (hok : storeOk S o (.reg .rdx) (out4 v) = true)
    (hww : writesWithin S [(0, 224, 352), (0, 792, 800), (o, 0, 128)] = true)
    (hrg : S.regions[o]? = some 128) (hv : v.eval (Env.ofMachine st.data R (fun _ => 0) 0) = g8 m i 7) :
    (st'.pc = Host.addrOf (k + 23) → (tcS (.reg .rdx)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = true →
      H23 k m (i + 1) st') ∧
    (st'.pc = Host.addrOf (k + 285) → (tcS (.reg .rdx)).eval (Env.ofMachine st.data R (fun _ => 0) 0) = false →
      EX k m st') := by
  obtain ⟨hmF, -⟩ := mapF hpre hA.bs.fix.kept
  obtain ⟨-, -, hnw⟩ := outC hpre hA.bs.ge hA.bs.lt
  have hl : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval (Env.ofMachine st.data R (fun _ => 0) 0) =
      word st.data.dmem (Fb m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) hR0 hmF ho
  unfold storeOk at hok
  ok_split hok with hsp hsi hkp hout
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => FR m 224 800 a ∨ InRange (outE m i) 128 a) :=
    (hm.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ =>
      fr_out3 hR0 hRo hnw ⟨p, hp, b, sz, by simpa only [Env.ofMachine_regions] using hb, h1, h2⟩
  have hv' : ∀ e < 8, ∀ c < 2, word st'.data.dmem (outE m i + BitVec.ofNat 64 (16 * e + 8 * c)) = outV m i e c :=
    outVal4 hA.isStk (fun w hw => by
      rw [hm.word hwf (r := o) (sz := 128) hrg hRo (by omega)]
      exact congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp hout w (List.mem_range.mpr hw)))) hl hrd hgs hv
  have hkr : ∀ q ∈ [Reg64.rbp, .r8], st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  obtain ⟨hF, hC, hD, hW⟩ := close hpre hA.bs hf (fun p hp => hp.imp (fun h => by unfold FR at *; omega) id)
    (hkr .rbp (by simp)) hm.df (hm.kept hwf) hv'
  have h208 := (hl 208 (by decide)).trans hA.bs.cst.c208
  have htc := tc_iff hA.bs.lt (x := .reg .rdx) (E := Env.ofMachine st.data R (fun _ => 0) 0) hdx h208
  constructor
  · intro hpc hc
    have hne := htc.mp hc
    have hlt := hA.bs.lt
    refine ⟨hpc, by have := hA.bs.ge; omega, by omega, ?_, (hkr .r8 (by simp)).trans hr8,
      (hm.regs .rsp _ hsp).trans (eval_ptr hR0 128), hF, hC, hD, hW⟩
    rw [hm.regs .rsi _ hsi]
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 1) = _
    rw [hdx, lit_add1]
  · intro hpc hc
    have he : i + 1 = eOf m := by
      have := mt htc.mpr (by rw [hc]; decide)
      omega
    exact ⟨hpc, hF, he ▸ hD, he ▸ hW⟩

end

end

end X86.Pilot.NC33Model
