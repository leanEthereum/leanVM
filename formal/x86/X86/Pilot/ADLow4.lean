module

public import X86.Pilot.ADLow3
import all X86.Pilot.ADLowWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: to `eq_table_serial` and back (274 to 286)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADLowW X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The low weights loop's frame words at claim `i` (`C3.ws`), the low weights' pointer `pl`. -/
def wsR (m : MachineData) (P : BitVec 64 × Nat) : List (Nat × BitVec 64) :=
  (16, BitVec.ofNat 64 (1024 * nc m)) :: (24, BitVec.ofNat 64 (40 * nc m)) :: (48, P.1) ::
    (160, BitVec.ofNat 64 (vars m)) :: (176, BitVec.ofNat 64 P.2) :: wsT m

def ws3 (m : MachineData) (i : Nat) (P : BitVec 64 × Nat) (pl : BitVec 64) : List (Nat × BitVec 64) :=
  (0, BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * i)) :: (8, pl + BitVec.ofNat 64 (16384 * i)) :: wsR m P

theorem wsR_le {m : MachineData} {P : BitVec 64 × Nat} {p : Nat × BitVec 64} (hp : p ∈ wsR m P) :
    16 ≤ p.1 ∧ p.1 ≤ 176 := by
  simp only [wsR, wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ws3_le {m : MachineData} {i : Nat} {P : BitVec 64 × Nat} {pl : BitVec 64} {p : Nat × BitVec 64}
    (hp : p ∈ ws3 m i P pl) : p.1 ≤ 176 := by
  simp only [ws3, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · simp
  · simp
  · exact (wsR_le hp).2

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `eq_table_serial`** (286) at claim `i`: the table of the point's low coordinates at frame offset 256, its
block at the head of the extra blocks; RBX and R12 the power's limbs. -/
structure A286 (k K : Nat) (m : MachineData) (n i : Nat) (P : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 286)
  bd : Body K m st
  lt : i < nc m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (1024 * i)
  r15 : st.data.regs.get64 .r15 = P.1 + BitVec.ofNat 64 (16 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i))
  pv : pair (st.data.regs.get64 .r12) (st.data.regs.get64 .rbx) = FieldPowers.powF gS (gl (inOf m) n).2 i
  ws : WordsAt st.data.dmem (G m) (ws3 m i P (ptrAt st.data.dmem (fa m 104)))
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  pw : nc m ≤ P.2 ∧ ∀ t < nc m,
    word128 st.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t
  hp : Heap K m st.data.dmem (hs3 m) [blkR st.data.dmem (fa m 256) 16, (P.1, 16 * P.2)]
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 i
  sm : SumsAt m st.data.dmem
  ev : VecAt st.data.dmem (fa m 256) 16
  el : lenAt st.data.dmem (fa m 256) = 1024
  evv : vecV st.data.dmem (fa m 256) = eqT gS (((inOf m).pt i).take 10)

omit [AllocModel] in
theorem inOf_pt (m : MachineData) (i : Nat) : (inOf m).pt i = elV m.dmem (ptP m i) (ptN m i) := by simp only [inOf]

omit [XHost] [AllocModel] in
theorem hs3_hdr : ∀ v ∈ hs3 m, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := by
  intro v hv
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩

omit [XHost] [AllocModel] in
/-- A 16-byte word through byte equality. -/
theorem word128_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) =
    d.get? (a + BitVec.ofNat 64 j)) : word128 d' a = word128 d a := by
  have h0 : word d' a = word d a := word_congr fun j hj => h j (by omega)
  have h8 : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) := word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  unfold word128
  rw [h0, h8]

/-- **From the low weights' head to `eq_table_serial`'s return** (274 to 286). -/
theorem step274 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {P : BitVec 64 × Nat} {st : MachineState} (hA : C3 k K m n i P st) : Eventually stepX (A286 k K m n i P) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hR := r0_map hpre hA.bd.ko
  -- Region 1: claim `i`.
  have mC : (clP m, 40 * nc m) ∈ roL m := by simp [roL]
  have hCn := (hpre.roMap _ mC).2
  dsimp only at hCn
  unfold NoWrap at hCn
  have eC : (cla m i).toNat = (clP m).toNat + 40 * i := toNat_add_ofNat _ _ (by omega)
  have hC := ro_part hpre hA.bd mC (b := cla m i) (n := 24) (by dsimp only; omega) (by dsimp only; omega)
    (by decide)
  -- Region 2: the power `i`.
  have hPn := hA.pnw
  unfold NoWrap at hPn
  have mP : (P.1, 16 * P.2) ∈ [(P.1, 16 * P.2)] := List.mem_singleton_self _
  have hle := hA.pw.1
  have eP : (P.1 + BitVec.ofNat 64 (16 * i)).toNat = P.1.toNat + 16 * i := toNat_add_ofNat _ _ (by omega)
  have hP16 := part_ok hA.pmap (by unfold NoWrap; omega) (Kept.refl _) (b := P.1 + BitVec.ofNat 64 (16 * i))
    (n := 16) (by omega) (by omega)
  have aPW := ex_fix hA.hp mP (r := (W K m, stack + K + 8)) (by simp [fixL]) (by dsimp only; omega)
    (by show stack + K + 8 ≠ 0; omega)
  have aPA := ex_fix hA.hp mP (r := (rspOf m + 8#64, 16)) (by simp [fixL]) (by dsimp only; omega) (by simp)
  dsimp only at aPW aPA
  unfold Apart at aPW aPA
  have hP0 : (P.1 + BitVec.ofNat 64 (16 * i)).toNat + 16 ≤ (R0 m).toNat ∨
      (R0 m).toNat + 1032 ≤ (P.1 + BitVec.ofNat 64 (16 * i)).toNat := by
    rw [eP]; omega_only [aPW, aPA, hw, h8, hr, h1, h2, h3, hle, hi]
  have hPC : Apart (P.1 + BitVec.ofNat 64 (16 * i)) 16 (cla m i) 24 := by
    refine apart_fresh (d := m.dmem) (fun j hj => ?_) hP16.2 (fun j hj => ?_) (by decide) (by decide)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ex_none hpre hA.hp (by simp [hs3]) hA.sm mP hA.pnw (by omega)
    · rw [← hC.same j hj]; exact hC.map j hj
  unfold Apart at hPC
  have hCr0 := hC.r0
  let E := Env.ofMachine st.data [(R0 m, 1032), (cla m i, 24), (P.1 + BitVec.ofNat 64 (16 * i), 16)]
    (fun _ => 0) (Host.addrOf (k + 286)).toBitVec
  have hwf : E.WF := by
    env_with [hR, ⟨hC.map, hC.nw⟩, hP16] [hP0, hCr0, hPC]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hl48 : E.load 0 48 8 = clP m := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 40) rfl]
    exact hA.ws (40, clP m) (by simp [wsT])
  have hal1 : (Sym.bin .add .W64 (.load 0 48 8) (.reg .r13)).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    show BinOp.apply .add .W64 (E.load 0 48 8) (st.data.regs.get64 .r13) = _
    rw [hl48, hA.r13]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hal2 : (Sym.reg .r15).eval E = E.base 2 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 2) rfl).symm
    exact hA.r15
  have hm : Match E S274 st.data := by
    match_with using [S274] [hrsp] []
    all_goals first | exact hal1 | exact hal2
  clear hal1 hal2
  ok_split wl274_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k3 ax3 bx3 dx3 si3 di3 sp3 r123 rt3 ww3 rg3
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i)) := hA.r14
  have hl116 : E.load 1 16 8 = BitVec.ofNat 64 (vars m) := by
    rw [load_eq (r := 1) rfl hC.map (by decide), hC.word (o := 16) (by decide)]
    have hv := hpre.ptLen i hi
    unfold ptN at hv
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.v40; omega)]
    exact hv
  have hnz : 0 < 16 * (nc m - i) := by omega
  have hnl : 16 * (nc m - i) < 18446744073709551616 := by
    have := nc_lt m; omega
  have hv17 := hpre.v17
  have hv40 := hpre.v40
  walk_open hp wl274 hwf hA.pc hm [h14, hl116] [hnz, hnl, hv17, hv40] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww3 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 1032 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp3).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 256 := (reg_of hm1 di3).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = ptP m i + BitVec.ofNat 64 0 := by
    rw [BitVec.add_zero]
    refine (reg_of hm1 si3).trans ?_
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hC.map (by decide), hC.word (o := 8) (by decide)]
    rfl
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 10 := (reg_of hm1 dx3).trans rfl
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hA.bd) hf1 (lim_lo hpre (by decide))
  have hpl := hpre.ptLen i hi
  have hpt0 := pt_part hpre hA.bd hi (b := ptP m i + BitVec.ofNat 64 0) (n := 160)
    (by rw [BitVec.add_zero]; exact Nat.le_refl _)
    (by rw [BitVec.add_zero, hpl]; omega) (by decide)
  have hpt1 := ADLow.RoPart.keep hpt0 hf1 hlim hk1
  refine call_leaf hpc1 hc.eq (eq_pre hpre hE1 himg1 hsp1 hdi1 hi (o := 0) (by omega) hsi1 hpt1 hdx1)
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hsm2, hvk, hexk, hfrk⟩ := eq_gen hpre hA.bd hA.hp hA.sm hs3_hdr
    (fun r hr h0 => by rw [List.mem_singleton] at hr; subst hr; exact ⟨hA.pmap, hA.pnw⟩) hf1 hk1 hm1.df hsp1 hdi1
    hsp2 hq
  obtain ⟨hv, hlen, hvv, -, -, -, hsv2⟩ := hq
  have hO : EqTS.outOf st1.data = fa m 256 := hdi1
  have hK : EqTS.kOf st1.data = 10 := by unfold EqTS.kOf; rw [hdx1]; rfl
  have hRr : EqTS.rOf st1.data = ptP m i + BitVec.ofNat 64 0 := hsi1
  rw [hO] at hv hlen hvv
  rw [hK] at hlen hvv
  rw [hRr] at hvv
  have hwd : ∀ o, o + 8 ≤ 256 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    (word_congr fun j hj => hfrk _ (by rw [faI_nat hpre (by omega)]; omega)
      (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega))
  have hplw : ptrAt st2.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide)
  have hb2 : st2.data.regs.get64 .rbx = word st.data.dmem (P.1 + BitVec.ofNat 64 (16 * i)) := by
    rw [hsv2.1 .rbx rfl, reg_of hm1 bx3]
    show E.load 2 0 8 = _
    rw [load_eq (r := 2) rfl hP16.1 (by decide), BitVec.add_zero]
  have h122 : st2.data.regs.get64 .r12 = word st.data.dmem (P.1 + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 8) := by
    rw [hsv2.1 .r12 rfl, reg_of hm1 r123]
    show E.load 2 8 8 = _
    rw [load_eq (r := 2) rfl hP16.1 (by decide)]
  refine ⟨hpc2, hB2, hi, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, ?_, ⟨hA.pw.1, fun t ht => ?_⟩, hH2, hA.pnw,
    hA.pmap.of_kept (hk1.trans hsv2.2.1), (hvk _ (by simp [hs3])).trans hA.ms, (hvk _ (by simp [hs3])).trans hA.cs,
    (hvk _ (by simp [hs3])).trans hA.lw, hsm2, hv, hlen, ?_⟩
  · rw [hsv2.1 .r13 rfl, reg_all hm1 k3 (by simp)]; exact hA.r13
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k3 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r15 rfl, reg_all hm1 k3 (by simp)]; exact hA.r15
  · rw [hsv2.1 .r14 rfl, reg_all hm1 k3 (by simp)]; exact hA.r14
  · rw [hb2, h122]; exact hA.pw.2 i hi
  · rw [hplw] at hp
    rw [← hA.ws p hp]
    exact hwd p.1 (by have := ws3_le hp; omega)
  · exact fsAt_keep hA.fs (X := fun q => ¬((R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 ∧
      ¬((R0 m).toNat + 264 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 288)))
      (fun q hq => hfrk q (Classical.not_not.mp hq).1 (Classical.not_not.mp hq).2.1 (Classical.not_not.mp hq).2.2)
      fun j hj hx => hx ⟨by rw [fs_nat hpre hj]; omega, by rw [fs_nat hpre hj]; omega,
        by rw [fs_nat hpre hj]; omega⟩
  · refine (word128_congr fun j hj => ?_).trans (hA.pw.2 t ht)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hexk _ (List.mem_singleton_self _) _ (by omega)
  · have he : elV st1.data.dmem (ptP m i + BitVec.ofNat 64 0) 10 = elV m.dmem (ptP m i) 10 := by
      rw [BitVec.add_zero] at hpt1 ⊢
      unfold elV
      refine List.map_congr_left fun t ht => word128_congr fun j hj => ?_
      rw [List.mem_range] at ht
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hpt1.same _ (by omega)
    rw [hvv, inOf_pt, elV_take _ _ (by omega), he]

end

end

end X86.Pilot.ADLow
