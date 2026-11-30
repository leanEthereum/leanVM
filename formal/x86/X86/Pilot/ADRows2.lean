module

public import X86.Pilot.ADRows1
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the low challenges' `eq` table (344 to 349)

`eq_table_serial` of a vector's first `c` elements (`eq_pre3`); the walk `w344` and the call: `B349`, the table at
frame offset 256, an extra block.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`eq_table_serial` of a vector's first `c` elements**, into the frame at 256. -/
theorem eq_pre3 (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (himg : X86.Code.ImageLoaded d)
    (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 256) {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d.dmem hs ex) {v : BitVec 64} (hv : v ∈ hs) {c : Nat} (hc0 : c ≠ 0) (hc : c ≤ 58)
    (hcl : c ≤ lenAt d.dmem v) (hsi : reg d .rsi = ptrAt d.dmem v) (hdx : reg d .rdx = BitVec.ofNat 64 c) :
    EqT.Pre 48 d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 256) (n := 24) (by decide)
  have hW : (MallocKit.W 48 d).toNat = (R0 m).toNat - (stack + 48) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega_only [h4, hr0, h1, h2])]
  have hO : EqTS.outOf d = fa m 256 := hdi
  have hR : EqTS.rOf d = ptrAt d.dmem v := hsi
  have hK : EqTS.kOf d = c := by
    unfold EqTS.kOf; rw [hdx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have g := hpre.stk.wG
  unfold Apart at g
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have e1 : (W K m).toNat ≤ (MallocKit.W 48 d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W 48 d).toNat + (stack + 48 + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre h.win e1 e2
  -- The vector's block, apart from the window and the registry.
  have hV := hH.vec v hv
  have hle := hV.le
  have hcap0 : capAt d.dmem v ≠ 0 := by omega
  obtain ⟨-, -, hbM, hbN, hbB, -⟩ := hV.own hcap0
  have hblk : blkR d.dmem v 16 = (ptrAt d.dmem v, capAt d.dmem v * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcap0]
  have aPW := heap_fix hH hv (r := (W K m, stack + K + 8)) (by simp [fixL])
  rw [hblk] at aPW
  have aPW' := aPW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aPW'
  unfold Apart at aPW' hbB
  unfold NoWrap at hbN
  have hI : ImgApart [(MallocKit.W 48 d, stack + 48 + 8), (base, size), (EqTS.outOf d, 24)] :=
    fun q hb ⟨r, hr', hq⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl | rfl <;> dsimp only at hq
      · rw [inRange_iff (by omega_only [hW, hr0, h4, h1, h2])] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
      · exact hpre.imgSep q hb ⟨(base, size), by simp [wrL], hq⟩
      · rw [hO, inRange_iff (by omega)] at hq
        exact hpre.imgSep q hb (win_in hpre (by omega) (by omega))
  obtain ⟨tn, ta, tg⟩ := hpre.tbls ".LCPI289_0" (by simp)
  refine ⟨⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], h.df⟩, by rw [hsp]; exact hal,
    by rw [hK]; exact hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    ro_apart hpre mT (by simp) e1 e2⟩, himg, hI, tn, ta, tg, ?_⟩ <;>
    simp -failIfUnchanged only [hO, hR, hK]
  · exact (win_part hpre h.win f1 f2).1
  · exact (win_part hpre h.win f1 f2).2
  · unfold Apart; omega_only [hW, hr0, h4, f0, h1, h2]
  · unfold Apart; omega_only [f0, f1, f2, g, hw, hw4, h1, h2, hr0]
  · exact fun i hi => hbM i (by omega)
  · unfold NoWrap; omega_only [hbN, hcl, hle]
  · unfold Apart; omega_only [aPW', hW, hw4, hw, h1, h2, h3, h4, hr0, hcl, hle]
  · unfold Apart; omega_only [aPW', f0, f1, f2, hw, hcl, hle]
  · unfold Apart; omega_only [hbB, hcl, hle]

/-- **The low challenges' `eq` table** (349): the table at 256, an extra block. -/
structure B349 (k K : Nat) (m : MachineData) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 349)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs3 m ++ [fa m 128]) [blkR st.data.dmem (fa m 256) 16]
  tv : VecAt st.data.dmem (fa m 256) 16
  tl : lenAt st.data.dmem (fa m 256) = 1024
  tq : vecV st.data.dmem (fa m 256) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = List.replicate (nW m / 2 ^ 10) 0
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (nW m / 2 ^ 14)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (nW m)
  r13 : st.data.regs.get64 .r13 = fa m 104
  r14 : st.data.regs.get64 .r14 = fa m 256
  rbx : st.data.regs.get64 .rbx = fa m 488

omit [XHost] [AllocModel] in
/-- The rows' headers lie below 256 in the frame. -/
theorem hs4_hdr : ∀ v ∈ hs3 m ++ [fa m 128], v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := fun v hv => by
  simp only [hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩
  · exact .inr ⟨128, rfl, by decide⟩

/-- **The table** (344 to 349): the walk, `eq_table_serial` of the ten low challenges. -/
theorem step344 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B344 k K m n st) : Eventually stepX (B349 k K m n) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S344 st.data := by match_with using [S344] [hrsp, hbx, h13, h14] []
  ok_split w344_ok with k0 bx0 dx0 si0 di0 sp0 r130 r140 ra0 ww0 rg0
  walk_open hp w344 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 256 := (reg_of hm1 di0).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  obtain ⟨l5, l6⟩ := rlo_len gS (inOf m) n
  have hlc : lenAt st.data.dmem (fa m 56) = 10 := by rw [← vecV_len, hA.rc.cs, l6]
  have hsi1 : reg st1.data .rsi = ptrAt st.data.dmem (fa m 56) := by
    refine (reg_of hm1 si0).trans ?_
    show E.load 0 72 8 = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 64) rfl]
    unfold ptrAt; rw [fa_off]
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 10 := by
    refine (reg_of hm1 dx0).trans ?_
    show E.load 0 80 8 = _
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 72) rfl]
    unfold lenAt at hlc
    rw [fa_off] at hlc
    apply BitVec.eq_of_toNat_eq
    rw [hlc]; rfl
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.rc.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hA.rc.bd) hf1 (lim_lo hpre (by decide))
  have hH1 : Heap K m st1.data.dmem (hs3 m ++ [fa m 128]) [] := heap_lo hpre hA.hp hf1
    (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩) (fun v hv i hi hx => by
      have := hlim _ hx
      rcases hs4_hdr v hv with rfl | ⟨o, rfl, ho⟩
      · have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
          (by simp [wrL]) (by obtain ⟨-, h2, -⟩ := geo hpre; show stack + K + 8 ≠ 0; omega) (by simp [wrL])
        have hvn := hpre.sNw
        obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
        unfold Apart at aSW
        unfold NoWrap at hvn
        rw [toNat_add_ofNat _ _ (by omega)] at this
        omega
      · rw [faI_nat hpre (by omega)] at this; omega) hk1
  have hs1 : ptrAt st1.data.dmem (fa m 56) = ptrAt st.data.dmem (fa m 56) := by
    unfold ptrAt; rw [fa_off]
    exact hf1.word fun i hi hx => by
      have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hlc1 : lenAt st1.data.dmem (fa m 56) = 10 := by
    unfold lenAt; rw [fa_off, ← hlc]; unfold lenAt; rw [fa_off]
    exact congrArg BitVec.toNat (hf1.word fun i hi hx => by
      have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega)
  refine call_leaf hpc1 hc.eq (eq_pre3 hpre hE1 himg1 hsp1 hdi1 hH1 (v := fa m 56)
    (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (c := 10)
    (by decide) (by decide) (Nat.le_of_eq hlc1.symm) (hsi1.trans hs1.symm) hdx1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hB2, hH2, hvk, -, hfrk⟩ := eq_gen2 hpre hA.rc.bd hA.hp hs4_hdr (fun r hr => by simp at hr) hf1 hk1
    hm1.df hsp1 hdi1 hsp2 hq
  obtain ⟨hv, hlen, hvv, -, -, -, hsv2⟩ := hq
  have hO : EqTS.outOf st1.data = fa m 256 := hdi1
  have hK : EqTS.kOf st1.data = 10 := by unfold EqTS.kOf; rw [hdx1]; rfl
  have hRr : EqTS.rOf st1.data = ptrAt st1.data.dmem (fa m 56) := hsi1.trans hs1.symm
  rw [hO] at hv hlen hvv
  rw [hK] at hlen hvv
  rw [hRr] at hvv
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2 (fun v hv => hvk v (List.mem_append_left _ hv)) fun q hq => by
    unfold InFr at hq
    exact hfrk q (by omega) (by obtain ⟨-, -, -, -, -, -, hr, -⟩ := geo hpre; omega) (by omega)
  have hcs1 : vecV st1.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1 := by
    rw [← hA.rc.cs]
    exact vecV_keep hf1 (fun i hi hx => by
      have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hA.hp (v := fa m 56) (by simp [hs3]) hi
      have := hlim _ hx
      obtain ⟨-, -, -, -, -, -, hr, -⟩ := geo hpre
      omega
  refine ⟨hpc2, hrc, hH2, hv, hlen, ?_, (hvk _ (by simp [hs3])).trans hA.rw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvv, ← hcs1]
    unfold vecV
    rw [hlc1]
  · rw [hsv2.1 .rbp rfl, reg_all hm1 k0 (by simp)]; exact hA.rbp
  · rw [hsv2.1 .r12 rfl, reg_all hm1 k0 (by simp)]; exact hA.r12
  · rw [hsv2.1 .r13 rfl, reg_of hm1 r130]; exact (eval_ptr rfl 112).trans (r0_fa m rfl)
  · rw [hsv2.1 .r14 rfl, reg_of hm1 r140]; exact (eval_ptr rfl 264).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_of hm1 bx0]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)

end

end

end X86.Pilot.ADRows
