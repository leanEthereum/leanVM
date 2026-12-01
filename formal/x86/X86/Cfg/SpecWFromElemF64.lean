module

public import X86.Cfg.SpecWSew2
public import X86.Pilot.FromElemF64

/-!
# `vec![F64::ZERO; n]`, every step's writes confined

`FromElemF64.fromS`, `fromJ`, `aCall`, `spec` over `wstepX Alloc.Reg (Wt m)`: `out`, the stack below the return
address and the bytes not data memory at the entry (the buffer). `spec_extend_with` is taken without growth
(`SpecExtendWith2.PreN`, `sewNG`), its window inside (`sewWin`); `__rust_alloc`'s in the stack (`raWin`).
-/

@[expose] public section

namespace X86.Pilot.FromElemF64

open X86.Sym X86.Code.F.From_elem_3d89b9f5 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit

theorem wA_w : allWithin (run code jumps [30] 0 SA) [(0, 0, 64)] = true := by decide +kernel
theorem wB_w : allWithin (run code jumps [30] 23 SB) [(0, 0, 64)] = true := by decide +kernel
theorem wD_w : allWithin (run code jumps [30] 30 SD) [(0, 0, 64)] = true := by decide +kernel
theorem wC_w : allWithin (run code jumps [30] 38 SC) [(0, 0, 64), (1, 0, 24)] = true := by decide +kernel

/-- A range inside another. -/
theorem inR_sub {x y q : BitVec 64} {n k : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (h1 : x.toNat ≤ y.toNat)
    (h2 : y.toNat + k ≤ x.toNat + n) (h : InRange y k q) : InRange x n q := by
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff hx]
  omega

/-- A byte not data memory after a run that keeps data memory was not before it. -/
theorem noneBack {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases hd : d.get? q with
  | none => rfl
  | some v => have := hk q (by rw [hd]; rfl); rw [h] at this; exact absurd this (by decide)

section
variable [AllocModel]

/-- What every step may write: `out`, the stack below the return address, the bytes not data memory at the entry. -/
def Wt (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (outOf m) 24 q ∨ InRange (W m) (stack + 296) q ∨ m.dmem.get? q = none

/-- The frame below the return address. -/
theorem covR {m : MachineData} (h : Pre m) (a : BitVec 64) (h1 : (R 64 m).toNat + 0 ≤ a.toNat)
    (h2 : a.toNat < (R 64 m).toNat + 64) : Wt m a := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have w0 := h.wNw
  unfold NoWrap at w0
  exact .inr (.inl (inRange_of_nat (n := stack + 296) (by omega_only [w0]) (by omega_only [hW, hR, h1])
    (by omega_only [hW, hR, hE, h2])))

/-- The return walk's writes: the frame and `out`. -/
theorem covC {m : MachineData} (h : Pre m) {d : MachineData} :
    ∀ p ∈ [((0 : Nat), (0 : Nat), (64 : Nat)), (1, 0, 24)], ∀ b sz,
      (Env.ofMachine d [(R 64 m, 72), (outOf m, 24)] (fun _ => 0) 0).regions[p.1]? = some (b, sz) →
        ∀ a : BitVec 64, b.toNat + p.2.1 ≤ a.toNat → a.toNat < b.toNat + p.2.2 → Wt m a := by
  intro p hp b sz hb a h1 h2
  have o0 := h.oNw
  unfold NoWrap at o0
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact covR h a h1 h2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inl (inRange_of_nat o0 (by dsimp only at h1; omega) (by dsimp only at h2; omega))

/-- `__rust_alloc`'s window: in the stack. -/
theorem raWin {m : MachineData} (h : Pre m) {d : MachineData} (hsp : rspOf d = R 64 m) {q : BitVec 64}
    (hq : RustAllocNN.Wt d q) : InRange (W m) (stack + 296) q := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have hst := h.stk
  have hWR := hst.nat.1
  have w0 := h.wNw
  unfold NoWrap at w0
  have hq' : InRange (WR 64 m) (stack + 40) q := by
    unfold RustAllocNN.Wt at hq
    rwa [hst.atCall hsp] at hq
  exact inR_sub (by omega_only [w0]) (by omega_only [hW, hWR]) (by omega_only [hW, hWR, hs, hE]) hq'

variable [XHostV]

/-- `spec_extend_with` is called with room for the `n` elements. -/
theorem sewNG {k : Nat} {m : MachineData} {p : BitVec 64} {st : MachineState} (hA : AtS k m p st) :
    ¬(SpecExtendWith2.capOf st.data - SpecExtendWith2.lenOf st.data < SpecExtendWith2.nOf st.data) := by
  intro hg
  have hsl : SpecExtendWith2.selfOf st.data = slot m := hA.rdi
  have hcap : capW st.data.dmem (slot m) = nOf m := by unfold capW; rw [hA.cap]; rfl
  have hlen : lenW st.data.dmem (slot m) = 0 := by unfold lenW; rw [hA.len]; rfl
  unfold SpecExtendWith2.capOf SpecExtendWith2.lenOf SpecExtendWith2.nOf SpecExtendWith2.nB at hg
  rw [hsl, hcap, hlen, hA.rsi] at hg
  unfold nOf at hg
  omega

/-- `spec_extend_with`'s window: the stack, the vector on it, its fresh buffer, the bytes not data memory. -/
theorem sewWin {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState} (hA : AtS k m p st)
    {q : BitVec 64} (hq : SpecExtendWith2.Wt st.data q) : Wt m q := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have w0 := h.wNw
  unfold NoWrap at w0
  have hsl : SpecExtendWith2.selfOf st.data = slot m := hA.rdi
  rcases hq with hq | hq | hq | hq
  · rw [ws_eq h hA.rsp] at hq
    exact .inr (.inl (hq.mono (by omega_only [])))
  · rw [hsl] at hq
    exact .inr (.inl (inR_sub (by omega_only [w0]) (by omega_only [hW, hs]) (by omega_only [hW, hs, hE]) hq))
  · unfold SpecExtendWith2.Old SpecExtendWith2.ptrOf oszW at hq
    rw [hsl] at hq
    have hcap : capW st.data.dmem (slot m) = nOf m := by unfold capW; rw [hA.cap]; rfl
    rw [hcap] at hq
    by_cases hn : nOf m = 0
    · simp only [hn, ↓reduceIte] at hq
      exact absurd hq (Nat.not_lt_zero _)
    · simp only [hn, ↓reduceIte] at hq
      obtain ⟨-, hF, -⟩ := hA.own hn
      have hp : ptrW st.data.dmem (slot m) = p := hA.ptr
      rw [hp, Nat.mul_comm] at hq
      exact .inr (.inr (fresh_none hF hq))
  · exact .inr (.inr (noneBack hA.cf.kept hq))

end

end X86.Pilot.FromElemF64

namespace X86.Pilot.FromElemF64

open X86.Sym X86.Code.F.From_elem_3d89b9f5 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit

section
variable [AllocModel] [XHostV]

/-- **From `spec_extend_with`'s call**: its contract, then `v` moved to `out` and the return. -/
theorem fromSW {k : Nat} (hp : Placed code k)
    (hse : SpecWX Alloc.Reg (Labels.label sewL) SpecExtendWith2.PreN SpecExtendWith2.Wt SpecExtendWith2.Post) {m :
        MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hA : AtS k m p st) : Eventually (wstepX Alloc.Reg (Wt m)) (Ret m) st := by
  refine call_leafWX (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 38) ⟨hA.pc, hA.ret⟩ hse
    ⟨sewPre h hA, sewNG hA⟩ (fun q hq => sewWin h hA hq) fun st2 hpc2 hsp2 hq => ?_
  have hAf := afterS h hA hq
  have hsv := hq.2.2.2.2
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := hsv.1
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk2 := hAf.k
  have fM2 : Mapped st2.data.dmem (R 64 m) 72 := fM.of_kept hk2
  have oM2 : Mapped st2.data.dmem (outOf m) 24 := h.oMap.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 64 m, 72), (outOf m, 24)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨fM2, fN⟩, ⟨oM2, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA.rsp])
  have h15 : reg st2.data .r15 = slot m := (hreg .r15 rfl).trans hA.r15
  have hbx : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans hA.rbx
  have hm : Match EC SC st2.data := by
    have h0 : Match EC (init [72, 24] [(.r15, .ptr 0 16), (.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h15.trans (eval_ptr rfl 16).symm, hsp2'.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EC.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wC_ok with hspC hpopC hc0 hc8 hc16 hwwC hrC
  refine walk_thenWX hp wC hwf (by walk_ret)
    (allWithin_cov wC wC_w (covC h)) hpc2 hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h' := hm3.sameOutside_range hwf hwwC (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hWo : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm3.word hwf (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval EC = word st2.data.dmem (R 64 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM2 ho
  have hsl : ∀ o, R 64 m + BitVec.ofNat 64 (16 + o) = slot m + BitVec.ofNat 64 o := fun o => by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcapO : capO m st3.data = capW st2.data.dmem (slot m) := by
    unfold capO capW
    have e := hWo 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, hc0, hL 16 (by decide)]
    rfl
  have hptrO : ptrO m st3.data = ptrW st2.data.dmem (slot m) := by
    unfold ptrO ptrW
    rw [hWo 8 (by decide), hc8, hL 24 (by decide), ← hsl 8]
  have hlenO : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rsi := by
    rw [hWo 16 (by decide), hc16, hL 32 (by decide),
      show R 64 m + BitVec.ofNat 64 32 = slot m + BitVec.ofNat 64 16 from hsl 16]
    exact hAf.len
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx =>
    not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
  refine ⟨exit_ret (r := 0) rfl fM2 (o := 64) (by decide) (hAf.words (64, word m.dmem (rspOf m)) (by simp [ws]))
    hpc3, exit_rsp hm3 rfl hspC (k := 72) (r72 m), ?_⟩
  unfold Post
  rw [hcapO, hptrO]
  refine ⟨hlenO, hAf.room, hAf.capOk, fun hc => ?_, fun t ht => ?_,
    fun q h1 h2 hq => (hlv3 q).trans (hAf.lv q h1 h2 hq), (hAf.f.trans hf3).mono fun q hq => ?_,
    ⟨exit_saved hm3 rfl fM2 hpopC (fun pr hpr => ?_) (fun q hq hq' => ?_), hk2.trans hk3,
      hm3.df.trans (hsv.2.2.trans hA.cf.df)⟩⟩
  · obtain ⟨a, hF, hl⟩ := hAf.fresh hc
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv3 _).trans hl⟩
  · have hroom := hAf.room
    have hc : capW st2.data.dmem (slot m) ≠ 0 := by omega
    obtain ⟨-, hF, -⟩ := hAf.fresh hc
    have hA' := AllocZeroed.fresh_apart hF (by omega) h.oMap (by decide) h.oNw
    have kw : ∀ o, o + 8 ≤ capW st2.data.dmem (slot m) * 8 →
        word st3.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) =
          word st2.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) := fun o ho =>
      hf3.word fun j hj hx => not_inRange_of_apart hA' hF.1 h.oNw (i := o + j) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
    rw [kw _ (by omega)]
    exact hAf.el t ht
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact ⟨by decide, hAf.words (40, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (48, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (56, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hq'
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact absurd (by simp) hq'
    · exact absurd (by simp) hq'

end

end X86.Pilot.FromElemF64

namespace X86.Pilot.FromElemF64

open X86.Sym X86.Code.F.From_elem_3d89b9f5 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit
open X86.Pilot.FromElemUsize (zero_test)

section
variable [AllocModel] [XHostV]

/-- **From the join**: the vector built, `spec_extend_with`'s call, the return. -/
theorem fromJW {k : Nat} (hp : Placed code k)
    (hse : SpecWX Alloc.Reg (Labels.label sewL) SpecExtendWith2.PreN SpecExtendWith2.Wt SpecExtendWith2.Post) {m :
        MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hJ : AtJ k m p st) : Eventually (wstepX Alloc.Reg (Wt m)) (Ret m) st := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk := hJ.cf.kept
  have fM1 := fM.of_kept hk
  let ED := Env.ofMachine st.data [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 38)).toBitVec
  have hwf : ED.WF := Env.wf_of ⟨⟨fM1, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match ED SD st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hJ.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wD_ok with hdi hsi h15 hsp hbx hkk hc16 hc24 hc32 hww hr
  refine walk_thenWX hp wD hwf (by walk_ret)
    (allWithin_box wD wD_w (r := 0) (lo := 0) (hi := 64) rfl (by decide) (covR h)) hJ.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => fromSW hp hse h (p := p) ?_, trivial⟩
  have hreg : ∀ q s, wD.S0.reg q = some s → reg st'.data q = s.eval ED := fun q s hq => hm'.regs q s hq
  have hf : SameOutside st.data.dmem st'.data.dmem (InRange (R 64 m) 40) := by
    have h' := hm'.sameOutside_range hwf hww (r := 0) (sz := 72) (lo := 0) (hi := 40) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk' := hm'.kept hwf
  have hWd : ∀ o, o + 8 ≤ 72 → word st'.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wD.S0.mem 0 o 8).eval ED := fun o ho => hm'.word hwf (r := 0) (sz := 72) (by rw [hr]; rfl) rfl ho
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun i hi hx =>
    not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
  refine ⟨hpc'.1, hpc'.2, (hreg _ _ hsp).trans (ptr0 rfl), (hreg _ _ hdi).trans (eval_ptr rfl 16),
    (hreg _ _ hsi).trans hJ.r14, (hreg _ _ hbx).trans hJ.rbx, (hreg _ _ h15).trans (eval_ptr rfl 16),
    fun q hq => (hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk q hq))).trans (hJ.ks q hq), ?_, ?_, ?_,
    fun hn => ?_, hJ.p8, fun q hq => (hlv q).trans (hJ.lv q hq), (hJ.f.trans hf).mono fun q hq => ?_,
    hJ.cf.walk hm' hwf hww (r := 0) (sz := 72) rfl rfl fun q hq hne => ?_⟩
  · rw [show slot m = R 64 m + BitVec.ofNat 64 16 from rfl, hWd 16 (by decide), hc16]
    exact hJ.rcx
  · rw [← hsl m 8, hWd 24 (by decide), hc24]
    exact hJ.rax
  · rw [← hsl m 16, hWd 32 (by decide), hc32]
    rfl
  · obtain ⟨a, hF, hl⟩ := hJ.own hn
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩, (hlv _).trans hl⟩
  · rcases hq with hq | hq
    · exact hq
    · exact .inl (hq.mono (by omega))
  · simp only [List.mem_singleton] at hq
    subst hq
    exact absurd rfl hne

/-- **`__rust_alloc(8 n, 8)`**, then the null test and the join. -/
theorem aCallW {k : Nat} (hp : Placed code k)
    (hra : SpecWX Alloc.Reg (Labels.label raL) RustAlloc.Pre RustAllocNN.Wt (NonNull RustAlloc.Post))
    (hse : SpecWX Alloc.Reg (Labels.label sewL) SpecExtendWith2.PreN SpecExtendWith2.Wt SpecExtendWith2.Post) {m :
        MachineData} (h : Pre m)
    {st1 : MachineState}
    (hm1 : Match (Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec) wA.S1 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 23)) (hn : nOf m ≠ 0) :
    Eventually (wstepX Alloc.Reg (Wt m)) (Ret m) st1 := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hst := h.stk
  have hn16 := h.n16
  have hsp0 := h.sp
  have hWR := hst.nat.1
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  ok_split wA1_ok with hdi1 hsi1 hsp1 hbx1 h141 hkk1 hpo1 hww1 hr1
  have hreg1 : ∀ q s, wA.S1.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
    have h' := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (fN.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk1 := hm1.kept hwf
  have hsp1' : rspOf st1.data = R 64 m := (hreg1 _ _ hsp1).trans (ptr0 rfl)
  have hcf1 : CallFrame m (R 64 m) (ws m) st1.data := ⟨wordsA h hm1 hwf hpo1 hr1, hm1.df, hk1⟩
  have hdi : (reg st1.data .rdi).toNat = 8 * nOf m := by rw [hreg1 _ _ hdi1]; exact s8_eval (E := EA) hn16
  have hsi : (reg st1.data .rsi).toNat = 8 := by rw [hreg1 _ _ hsi1]; rfl
  have hpre1 := rustAllocPre hst hsp1' hk1 hm1.df (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leafWX (env := EA) (k := k) (i := 23) hpc1 hra hpre1
    (fun q hq => .inr (.inl (raWin h hsp1' hq))) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hp0, hF, hal, hadd, hfr, hfr1, hsv⟩ := afterRustAlloc hst hsp1' hk1 hf1 hq
  rw [hdi] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hcf1.call hsv hfr1 fun pr hpr j hj hx => by
    have ho : 40 ≤ pr.1 ∧ pr.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (fM _ (by omega)) hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (hst.wNw.mono (by omega)), toNat_add_ofNat _ _ (by omega), hR, hWR] at hx
      omega
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1'])
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := fun q hq => hsv.1 q hq
  have fM2 := fM.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 64 m, 72)] (fun _ => 0) 0
  have hwfB : EB.WF := Env.wf_of ⟨⟨fM2, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmB : Match EB SB st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wB1_ok with haxB hcxB h14B hbxB hspB hkkB hwwB hrB
  refine walk_thenWX hp wB hwfB (by walk_ret)
    (allWithin_box wB wB_w (r := 0) (lo := 0) (hi := 64) rfl (by decide) (covR h)) hpc2 hmB ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st3 ⟨hm3, _, hpc3⟩ => fromJW hp hse h (p := reg st2.data .rax) ?_, trivial⟩
  · exfalso
    exact hp0 ((zero_test .rax true hc.1).mp rfl)
  have hreg3 : ∀ q s, wB.S0.reg q = some s → reg st3.data q = s.eval EB := fun q s hq => hm3.regs q s hq
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (fun _ => False) := by
    have h' := hm3.sameOutside_within hwfB hwwB
    exact h'.mono fun q ⟨pr, hpr, _⟩ => absurd hpr (List.not_mem_nil)
  have hk3 := hm3.kept hwfB
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun _ _ hx => hx
  have h14 : reg st2.data .r14 = reg m .rsi := (hreg2 .r14 rfl).trans (hreg1 _ _ h141)
  have hcs : ∀ q ∈ kept3, calleeSaved q = true := fun q hq => by
    simp only [kept3, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rfl
  refine ⟨hpc3, (hreg3 _ _ hspB).trans ((eval_ptr rfl 8).trans hsp2'.symm |>.trans hsp2'), hreg3 _ _ haxB,
    (hreg3 _ _ hcxB).trans h14, (hreg3 _ _ h14B).trans h14,
    (hreg3 _ _ hbxB).trans ((hreg2 .rbx rfl).trans ((hreg1 _ _ hbx1).trans rfl)),
    fun q hq => (hreg3 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkkB q hq))).trans ((hreg2 q (hcs q hq)).trans
      (hreg1 _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk1 q hq)))),
    fun _ => ⟨hp0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv _).trans hadd.1⟩,
    fun h' => absurd h' hn,
    fun q hq => (hlv q).trans (hadd.2 q hq), (hfr.trans hf3).mono fun q hq => ?_,
    hcf2.keep hf3 (fun _ _ _ _ hx => hx) hm3.df hk3⟩
  have none_of : ¬(m.dmem.get? q).isSome → m.dmem.get? q = none := fun hn' => by
    cases hm : m.dmem.get? q
    · rfl
    · rw [hm] at hn'; exact absurd rfl hn'
  rcases hq with (hq | hq | hq) | hq
  · exact .inr (.inr (.inr (none_of fun hq' => RustAlloc.not_fresh hF hq' hq)))
  · exact .inr (.inl hq)
  · have wN := hst.wNw
    have wN' := wN
    unfold NoWrap at wN'
    rw [inRange_iff (wN.mono (by omega)), hWR] at hq
    by_cases hlo : q.toNat < (R 64 m).toNat
    · refine .inr (.inr (.inl ((inRange_iff (h.wNw.mono (by omega))).mpr ?_)))
      rw [hW]
      omega
    · exact .inl ((inRange_iff (fN.mono (by omega))).mpr (by rw [hR] at hlo ⊢; omega))
  · exact hq.elim

/-- **The contract**: placed anywhere, `from_elem` returns a vector of `n` zero `F64`s. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hra : SpecWX Alloc.Reg (Labels.label raL) RustAlloc.Pre RustAllocNN.Wt (NonNull RustAlloc.Post))
    (hse : SpecWX Alloc.Reg (Labels.label sewL) SpecExtendWith2.PreN SpecExtendWith2.Wt SpecExtendWith2.Post) : SpecWX
        Alloc.Reg (Host.addrOf k) Pre Wt Post := by
  intro m h
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hn16 := h.n16
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 23)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, trivial⟩ trivial trivial
      trivial
  have hz : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 s8 s8) (.lit 0)).eval EA = b → (b = true ↔ nOf m = 0) :=
    fun b hb => by
      rw [s8_zero hb, show (EA.regs .rsi) = reg m .rsi from rfl]
      unfold nOf at hn16 ⊢
      omega
  ok_split wA0_ok with hax0 hcx0 h140 hbx0 hsp0 hkk0 hpo0 hww0 hr0
  refine walk_thenWX hp wA hwf (by walk_ret)
    (allWithin_box wA wA_w (r := 0) (lo := 0) (hi := 64) rfl (by decide) (covR h)) rfl hm ⟨fun st1 ⟨hm1, hc, hpc1⟩ =>
        fromJW hp hse h (p := 8#64) ?_,
    fun st1 ⟨hm1, hc, hpc1⟩ => aCallW hp hra hse h hm1 hpc1 fun h0 => absurd ((hz _ hc.1).mpr h0) (by decide),
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hn : nOf m = 0 := (hz _ hc.1).mp rfl
    have hsi : reg m .rsi = 0 := BitVec.eq_of_toNat_eq hn
    have hreg : ∀ q s, wA.S0.reg q = some s → reg st1.data q = s.eval EA := fun q s hq => hm1.regs q s hq
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
      have h' := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (fN.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk1 := hm1.kept hwf
    have hlv : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hf1 fun i hi hx =>
      not_inRange_of_apart (fG.mono (by omega) (Nat.le_refl _)).symm base_nw (fN.mono (by omega)) hi hx
    refine ⟨hpc1, (hreg _ _ hsp0).trans (eval_ptr rfl 8), hreg _ _ hax0, (hreg _ _ hcx0).trans hsi.symm,
      hreg _ _ h140, hreg _ _ hbx0, fun q hq => hreg _ _ (beq_iff_eq.mp (List.all_eq_true.mp hkk0 q hq)),
      fun h' => absurd hn h', fun _ => rfl, fun q _ => hlv q, hf1.mono fun q hq => .inl hq,
      ⟨wordsA h hm1 hwf hpo0 hr0, hm1.df, hk1⟩⟩
  · exfalso
    have h' : ovf.eval EA = false := hc.1
    rw [ovf_true (env := EA) hn16] at h'
    exact absurd h' (by decide)

end

end X86.Pilot.FromElemF64

end
