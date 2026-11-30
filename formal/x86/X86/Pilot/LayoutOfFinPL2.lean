module

public import X86.Pilot.LayoutOfFinPL
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks2

/-!
# `cpu::layout::layout_of`: a column of the placements' loop

At the loop's head (438): a `None` column stores `Placement::VIRTUAL` and goes on (`stepPL`), a `Some` column goes
to 443. The model's placement of a column by its kappa (`place_none`, `place_some`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- Column `j`'s kappa is `None`. -/
def entNone (ks : List (Option (BitVec 64))) (j : Nat) : Prop := ∀ h : j < ks.length, ks[j] = none

/-- Column `j` as the kappas' words show it, its kappa named. -/
theorem ks_cases2 {d : DataMem} {q : BitVec 64} {ks : List (Option (BitVec 64))} (h : KsAt d q ks) {j : Nat}
    (hj : j < ks.length) :
    (cmt ks (j + 1) = cmt ks j ∧ word d (q + BitVec.ofNat 64 (16 * j)) = 0 ∧ entNone ks j) ∨
      (∃ v, cmt ks (j + 1) = cmt ks j ++ [v] ∧ word d (q + BitVec.ofNat 64 (16 * j)) = 1 ∧
        word d (q + BitVec.ofNat 64 (16 * j + 8)) = v ∧ entIs ks j v) := by
  obtain ⟨e0, e8⟩ := h j hj
  rw [cmt_succ hj]
  cases hk : ks[j] with
  | none => rw [hk] at e0; exact .inl ⟨by simp, e0, fun _ => hk⟩
  | some v =>
    rw [hk] at e0
    exact .inr ⟨v, rfl, e0, e8 v hk, fun _ => hk⟩

theorem place_none {ks : List (Option (BitVec 64))} {j : Nat} (h : entNone ks j) (hj : j < ks.length) :
    ∀ hp : j < (placements ks).length, (placements ks)[j] = (BitVec.allOnes 64, 0) := fun hp => by
  rw [placements_get, h hj]; rfl

theorem place_some {ks : List (Option (BitVec 64))} {j : Nat} {v : BitVec 64} (h : entIs ks j v) (hj : j < ks.length) :
    ∀ hp : j < (placements ks).length, (placements ks)[j] = (v, (offsets (committed ks)).offs (cmt ks j).length) :=
  fun hp => by rw [placements_get, h hj]; rfl

theorem PE_of {d : DataMem} {pb : BitVec 64} {ps : List (BitVec 64 × BitVec 64)} {j : Nat} {a b : BitVec 64}
    (hps : ∀ h : j < ps.length, ps[j] = (a, b)) (h0 : word d (pb + BitVec.ofNat 64 (16 * j)) = a)
    (h8 : word d (pb + BitVec.ofNat 64 (16 * j + 8)) = b) : PE d pb ps j := fun h => by
  rw [hps h]; exact ⟨h0, h8⟩

variable [XHost] [AllocModel]

/-- **`PLB` through a walk that writes nothing** and keeps the loop's registers. -/
theorem PLB.nowalk {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {ob pb : BitVec 64}
    {j : Nat} {st st1 : MachineState} (hb : PLB m d0 q cb cc ob pb j st) (hj : j ≤ nCols)
    {R : List (BitVec 64 × Nat)} (hR0 : R[0]? = some (Fb m, 960)) {S : SState}
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF)
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st1.data) (hmem : S.mem = [])
    (hkp : kps S [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r10, .r12, .r13, .r14, .r15] = true)
    (hsp : S.reg .rsp = some (.ptr 0 16)) : PLB m d0 q cb cc ob pb j st1 := by
  have hww : writesWithin S [] = true := by rw [writesWithin, hmem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (frR hm1 hwf hww (r := 0) hR0 (by decide)).mono fun _ ⟨_, hp, _⟩ => absurd hp (List.not_mem_nil)
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq hf fun _ _ h => h
  have hw : ∀ (o : Nat) (v : BitVec 64), word st.data.dmem (F m + BitVec.ofNat 64 o) = v →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = v := fun o v h => (hf.word fun _ _ h => h).trans h
  have hkr : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r10, .r12, .r13, .r14, .r15],
      reg st1.data r = reg st.data r := fun r hr => reg_all hm1 hkp hr
  have hcap : capAt st1.data.dmem (F m + 144#64) = cc := by
    rw [← hb.w144]; unfold capAt; rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, hw _ _ rfl]
  exact ⟨((reg_of hm1 hsp).trans (eval_ptr hR0 16)).trans (fb16 m),
    KE.walkR hpre hb.ke hR0 hm1 hwf hww (by decide) (avoid_of (ws_off' m) (by omega) rfl) (avoidE m (by decide)),
    hb.q0, hb.eb.keepG (Z := fun _ => False) hf (fun _ h => h.elim) (fun _ _ h => h) (fun _ _ _ h => h)
      (fun _ _ h => h) fun x _ => hlv x, hb.pbk.keep hf (fun _ _ h => h) (hlv _),
    hb.pw.keep hf (by have : nCols = 158 := rfl; omega) (fun _ _ h => h), hw 16 _ hb.w16, hw 64 _ hb.w64, hcap,
    hw 504 _ hb.w504, hw 512 _ hb.w512, (hkr .rax (by simp)).trans hb.rax, (hkr .rbx (by simp)).trans hb.rbx,
    (hkr .rcx (by simp)).trans hb.rcx, (hkr .rdx (by simp)).trans hb.rdx, (hkr .rsi (by simp)).trans hb.rsi,
    (hkr .rbp (by simp)).trans hb.rbp, (hkr .r10 (by simp)).trans hb.r10, (hkr .r12 (by simp)).trans hb.r12,
    (hkr .r13 (by simp)).trans hb.r13, (hkr .r14 (by simp)).trans hb.r14, (hkr .r15 (by simp)).trans hb.r15⟩

/-- **A column of the placements' loop.** -/
theorem stepPL {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {d0 : DataMem} {q cb : BitVec 64}
    {cc : Nat} {ob pb : BitVec 64} {j : Nat} (st : MachineState) (h : PLk k m d0 q cb cc ob pb j st) :
    Eventually (stepX) (fun st' => (j + 1 < nCols ∧ PLk k m d0 q cb cc ob pb (j + 1) st') ∨
      (j + 1 = nCols ∧ D463 k m d0 q cb cc ob pb st') ∨ (∃ kk, P443 k m d0 q cb cc ob pb j kk st')) st := by
  obtain ⟨hpc, hj, hb⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := hb.ke.cf.kept
  have hk0 := hb.ke.k0
  have hnc : nCols = 158 := rfl
  have hqn := hb.eb.kb.nw
  have hpn := hb.pbk.nw
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have a1 := fresh_ap hb.eb.kb.f0 hqn (by decide) (frameM hpre hk0).1 (by decide)
  have a2 := fresh_ap hb.pbk.f0 hpn (by decide) (frameM hpre hk0).1 (by decide)
  have a3 := hb.pbk.aq
  unfold Apart at a1 a2 a3
  unfold NoWrap at hqn hpn hFn
  have heq : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hep : (pb + BitVec.ofNat 64 (16 * j)).toNat = pb.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
  have hmq : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * j)) 16 := hb.eb.kb.map.shift (by omega)
  have hmp : Mapped st.data.dmem (pb + BitVec.ofNat 64 (16 * j)) 16 := hb.pbk.map.shift (by omega)
  have hnq : NoWrap (q + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
  have hnp : NoWrap (pb + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16),
    (pb + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨hmq, hnq⟩, ⟨hmp, hnp⟩] [heq, hep, a1, a2, a3, hj, hnc, hqn, hpn, hFn]
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hb.rsp, fb16]
  have hal1 : BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r14) =
      q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [show st.data.regs.get64 .rbp = q from hb.rbp,
      show st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 16 * j) from hb.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [off2]; congr 2; omega
  have hal2 : BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) =
      pb + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 := by
    rw [show st.data.regs.get64 .rax = pb from hb.rax,
      show st.data.regs.get64 .r14 = BitVec.ofNat 64 (8 + 16 * j) from hb.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [off2]; congr 2; omega
  have hal := fb_al hpre
  have hm : Match E S438 st.data := by
    match_with using [S438] [hrsp, hal1, hal2] [hal]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r14) = _
      rw [hal1, Env.base_eq (r := 1) rfl]; rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (st.data.regs.get64 .r14) = _
      rw [hal2, Env.base_eq (r := 2) rfl]; rfl
  have hjl : j < (ksOf m).length := by rw [ks_len]; exact hj
  have hc15 := rcxC (show st.data.regs.get64 .r15 = BitVec.ofNat 64 nCols from hb.r15)
    (show st.data.regs.get64 .rcx = BitVec.ofNat 64 j from hb.rcx) hj
  have wp : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → S.regions = [960, 16, 16] → ∀ o, o + 8 ≤ 16 →
      word st1.data.dmem (pb + BitVec.ofNat 64 (16 * j + o)) = (loadSym S.mem 2 o 8).eval E :=
    fun S st1 hm1 hrg o ho => by
      rw [← off2]; exact hm1.word hwf (r := 2) (sz := 16) (by rw [hrg]; rfl) rfl ho
  ok_split f438_ok with a0kp a0cx a0r14 a0sp a0w0 a0w8 a0ww a0rg a1kp a1sp a1mem a1rg
  rcases ks_cases2 hb.eb.ks hjl with ⟨hcm, w0, hno⟩ | ⟨v, hcm, w0, w8, hev⟩
  · have l10 : E.load 1 0 4 = BitVec.ofNat 64 0 := by
      rw [load_eqN (r := 1) rfl hmq (by omega), BitVec.add_zero]
      exact wordN4' (hmq.mono (by omega)) (by omega) w0
    walk_open hp f438 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
    · have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r15)
          (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)))) = true := hc1.1
      rw [hc15] at hc
      have hlt : j + 1 < nCols := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; omega
      have hwe : PE st1.data.dmem pb (placements (ksOf m)) j := PE_of (place_none hno hjl)
        (by rw [← Nat.add_zero (16 * j), wp _ st1 hm1 a0rg 0 (by omega), a0w0]; rfl)
        (by rw [wp _ st1 hm1 a0rg 8 (by omega), a0w8]; rfl)
      refine .done _ (.inl ⟨hlt, (pl_fin hpre hb hj (R := [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16),
        (pb + BitVec.ofNat 64 (16 * j), 16)]) rfl rfl hwf _ st1 hm1 a0ww (by decide +kernel) a0cx a0r14 a0sp
        (by rw [hcm]; exact (reg_all hm1 a0kp (by simp)).trans hb.rsi) hwe).1 hlt hpc1⟩)
    · have hc : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r15)
          (BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)))) = false := hc1.1
      rw [hc15] at hc
      have he : j + 1 = nCols := by simpa using hc
      have hwe : PE st1.data.dmem pb (placements (ksOf m)) j := PE_of (place_none hno hjl)
        (by rw [← Nat.add_zero (16 * j), wp _ st1 hm1 a0rg 0 (by omega), a0w0]; rfl)
        (by rw [wp _ st1 hm1 a0rg 8 (by omega), a0w8]; rfl)
      refine .done _ (.inr (.inl ⟨he, (pl_fin hpre hb hj (R := [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16),
        (pb + BitVec.ofNat 64 (16 * j), 16)]) rfl rfl hwf _ st1 hm1 a0ww (by decide +kernel) a0cx a0r14 a0sp
        (by rw [hcm]; exact (reg_all hm1 a0kp (by simp)).trans hb.rsi) hwe).2 he hpc1⟩))
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
  · have l10 : E.load 1 0 4 = BitVec.ofNat 64 1 := by
      rw [load_eqN (r := 1) rfl hmq (by omega), BitVec.add_zero]
      exact wordN4' (hmq.mono (by omega)) (by omega) w0
    have hlt := cmt_lt hj hev
    walk_open hp f438 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = true := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
    · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = true := hc1.of_mem (by simp)
      rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
    · have hc : CmpOp.apply .eq .W64 (st.data.regs.get64 .rsi) (st.data.regs.get64 .rdx) = true := hc1.1
      rw [show st.data.regs.get64 .rsi = _ from hb.rsi, show st.data.regs.get64 .rdx = _ from hb.rdx,
        addNe (by omega) (by omega) (by omega)] at hc
      exact absurd hc (by decide)
    · exact .done _ (.inr (.inr ⟨v, hpc1, hj, hev, hlt, PLB.nowalk hpre hb (by omega) rfl hwf hm1 a1mem a1kp a1sp⟩))

end

end X86.Pilot.LayoutOf
