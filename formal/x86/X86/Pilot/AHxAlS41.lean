module

public import X86.Pilot.AHxAlGr2

/-!
# `cpu::execute::alloc`: from `note`'s return to the tail

`step49`: back from `grow` (`H49`), `w49`: its `ud2` refuted (the powers reach past `base`), the point 53. `step41`:
`w41`: the `ud2` leaves refuted; without `grow` the point 53 with `note`'s memory (`l53_none`); else `grow(m, nf - 1)`
(`growPre`), its return (`growEff`) and `step49`.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

theorem le_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  rw [ult_ofNat ha hb]
  have e2 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
    unfold CmpOp.apply
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    simp only [low_W64, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  rw [e2]
  by_cases h : a < b
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : a = b
    · simp [h']
    · simp only [h, h', decide_false, Bool.or_false]
      exact (decide_eq_false (by omega)).symm

theorem ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold CmpOp.apply
  simp only [low, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [AllocModel] [XHostV]

/-- Back from `grow`: as 53, without RAX. -/
structure H49 (k : Nat) (m : MachineData) (e : DataMem) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 49)
  rsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = MOf m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (bA m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (clA m)
  r15 : reg st.data .r15 = gOf m
  rbp : reg st.data .rbp = reg m .rbp
  ws : WordsAt st.data.dmem (R 112 m) (ws m)
  df : st.data.df = m.df
  so : SameOutside e st.data.dmem (WinN N m)
  kp : Kept e st.data.dmem

theorem step49 {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} (hpre : Pre m) {e : DataMem}
    (hL : L53 m e) (hlen : bA m < lenW e (gOf m)) {st : MachineState} (h : H49 k m e st) :
    Eventually (stepX) (Ret m) st := by
  have fr : Mapped st.data.dmem (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := fr_map hL.mem (fun q _ hs => h.kp q hs)
  obtain ⟨fM, fN⟩ := fr
  have gN : NoWrap (gOf m) 24 := hpre.gp.sNw.mono (by decide)
  have gM : Mapped st.data.dmem (gOf m) 24 := hL.gM.of_kept h.kp
  have gK : ∀ i < 24, st.data.dmem.get? (gOf m + BitVec.ofNat 64 i) = e.get? (gOf m + BitVec.ofNat 64 i) :=
    fun i hi => h.so _ (not_inRange_of_apart hpre.aw.hs hpre.gp.sNw hpre.mem.stk.wNw (by omega))
  let E := Env.ofMachine st.data [(R 112 m, 120), (gOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨gM, gN⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact fr_g hpre)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E S49 st.data := by
    have h0 : Match E (init [120, 24] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
    have a1 : (Sym.reg .r15).eval E = E.base 1 + BitVec.ofInt 64 0 := h.r15.trans (by
      rw [Env.base_eq (b := gOf m) (n := 24) rfl]; exact (BitVec.add_zero _).symm)
    exact h0.withAlias a1
  have hgw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word e (gOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl gM ho]
    exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact gK _ (by omega)
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (lenW e (gOf m)) := by
    rw [hgw 16 (by decide)]
    unfold lenW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (bA m) := h.r12
  have hb64 : bA m < 2 ^ 64 := by have := hL.nfle; unfold nfA at this; omega
  have hlen64 : lenW e (gOf m) < 2 ^ 64 := (word e (gOf m + BitVec.ofNat 64 16)).isLt
  ok_split w49_a with ax1 sp1 cs1 ww1 rg1
  walk_open hp w49 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc : (CmpOp.apply .ult .W64 (E.load 1 16 8) (E.regs .r12) ||
        CmpOp.apply .eq .W64 (E.load 1 16 8) (E.regs .r12)) = true := hc1.1
    rw [hl16, hr12, le_eval hlen64 hb64] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, _⟩ => by simp at hp
  exact step53 hp hput hpre hL ⟨hpc1, (hm1.regs .rsp _ sp1).trans (eval_ptr rfl 8),
    (reg_all hm1 cs1 (q := .rbx) (by simp)).trans h.rbx, (reg_all hm1 cs1 (q := .r12) (by simp)).trans h.r12,
    (reg_all hm1 cs1 (q := .r14) (by simp)).trans h.r14, (hm1.regs .rax _ ax1).trans (hgw 8 (by decide)),
    (reg_all hm1 cs1 (q := .rbp) (by simp)).trans h.rbp, fun p hp => (hf1.word fun _ _ h => h).trans (h.ws p hp),
    hm1.df.trans h.df, (h.so.trans hf1).mono fun q h => h.elim id False.elim, h.kp.trans (hm1.kept hwf)⟩

end

end X86.Pilot.AHxAl
