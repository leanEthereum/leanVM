module

public import X86.Pilot.NC10Model
public import X86.Pilot.NC10Walks
public import X86.Cfg.Tac2
public import X86.Pilot.HashManyGroup

/-!
# `New_call_10`'s entry: the pushes, the closure's copies, the first task's head or the return
-/

namespace X86.Pilot.NC10Entry

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Walks X86.Pilot.NC10Model

@[expose] public section

theorem g384 (m : MachineData) : G m + BitVec.ofNat 64 384 = rspOf m := below_add _ _

section
variable [AllocModel]

/-- The places as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (G m).toNat + 384 = (rspOf m).toNat ∧ (WB m).toNat + WIN = (G m).toNat ∧ (G m).toNat + 392 ≤ 2 ^ 64 := by
  have h0 := hpre.sp
  have h1 := hpre.fNw
  unfold NoWrap at h1
  have e1 : (G m).toNat = (rspOf m).toNat - 384 := toNat_below (by omega_only [h0])
  have e2 : (WB m).toNat = (rspOf m).toNat - (WIN + 384) := toNat_below h0
  rw [e1]
  generalize (WB m).toNat = a at *
  generalize (rspOf m).toNat = r at *
  generalize WIN = b at *
  omega_only [h0, h1, e2]

/-- The frame: data memory, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (G m) 392 ∧ NoWrap (G m) 392 := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have h1 := hpre.fNw
  unfold NoWrap at h1
  exact ⟨mapped_sub hpre.fMap hpre.fNw (by omega_only [g1]) (by omega_only [g1]), by unfold NoWrap; omega_only [g2]⟩

/-- A byte of the frame below the return address lies in `XT`'s window. -/
theorem g_xt {m : MachineData} (hpre : Pre m) {t : Nat} {p : BitVec 64} (h : InRange (G m) 384 p) : XT m t p := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  have n2 := hpre.fNw
  unfold NoWrap at n2
  rw [inRange_iff (by omega_only [g2])] at h
  exact .inl ((inRange_iff (by omega_only [g1, g2])).mpr ⟨by omega_only [g1, h], by omega_only [g1, h]⟩)

end

section
variable [AllocModel] [Host]

/-- **The entry**: no tasks, the return; else the first task's head. -/
theorem entry {k : Nat} (hp : Placed code k) (cv : Cv) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => AtRet cv m st ∨ At39 k cv m (sOf m) st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre
  have cA := hpre.fC
  have cN := hpre.cNw
  have bg := hpre.big
  unfold Apart at cA
  unfold NoWrap at cN
  have hrsp : m.regs.get64 .rsp = G m + BitVec.ofNat 64 384 := (g384 m).symm
  let E := Env.ofMachine m [(G m, 392), (clo m, 96)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨fm, fn⟩, ⟨hpre.cMap, hpre.cNw⟩] [g0, g1, g2, cA, cN]
  have hm : Match E S0 m := by match_with using [S0] [hrsp, clo] [g0]
  ok_split w0_ok with a0cs a0kp a0sp a0144 a0336 a0344 a0352 a0360 a0368 a0376 a0ww a0rg a1kp a1ax a1sp a1r12
    a1r13 a1w160 a1w72 a1w192 a1w184 a1w208 a1w8 a1w200 a1w48 a1w216 a1w240 a1w128 a1w120 a1w136 a1w144 a1w336
    a1w344 a1w352 a1w360 a1w368 a1w376 a1ww a1rg
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · -- No tasks: the return.
    have hse0 : (m.regs.get64 .rdx).toNat ≤ (m.regs.get64 .rsi).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      omega
    have hse : eOf m ≤ sOf m := hse0
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl fm (by decide) (by rw [g384]) hpc1,
      exit_rsp hm1 rfl a0sp (by rw [← g384, BitVec.add_assoc]; rfl), ?_, ?_, ?_⟩)
    · exact fun t ht => absurd ht.2 (by have := ht.1; omega)
    · refine (hm1.sameOutside_within hwf a0ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩
    · exact ⟨fun r hr => hm1.calleeSaved a0cs r hr, hm1.kept hwf, hm1.df⟩
  · -- The first task's head.
    have hse0 : (m.regs.get64 .rsi).toNat < (m.regs.get64 .rdx).toNat := by
      have hc := hc1
      simp +zetaDelta only [CondsOk, AllOf, SBool.eval, Sym.eval, Env.ofMachine_regs, CmpOp.apply, BitVec.ult,
        low_W64, and_true, Bool.not_eq_eq_eq_not, decide_eq_true_eq, Bool.not_false] at hc
      omega
    have hse : sOf m < eOf m := hse0
    have e384 : (G m + BitVec.ofNat 64 384).toNat = (G m).toNat + 384 := toNat_add_ofNat _ _ (by omega_only [g2])
    have h384 : WordsAt st1.data.dmem (G m) [(384, word m.dmem (rspOf m))] := by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      refine (keepW (a := G m + BitVec.ofNat 64 384) (hm1.sameOutside_within hwf a1ww)
        (by omega_only [e384, g2])
        fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_).trans (by rw [g384]; rfl)
      rw [e384]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2 <;>
        omega_only [h1, h2]
    have hL : ∀ o, o + 8 ≤ 96 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cMap ho
    have hsh : (Sym.bin .shl .W64 (.reg .rsi) (.lit 14)).eval E = BitVec.ofNat 64 (16384 * sOf m) := by
      show BinOp.apply .shl .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 14) = _
      rw [X86.Pilot.HashMany.shlN _ (by decide)]
      congr 1
      unfold sOf reg
      omega
    have hsv := words_walk hm1 hwf (r := 0) (sz' := 392) (by rw [a1rg]; rfl) rfl w0_syms
    simp (disch := decide) only [List.map_cons, List.map_nil, hL, hsh] at hsv
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hsv
    refine .done _ (.inr ⟨hpc1, Nat.le_refl _, hse, by reg_fast [] [], ?_, ?_,
      ⟨WordsAt.sub (WordsAt.append hsv h384) fun p hp => ?_, hm1.df, hm1.kept hwf⟩, ?_,
      fun t' h1 h2 => absurd h2 (by omega)⟩)
    · show st1.data.regs.get64 .r12 = _
      rw [reg_of hm1 a1r12]
      exact ((BitVec.ofNat_toNat 64 (m.regs.get64 .rsi)).trans (BitVec.setWidth_eq _)).symm
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 a1r13]
      exact hL 0 (by decide)
    · simp only [wsT, wsE, wsX, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, reg, widthP] at hp ⊢
      rcases hp with ((((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl)) | rfl)
      all_goals simp
    · refine (hm1.sameOutside_within hwf a1ww).mono fun p ⟨q, hq, b, sz, hb, h1, h2⟩ => g_xt hpre ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hb <;> simp only at h1 h2
      all_goals exact (inRange_iff (by omega_only [g2])).mpr ⟨by omega_only [h1], by omega_only [h2]⟩

end

end

end X86.Pilot.NC10Entry
