module

public import X86.Pilot.GkrMsgStep

/-!
# `gkr::add_message`: the two call steps

A point's walk start (`matchSW`), a leaf's word as a frame value (`wordAt`), an operand's words (`opWord`), an
operand's place (`opReg`), and the steps: a walk to `mul_unreduced` and its contract (`stepMul`), a walk to `reduce` and
its contract (`stepRed`), from the decided `mulOk` and `redOk`.
-/

namespace X86.Pilot.GkrMsgCall

open X86.Sym X86.Code.F.Gkr_add_message_d8ca4e3e X86.Pilot.GkrMsgVal X86.Pilot.GkrMsgModel X86.Pilot.GkrMsgStep
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

theorem allOf_rg [Labels] {env : Env} {d : MachineData} {rg : List (Reg64 × Nat × Nat)}
    (h : ∀ p ∈ rg, d.regs.get64 p.1 = (Sym.ptr p.2.1 (p.2.2 : Int)).eval env) :
    AllOf (fun p : Reg64 × Sym => d.regs.get64 p.1 = p.2.eval env)
      (rg.map fun p => (p.1, Sym.ptr p.2.1 (p.2.2 : Int))) := by
  induction rg with
  | nil => trivial
  | cons p rg ih => exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

theorem g_add {m : MachineData} (h : (G m).toNat + 4896 ≤ 2 ^ 64) {o : Nat} (ho : o < 4896) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)

/-- A frame word apart from a frame window. -/
theorem notWin {m : MachineData} (g5 : (G m).toNat + 4896 ≤ 2 ^ 64) {o n x : Nat} (hx : x + 8 ≤ 4800)
    (hon : o + n ≤ 4800) (h : x + 8 ≤ o ∨ o + n ≤ x) :
    ∀ i < 8, ¬InRange (G m + BitVec.ofNat 64 o) n (G m + BitVec.ofNat 64 x + BitVec.ofNat 64 i) := by
  intro i hi hin
  rw [inRange_iff (by rw [g_add g5 (by omega)]; omega), g_add g5 (by omega),
    toNat_add_ofNat _ _ (by rw [g_add g5 (by omega)]; omega), g_add g5 (by omega)] at hin
  omega

/-- The caller's words lie in the pushes' 56 bytes. -/
theorem ws_lt {m : MachineData} : ∀ p ∈ ws m, p.1 + 8 ≤ 56 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

section
variable [XHostV]

/-- **A point's walk start.** -/
theorem matchSW {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk}
    {rg : List (Reg64 × Nat × Nat)} {st : MachineState} (hA : At kk m a L rg st) (hrg : ∀ p ∈ rg, p.2.1 < 5)
    (b : Nat) : Match (E kk m st b) (SW rg) st.data := by
  obtain ⟨g1, _, _, _, _⟩ := gp hpre
  have h0 : Match (E kk m st b) (init [4800, 128, 1024, 1024, 56] (regsS rg)) st.data := by
    refine match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm,
      hA.rbx.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hA.rbp.trans (eval_ptr rfl 40).symm,
      allOf_rg fun p hp => ?_⟩ trivial trivial trivial
    obtain ⟨sz, hsz⟩ := R_get m (hrg p hp)
    exact (hA.regs p hp).trans (eval_ptr hsz p.2.2).symm
  refine ((h0.withAlign ?_).withAlign ?_).withAlign ?_
  · rw [Env.base_eq (b := G m) (n := 4800) rfl]; omega
  · rw [Env.base_eq (b := eqP m) (n := 128) rfl]; exact hpre.eAl
  · rw [Env.base_eq (b := accP m) (n := 1024) rfl]; exact hpre.aAl

/-- A register the leaf names as a region's place. -/
theorem leafReg {kk : Nat} {m : MachineData} {st : MachineState} {b : Nat} {S : SState} {st1 : MachineState}
    (hm1 : Match (E kk m st b) S st1.data) {q : Reg64} {r o : Nat} (hr : r < 5)
    (h : S.reg q = some (.ptr r (o : Int))) : st1.data.regs.get64 q = baseR m r + BitVec.ofNat 64 o := by
  obtain ⟨sz, hsz⟩ := R_get m hr
  rw [hm1.regs q _ h]
  exact eval_ptr (env := E kk m st b) hsz o

/-- **A leaf's word as a frame value**: what `wv` decides of the leaf's symbolic word. -/
theorem wordAt {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk} {st : MachineState}
    (hs : Start kk m a L st) {b : Nat} {S : SState} {st1 : MachineState} (hm1 : Match (E kk m st b) S st1.data)
    (hreg : S.regions = [4800, 128, 1024, 1024, 56]) {r o sz : Nat}
    (hr : [4800, 128, 1024, 1024, 56][r]? = some sz) (ho : o + 8 ≤ sz) {v : Val} {k w : Nat}
    (hv : wv L (loadSym S.mem r o 8) v k w = true) :
    word st1.data.dmem (baseR m r + BitVec.ofNat 64 o) = v.ev m k w := by
  have hr5 : r < 5 := by
    rcases (by omega : r < 5 ∨ 5 ≤ r) with h | h
    · exact h
    · rw [List.getElem?_eq_none (by simp; omega)] at hr; cases hr
  obtain ⟨sz', hsz⟩ := R_get m hr5
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  rw [hm1.word hwf (r := r) (sz := sz) (by rw [hreg]; exact hr) hsz ho]
  exact wv_sound (fun _ h => ld0 hpre hs.cf.kept h) hs.live (fun _ h => ld1 hpre hs.cf.kept hs.fr h)
    (fun _ h => ld2 hpre hs.cf.kept hs.fr h) (fun _ h => ld3 hpre hs.cf.kept hs.fr h) _ _ _ _ hv

/-- **An operand's words**: chunk `k` of `v` at `o` in the frame or `eq`, at the leaf. -/
theorem opWord {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk} {st : MachineState}
    (hs : Start kk m a L st) {b : Nat} {S : SState} {st1 : MachineState} (hm1 : Match (E kk m st b) S st1.data)
    (hreg : S.regions = [4800, 128, 1024, 1024, 56]) {r o n : Nat} {v : Val}
    (hr : r = 0 ∧ o + 32 * n ≤ 4800 ∨ r = 1 ∧ o = 0 ∧ n ≤ 4) (hv : opOk L S r o n v = true) :
    ∀ k < n, ∀ w < 4, word st1.data.dmem (baseR m r + BitVec.ofNat 64 (o + 32 * k + 8 * w)) = v.ev m k w := by
  intro k hk w hw
  have hvk := List.all_eq_true.mp (List.all_eq_true.mp hv k (List.mem_range.mpr hk)) w (List.mem_range.mpr hw)
  rcases hr with ⟨rfl, hb⟩ | ⟨rfl, rfl, hn⟩
  · exact wordAt hpre hs hm1 hreg (r := 0) rfl (by omega) hvk
  · exact wordAt hpre hs hm1 hreg (r := 1) rfl (by omega) hvk

/-- An operand's place: the frame's 128 bytes at `o`, or `eq`. -/
theorem opReg {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {r o oO : Nat}
    (h : opIn r o oO = true) (hO : oO + 256 ≤ 4800) :
    Mapped d (baseR m r + BitVec.ofNat 64 o) 128 ∧ NoWrap (baseR m r + BitVec.ofNat 64 o) 128 ∧
      (baseR m r + BitVec.ofNat 64 o).toNat % 32 = 0 ∧
      ((baseR m r + BitVec.ofNat 64 o).toNat + 128 ≤ (G m).toNat + oO ∨
        (G m).toNat + oO + 256 ≤ (baseR m r + BitVec.ofNat 64 o).toNat) ∧
      ((baseR m r + BitVec.ofNat 64 o).toNat + 128 ≤ (G m).toNat + 24 ∨
        (G m).toNat + 32 ≤ (baseR m r + BitVec.ofNat 64 o).toNat) ∧
      (r = 0 ∧ (baseR m r + BitVec.ofNat 64 o).toNat = (G m).toNat + o ∧ o + 128 ≤ 4800 ∨
        r = 1 ∧ o = 0 ∧ baseR m r + BitVec.ofNat 64 o = eqP m) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨n1, -, -, n4, -⟩ := nums hpre
  simp only [opIn, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨rfl, ha⟩, h1⟩, h2⟩, h3⟩ | ⟨rfl, rfl⟩
  · have e := g_add g5 (o := o) (by omega)
    rw [baseR0]
    have hp := part_ok hpre.kMap hpre.kNw hk (b := G m + BitVec.ofNat 64 o) (n := 128) (by omega) (by omega)
    refine ⟨hp.1, hp.2, ?_, ?_, ?_, .inl ⟨rfl, e, h2⟩⟩ <;> omega
  · rw [baseR1, BitVec.add_zero]
    have := hpre.eAl
    exact ⟨hpre.eMap.of_kept hk, hpre.eNw, this, by omega, by omega, .inr ⟨rfl, rfl, rfl⟩⟩

/-- The caller's words miss a frame window. -/
theorem wsOut {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 4800) :
    ∀ p ∈ ws m, ∀ j < 8,
      ¬InRange (G m + BitVec.ofNat 64 o) n (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  intro p hp j hj hin
  have hl := ws_lt p hp
  rw [inRange_iff (by rw [g_add g5 (by omega)]; omega), g_add g5 (by omega),
    toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- A walk's frame writes, from the return slot on, lie in the frame. -/
theorem frWalk {m : MachineData} (hpre : Pre m) {d0 d1 d2 : DataMem} (h0 : SameOutside d0 d1 (Fr m))
    (h1 : SameOutside d1 d2 (InRange (G m + BitVec.ofNat 64 24) (4800 - 24))) : SameOutside d0 d2 (Fr m) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  exact (h0.trans h1).mono fun p h => h.elim id fun h => .inl (h.widen0 (by decide) (by unfold NoWrap; omega))

/-- A callee's window lies in the frame. -/
theorem frCall {m : MachineData} (hpre : Pre m) {d0 d1 d2 : DataMem} (h0 : SameOutside d0 d1 (Fr m)) {o n : Nat}
    (hn : o + n ≤ 4800) (h1 : SameOutside d1 d2 (InRange (G m + BitVec.ofNat 64 o) n)) :
    SameOutside d0 d2 (Fr m) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  exact (h0.trans h1).mono fun p h => h.elim id fun h => .inl (h.widen0 hn (by unfold NoWrap; omega))

/-- The leaf's frame and the caller's words, through a walk writing the frame from the return slot on. -/
theorem walkFrame {kk : Nat} {m : MachineData} (hpre : Pre m) {a : Nat} {L : List Chunk} {st : MachineState}
    (hs : Start kk m a L st) {b : Nat} {S : SState} {st1 : MachineState} (hm1 : Match (E kk m st b) S st1.data)
    (hww : writesWithin S [(0, 24, 4800)] = true) :
    CallFrame m (SA m) (ws m) st1.data ∧ SameOutside m.dmem st1.data.dmem (Fr m) ∧
      SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (4800 - 24)) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := gp hpre
  have hwf := env_ok hpre hs.cf.kept (Host.addrOf (kk + b)).toBitVec
  have hf1 := hm1.sameOutside_range hwf hww (r := 0) (sz := 4800) (lo := 24) (hi := 4800) rfl
    (by unfold NoWrap; omega) (by decide)
  refine ⟨hs.cf.walk hm1 hwf hww (r := 4) (sz := 56) rfl rfl fun q hq _ b' sz' hb => ?_, frWalk hpre hs.fr hf1, hf1⟩
  simp only [List.mem_singleton] at hq
  subst hq
  simp only [R] at hb
  cases hb
  show Apart (G m) 4800 (SA m) 56
  unfold Apart
  omega

omit [XHostV] in
theorem cs_of (q : Reg64) (h : [Reg64.r12, .r13, .r14, .r15].contains q = true) : calleeSaved q = true := by
  cases q <;> first | rfl | exact absurd h (by decide)

/-- The registers the next point names, through a callee keeping the callee-saved ones. -/
theorem regsNext {kk : Nat} {m : MachineData} {st : MachineState} {b : Nat} {S : SState} {st1 st2 : MachineState}
    (hm1 : Match (E kk m st b) S st1.data) {rg : List (Reg64 × Nat × Nat)} (hrg : regsOk S rg = true)
    (hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) :
    ∀ p ∈ rg, st2.data.regs.get64 p.1 = baseR m p.2.1 + BitVec.ofNat 64 p.2.2 := by
  intro p hp
  have h := List.all_eq_true.mp hrg p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hc, hq⟩, h5⟩ := h
  rw [hcs _ (cs_of _ hc)]
  exact leafReg hm1 h5 hq

end

end

end X86.Pilot.GkrMsgCall
