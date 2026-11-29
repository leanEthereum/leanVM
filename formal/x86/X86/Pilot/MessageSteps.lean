module

public import X86.Pilot.MessageModel

/-!
# The pool task of `constraints::message_joined`: the frame's kit, the prologue and the exit

The frame's places (`geo`, `gp`), a walk's or a callee's writes in the frame as ranges of offsets (`FrL`), what they
keep (`words_keepL`, `bs_keep`, decided by `avoidL`), the frame's environment (`envF`); the prologue (`entry`) and
the exit (`exit`).
-/

namespace X86.Pilot.MessageSteps

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel

@[expose] public section

/-! ## The frame's places -/

theorem geo {m : MachineData} (h : 2224 ≤ (rspOf m).toNat) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 2144 ∧
      (T m).toNat = (rspOf m).toNat - 2224 := by
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hsa, ?_, by unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega⟩
  unfold G
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
  omega

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Bytes of the frame in the ranges `lim`, offsets from `G`. -/
def FrL (m : MachineData) (lim : List (Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, (G m).toNat + q.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2

/-- The words at the offsets miss the ranges. -/
def avoidL (offs : List Nat) (lim : List (Nat × Nat)) : Bool :=
  offs.all fun o => lim.all fun q => decide (o + 8 ≤ q.1) || decide (q.2 ≤ o)

/-- The ranges lie in the frame. -/
def inFr (lim : List (Nat × Nat)) : Bool := lim.all fun q => decide (q.2 ≤ 2144)

theorem inFr_mem {m : MachineData} {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 2144 := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hin q hq)
  omega

/-- A walk's writes, all in the frame (region 0 at `G`), as ranges. -/
theorem frL_walk [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : R[0]? = some (G m, 2144)) (hl : lim.all (fun p => p.1 == 0) = true) :
    SameOutside d.dmem st'.data.dmem (FrL m (lim.map fun p => (p.2.1, p.2.2))) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
    have h0 : p.1 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hl p hp)
    simp only [Env.ofMachine_regions] at hbq
    rw [h0, hr] at hbq
    cases hbq
    exact ⟨(p.2.1, p.2.2), List.mem_map.mpr ⟨p, hp, rfl⟩, h1, h2⟩

/-- A callee's window of the frame, as a range. -/
theorem frL_of_inRange {m : MachineData} (hg : (G m).toNat + 2144 < 2 ^ 64) {o n : Nat} (h : o + n ≤ 2144)
    {p : BitVec 64} (hp : InRange (G m + BitVec.ofNat 64 o) n p) : FrL m [(o, o + n)] p := by
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hp
  exact ⟨(o, o + n), List.mem_singleton_self _, by simp only; omega, by simp only; omega⟩

theorem frL_mono {m : MachineData} {lim lim' : List (Nat × Nat)} (h : ∀ q ∈ lim, q ∈ lim') {p : BitVec 64}
    (hp : FrL m lim p) : FrL m lim' p := by
  obtain ⟨q, hq, h1, h2⟩ := hp
  exact ⟨q, h q hq, h1, h2⟩

/-- **Frame words a write misses**, decided by `avoidL`. -/
theorem words_keepL {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {d d' : DataMem}
    {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim))
    (hav : avoidL (ws.map Prod.fst) lim = true) (hws : (ws.map Prod.fst).all (fun o => decide (o + 8 ≤ 2144)) = true) :
    WordsAt d' (G m) ws :=
  h.keep hf fun p hp i hi ⟨q, hq, h1, h2⟩ => by
    have hpm : p.1 ∈ ws.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have h8 := of_decide_eq_true (List.all_eq_true.mp hws p.1 hpm)
    have hq' := List.all_eq_true.mp (List.all_eq_true.mp hav p.1 hpm) q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq'
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

section
variable [Host]

/-- The places of the frame, the pushes and the stack. -/
theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat % 32 = 0 ∧ (T m).toNat ≤ (G m).toNat ∧ (G m).toNat + 2144 ≤ (SA m).toNat ∧
      (SA m).toNat + 48 = (rspOf m).toNat ∧ (T m).toNat + 2224 = (rspOf m).toNat ∧ (T m).toNat + 2232 ≤ 2 ^ 64 := by
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have k0 := hpre.kNw
  have hl := hpre.kLo
  unfold NoWrap at k0
  omega

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 2144) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, -, -, -, h⟩ := gp hpre
  obtain ⟨-, h1, h2, -, -, -⟩ := gp hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 2144 ∧ NoWrap (G m) 2144 := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hk, by unfold NoWrap; omega⟩

/-- Output slot `i`'s byte `o`, as a number. -/
theorem out_nat {m : MachineData} (hpre : Pre m) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < eOf m) {o : Nat} (ho : o < 48) :
    (outE m i + BitVec.ofNat 64 o).toNat = (outE m (sOf m)).toNat + 48 * (i - sOf m) + o := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m i + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (48 * (i - sOf m) + o) := by
    unfold outE
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The stack below the return address holds the frame. -/
theorem frL_T {m : MachineData} (hpre : Pre m) {lim : List (Nat × Nat)} (hin : inFr lim = true) {p : BitVec 64}
    (h : FrL m lim p) : InRange (T m) 2224 p := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have := inFr_mem hin h
  rw [inRange_iff (by omega)]
  omega

/-- Items' outputs below `i` are apart from the stack. -/
theorem out_notT {m : MachineData} (hpre : Pre m) {i' : Nat} (h1 : sOf m ≤ i') (h2 : i' < eOf m) {o : Nat}
    (ho : o < 48) : ¬InRange (T m) 2224 (outE m i' + BitVec.ofNat 64 o) := by
  obtain ⟨_, -, -, -, -, h5⟩ := gp hpre
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0
  rw [inRange_iff (by omega), out_nat hpre h1 h2 ho]
  have : 48 * (i' - sOf m) + o < 48 * (eOf m - sOf m) := by
    have : i' - sOf m < eOf m - sOf m := by omega
    omega
  omega

/-- The output words written stay through the frame's writes. -/
theorem done_keep {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d d' : DataMem} (h : Done m d i)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (T m) 2224 p) : Done m d' i :=
  fun i' h1 h2 e he c hc => by
    rw [hf.word fun j hj hx => out_notT hpre h1 (by omega) (o := 16 * e + 8 * c + j) (by omega) (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hX _ hx)]
    exact h i' h1 h2 e he c hc

omit [Host] in
theorem ws_le {m : MachineData} : ∀ p ∈ ws m, p.1 ≤ 48 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **What every point keeps, through frame writes** that miss the constants. -/
theorem bs_keep {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i ≤ eOf m) {d d' : MachineData} (h : Bs m i d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL [288, 264, 280, 272, 200] lim = true) (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) : Bs m i d' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  refine ⟨h.cf.keep hf (fun p hp j hj hx => ?_) hdf hk, words_keepL (by omega) h.cst hf hav (by simp [cstW]),
    done_keep hpre hi h.done hf fun p hp => frL_T hpre hin hp,
    (h.frame.trans hf).mono fun p hp => hp.elim id fun hp => .inr (frL_T hpre hin hp), hb.trans h.rbp⟩
  have := ws_le p hp
  have hm := inFr_mem hin hx
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hm
  omega

/-- The frame's environment and its match, RSP 160 into the frame. -/
theorem envF {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem)
    (hsp : rspOf st.data = G m + BitVec.ofNat 64 160) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) ret) SF st.data := by
  obtain ⟨hga, _, _, _, _, _⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  refine ⟨Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _), ?_⟩
  have h0 : Match (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) ret) (init [2144] [(.rsp, .ptr 0 160)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)

/-- **The exit**: the pushes popped, the return. -/
theorem exit {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : X483 k m st) :
    Eventually (step1 Host.exe) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.cf.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_0 with hsp hpop hmem
  refine walk_then hp wX hwf (by walk_ret) hX.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hcf := hX.cf
  refine ⟨exit_ret (r := 0) rfl hmS (o := 48) (by decide) (hcf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    fun i h1 h2 => hd ▸ hX.done i h1 h2, hd ▸ hX.frame,
    exit_saved hm' rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hcf.kept, hm'.df.trans hcf.df⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn

omit [Host] in
/-- Nothing is done before the range's start. -/
theorem done_le {m : MachineData} {d : DataMem} {i : Nat} (h : i ≤ sOf m) : Done m d i :=
  fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega)

/-- **The prologue**: the pushes, the aligned frame, the closure's words; the first item's head, or the exit. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => H22 k m (sOf m) st ∨ X483 k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hrg3 hsv1 hww1 hrg1
  refine walk_then hp wE hwf0 (by walk_ret) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf0 hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl
      (by unfold NoWrap; omega) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 160 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1984) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    have ha := and_m32 (SA m)
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    rw [ha]
    omega
  have hreg1 : ∀ q ∈ [Reg64.rdi, .rsi, .rdx], st1.data.regs.get64 q = m.regs.get64 q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrg3 q hq))
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    have hsv : ∀ i < 6, word st1.data.dmem (SA m + BitVec.ofNat 64 (8 * i)) =
        m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
      rw [hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))]
      rfl
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv 0 (by decide)
    · exact hsv 1 (by decide)
    · exact hsv 2 (by decide)
    · exact hsv 3 (by decide)
    · exact hsv 4 (by decide)
    · exact hsv 5 (by decide)
    · show word st1.data.dmem (SA m + BitVec.ofNat 64 48) = _
      rw [sa48, hf1.word fun j hj h => by
        rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega]
  have cK := hpre.cl.k
  have c0 := hpre.cl.nw
  unfold Apart at cK
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = cw m o :=
    fun o ho => hf1.word fun j hj h => by
      rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)] at h
      omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 2144), (clOf m, 40)] (fun _ => 0) 0
  have hmC := hpre.cl.map.of_kept hk1
  have a1 : Apart (G m) 2144 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = cw m o :=
    fun o ho => (load_eq (r := 1) rfl hmC ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [2144, 40] [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 160).symm,
        (hreg1 .rdi (by simp)).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)
  have hfr1 : ∀ p, InRange (SA m) 48 p → InRange (T m) 2224 p := fun p h => by
    rw [inRange_iff (by omega)] at h ⊢
    omega
  have hcond : ∀ b : Bool, cR.eval EP = b → (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [cR, SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hreg1 .rsi (by simp),
      show (Sym.reg .rdx).eval EP = _ from hreg1 .rdx (by simp)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have cf2 : ∀ (st2 : MachineState) (lim : List (Nat × Nat)), SameOutside st1.data.dmem st2.data.dmem (FrL m lim) →
      inFr lim = true → st2.data.df = st1.data.df → Kept st1.data.dmem st2.data.dmem →
      CallFrame m (SA m) (ws m) st2.data ∧ SameOutside m.dmem st2.data.dmem (InRange (T m) 2224) := by
    intro st2 lim hf hin hdf hk
    refine ⟨hcf1.keep hf (fun p hp j hj hx => ?_) hdf hk,
      (hf1.trans hf).mono fun p h => h.elim (hfr1 p) (frL_T hpre hin)⟩
    have := ws_le p hp
    have hm := inFr_mem hin hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hm
    omega
  refine walk_then hp wP hwfP (by walk_ret) hpc1 hmP ⟨fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inr ?_),
    fun st2 ⟨hm2, hc2, hpc2⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split wP_0 with hsp0 hbp0 h288 hww0 hrg0
    have hes := (hcond _ hc2.1).mp rfl
    have hf2 := frL_walk hm2 hwfP hww0 (m := m) rfl rfl
    obtain ⟨hcf, hfr⟩ := cf2 st2 _ hf2 (by decide) hm2.df (hm2.kept hwfP)
    exact ⟨hpc2, hcf, done_le hes, hfr.mono fun p h => .inr h,
      (hm2.regs .rbp _ (beq_iff_eq.mp hbp0)).trans hrbp1⟩
  · ok_split wP_1 with hsp1' hbp1' hcx h288 hcs hww1' hrg1'
    have hlt : sOf m < eOf m := by
      have := hcond _ hc2.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf2 := frL_walk hm2 hwfP hww1' (m := m) rfl rfl
    obtain ⟨hcf, hfr⟩ := cf2 st2 _ hf2 (by decide) hm2.df (hm2.kept hwfP)
    have hw : ∀ o, o + 8 ≤ 2144 → word st2.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm2.word hwfP (r := 0) (sz := 2144) (by rw [hrg1']; rfl) rfl ho
    refine ⟨hpc2, Nat.le_refl _, hlt, ⟨hcf, fun p hp => ?_, done_le (Nat.le_refl _), hfr.mono fun p h => .inr h,
      (hm2.regs .rbp _ (beq_iff_eq.mp hbp1')).trans hrbp1⟩, (hm2.regs .rsp _ hsp1').trans (eval_ptr rfl 160),
      (hm2.regs .rcx _ hcx).trans ((hreg1 .rsi (by simp)).trans (toN _))⟩
    have hc := fun q (hq : q ∈ cstSlots) => beq_iff_eq.mp (List.all_eq_true.mp hcs q hq)
    simp only [cstW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hw 288 (by decide), h288]; exact hreg1 .rdx (by simp)
    · rw [hw 264 (by decide), hc (264, 32) (by simp [cstSlots])]; exact hl1 32 (by decide)
    · rw [hw 280 (by decide), hc (280, 8) (by simp [cstSlots])]; exact hl1 8 (by decide)
    · rw [hw 272 (by decide), hc (272, 16) (by simp [cstSlots])]; exact hl1 16 (by decide)
    · rw [hw 200 (by decide), hc (200, 24) (by simp [cstSlots])]; exact hl1 24 (by decide)

end

end

end X86.Pilot.MessageSteps
