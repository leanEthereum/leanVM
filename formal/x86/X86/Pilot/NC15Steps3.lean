module

public import X86.Pilot.NC15Steps2

/-!
# `combine_rows`' fold block task: the entry

The decided register and word lists read back (`regs_of`, `mem_of`, `kp_of`); the prologue to the first block's head,
or the return of an empty range (`entry`).
-/

namespace X86.Pilot.NC15Steps3

open X86.Sym X86.Cfg X86.Code.F.New_call_28e09140 X86.Pilot.NC15Walks X86.Pilot.NC15Model X86.Pilot.NC15Steps1
open X86.Pilot.NC15Steps2 X86.Alloc X86.AllocModel

@[expose] public section

theorem regs_of {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64} {s : Sym}
    (hq : (q, s) ∈ l) : S.reg q = some s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem mem_of {S : SState} {r : Nat} {l : List (Nat × Sym)} (h : memIs S r l = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ l) : loadSym S.mem r o 8 = s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem kp_of {S : SState} {qs : List Reg64} (h : kp S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem ptrs_of {S : SState} (h : regsAre S ptrs = true) :
    S.reg .r13 = some (.ptr 0 160) ∧ S.reg .r14 = some (.ptr 0 112) ∧ S.reg .r15 = some (.ptr 0 128) ∧
      S.reg .rsp = some (.ptr 0 16) :=
  ⟨regs_of h (by simp [ptrs]), regs_of h (by simp [ptrs]), regs_of h (by simp [ptrs]), regs_of h (by simp [ptrs])⟩

section
variable [AllocModel]

omit [AllocModel] in
/-- The frame's registers after a walk from a point that had them. -/
theorem rg_of [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hr : R[0]? = some (G m, 240))
    (h : regsAre S ptrs = true) : Rg m st.data := by
  obtain ⟨h13, h14, h15, hsp⟩ := ptrs_of h
  have hR : (Env.ofMachine d R vars ret).regions[0]? = some (G m, 240) := hr
  exact ⟨(hm.regs .rsp _ hsp).trans (eval_ptr hR 16), (hm.regs .r13 _ h13).trans (eval_ptr hR 160),
    (hm.regs .r14 _ h14).trans (eval_ptr hR 112), (hm.regs .r15 _ h15).trans (eval_ptr hR 128)⟩

/-- Nothing is done before the range's start. -/
theorem done_le {m : MachineData} {d : DataMem} {b : Nat} (h : b ≤ sOf m) : Done m d b :=
  ⟨fun _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

omit [AllocModel] in
theorem ws_le {m : MachineData} : ∀ p ∈ ws m, p.1 + 8 ≤ 240 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

omit [AllocModel] in
theorem ws_fst {m : MachineData} : (ws m).map Prod.fst = wsO := rfl

/-- The registry through writes in the stack. -/
theorem live_T {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (T m) (stack + 304) q) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun i hi hq => by
    have h1 := hX _ hq
    have k0 := hpre.kG
    have k1 := hpre.kNw
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at k0
    unfold NoWrap at k1 b0
    simp only [← Nat.add_assoc] at k0 k1
    rw [inRange_iff (show (T m).toNat + (stack + 304) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega),
      toNat_add_ofNat _ _ (by omega)] at h1
    omega

/-- **What every point keeps, through frame writes** that miss the frame's words. -/
theorem bs_keepF {m : MachineData} (hpre : Pre m) {b : Nat} {d d' : MachineData} (h : Bs m b d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hav : avoidL wsO lim = true) (hs : sOf m ≤ b) (hb : b < eOf m) (hdf : d'.df = d.df)
    (hk : Kept d.dmem d'.dmem) : Bs m b d' := by
  obtain ⟨_, _, _, hg⟩ := gp hpre
  have hX : ∀ q, FrL m lim q → InRange (T m) (stack + 304) q := fun q hq => frL_T hpre hin hq
  have hlv : ∀ q, live d'.dmem q = live d.dmem q := live_T hpre hf hX
  refine ⟨⟨words_keepL hg h.cf.words hf (by rw [ws_fst]; exact hav) (by rw [ws_fst]; decide), hdf.trans h.cf.df,
    h.cf.kept.trans hk⟩, done_keep hpre hs hb h.cf.kept h.done hf (fun q hq => .inl (hX q hq)) hk
    (fun b' _ _ _ => hlv _), xt_keep h.cf.kept h.frame hf (fun q hq => .inl (hX q hq)),
    fun q hq => (hlv q).trans (h.lv q hq)⟩

variable [XHostV]

/-- **The prologue**: the pushes, the closure's words; the first block's head, or the return of an empty range. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => H25 k m (sOf m) st ∨ Ret m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre (Kept.refl m.dmem)
  have hmC := hpre.cl.map
  have aGC := ro_apartG hpre hpre.cl
  let E := Env.ofMachine m [(G m, 240), (clOf m, 40)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmC, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aGC)
  have hm : Match E S0 m := by
    have h0 : Match E (init [240, 40] [(.rsp, .ptr 0 232)]) m :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 232).trans (g_add m)).symm, trivial⟩ trivial trivial
        trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := G m) (n := 240) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := clOf m) (n := 40) rfl]
    simp
    rfl
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval E = cw m o := fun o ho => load_eq (r := 1) rfl hmC ho
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hfrT : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      writesWithin S [(0, 16, 64), (0, 184, 232)] = true →
      SameOutside m.dmem st'.data.dmem (FrL m [(16, 64), (184, 232)]) := fun S st' hm' hww =>
    frL_walk (m := m) hm' hwf hww rfl rfl
  refine walk_then hp w0 hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · ok_split w0_0 with hsp0 hcs0 hww0 hrg0
    have hes := (hcond _ hc.1).mp rfl
    have hf := (hfrT _ st' hm' (by
      simp only [writesWithin, List.all_eq_true] at hww0 ⊢
      intro w hw
      have := hww0 w hw
      simp only [List.any_cons, List.any_nil, Bool.or_false] at this ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
      omega)).mono fun q hq => frL_T hpre (by decide) hq
    refine ⟨exit_ret (r := 0) rfl hmG (o := 232) (by decide) (by rw [g_add]) hpc',
      exit_rsp hm' rfl hsp0 (k := 240) ?_, done_le hes, hf.mono fun q hq => .inr (.inr (.inl hq)),
      fun q _ => live_T hpre hf (fun _ h => h) q, fun r hr => (hm'.calleeSaved hcs0 r hr), hm'.kept hwf, hm'.df⟩
    rw [← g_add m, BitVec.add_assoc]
    rfl
  · ok_split w0_1 with hrg1 hpt1 hmi1 hpu1 hww1 hrr1
    have hlt : sOf m < eOf m := by
      have := (hcond _ hc.1)
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := hfrT _ st' hm' hww1
    have hk : Kept m.dmem st'.data.dmem := hm'.kept hwf
    have hw : ∀ o, o + 8 ≤ 240 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 240) (by rw [hrr1]; rfl) rfl ho
    have hpu : ∀ p ∈ pushL, word st'.data.dmem (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := fun p hp => by
      have hb : ∀ p ∈ pushL, p.2 + 8 ≤ 240 := by decide
      rw [hw p.2 (hb p hp), beq_iff_eq.mp (List.all_eq_true.mp hpu1 p hp)]
      rfl
    have hcf : CallFrame m (G m) (ws m) st'.data := by
      refine ⟨fun p hp => ?_, hm'.df, hk⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hw 16 (by decide), mem_of hmi1 (s := .load 1 24 8) (by simp)]; exact hl1 24 (by decide)
      · rw [hw 24 (by decide), mem_of hmi1 (s := .load 1 32 8) (by simp)]; exact hl1 32 (by decide)
      · rw [hw 32 (by decide), mem_of hmi1 (s := .load 1 16 8) (by simp)]; exact hl1 16 (by decide)
      · rw [hw 40 (by decide), mem_of hmi1 (s := .load 1 8 8) (by simp)]; exact hl1 8 (by decide)
      · rw [hw 48 (by decide), mem_of hmi1 (s := .load 1 0 8) (by simp)]
        exact hl1 0 (by decide)
      · rw [hw 56 (by decide), mem_of hmi1 (s := .reg .rdx) (by simp)]; rfl
      · exact hpu (.rbx, 184) (by simp [pushL])
      · exact hpu (.r12, 192) (by simp [pushL])
      · exact hpu (.r13, 200) (by simp [pushL])
      · exact hpu (.r14, 208) (by simp [pushL])
      · exact hpu (.r15, 216) (by simp [pushL])
      · exact hpu (.rbp, 224) (by simp [pushL])
      · show word st'.data.dmem (G m + BitVec.ofNat 64 232) = word m.dmem (rspOf m)
        rw [← g_add m]
        exact word_keepL g4 hf (by decide) (by decide)
    refine ⟨hpc', Nat.le_refl _, hlt, ⟨hcf, done_le (Nat.le_refl _),
      hf.mono fun q hq => .inr (.inr (.inl (frL_T hpre (by decide) hq))),
      fun q _ => live_T hpre hf (fun _ h => frL_T hpre (by decide) h) q⟩, rg_of hm' rfl hpt1, ?_⟩
    rw [hm'.regs .rbx _ (regs_of hrg1 (s := .reg .rsi) (by simp))]
    exact toN _

end

end

end X86.Pilot.NC15Steps3
