module

public import X86.Pilot.DropPgmWalks

/-!
# The drop glue of `Program`: the points and the capacity step

A point (`At`): the pc, `Pt` with the blocks freed so far `L`, registers `rs`, and with `sl` the `Program`'s pointer
saved at 8 in the frame. The walks' environments (`envS`, `envB`), the values, and `capStep`: one step for every
walk decided by `capLeaf` (a capacity zero leads to the next cut, otherwise `free` on its buffer).
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_5d7b6841
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.DropSeq (F nw cz_eval)
open X86.Pilot.DropSeq2 (K pM W Core Com Pt nums F_eq own_later wmap fmap pt_mid pt_cl free_step mid cl)
open X86.Pilot.Drop4 (buf_ne buf_zero)

@[expose] public section

/-! ## Leaf checks -/

theorem keepsAll_spec {S0 S : SState} {ks : List Reg64} (h : keepsAll S0 ks S = true) :
    ∀ q ∈ ks, ∃ v, S0.reg q = some v ∧ S.reg q = some v := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at this
  obtain ⟨h1, v, hv⟩ := this
  exact ⟨v, hv, h1.trans hv⟩

theorem same_spec {ks : List Reg64} {S : SState} (h : same ks S = true) : ∀ q ∈ ks, S.reg q = some (.reg q) := by
  intro q hq
  have := List.all_eq_true.mp h q hq
  simpa only [beq_iff_eq] using this

theorem capLeaf_spec {S0 : SState} {c r o : Nat} {rdi : Sym} {ks : List Reg64} {lf : Leaf}
    (h : capLeaf S0 c r o rdi ks lf = true) : keepsAll S0 ks lf.S = true ∧
      ((lf.stop = .at c ∧ mid lf.S = true ∧ (zc r o, true) ∈ lf.conds) ∨
       (lf.stop = .call "free" c ∧ cl lf.S = true ∧ (zc r o, false) ∈ lf.conds ∧ lf.S.reg .rdi = some rdi)) := by
  unfold capLeaf at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  split at h2
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
    exact .inl ⟨by assumption, h2.1, h2.2⟩
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h2
    exact .inr ⟨h2.1.1.1, h2.1.1.2, h2.1.2, h2.2⟩

theorem regs_keep [Labels] {env : Env} {S0 S : SState} {d d' : MachineData} (hm : Match env S0 d)
    (hm' : Match env S d') : ∀ {rs : List (Reg64 × BitVec 64)}, keepsAll S0 (rs.map Prod.fst) S = true →
      AllOf (fun p : Reg64 × BitVec 64 => reg d p.1 = p.2) rs →
      AllOf (fun p : Reg64 × BitVec 64 => reg d' p.1 = p.2) rs
  | [], _, _ => trivial
  | p :: rs, hk, ⟨h1, h2⟩ => by
    obtain ⟨v, h0, h1'⟩ := keepsAll_spec hk p.1 (List.mem_cons_self ..)
    refine ⟨(hm'.regs _ _ h1').trans ((hm.regs _ _ h0).symm.trans h1), regs_keep hm hm' ?_ h2⟩
    simp only [keepsAll, List.map_cons, List.all_cons, Bool.and_eq_true] at hk ⊢
    exact hk.2

theorem regs_cs {d d2 : MachineData} (hk : ∀ q, calleeSaved q = true → reg d2 q = reg d q) :
    ∀ {rs : List (Reg64 × BitVec 64)}, (rs.map Prod.fst).all calleeSaved = true →
      AllOf (fun p : Reg64 × BitVec 64 => reg d p.1 = p.2) rs →
      AllOf (fun p : Reg64 × BitVec 64 => reg d2 p.1 = p.2) rs
  | [], _, _ => trivial
  | p :: rs, hc, ⟨h1, h2⟩ => by
    simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hc
    exact ⟨(hk _ hc.1).trans h1, regs_cs hk hc.2 h2⟩

/-! ## Values -/

theorem cntR_eval [Labels] {E : Env} {q : Reg64} {n j : Nat} (hr : E.regs q = BitVec.ofNat 64 (n - j)) (hj : j < n)
    (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg q) (.lit 1)) (.lit 0))).eval E = !decide (j + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (E.regs q) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = _
  rw [hr, DropSeq.dec_eval hj]
  simp only [CmpOp.apply, low_W64]
  by_cases h : j + 1 = n
  · simp [h]
  · have : BitVec.ofNat 64 (n - (j + 1)) ≠ 0 := by
      intro h'
      have h2 : (BitVec.ofNat 64 (n - (j + 1))).toNat = 0 := by rw [h']; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    simpa [h] using this

theorem nextR_eval [Labels] {E : Env} {a b : Reg64} {n i : Nat} (ha : E.regs a = BitVec.ofNat 64 n)
    (hb : E.regs b = BitVec.ofNat 64 i) (hi : i < n) (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .eq .W64 (.reg a) (.bin .add .W64 (.reg b) (.lit 1)))).eval E = !decide (i + 1 = n) := by
  show (!CmpOp.apply .eq .W64 (E.regs a) (BinOp.apply .add .W64 (E.regs b) (BitVec.ofNat 64 1))) = _
  rw [ha, hb]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  · intro h
    rw [h]

theorem r13_eval [Labels] {E : Env} {i : Nat} (h : E.regs .r12 = BitVec.ofNat 64 i) :
    r13S.eval E = BitVec.ofNat 64 (3 * i) := by
  show BinOp.apply .add .W64 (E.regs .r12) (BinOp.apply .mul .W64 (E.regs .r12) (BitVec.ofNat 64 2)) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

theorem a91_eval [Labels] {E : Env} {p : BitVec 64} {i : Nat} (h14 : E.regs .r14 = p)
    (h13 : E.regs .r13 = BitVec.ofNat 64 (3 * i)) : a91.eval E = p + BitVec.ofNat 64 (24 * i) := by
  show BinOp.apply .add .W64 (E.regs .r14) (BinOp.apply .mul .W64 (E.regs .r13) (BitVec.ofNat 64 8)) = _
  rw [h14, h13]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul]
  congr 2
  omega

theorem a75_eval [Labels] {E : Env} {p : BitVec 64} {i : Nat} (h14 : E.regs .r14 = p)
    (h12 : E.regs .r12 = BitVec.ofNat 64 i) : a75.eval E = p + BitVec.ofNat 64 (24 * i) := by
  show BinOp.apply .add .W64 (E.regs .r14) (BinOp.apply .mul .W64 (r13S.eval E) (BitVec.ofNat 64 8)) = _
  rw [h14, r13_eval h12]
  simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_mul]
  congr 2
  omega

/-- A word of a field. -/
theorem fa_add (s : BitVec 64) (o o' : Nat) : fa s o + BitVec.ofNat 64 o' = s + BitVec.ofNat 64 (o + o') := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

section
variable [AllocModel] {m : MachineData}

/-! ## The points -/

/-- A point at `c`: the blocks `L` freed, the registers `rs`, with `sl` the `Program`'s pointer saved at 8. -/
structure At [XHostV] (k c : Nat) (m : MachineData) (L : List (BitVec 64 × Nat)) (rs : List (Reg64 × BitVec 64))
    (sl : Bool) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c)
  pt : Pt N blkM m st.data L
  regs : AllOf (fun p : Reg64 × BitVec 64 => reg st.data p.1 = p.2) rs
  slot : sl = true → word st.data.dmem (F m + BitVec.ofNat 64 8) = pM m

theorem At.congrL [XHostV] {k c : Nat} {L L' : List (BitVec 64 × Nat)} {rs : List (Reg64 × BitVec 64)} {sl : Bool}
    {st : MachineState} (h : At k c m L rs sl st) (hL : L = L') : At k c m L' rs sl st := hL ▸ h

omit [AllocModel] in
theorem slot_keep {sl : Bool} {d d' : MachineData} (h : sl = true → word d.dmem (F m + BitVec.ofNat 64 8) = pM m)
    (ht : SameB d.dmem d'.dmem (F m + BitVec.ofNat 64 8) 64) :
    sl = true → word d'.dmem (F m + BitVec.ofNat 64 8) = pM m :=
  fun hs => (word_congr fun i hi => ht i (by omega)).trans (h hs)

/-! ## Environments -/

section
variable [Labels]

theorem env0 (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(F m, 72)] vars ret).WF := by
  obtain ⟨r, hL⟩ := hp.pfx
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre.core
  have := hpre.core.sp
  exact Env.wf_of ⟨⟨fmap hpre.core hL hp.eff, nw (a := F m) (n := 72) (by omega)⟩, trivial⟩
    (List.pairwise_singleton _ _)

theorem env_of (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    {a : BitVec 64} {n : Nat} (hmap : Mapped d.dmem a n) (hnw : NoWrap a n) (hw : Apart a n (W m) (K + 8))
    {vars : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine d [(F m, 72), (a, n)] vars ret).WF := by
  obtain ⟨r, hL⟩ := hp.pfx
  have hF := fmap hpre.core hL hp.eff
  obtain ⟨hFn, hW, hr, hK⟩ := nums hpre.core
  have := hpre.core.sp
  unfold NoWrap at hnw; unfold Apart at hw
  refine Env.wf_of ⟨⟨hF, nw (a := F m) (n := 72) (by omega)⟩, ⟨hmap, nw (a := a) (n := n) (by omega)⟩, trivial⟩ ?_
  have h01 : Apart (F m) 72 a n := by unfold Apart; omega
  exact List.Pairwise.cons (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact h01)
    (List.pairwise_singleton _ _)

/-- The frame and the `Program`. -/
theorem envS (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (pM m, 232)] vars ret).WF ∧ Mapped d.dmem (pM m) 232 ∧
      SameB m.dmem d.dmem (pM m) 232 := by
  have hs : SameB m.dmem d.dmem (pM m) 232 := hp.com.elems
  have hmp : Mapped d.dmem (pM m) 232 := fun i hi => by rw [hs i hi]; exact hpre.core.tMap i hi
  exact ⟨env_of hpre hp hmp hpre.core.tNw hpre.core.tW, hmp, hs⟩

/-- The frame and bytes of a block not yet freed. -/
theorem envB (hpre : Pre m) {d : MachineData} {L q : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    (hL : blkM m = L ++ q) {b : BitVec 64 × Nat} (hb : b ∈ q) {o n : Nat} (hon : o + n ≤ b.2)
    {a : BitVec 64} (ha0 : b.1 + BitVec.ofNat 64 o = a) (hn0 : 0 < n := by omega) {vars : Nat → BitVec 64}
    {ret : BitVec 64} :
    (Env.ofMachine d [(F m, 72), (a, n)] vars ret).WF ∧ Mapped d.dmem a n ∧ SameB m.dmem d.dmem a n := by
  subst ha0
  obtain ⟨-, hbm, hbs⟩ := own_later hpre.core hL hp.eff hb
  have hbB : b ∈ blkM m := by rw [hL]; exact List.mem_append_right _ hb
  obtain ⟨-, -, -, hn, -, hwb, -⟩ := hpre.core.own b hbB
  unfold NoWrap at hn; unfold Apart at hwb
  have ha : (b.1 + BitVec.ofNat 64 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨env_of hpre hp (hbm.shift hon) ?_ ?_, hbm.shift hon, same_off hbs hon⟩
  · unfold NoWrap; omega
  · unfold Apart; rw [ha]; omega

end

/-! ## The capacity step -/

/-- **A walk decided by `capLeaf`**: the buffer whose capacity the walk tests, freed if any; the registers `rs` and
the saved pointer kept. -/
theorem capStep [XHostV] {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hpre : Pre m) {c c' : Nat} {L : List (BitVec 64 × Nat)} {rs : List (Reg64 × BitVec 64)} {sl : Bool}
    {st : MachineState} (h : At k c m L rs sl st) {R' : List (BitVec 64 × Nat)} {S : SState} {r o : Nat}
    {rdi : Sym} {s : BitVec 64}
    (hwf : (Env.ofMachine st.data ((F m, 72) :: R') (fun _ => 0) (Host.addrOf (k + c')).toBitVec).WF)
    (hm : Match (Env.ofMachine st.data ((F m, 72) :: R') (fun _ => 0) (Host.addrOf (k + c')).toBitVec) S st.data)
    (hok : allL (run code jumps cuts c S) (capLeaf S c' r o rdi (rs.map Prod.fst)) = true)
    (hcs : (rs.map Prod.fst).all calleeSaved = true)
    (hcap : (Env.ofMachine st.data ((F m, 72) :: R') (fun _ => 0) (Host.addrOf (k + c')).toBitVec).load r o 8 =
      capOf m.dmem s)
    (hrdi : rdi.eval (Env.ofMachine st.data ((F m, 72) :: R') (fun _ => 0) (Host.addrOf (k + c')).toBitVec) =
      ptrOf m.dmem s)
    (hL : ∃ q, blkM m = L ++ (bufB m.dmem s ++ q)) :
    Eventually (stepX) (At k c' m (L ++ bufB m.dmem s) rs sl) st := by
  rcases hw0 : run code jumps cuts c S with _ | lv
  · rw [hw0] at hok; exact absurd hok Bool.false_ne_true
  rw [hw0] at hok
  have hok' : ∀ lf ∈ lv, capLeaf S c' r o rdi (rs.map Prod.fst) lf = true := List.all_eq_true.mp hok
  refine walk_cases hp hw0 hwf (fun lf hlf => ?_) h.pc hm fun lf hlf st' ⟨hm', hcd, hpc'⟩ => ?_
  · rcases (capLeaf_spec (hok' lf hlf)).2 with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · trivial
    · rfl
  obtain ⟨hk, hl⟩ := capLeaf_spec (hok' lf hlf)
  have hrs := regs_keep hm hm' hk h.regs
  have hz := cz_eval (Env.ofMachine st.data ((F m, 72) :: R') (fun _ => 0) (Host.addrOf (k + c')).toBitVec) r o
  rw [hcap] at hz
  rcases hl with ⟨hs, hmid, hc⟩ | ⟨hs, hcl, hc, hrd⟩
  · rw [hs] at hpc'
    have hc0 : capOf m.dmem s = 0 := by
      have := hcd.of_mem hc; rw [zc, hz] at this; exact of_decide_eq_true this
    obtain ⟨hpt, ht⟩ := pt_mid hpre.core h.pt hwf hm' hmid
    refine .done _ ⟨hpc', ?_, hrs, slot_keep h.slot ht⟩
    rw [buf_zero hc0, List.append_nil]; exact hpt
  · rw [hs] at hpc'
    have hc0 : capOf m.dmem s ≠ 0 := by
      have := hcd.of_mem hc; rw [zc, hz] at this; exact of_decide_eq_false this
    obtain ⟨hrsp', hc', he', hdf', ht⟩ := pt_cl hpre.core h.pt hwf hm' hcl
    obtain ⟨q, hq⟩ := hL
    rw [buf_ne hc0] at hq ⊢
    exact free_step hfree hpre.core hq hc' he' hrsp' ((hm'.regs .rdi _ hrd).trans hrdi) hdf' rfl hpc'
      fun st2 hpc2 hcs2 hpt ht2 => .done _ ⟨hpc2, hpt, regs_cs hcs2 hcs hrs, slot_keep (slot_keep h.slot ht) ht2⟩

end

end

end X86.Pilot.DropPgm
