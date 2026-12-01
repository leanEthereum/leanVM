module

public import X86.Pilot.LayoutBuildFlKit
public import X86.Pilot.DispatchAllocRg
public import X86.Pilot.NC10Model

/-!
# `cpu::layout::build`: the fill's dispatch family

`dispatch(nT, New_call_10, &closure)` (the closure at frame 264..368, `FillCtx::fill` over `chunks_mut(&mut tasks, 1)`)
as an allocating family (`New_call_10` allocates and frees its `staged` buffer), `flF`: stack `NC10Model.WIN + 384`;
inputs every byte of data memory at the dispatch entry outside the dispatch's window, the registry and the fill's
chunks; range `s..e`'s outputs its tasks' chunks of the table's filled columns (`flOut`); its result each chunk word
the column's value at its row. `FlD`: what the dispatch entry knows (the turn's `TS` with the closure's words, the
tasks' chunks). `FillTasks`: `New_call_10`'s contract on every range keeping `RegInv` (`TasksRg`), the hypothesis the
task's Program theorem discharges.

`fl_none`, `fl_disj`: the chunks are fresh at the build's entry, apart from the registry, inside `q` or `virt`, and
distinct tasks' chunks apart.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc X86.Pilot.DispatchAllocRg
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel]

/-- The fill's task stack: `New_call_10`'s frame and its callees' window. -/
def flS : Nat := NC10Model.WIN + 384

variable [XHostV]

/-- **The fill's dispatch family.** -/
noncomputable def flF (D : Nat) (m : MachineData) (V : Vals) (B : Bufs) (t : Nat) : Family where
  S := flS
  ro := fun d p => (d.dmem.get? p).isSome ∧ ¬InRange (stackWin (D + flS) d) (D + flS + 8) p ∧
    ¬InRange base size p ∧ ¬flOut m B t 0 (nT m t) p
  out := fun _ s e p => flOut m B t s e p
  post := fun _ s e _ m1' => ∀ i, s ≤ i → i < e → ∀ c < tw t, ∀ r < chunkN m t i,
    word m1'.dmem (chunkP m B t c i + BitVec.ofNat 64 (8 * r)) = cv V m (tbase t + lcol t c) (4096 * i + r)

/-- The closure's words (frame 264 to 360): `&width`, `&n_rows`, `&FillCtx`, `&table`, the outputs, `nrows`,
`&skip`'s bounds, `&padding`, the tasks, their chunk size and count (twice). -/
def LF (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) : List (Nat × BitVec 64) :=
  [(264, F m + BitVec.ofNat 64 432), (272, F m + BitVec.ofNat 64 104), (280, F m + BitVec.ofNat 64 656),
    (288, F m + BitVec.ofNat 64 120), (296, B.O), (304, BitVec.ofNat 64 (nrows m)),
    (312, F m + BitVec.ofNat 64 240), (320, F m + BitVec.ofNat 64 248), (328, F m + BitVec.ofNat 64 392),
    (336, T), (344, 1#64), (352, BitVec.ofNat 64 (nT m t)), (360, BitVec.ofNat 64 (nT m t))]

/-- The frame's words at the fill's dispatch. -/
def LD (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) : List (Nat × BitVec 64) :=
  LCt m B t T ++ [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
    (536, BitVec.ofNat 64 (nT m t))] ++ LF m B t T

/-- **What the fill's dispatch entry knows**: RSP the frame's base less 8 (the return address pushed), the closure
at frame 264, `nT` tasks, `New_call_10`; the turn's `TS` with the closure's words; the tasks' chunks. -/
structure FlD (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  data : dataOf d = F m + BitVec.ofNat 64 264
  nn : nOf d = nT m t
  call : callOf d = Labels.label X86.Code.F.New_call_f142c997.sym
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) (LD m B t T) (DoneB t) d
  tasks : TasksAt m B t T vp (tw t) d.dmem

/-- **The fill's tasks' contract** (`New_call_10`'s, keeping `RegInv`) at its dispatch. -/
def FillTasks (D : Nat) (TP : MachineData → Prop) (V : Vals) : Prop :=
  ∀ m B t Pd pcap T vp d, Pre D TP m → FlD D V m B t Pd pcap T vp d → TasksRg (flF D m V B t) d

/-! ## The chunks -/

/-- A chunk byte: fresh at the entry, apart from the registry, in `q` or `virt`. -/
theorem fl_none {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : Body D V m B d) {t s e : Nat} {p : BitVec 64} (t6 : t < 6) (hp : flOut m B t s e p) :
    m.dmem.get? p = none ∧ ¬InRange base size p ∧ (InRange B.Q (8 * qn m) p ∨ InRange B.P (8 * B.Pc) p) := by
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have hpc := hb.pc
  obtain ⟨i, c, r, -, h2, -, hr, hw⟩ := fl_word h hpc t6 hp
  have inB : ∀ {b : BitVec 64} {n : Nat}, Own m d.dmem b n → InRange b n p →
      m.dmem.get? p = none ∧ ¬InRange base size p := fun {b n} bO hin => by
    have hn : n ≠ 0 := by intro h0; unfold InRange at hin; omega
    obtain ⟨-, -, -, bnw, bg, -⟩ := bO.2 hn
    refine ⟨bO.none hin, fun hx => ?_⟩
    exact apX bg bnw base_nw hin hx
  rcases hw with ⟨pos, n, -, hn, hq, hin, -⟩ | ⟨l, -, hl, hs, hin, -⟩
  · have hrow := row_lt hr
    have qs := h.ck.qSz
    have hQ := inR8_sub (N := 8 * qn m) (by omega) (by omega) hin
    exact ⟨(inB qO hQ).1, (inB qO hQ).2, .inl hQ⟩
  · have hrow := row_lt hr
    have e1 : l * steps m + (4096 * i + r) < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    have hP := inR8_sub (N := 8 * B.Pc) (by omega) (by omega) hin
    exact ⟨(inB pO hP).1, (inB pO hP).2, .inr hP⟩

omit [AllocModel] [XHostV] in
/-- A multiple's quotient. -/
theorem lane_eq {l l' s x x' : Nat} (hx : x < s) (hx' : x' < s) (h : l * s + x = l' * s + x') : l = l' ∧ x = x' := by
  have hs : 0 < s := by omega
  have e1 : (x + l * s) / s = l := by rw [Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hx, Nat.zero_add]
  have e2 : (x' + l' * s) / s = l' := by rw [Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hx', Nat.zero_add]
  have : l = l' := by rw [← e1, ← e2]; congr 1; omega
  subst this
  omega

/-- **Distinct tasks' chunks are apart.** -/
theorem fl_disj {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : Body D V m B d) {t s1 e1 s2 e2 : Nat} {p : BitVec 64} (t6 : t < 6) (hle : e1 ≤ s2)
    (h1 : flOut m B t s1 e1 p) (h2 : flOut m B t s2 e2 p) : False := by
  have hpc := hb.pc
  obtain ⟨i1, c1, r1, -, a2, ac, ar, aw⟩ := fl_word h hpc t6 h1
  obtain ⟨i2, c2, r2, b1, b2, bc, br, bw⟩ := fl_word h hpc t6 h2
  have ri1 := row_lt ar
  have ri2 := row_lt br
  have rr1 : r1 < 4096 := Nat.lt_of_lt_of_le ar (Nat.min_le_left _ _)
  have rr2 : r2 < 4096 := Nat.lt_of_lt_of_le br (Nat.min_le_left _ _)
  have hne : i1 ≠ i2 := by omega
  have nc := h.ck.nc
  obtain ⟨-, g1, -⟩ := tcol_of t6 ac
  obtain ⟨-, g2, -⟩ := tcol_of t6 bc
  have qO := hb.own' (p := B.Q) (n := 8 * qn m) (by simp [Bufs.list])
  have pO := hb.own' (p := B.P) (n := 8 * B.Pc) (by simp [Bufs.list])
  have qp : 8 * qn m ≠ 0 → 8 * B.Pc ≠ 0 → Apart B.Q (8 * qn m) B.P (8 * B.Pc) := fun h1 h2 =>
    disj_idx hb.dj (i := 1) (j := 3) (by simp [Bufs.list]) (by simp [Bufs.list]) (by decide) h1 h2
  have qs := h.ck.qSz
  have virtQ : ∀ {l pos x y : Nat}, l < lanes → x < steps m → pos + y + 1 ≤ qn m →
      InRange (B.P + BitVec.ofNat 64 (8 * (l * steps m + x))) 8 p →
      InRange (B.Q + BitVec.ofNat 64 (8 * (pos + y))) 8 p → False := fun {l pos x y} hl hx hy hP hQ => by
    have e1 : l * steps m + x < lanes * steps m := by
      have := Nat.mul_le_mul_right (steps m) (Nat.succ_le_of_lt hl)
      rw [Nat.succ_mul] at this
      omega
    have iP := inR8_sub (N := 8 * B.Pc) (by omega) (by omega) hP
    have iQ := inR8_sub (N := 8 * qn m) (by omega) (by omega) hQ
    have q0 : 8 * qn m ≠ 0 := by omega
    have p0 : 8 * B.Pc ≠ 0 := by omega
    exact apX (qp q0 p0) (qO.2 q0).2.2.2.1 (pO.2 p0).2.2.2.1 iQ iP
  rcases aw with ⟨pos, n, hw, hn, hq, hin, hj⟩ | ⟨l, hw, hl, hs, hin, hj⟩ <;>
    rcases bw with ⟨pos', n', hw', hn', hq', hin', hj'⟩ | ⟨l', hw', hl', hs', hin', hj'⟩
  · by_cases hc : c1 = c2
    · subst hc
      rw [hw] at hw'
      simp only [Win.q.injEq] at hw'
      omega
    · have hg : tbase t + lcol t c1 ≠ tbase t + lcol t c2 := fun e => hc (lcol_inj t6 (by omega))
      exact win_disj (nv := nv m) (by rw [nc]; decide) h.ck.k4
        (by rw [nc, show nCols = 158 from rfl]; exact g1) (by rw [nc, show nCols = 158 from rfl]; exact g2) hg hw
        hw' (j := pos + (4096 * i1 + r1)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · exact virtQ hl' (by omega) (by omega) hin' hin
  · exact virtQ hl (by omega) (by omega) hin hin'
  · obtain ⟨el, ex⟩ := lane_eq (show 4096 * i1 + r1 < steps m by omega) (show 4096 * i2 + r2 < steps m by omega)
      (hj.symm.trans hj')
    omega

end

end

end X86.Pilot.LayoutBuild
