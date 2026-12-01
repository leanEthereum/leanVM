module

public import X86.Pilot.LayDefs

/-!
# `AdditiveNttF64::layers`: lemmas on the frame

The stack's numbers (`Geo`), ranges inside it (`Pre.sub`, `Pre.frame`), a walk's frame (`fr_frame`), the caller's
words after the entry (`ws_entry`), the registry through the frame's writes (`live_W`), the bytes every point keeps
(`rs_keep`, `self_keep`).
-/

namespace X86.Pilot.Lay

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

theorem B_add (m : MachineData) : B m + BitVec.ofNat 64 160 = rspOf m := r_add 160 m

/-- The caller's words' offsets. -/
def wsOffs : List Nat := [112, 120, 128, 136, 144, 152, 160]

theorem avoid_ws (m : MachineData) {lim : List (Nat × Nat × Nat)}
    (h : wsOffs.all (fun o => decide (o + 8 ≤ 168) && lim.all fun q => q.1 != 0 || decide (o + 8 ≤ q.2.1) ||
      decide (q.2.2 ≤ o)) = true) : wordsAvoid (ws m) 0 168 lim = true := by
  simpa only [wordsAvoid, ws, wsOffs, List.all_cons, List.all_nil] using h

theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 112 ≤ p.1 ∧ p.1 ≤ 160 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem apartIn {a W b : BitVec 64} {k N w : Nat} (h : Apart W N a k) (h1 : W.toNat ≤ b.toNat)
    (h2 : b.toNat + w ≤ W.toNat + N) : Apart b w a k := by
  unfold Apart at *
  omega

theorem nwIn {W b : BitVec 64} {N w : Nat} (h : NoWrap W N) (h2 : b.toNat + w ≤ W.toNat + N) : NoWrap b w := by
  unfold NoWrap at *
  omega

section
variable [AllocModel] [XHostV]

/-- The stack's numbers. -/
structure Geo (m : MachineData) : Prop where
  w : (W m).toNat = (rspOf m).toNat - (stack + 192)
  b : (B m).toNat = (rspOf m).toNat - 160
  lo : stack + 192 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem Pre.geo {m : MachineData} (h : Pre m) : Geo m := by
  have h0 := h.stk.sp
  have h1 := h.stk.wNw
  obtain ⟨e1, e2⟩ := h.stk.nat
  unfold NoWrap at h1
  exact ⟨e1, e2, by omega, by omega⟩

/-- A range within the stack: data memory, not wrapping, apart from the registry, `runs`, `self` and the table. -/
theorem Pre.sub {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (W m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (W m).toNat + (stack + 200)) :
    Mapped m.dmem b k ∧ NoWrap b k ∧ Apart b k base size ∧ Apart b k (rsOf m) (16 * nOf m) ∧
      Apart b k (selfOf m) 32 ∧ Apart b k tbl 16 :=
  ⟨mapped_sub h.stk.wMap h.stk.wNw h1 h2, nwIn h.stk.wNw h2, apartIn h.stk.wG h1 h2,
    apartIn h.rsW.symm h1 h2, apartIn h.sW.symm h1 h2, apartIn h.gW.symm h1 h2⟩

theorem Pre.frame {m : MachineData} (h : Pre m) :
    Mapped m.dmem (B m) 168 ∧ NoWrap (B m) 168 ∧ Apart (B m) 168 base size ∧ Apart (B m) 168 (rsOf m) (16 * nOf m) ∧
      Apart (B m) 168 (selfOf m) 32 ∧ Apart (B m) 168 tbl 16 := by
  have g := h.geo
  have := g.w
  have := g.b
  have := g.lo
  exact h.sub (by omega) (by omega)

/-- The frame's environment over `d`. -/
abbrev EF (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 168)] (fun _ => 0) ret

theorem wf_F {m d : MachineData} (h : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EF m d ret).WF :=
  Env.wf_of ⟨⟨h.frame.1.of_kept hk, h.frame.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- A frame range below the return address lies in the stack. -/
theorem inW {m : MachineData} (h : Pre m) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 160) {q : BitVec 64}
    (hq : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (W m) (stack + 192) q := by
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have e1 : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo :=
    toNat_add_ofNat _ _ (by omega_only [gb, gl, gt, hh, hl])
  rw [inRange_iff (by rw [e1]; omega_only [gb, gl, gt, hh, hl]), e1] at hq
  exact (inRange_iff (show NoWrap (W m) (stack + 192) by unfold NoWrap; omega_only [gw, gl, gt])).mpr
    (by omega_only [gw, gb, gl, hq, hh])

/-- **A walk's frame**: its writes in bytes `[lo, hi)` of the frame (region 0), below the return address. -/
theorem fr_frame {m d d' : MachineData} {ret : BitVec 64} (h : Pre m) {rest : List (BitVec 64 × Nat)}
    {S : SState} (hm : Match (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret) S d')
    (hwf : (Env.ofMachine d ((B m, 168) :: rest) (fun _ => 0) ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 160)
    (hlim : lim.all (fun p => p.1 == 0 && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) :
    SameOutside d.dmem d'.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)) ∧ SameOutside d.dmem d'.dmem (Fr m) := by
  have h1 := hm.sameOutside_range hwf hw (r := 0) (b := B m) (sz := 168) (lo := lo) (hi := hi) rfl
    (h.frame.2.1.mono (by omega)) hlim
  exact ⟨h1, h1.mono fun q hq => .inr (.inl (inW h hl hh hq))⟩

/-- The registry through writes in the stack. -/
theorem live_W {m : MachineData} (h : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (W m) (stack + 192) q) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi hx => not_inRange_of_apart (h.stk.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw
    (h.stk.wNw.mono (by omega)) hi (hX _ hx)

/-- The caller's words after the entry's writes. -/
theorem ws_entry {m d : MachineData} {ret : BitVec 64} (h : Pre m) {rest : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m ((B m, 168) :: rest) (fun _ => 0) ret) S d)
    (hwf : (Env.ofMachine m ((B m, 168) :: rest) (fun _ => 0) ret).WF) (hok : wsOk S = true)
    (hr : S.regions.head? = some 168) : WordsAt d.dmem (B m) (ws m) := by
  have hb : ∀ q ∈ wsSyms, q.1 + 8 ≤ 168 := by decide
  have hw : ∀ q ∈ wsSyms, word d.dmem (B m + BitVec.ofNat 64 q.1) =
      q.2.eval (Env.ofMachine m ((B m, 168) :: rest) (fun _ => 0) ret) := fun q hq => by
    have h1 := List.all_eq_true.mp hok q hq
    rw [beq_iff_eq] at h1
    rw [← h1]
    exact hm.word hwf (r := 0) (sz := 168) (by cases hS : S.regions <;> simp_all) rfl (hb q hq)
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw (112, .reg .rbx) (by simp [wsSyms])
  · exact hw (120, .reg .r12) (by simp [wsSyms])
  · exact hw (128, .reg .r13) (by simp [wsSyms])
  · exact hw (136, .reg .r14) (by simp [wsSyms])
  · exact hw (144, .reg .r15) (by simp [wsSyms])
  · exact hw (152, .reg .rbp) (by simp [wsSyms])
  · refine (hw (160, .load 0 160 8) (by simp [wsSyms])).trans ?_
    show (Env.ofMachine m ((B m, 168) :: rest) (fun _ => 0) ret).load 0 160 8 = _
    rw [load_eq rfl h.frame.1 (by decide)]
    exact congrArg (word m.dmem) (B_add m)

/-- `runs`' entries through the frame every point keeps. -/
theorem rs_keep {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (fun q => InRuns m q ∨ Fr m q))
    {j : Nat} (hj : j < 16 * nOf m) :
    d.get? (rsOf m + BitVec.ofNat 64 j) = m.dmem.get? (rsOf m + BitVec.ofNat 64 j) := by
  refine hf _ fun hx => ?_
  rcases hx with ⟨k, hk, hx⟩ | hx | hx | hx
  · have r := h.runs k hk
    exact not_inRange_of_apart r.rs.symm h.rsNw r.nw hj hx
  · exact not_inRange_of_apart h.rsG h.rsNw base_nw hj hx
  · exact not_inRange_of_apart (h.rsW.mono (Nat.le_refl _) (by omega)) h.rsNw (h.stk.wNw.mono (by omega)) hj hx
  · have := h.rsMap j hj
    rw [hx] at this
    exact absurd this (by decide)

theorem rs_word {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (fun q => InRuns m q ∨ Fr m q))
    {o : Nat} (ho : o + 8 ≤ 16 * nOf m) :
    word d (rsOf m + BitVec.ofNat 64 o) = word m.dmem (rsOf m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rs_keep h hf (by omega)

/-- The table through the frame every point keeps. -/
theorem tbl_keep {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (fun q => InRuns m q ∨ Fr m q))
    {j : Nat} (hj : j < 16) : d.get? (tbl + BitVec.ofNat 64 j) = m.dmem.get? (tbl + BitVec.ofNat 64 j) := by
  refine hf _ fun hx => ?_
  rcases hx with ⟨k, hk, hx⟩ | hx | hx | hx
  · have r := h.runs k hk
    exact not_inRange_of_apart r.tb.symm h.gNw r.nw hj hx
  · exact not_inRange_of_apart h.gG h.gNw base_nw hj hx
  · exact not_inRange_of_apart (h.gW.mono (Nat.le_refl _) (by omega)) h.gNw (h.stk.wNw.mono (by omega)) hj hx
  · have := h.gMap j hj
    rw [hx] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.Lay
