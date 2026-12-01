module

public import X86.Pilot.GrpOrdDefs

/-!
# `child::group_order`: lemmas on the frame

`EF`: a walk's environment over the frame alone. `ws_entry`: the caller's words after the entry's writes; `avoid_ws`:
`wordsAvoid` by the words' offsets. `inW`: a frame range inside the stack; `fr_frame`: a walk's frame in `Fr`.
`memb`: the members' bytes through `Fr`.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit

@[expose] public section

theorem B_add (m : MachineData) : B m + BitVec.ofNat 64 152 = rspOf m := r_add 152 m

/-- The caller's words' offsets. -/
def wsOffs : List Nat := [80, 104, 112, 120, 128, 136, 144, 152]

/-- `wordsAvoid` of the caller's words, by their offsets. -/
theorem avoid_ws (m : MachineData) {lim : List (Nat × Nat × Nat)}
    (h : wsOffs.all (fun o => decide (o + 8 ≤ 160) && lim.all fun q => q.1 != 0 || decide (o + 8 ≤ q.2.1) ||
      decide (q.2.2 ≤ o)) = true) : wordsAvoid (ws m) 0 160 lim = true := by
  simpa only [wordsAvoid, ws, wsOffs, List.all_cons, List.all_nil] using h

theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : 80 ≤ p.1 ∧ p.1 ≤ 152 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem zext8 (x : BitVec 64) : (UnOp.apply (.zext .W8) .W32 x).toNat = x.toNat % 256 := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- Entry `i`'s address, as the sort computes it. -/
theorem el_eval (ob : BitVec 64) (i : Nat) : BinOp.apply .add .W64 ob (BinOp.apply .mul .W64 (BinOp.apply .add .W64
    (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
    ob + BitVec.ofNat 64 (24 * i) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (i + i * 2) * 8 = 24 * i by omega]

theorem ofNat_tn (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

/-- `24 n` as the entry computes it. -/
theorem n24_eval [Labels] (E : Env) {x : BitVec 64} (hx : E.regs .rdx = x) (h : 24 * x.toNat < 2 ^ 63) :
    n24S.eval E = BitVec.ofNat 64 (24 * x.toNat) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  simp only [BinOp.apply, low_W64, ext_W64, hx]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod]
  have e1 : x.toNat * 8 % 18446744073709551616 = x.toNat * 8 := Nat.mod_eq_of_lt (by omega_only [h])
  have e2 : x.toNat * 8 * 2 % 18446744073709551616 = x.toNat * 8 * 2 := Nat.mod_eq_of_lt (by omega_only [h])
  rw [e1, e2, Nat.mod_eq_of_lt (by omega_only [h]), Nat.mod_eq_of_lt (by omega_only [h])]
  omega_only []

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A fresh block's bytes were not data memory. -/
theorem fresh_none {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n) {q : BitVec 64}
    (hq : InRange p n q) : d.get? q = none := by
  have hnw := hF.1
  rw [inRange_iff hnw] at hq
  unfold NoWrap at hnw
  have e : q = p + BitVec.ofNat 64 (q.toNat - p.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact hF.2.1 _ (by omega)

/-- The frame's environment over `d`. -/
abbrev EF (m d : MachineData) (ret : BitVec 64) : Env := Env.ofMachine d [(B m, 160)] (fun _ => 0) ret

theorem wf_F {m d : MachineData} (h : Pre m) (hk : Kept m.dmem d.dmem) (ret : BitVec 64) : (EF m d ret).WF :=
  Env.wf_of ⟨⟨h.frame.1.of_kept hk, h.frame.2.1⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem al_F {m : MachineData} (h : Pre m) : (B m).toNat % 2 ^ 4 = 0 := by
  have g := h.geo
  have := g.b
  have := g.lo
  have := h.al
  omega

theorem r144 {m : MachineData} (h : Pre m) : R 144 m = B m + BitVec.ofNat 64 8 := by
  have g := h.geo
  have gb := g.b
  have gl := g.lo
  apply BitVec.eq_of_toNat_eq
  unfold R
  rw [toNat_below (by omega_only [gl]), toNat_add_ofNat _ _ (by omega_only [gb, gl, g.top]), gb]
  omega_only [gl]

/-- `__rust_alloc`'s stack, its call 144 below the return address. -/
theorem Pre.stk {m : MachineData} (h : Pre m) : RStk 144 m := by
  have g := h.geo
  have h0 := h.sp
  have hw := g.w
  have e : (WR 144 m).toNat = (rspOf m).toNat - (stack + 176) := toNat_below (by omega)
  obtain ⟨a, b, c, -⟩ := h.sub (b := WR 144 m) (k := stack + 184) (by omega) (by omega)
  exact ⟨by omega, a, b, c, h.df⟩

/-- A frame range below the return address lies in the stack. -/
theorem inW {m : MachineData} (h : Pre m) {lo hi : Nat} (hl : lo ≤ hi) (hh : hi ≤ 152) {q : BitVec 64}
    (hq : InRange (B m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (W m) (stack + 264) q := by
  have g := h.geo
  have gw := g.w
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have e1 : (B m + BitVec.ofNat 64 lo).toNat = (B m).toNat + lo :=
    toNat_add_ofNat _ _ (by omega_only [gb, gl, gt, hh, hl])
  rw [inRange_iff (by rw [e1]; omega_only [gb, gl, gt, hh, hl]), e1] at hq
  exact (inRange_iff (show NoWrap (W m) (stack + 264) by unfold NoWrap; omega_only [gw, gl, gt])).mpr
    (by omega_only [gw, gb, gl, hq, hh])

/-- The caller's words after the entry's writes. -/
theorem ws_entry {m d : MachineData} {ret : BitVec 64} (h : Pre m) {S : SState} (hm : Match (EF m m ret) S d)
    (hwf : (EF m m ret).WF) (hok : wsOk S = true) (hr : S.regions = [160]) : WordsAt d.dmem (B m) (ws m) := by
  have hb : ∀ q ∈ wsSyms, q.1 + 8 ≤ 160 := by decide
  have hw : ∀ q ∈ wsSyms, word d.dmem (B m + BitVec.ofNat 64 q.1) = q.2.eval (EF m m ret) := fun q hq => by
    have h1 := List.all_eq_true.mp hok q hq
    rw [beq_iff_eq] at h1
    rw [← h1]
    exact hm.word hwf (r := 0) (sz := 160) (by rw [hr]; rfl) rfl (hb q hq)
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hw (80, .reg .rdi) (by simp [wsSyms])
  · exact hw (104, .reg .rbx) (by simp [wsSyms])
  · exact hw (112, .reg .r12) (by simp [wsSyms])
  · exact hw (120, .reg .r13) (by simp [wsSyms])
  · exact hw (128, .reg .r14) (by simp [wsSyms])
  · exact hw (136, .reg .r15) (by simp [wsSyms])
  · exact hw (144, .reg .rbp) (by simp [wsSyms])
  · refine (hw (152, .load 0 152 8) (by simp [wsSyms])).trans ?_
    show (EF m m ret).load 0 152 8 = _
    rw [load_eq rfl h.frame.1 (by decide)]
    exact congrArg (word m.dmem) (B_add m)

/-- **A walk's frame in `Fr`**: its writes in bytes `[lo, hi)` of the frame, below the return address. -/
theorem fr_frame {m d d' : MachineData} {ret : BitVec 64} (h : Pre m) (hk : Kept m.dmem d.dmem) {S : SState}
    (hm : Match (EF m d ret) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {lo hi : Nat}
    (hl : lo ≤ hi) (hh : hi ≤ 152)
    (hlim : lim.all (fun p => p.1 == 0 && decide (lo ≤ p.2.1) && decide (p.2.2 ≤ hi)) = true) :
    SameOutside d.dmem d'.dmem (InRange (B m + BitVec.ofNat 64 lo) (hi - lo)) ∧
      SameOutside d.dmem d'.dmem (Fr m) := by
  have h1 := hm.sameOutside_range (wf_F h hk ret) hw (r := 0) (b := B m) (sz := 160) (lo := lo) (hi := hi) rfl
    (h.frame.2.1.mono (by omega)) hlim
  exact ⟨h1, h1.mono fun q hq => .inr (.inl (inW h hl hh hq))⟩

/-- The registry through writes in the stack. -/
theorem live_W {m : MachineData} (h : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (W m) (stack + 264) q) : ∀ q, live d' q = live d q :=
  live_eq hf fun i hi hx => not_inRange_of_apart (h.wG.symm.mono (Nat.le_refl _) (by omega)) base_nw
    (h.wNw.mono (by omega)) hi (hX _ hx)

/-- **The members' bytes** through `Fr`. -/
theorem memb {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {j : Nat}
    (hj : j < 24 * nOf m) : d.get? (sOf m + BitVec.ofNat 64 j) = m.dmem.get? (sOf m + BitVec.ofNat 64 j) := by
  refine hf _ fun hx => ?_
  rcases hx with hx | hx | hx
  · exact not_inRange_of_apart h.sG h.sNw base_nw hj hx
  · exact not_inRange_of_apart (h.sW.mono (Nat.le_refl _) (by omega)) h.sNw (h.wNw.mono (by omega)) hj hx
  · have := h.sMap j hj
    rw [hx] at this
    exact absurd this (by decide)

theorem memb_word {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Fr m)) {o : Nat}
    (ho : o + 8 ≤ 24 * nOf m) : word d (sOf m + BitVec.ofNat 64 o) = word m.dmem (sOf m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact memb h hf (by omega)

end

end

end X86.Pilot.GrpOrd
