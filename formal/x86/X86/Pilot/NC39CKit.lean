module

public import X86.Pilot.NC39CWalks
public import X86.Pilot.NC39Defs

/-!
# `eq_sums`' fold block task: the kit of a row's head, a column's test, the slot update

The frame's places (`gp`, `mapG`), the read-only inputs (`ro_word`), and what every point keeps through writes in
the stack or the block's vector (`W`: `done_keepW`, `xt_keepW`, `acc_keepW`), its registers through a walk that
writes nothing (`hc_eqd`).
-/

namespace X86.Pilot.NC39CKit

open X86.Sym X86.Cfg X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39CWalks X86.Pilot.NC39Model
open X86.Alloc X86.AllocModel

@[expose] public section

theorem regs_of {S : SState} {l : List (Reg64 × Sym)} (h : regsAre S l = true) {q : Reg64} {s : Sym}
    (hq : (q, s) ∈ l) : S.reg q = some s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem mem_of {S : SState} {r : Nat} {l : List (Nat × Sym)} (h : memIs S r l = true) {o : Nat} {s : Sym}
    (hq : (o, s) ∈ l) : loadSym S.mem r o 8 = s := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem kp_of {S : SState} {qs : List Reg64} (h : kp S qs = true) {q : Reg64} (hq : q ∈ qs) :
    S.reg q = some (.reg q) := beq_iff_eq.mp (List.all_eq_true.mp h _ hq)

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem ofNat_toNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem add_off (a : BitVec 64) (o j : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_eq (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- A byte of a mapped range is data memory. -/
theorem some_of_in {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hn : NoWrap a n)
    (hq : InRange a n q) : (d.get? q).isSome := by
  unfold NoWrap at hn
  rw [inRange_iff hn] at hq
  have e : q = a + BitVec.ofNat 64 (q.toNat - a.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact h _ (by omega)

/-- The frame's registers after a walk from a point that had them. -/
theorem rg_of [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st.data) (hr : R[0]? = some (G m, 336))
    (h : regsAre S ptrs = true) : Rg m st.data := by
  have hR : (Env.ofMachine d R vars ret).regions[0]? = some (G m, 336) := hr
  exact ⟨(hm.regs .rsp _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 16),
    (hm.regs .r12 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 264),
    (hm.regs .r13 _ (regs_of h (by simp [ptrs]))).trans (eval_ptr hR 80)⟩

section
variable [AllocModel]

/-- What a step of block `b` with vector `p` may write: the stack, or the vector's block. -/
def W (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange (T m) (stack + 408) q ∨ (nA m ≠ 0 ∧ InRange p (16 * nA m) q)

/-- A byte of a block allocated since the entry was not data memory then. -/
theorem fresh_none {m : MachineData} {d : DataMem} {p q : BitVec 64} {n : Nat} (hB : Blk m d p n)
    (hq : InRange p n q) : m.dmem.get? q = none := by
  have hn := hB.nw
  unfold NoWrap at hn
  rw [inRange_iff hn] at hq
  have e : q = p + BitVec.ofNat 64 (q.toNat - p.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact hB.fresh _ (by omega)

theorem w_XT {m : MachineData} {b : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d) {q : BitVec 64}
    (hq : W m p q) : XT m b q := by
  rcases hq with hq | ⟨hn, hq⟩
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (fresh_none (hacc.blk hn) hq)))

theorem blk_keep {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.ne, h.al, h.nw, h.map.of_kept hk, h.rg, h.fresh, hl.trans h.lv⟩

variable [XHostV]

/-! ## The places -/

theorem gp {m : MachineData} (hpre : Pre m) :
    (G m).toNat + 328 = (rspOf m).toNat ∧ (T m).toNat + stack + 72 = (G m).toNat ∧ (G m).toNat % 16 = 0 ∧
      (G m).toNat + 336 ≤ 2 ^ 64 := by
  have hs := hpre.sp
  have ha := hpre.al
  have hk := hpre.kNw
  unfold NoWrap at hk
  simp only [← Nat.add_assoc] at hk
  have h1 : (G m).toNat = (rspOf m).toNat - 328 := toNat_below (show 328 ≤ (rspOf m).toNat by omega)
  have h2 : (T m).toNat = (rspOf m).toNat - (stack + 400) := toNat_below hs
  omega

theorem gk {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 336) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨-, -, -, h⟩ := gp hpre
  exact toNat_add_ofNat _ _ (by omega)

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 336 ∧ NoWrap (G m) 336 := by
  obtain ⟨h0, h1, h2, h3⟩ := gp hpre
  have hn := hpre.kNw
  unfold NoWrap at hn
  simp only [← Nat.add_assoc] at hn
  exact ⟨(mapped_sub hpre.kMap hpre.kNw (b := G m) (n' := 336) (by omega_only [h1])
    (by omega_only [h1])).of_kept hk, by unfold NoWrap; omega_only [h3]⟩

/-- A read-only input and the frame are apart. -/
theorem ro_apartG {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hr : Ro m a n) :
    Apart (G m) 336 a n := by
  obtain ⟨h0, h1, h2, h3⟩ := gp hpre
  have hk := hr.k
  unfold Apart at hk ⊢
  omega

/-- A byte of a read-only input is outside what the task may change. -/
theorem ro_notXT {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {a : BitVec 64} {n : Nat}
    (hr : Ro m a n) {i : Nat} (hi : i < n) : ¬XT m b (a + BitVec.ofNat 64 i) := by
  have hk := hr.k
  have hO := hr.o
  have hg := hr.g
  have hn := hr.nw
  have o0 := hpre.oNw
  have k0 := hpre.kNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at hk hO hg
  unfold NoWrap at hn o0 k0 b0
  simp only [← Nat.add_assoc] at hk k0
  have h24 : 24 * (b - sOf m) ≤ 24 * (eOf m - sOf m) := by omega
  have hq : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (hx | hx | hx | hx)
  · rw [inRange_iff (by omega), hq] at hx; omega
  · rw [inRange_iff b0, hq] at hx; omega
  · rw [inRange_iff (show (T m).toNat + (stack + 408) ≤ 2 ^ 64 by rw [← Nat.add_assoc]; omega), hq] at hx; omega
  · have := hr.map i hi
    rw [hx] at this
    exact absurd this (by decide)

/-- A read-only input's word, as the entry had it. -/
theorem ro_word {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) :=
  hfr.word fun j hj hx => ro_notXT hpre hb hr (i := o + j) (by omega) (by rwa [add_off] at hx)

theorem ro_word0 {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {d : DataMem}
    (hfr : SameOutside m.dmem d (XT m b)) {a : BitVec 64} {n : Nat} (hr : Ro m a n) (ho : 8 ≤ n) :
    word d a = word m.dmem a := by
  have := ro_word hpre hb hfr hr (o := 0) ho
  rwa [BitVec.add_zero] at this

/-! ## Writes in the stack or the vector -/

theorem tNw {m : MachineData} (hpre : Pre m) : (T m).toNat + (stack + 408) ≤ 2 ^ 64 := hpre.kNw

theorem w_notOut {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d)
    {q : BitVec 64} (hq : W m p q) : ¬InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) q := by
  intro ho
  rcases hq with hq | ⟨hn, hq⟩
  · have oK := hpre.oK
    have o0 := hpre.oNw
    unfold Apart at oK
    unfold NoWrap at o0
    rw [inRange_iff (tNw hpre)] at hq
    rw [inRange_iff o0] at ho
    omega
  · have h1 := some_of_in hpre.oMap hpre.oNw ho
    rw [fresh_none (hacc.blk hn) hq] at h1
    exact absurd h1 (by decide)

theorem w_notBase {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d)
    {q : BitVec 64} (hq : W m p q) : ¬InRange base size q := by
  intro hb
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  rw [inRange_iff b0] at hb
  rcases hq with hq | ⟨hn, hq⟩
  · have kG := hpre.kG
    unfold Apart at kG
    rw [inRange_iff (tNw hpre)] at hq
    omega
  · have hB := hacc.blk hn
    have rg := hB.rg
    have nw := hB.nw
    unfold Apart at rg
    unfold NoWrap at nw
    rw [inRange_iff nw] at hq
    omega

/-- A done slot's block misses what a step may write. -/
theorem w_notDone {m : MachineData} (hpre : Pre m) {b b' : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d)
    (h1 : sOf m ≤ b') (h2 : b' < b) (hn : nA m ≠ 0) (hB : Blk m d (slotP m d b') (16 * nA m)) {q : BitVec 64}
    (hq : W m p q) : ¬InRange (slotP m d b') (16 * nA m) q := by
  intro hs
  rcases hq with hq | ⟨-, hq⟩
  · have := some_of_in hpre.kMap hpre.kNw hq
    rw [fresh_none hB hs] at this
    exact absurd this (by decide)
  · have a := hacc.ap b' h1 h2 hn
    have n1 := hB.nw
    have n2 := (hacc.blk hn).nw
    unfold Apart at a
    unfold NoWrap at n1 n2
    rw [inRange_iff n1] at hs
    rw [inRange_iff n2] at hq
    omega

/-- Output slot `b'`'s byte `o`, in the outputs. -/
theorem out_in {m : MachineData} (hpre : Pre m) {b' : Nat} (h1 : sOf m ≤ b') (h2 : b' < eOf m) {o : Nat}
    (ho : o < 24) : InRange (outE m (sOf m)) (24 * (eOf m - sOf m)) (outE m b' + BitVec.ofNat 64 o) := by
  have o0 := hpre.oNw
  unfold NoWrap at o0
  have e : outE m b' + BitVec.ofNat 64 o = outE m (sOf m) + BitVec.ofNat 64 (24 * (b' - sOf m) + o) := by
    unfold outE
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e]
  exact inRange_add o0 (by omega)

/-- An output word of a slot of the range, through a step. -/
theorem out_keepW {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : DataMem} (hacc : Acc m b p d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → W m p q) {b' : Nat} (h1 : sOf m ≤ b')
    (h2 : b' < eOf m) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (outE m b' + BitVec.ofNat 64 o) = word d (outE m b' + BitVec.ofNat 64 o) :=
  hf.word fun j hj hx => w_notOut hpre hacc (hX _ hx) (by rw [add_off]; exact out_in hpre h1 h2 (by omega))

/-- The registry, through a step. -/
theorem live_keepW {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d d' : DataMem} (hacc : Acc m b p d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → W m p q) : ∀ q, live d' q = live d q :=
  MallocKit.live_eq hf fun _ hi hx => w_notBase hpre hacc (hX _ hx) (inRange_add base_nw hi)

/-- **The done slots, through a step**. -/
theorem done_keepW {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {p : BitVec 64} {d d' : DataMem}
    (hacc : Acc m b p d) (h : Done m d b) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → W m p q) (hk : Kept d d') : Done m d' b := by
  have hsl : ∀ b', sOf m ≤ b' → b' < b → slotP m d' b' = slotP m d b' := fun b' h1 h2 =>
    out_keepW hpre hacc hf hX h1 (by omega) (by decide)
  refine ⟨fun b' h1 h2 => ?_, fun b1 b2 h1 h2 h3 hn => ?_⟩
  · have hS := h.slot b' h1 h2
    have e := hsl b' h1 h2
    refine ⟨?_, ?_, fun hz => e ▸ hS.z hz, fun hn => e ▸ blk_keep (hS.blk hn) hk (live_keepW hpre hacc hf hX _),
      fun t ht => ?_⟩
    · have := out_keepW hpre hacc hf hX h1 (by omega) (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hS.cap
    · exact (out_keepW hpre hacc hf hX h1 (by omega) (o := 16) (by decide)).trans hS.len
    · have hn : nA m ≠ 0 := by omega
      have hB := hS.blk hn
      rw [e]
      refine (hf.word128 fun j hj hx => w_notDone hpre hacc h1 h2 hn hB (hX _ hx) ?_).trans (hS.val t ht)
      rw [add_off]
      exact inRange_add hB.nw (by omega)
  · rw [hsl b1 h1 (by omega), hsl b2 (by omega) h3]
    exact h.ap b1 b2 h1 h2 h3 hn

omit [XHostV] in
/-- **The task's frame, through a step**. -/
theorem xt_keepW {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : DataMem} (hacc : Acc m b p d)
    (hfr : SameOutside m.dmem d (XT m b)) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → W m p q) : SameOutside m.dmem d' (XT m b) :=
  (hfr.trans hf).mono fun q hq => hq.elim id fun h => w_XT hacc (hX q h)

/-- **The block's vector, through a step** that misses its frame words. -/
theorem acc_keepW {m : MachineData} (hpre : Pre m) {b : Nat} (hb : b ≤ eOf m) {p : BitVec 64} {d d' : DataMem}
    (hacc : Acc m b p d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ q, X q → W m p q)
    (hk : Kept d d')
    (hw : ∀ o, o = 16 ∨ o = 24 ∨ o = 32 → ∀ i < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    Acc m b p d' := by
  refine ⟨(hf.word (hw 16 (.inl rfl))).trans hacc.ptr, (hf.word (hw 24 (.inr (.inl rfl)))).trans hacc.len,
    (hf.word (hw 32 (.inr (.inr rfl)))).trans hacc.cap, hacc.z,
    fun hn => blk_keep (hacc.blk hn) hk (live_keepW hpre hacc hf hX _), fun b' h1 h2 hn => ?_⟩
  unfold slotP
  rw [out_keepW hpre hacc hf hX h1 (by omega) (o := 8) (by decide)]
  exact hacc.ap b' h1 h2 hn

/-- A frame byte is not in the vector's block. -/
theorem frame_notBlk {m : MachineData} (hpre : Pre m) {b : Nat} {p : BitVec 64} {d : DataMem} (hacc : Acc m b p d)
    (hn : nA m ≠ 0) {o : Nat} (ho : o < 336) : ¬InRange p (16 * nA m) (G m + BitVec.ofNat 64 o) := by
  intro h
  obtain ⟨h0, h1, h2, h3⟩ := gp hpre
  have := some_of_in hpre.kMap hpre.kNw (q := G m + BitVec.ofNat 64 o) (by
    rw [inRange_iff (tNw hpre), gk hpre ho]; omega)
  rw [fresh_none (hacc.blk hn) h] at this
  exact absurd this (by decide)

/-! ## A walk that writes nothing -/

theorem bs_eqd {m : MachineData} {b : Nat} {d d' : MachineData} (h : Bs m b d) (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : Bs m b d' :=
  ⟨⟨fun q hq => by rw [hd]; exact h.cf.words q hq, hdf.trans h.cf.df, hd ▸ h.cf.kept⟩, hd ▸ h.done,
    hd ▸ h.frame⟩

omit [AllocModel] [XHostV] in
theorem fwd_eqd {m d d' : MachineData} (hd : d'.dmem = d.dmem) (o : Nat) : fwd m d' o = fwd m d o := by
  unfold fwd; rw [hd]

theorem bk_eqd {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Bk m b p d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hrg : Rg m d') : Bk m b p d' :=
  ⟨h.ge, h.lt, bs_eqd h.bs hd hdf, hrg, hd ▸ h.acc, (fwd_eqd hd _).trans h.w104, (fwd_eqd hd _).trans h.w120,
    (fwd_eqd hd _).trans h.w128⟩

theorem rw_eqd {m : MachineData} {b : Nat} {p : BitVec 64} {d d' : MachineData} (h : Rw m b p d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hrg : Rg m d') : Rw m b p d' :=
  ⟨bk_eqd h.bk hd hdf hrg, (fwd_eqd hd _).trans h.w112, h.lohi, (fwd_eqd hd _).trans h.w152,
    (fwd_eqd hd _).trans h.w160, (fwd_eqd hd _).trans h.w176⟩

theorem hc_eqd {m : MachineData} {b i h : Nat} {p : BitVec 64} {d d' : MachineData} (hc : Hc m b i h p d)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) (hrg : Rg m d') : Hc m b i h p d' :=
  ⟨rw_eqd hc.rw hd hdf hrg, hc.i1, hc.i2, (fwd_eqd hd _).trans hc.w168, (fwd_eqd hd _).trans hc.w184,
    (fwd_eqd hd _).trans hc.w192, (fwd_eqd hd _).trans hc.w200, (fwd_eqd hd _).trans hc.w208, hc.hge, hc.hlt⟩

end

end

end X86.Pilot.NC39CKit
