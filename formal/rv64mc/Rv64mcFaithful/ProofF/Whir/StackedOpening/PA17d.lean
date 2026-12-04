import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17s

/-!
# A17, the point (labels 1846 to 1878)

`a17_c1` runs from label 1846 (`S1846`) through `[alphas, tail].concat()` to label 1862 (`S1862`); `a17_c2` from
there through the rotation's bounds check (to 2117, refuted) and `[point[f..], point[..f]].concat()` to label 1879
(`S1879`).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## Stores to frame slots -/

/-- The frame: the words from its base to the entry's stack top. -/
def SlW (X : Ctx) (a : Word) : Prop := (X.regs .x2).toNat - 0x380 ≤ a.toNat ∧ a.toNat < (X.regs .x2).toNat

/-- **Stores to frame slots**, the last store first. -/
def stores (X : Ctx) (M : MachineState) : List (Nat × Word) → MachineState
  | [] => M
  | e :: l => (stores X M l).setMem (X.at_ e.1) e.2

section Stores

variable {X : Ctx} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
  (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
include hlo hhi

theorem stores_fw {M : MachineState} :
    ∀ l : List (Nat × Word), (∀ e ∈ l, e.1 < 0x380) → FrameW (SlW X) M (stores X M l)
  | [], _ => FrameW.refl _ M
  | e :: l, h => (stores_fw (M := M) l fun e' he => h e' (List.mem_cons_of_mem _ he)).setMem (by
      have := h e List.mem_cons_self; have := Ctx.at_toNat hlo hhi this; unfold SlW; omega)

theorem stores_get {M : MachineState} {o : Nat} (ho : o < 0x380) :
    ∀ l : List (Nat × Word), (∀ e ∈ l, e.1 < 0x380) →
      (stores X M l).getMem (X.at_ o) = (l.lookup o).getD (M.getMem (X.at_ o))
  | [], _ => rfl
  | e :: l, h => by
    have ih := stores_get (M := M) ho l fun e' he => h e' (List.mem_cons_of_mem _ he)
    obtain ⟨o', v⟩ := e
    simp only [stores, List.lookup_cons]
    by_cases he : o = o'
    · subst he
      simp
    · rw [set_keep hlo hhi ho (h _ List.mem_cons_self) he, ih, show (o == o') = false from beq_false_of_ne he]

/-- **A frame store keeps the allocator, the static data, and every word outside a step's set.** -/
theorem slw_keep {M M' : MachineState} {g : LHeap} {lv lv' : List Hole} (hA : AllocAt X.env.alloc M g lv)
    (hS : X.env.Static M) (hf : FrameW (SlW X) M M') :
    AllocAt X.env.alloc M' g lv ∧ X.env.Static M' ∧ FrameW (StepW X.env lv' (X.regs .x2)) M M' := by
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  refine ⟨Auto.allocAt_frame hA hf fun a ha => Auto.keepA_out hA.1 ?_, EnvH.static_frameW hS hf fun a ha => ?_,
    hf.mono fun a ha => StepW.stack ?_ ha.2⟩ <;> unfold SlW at ha <;> omega

end Stores

/-! ## Slices of buffers -/

/-- **A range of an `E` buffer in a block in use** is off the free heap and below the heap's top. -/
theorem buf_off {env : EnvH} {M : MachineState} {g : LHeap} {lv bs : List Hole} {ptr : Word} {c j l : Nat}
    (hb : BufH ptr (GenF.Layouts.E.byteSize * c) bs) (hs : ∀ b ∈ bs, b ∈ lv) (hA : AllocAt env.alloc M g lv)
    (hjl : j + l ≤ c) (hl : 0 < l) (hend : ptr.toNat + GenF.Layouts.E.byteSize * c < 2 ^ 64) :
    OffFree env lv (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) (GenF.Layouts.E.byteSize * l) ∧
      (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)).toNat + GenF.Layouts.E.byteSize * l ≤ env.alloc.top := by
  simp only [GenF.Layouts.E.byteSize] at hb hend ⊢
  have hp : (ptr + BitVec.ofNat 64 (16 * j)).toNat = ptr.toNat + 16 * j := toNat_add_ofNat (by omega)
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  obtain ⟨hb1, hb2, -⟩ := allocAt_block hA (hs b (by simp))
  have hsz := le_alignSize (16 * c)
  rw [← hbs] at hsz
  rw [hp]
  exact ⟨.inr (.inr ⟨b, hs b (by simp), by omega, by omega⟩), by omega⟩

/-- **Two slices at slots `o` to `o + 32`** as `concat`'s argument, apart from a `sret` slot `d`. -/
theorem slices2 {X : Ctx} {m : MachineState} {lv : List Hole} {xs ys : List E} {o d : Nat}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (hd : d + 24 ≤ 0x380)
    (hx : ESliceH X.env X.sp (m.getMem (X.at_ o)) (m.getMem (X.at_ (o + 8))) xs m)
    (hy : ESliceH X.env X.sp (m.getMem (X.at_ (o + 16))) (m.getMem (X.at_ (o + 24))) ys m)
    (hxo : xs = [] ∨ OffFree X.env lv (m.getMem (X.at_ o)) (GenF.Layouts.E.byteSize * xs.length) ∧
      (m.getMem (X.at_ o)).toNat + GenF.Layouts.E.byteSize * xs.length ≤ X.env.alloc.top)
    (hyo : ys = [] ∨ OffFree X.env lv (m.getMem (X.at_ (o + 16))) (GenF.Layouts.E.byteSize * ys.length) ∧
      (m.getMem (X.at_ (o + 16))).toNat + GenF.Layouts.E.byteSize * ys.length ≤ X.env.alloc.top) :
    ∀ k (h : k < [xs, ys].length), SliceEAt X.env X.sp m (X.at_ o + BitVec.ofNat 64 (sliceB * k)) [xs, ys][k] ∧
      ([xs, ys][k] = [] ∨
        Rv64mc.Spec.Transcript.Apart (m.getMem (X.at_ o + BitVec.ofNat 64 (sliceB * k))) (eB * [xs, ys][k].length)
          (X.at_ d) vecB ∧
        OffFree X.env lv (m.getMem (X.at_ o + BitVec.ofNat 64 (sliceB * k))) (eB * [xs, ys][k].length)) := by
  have ed := Ctx.at_toNat hlo hhi (o := d) (by omega)
  have hl := X.env.layout
  intro k hk
  simp only [List.length_cons, List.length_nil] at hk
  unfold SliceEAt
  rcases k with _ | _ | k
  · simp only [List.getElem_cons_zero, X.at_add, sliceB, sliceLen, GenF.Layouts.SliceE.ptr,
      GenF.Layouts.SliceE.byteSize, Nat.mul_zero, Nat.add_zero]
    refine ⟨hx, hxo.imp_right fun h => ⟨.inl ?_, h.1⟩⟩
    simp only [eB] at h ⊢; omega
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero, X.at_add, sliceB, sliceLen, GenF.Layouts.SliceE.ptr,
      GenF.Layouts.SliceE.byteSize, Nat.zero_add, Nat.mul_one, Nat.add_zero, Nat.add_assoc]
    refine ⟨hy, hyo.imp_right fun h => ⟨.inl ?_, h.1⟩⟩
    simp only [eB] at h ⊢; omega
  · omega

/-- **`concat`'s byte count over two slices**, their lengths in the slots. -/
theorem sum2 {m : MachineState} {a : Word} {x y : Nat}
    (hx : m.getMem (a + BitVec.ofNat 64 8) = BitVec.ofNat 64 x)
    (hy : m.getMem (a + BitVec.ofNat 64 24) = BitVec.ofNat 64 y)
    (hx64 : x < 2 ^ 64) (hy64 : y < 2 ^ 64) :
    ((List.range (2#64 : Word).toNat).map fun k => (m.getMem (a + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum =
      x + y := by
  show ((List.range 2).map fun k => (m.getMem (a + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat).sum = x + y
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, sliceB, sliceLen, GenF.Layouts.SliceE.byteSize, GenF.Layouts.SliceE.len]
  rw [show 16 * 0 + 8 = 8 from rfl, show 16 * 1 + 8 = 24 from rfl, hx, hy, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hy64]
  omega

/-- **A `Vec<E>` whose capacity is its length** as `BodyAtH`. -/
theorem body_of_evec17 {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs)
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 xs.length) :
    BodyAtH GenF.Layouts.E.byteSize EEl M xs.length (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc', hp, -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := h
  simp only [List.length_map] at hle heb hel
  have hcap : cap = xs.length := by
    rw [hc] at hc'
    have := congrArg BitVec.toNat hc'
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at this
    omega
  subst hcap
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  rw [hfl, List.append_nil, hp]
  refine ⟨le_rfl, hlt, hend, hbuf, fun k hk => ?_⟩
  have := (hel k hk (by omega)).1
  simpa only [List.getElem_map, EEl] using this

/-- **A `Vec<E>`'s buffer** as `BodyAtH` at its capacity. -/
theorem body_of_evec' {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) :
    ∃ cap, BodyAtH GenF.Layouts.E.byteSize EEl M cap (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)) xs bs := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, hlt, hend, hbuf, heb, hel, rfl⟩ := h
  simp only [List.length_map] at hle heb hel
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  rw [hfl, List.append_nil, hp]
  refine ⟨cap, hle, hlt, hend, hbuf, fun k hk => ?_⟩
  have := (hel k hk (by omega)).1
  simpa only [List.getElem_map, EEl] using this

/-- **A suffix and a prefix of an `E` buffer in a block in use** as slices for any callee at `sp`, each off the free
heap and below the heap's top where nonempty. -/
theorem body_slice17 {env : EnvH} {m : MachineState} {g : LHeap} {lv bs : List Hole} {sp ptr : Word} {cap k : Nat}
    {xs : List E} (hb : BodyAtH GenF.Layouts.E.byteSize EEl m cap ptr xs bs) (hA : AllocAt env.alloc m g lv)
    (hs : ∀ b ∈ bs, b ∈ lv) (hwin : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000)
    (hk : k ≤ xs.length) :
    (ESliceH env sp (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) (BitVec.ofNat 64 (xs.length - k))
        (xs.drop k) m ∧
      (xs.drop k = [] ∨
        OffFree env lv (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k))
          (GenF.Layouts.E.byteSize * (xs.drop k).length) ∧
        (ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat + GenF.Layouts.E.byteSize * (xs.drop k).length ≤
          env.alloc.top)) ∧
    (ESliceH env sp ptr (BitVec.ofNat 64 k) (xs.take k) m ∧
      (xs.take k = [] ∨ OffFree env lv ptr (GenF.Layouts.E.byteSize * (xs.take k).length) ∧
        ptr.toNat + GenF.Layouts.E.byteSize * (xs.take k).length ≤ env.alloc.top)) := by
  have hbo := buf_off (j := k) (l := xs.length - k) hb.2.2.2.1 hs hA (by have := hb.1; omega)
  have hbt := buf_off (j := 0) (l := k) hb.2.2.2.1 hs hA (by have := hb.1; omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at hbt
  have hlen : (xs.drop k).length = xs.length - k := by simp
  have hlt : (xs.take k).length = k := by simp [hk]
  refine ⟨⟨?_, ?_⟩, (eslice_take_of_body hb hA hs hwin hk).1, ?_⟩
  rotate_left
  · rcases Nat.eq_zero_or_pos (xs.length - k) with h0 | hpos
    · exact .inl (List.drop_eq_nil_of_le (by omega))
    · rw [hlen]; exact .inr (hbo hpos hb.2.2.1)
  · rcases Nat.eq_zero_or_pos k with h0 | hpos
    · exact .inl (by simp [h0])
    · rw [hlt]; exact .inr (hbt hpos hb.2.2.1)
  obtain ⟨hle, hlt', hend, hbuf, hel⟩ := hb
  simp only [GenF.Layouts.E.byteSize] at hend hbuf hel ⊢
  have hpk : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := toNat_add_ofNat (by omega)
  have hel' : EListAtH m (ptr + BitVec.ofNat 64 (16 * k)) ((xs.drop k).map Model.limbs) := by
    refine ⟨by simp only [List.length_map, hlen, GenF.Layouts.E.byteSize]; rw [hpk]; omega, fun j hj => ?_⟩
    simp only [List.length_map, hlen] at hj
    have := hel (k + j) (by omega)
    simp only [EEl, GenF.Layouts.E.byteSize, List.getElem_map, List.getElem_drop] at this ⊢
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * k + 16 * j = 16 * (k + j) by omega]
  rcases Nat.eq_zero_or_pos (xs.length - k) with h0 | hpos
  · exact ⟨by rw [hlen], hel', .inl (List.drop_eq_nil_of_le (by omega))⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hA (hs b (by simp))
  have hsz := le_alignSize (16 * cap)
  rw [← hbs] at hsz
  refine ⟨by rw [hlen], hel', .inr ⟨by rw [hpk]; omega, inWindow_iff.2 (.inl ⟨by rw [hpk]; omega, by
    simp only [GenF.Layouts.E.byteSize, hlen]; rw [hpk]; omega⟩), .inl (by
    simp only [GenF.Layouts.E.byteSize, hlen]; have := env.layout; have := env.alloc_ok; unfold AllocEnv.Ok at *
    rw [hpk]; omega)⟩⟩

/-- `lookup` misses a key not among the list's. -/
theorem lookup_none {l : List (Nat × Word)} {o : Nat} (h : o ∉ l.map Prod.fst) : l.lookup o = none := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨a, b⟩ := e
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.lookup_cons]
    rw [show (o == a) = false from beq_false_of_ne h.1]
    exact ih h.2

/-- **An `E` buffer kept** where its blocks agree. -/
theorem ebody_agree {M M' : MachineState} {cap : Nat} {ptr : Word} {xs : List E} {bs : List Hole}
    (h : BodyAtH GenF.Layouts.E.byteSize EEl M cap ptr xs bs)
    (hb : ∀ b ∈ bs, Agree M M' (b.addr / 8 * 8) (b.addr + b.size)) :
    BodyAtH GenF.Layouts.E.byteSize EEl M' cap ptr xs bs :=
  BodyAtH.agree h (by decide) hb fun p x h1 h2 he => by
    simp only [EEl, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at he h1 h2 ⊢
    exact ⟨(agree_word h2 (k := 0) (by omega) (by omega) (by omega)).trans he.1,
      (agree_word h2 (k := 8) (by omega) (by omega) (by omega)).trans he.2⟩

/-- **At label 1862** (the point concatenated): `K17` with `tail` (`bTl`) and the point `alphas ++ tail` (`bPt`, at
`0x2a8`, its capacity its length) allocated, the claim `c'` in `0x1c8`, `0x1d8`, `1` in `0x1b8`. -/
def S1862 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (t2 : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bTl bPt, K17 X cfg sc ℓ s al rs sub F false (bTl ++ bPt)
      (scP X cfg ℓ al + allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length)))) g lv r M ∧
    Tr X M t2 ∧ t2.checked = true ∧ r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧ tail.length = X.logN - al.length ∧
    EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
    M.getMem (X.at_ 0x2a8) = BitVec.ofNat 64 (al ++ tail).length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 ∧
    (vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)


/-- The stores of labels 1846 to 1856, the last first. -/
abbrev l46 (X : Ctx) (M : MachineState) (r : Reg → Word) (c' : E) : List (Nat × Word) :=
  [(0x2d8, M.getMem (X.at_ 0x68)), (0x2d0, M.getMem (X.at_ 0xc8)), (0x2c8, M.getMem (X.at_ 0x170)),
    (0x2c0, M.getMem (X.at_ 0x268)), (0x1c0, r .x20), (0x1b8, 1#64), (0x1c8, (Model.limbs c').1)]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1846 to 1861**: the claim and `1` stored, the slices of `alphas` and `tail` at `0x2c0`, their
concatenation into `0x2a8`. -/
theorem a17_c1 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ r M, S1862 X cfg sc ℓ s al rs sub F tail c' t2 r M → AtV p i Q ret top rest 3724 r M)
    (hS1 : S1846 X cfg sc ℓ s al rs sub F tail c' t2 r M) :
    AtV p i Q ret top rest 3692 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bTl, hK, hTr, hc, r22, hTl, w68, htl, r21, w1d8, r19, r23, r25, hRun, hFail⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by have := Fx.al; rw [hx2]; omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hp := Fx.hp
  have hL := Fx.hL
  have hCc := Fx.hCc [al, tail] lv [] (X.τ + (scP X cfg ℓ al + grownP al.length s.glued.length))
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl46 : ∀ e ∈ l46 X M r c', e.1 < 0x380 := by simp
  obtain ⟨hA46, hS46, hF46⟩ := slw_keep (lv' := lv) hlo hhi2 hAt hSt (stores_fw hlo hhi2 (M := M) _ hl46)
  have hg46 : ∀ o, o < 0x380 → (stores X M (l46 X M r c')).getMem (X.at_ o) =
      ((l46 X M r c').lookup o).getD (M.getMem (X.at_ o)) := fun o ho => stores_get hlo hhi2 ho _ hl46
  have hk46 : ∀ o, o < 0x380 → (l46 X M r c').lookup o = none →
      (stores X M (l46 X M r c')).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn => by rw [hg46 o ho, hn]; rfl
  have hv46 : ∀ o v, o < 0x380 → (l46 X M r c').lookup o = some v →
      (stores X M (l46 X M r c')).getMem (X.at_ o) = v := fun o v ho hn => by rw [hg46 o ho, hn]; rfl
  have hsubA : ∀ b ∈ bA, b ∈ lv := fun b hb => hpm.symm.subset (by simp [hb])
  have hsubT : ∀ b ∈ bTl, b ∈ lv := fun b hb => hpm.symm.subset (by simp [hb])
  have ag46 : ∀ b ∈ lv, Agree M (stores X M (l46 X M r c')) (b.addr / 8 * 8) (b.addr + b.size) :=
    fun b hb => blk_agree hAt hlo' hF46 hb
  obtain ⟨-, hEA, -⟩ := hLc
  have hEA' : EVecAtH (stores X M (l46 X M r c')) (X.at_ 0x260) (al.map Model.limbs) bA := by
    refine EVecAtH.agree hEA ?_ ?_ ?_ fun b hb => ag46 b (hsubA b hb) <;> rw [X.at_add] <;>
      exact hk46 _ (by norm_num) rfl
  obtain ⟨capA, hBA⟩ := body_of_evec' hEA'
  have hsA := (body_slice17 (sp := X.sp) (k := al.length) hBA hA46 hsubA hwin le_rfl).2
  have hTl' := ebody_agree hTl fun b hb => ag46 b (hsubT b hb)
  have hsT := (body_slice17 (sp := X.sp) (k := tail.length) hTl' hA46 hsubT hwin le_rfl).2
  simp only [List.take_length] at hsA hsT
  have e1 : (stores X M (l46 X M r c')).getMem (X.at_ 0x2c0) =
      (stores X M (l46 X M r c')).getMem (X.at_ 0x260 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) := by
    rw [X.at_add]; exact (hv46 _ _ (by norm_num) rfl).trans (hk46 _ (by norm_num) rfl).symm
  have e2 : (stores X M (l46 X M r c')).getMem (X.at_ (0x2c0 + 8)) = BitVec.ofNat 64 al.length :=
    (hv46 _ _ (by norm_num) rfl).trans hLl.1
  have e3 : (stores X M (l46 X M r c')).getMem (X.at_ (0x2c0 + 16)) = M.getMem (X.at_ 0xc8) :=
    hv46 _ _ (by norm_num) rfl
  have e4 : (stores X M (l46 X M r c')).getMem (X.at_ (0x2c0 + 24)) = BitVec.ofNat 64 tail.length :=
    (hv46 _ _ (by norm_num) rfl).trans w68
  have hSL := slices2 (lv := lv) hlo hhi2 (o := 0x2c0) (d := 0x2a8) (by norm_num)
    (by rw [e1, e2]; exact hsA.1) (by rw [e3, e4]; exact hsT.1) (by rw [e1]; exact hsA.2) (by rw [e3]; exact hsT.2)
  have hsum := foldsSum_le hP7.1
  have hab : al.length ≤ X.logN := by
    have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hP7.1.2.2.2] at this; have := hP7.2.2.2.2.2.2.1; omega
  have hsum46 : ∀ m : MachineState, m = stores X M (l46 X M r c') →
      (List.map (fun k => (m.getMem (X.sp + 704#64 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat)
        (List.range (2#64 : Word).toNat)).sum = al.length + tail.length := by
    rintro m rfl
    exact sum2 (by rw [show X.sp + 704#64 + 8#64 = X.at_ (0x2c0 + 8) from X.at_add 0x2c0 8]; exact e2)
      (by rw [show X.sp + 704#64 + 24#64 = X.at_ (0x2c0 + 24) from X.at_add 0x2c0 24]; exact e4) (by omega) (by omega)
  have hb46 := a17_budget (δ := scP X cfg ℓ al + allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))))
    hP7 (by unfold c15P scP c14P; omega)
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hTr' := fun (m1 : MachineState) (hf : FrameW (StepW X.env lv (X.regs .x2)) M m1) =>
    tr_keep (by omega) Fx.hae hP hA0 (hf.mono fun a h => StepW.mono h hlvX le_rfl) hTr
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x2a8 ∨ 0x2c0 ≤ o) ∧
      o ∉ [0x2d8, 0x2d0, 0x2c8, 0x2c0, 0x1c0, 0x1b8, 0x1c8] := by decide
  have stash := Stash.mk (And.intro hK <| And.intro hTr' <| And.intro hc <| And.intro hTl <| And.intro w68 <|
    And.intro htl <| And.intro w1d8 <| And.intro hRun <| And.intro hFail <| And.intro hS <| And.intro hP <|
    And.intro hlvX <| And.intro hAt <| And.intro hfr <| And.intro hhi <| And.intro hA46 <| And.intro hS46 <|
    And.intro hF46 <| And.intro hv46 <| And.intro hk46 <| And.intro hsubT <| And.intro hSL <| And.intro hsum <|
    And.intro hab <| And.intro hsum46 <| And.intro hb46 <| And.intro hok <| And.intro hkey <| k)
  clear hK hTr hc hTl w68 htl w1d8 hRun hFail hEn hS hP7 hP hlvX hAt hpm hfr hhi hLl k hV hRd hSb hFo r27 hQ
    hWd w1e0 hRp hJ hFr hSt hA46 hS46 hF46 hg46 hk46 hv46 hsubA hsubT ag46 hEA hEA' hBA hsA hTl' hsT e1 e2 e3 e4
    hSL hsum
    hab hsum46 hb46 hA0 hTr' hok hkey hl46
  have hR := And.intro h2 (And.intro r21 (And.intro r19 (And.intro r22 (And.intro r23 r25))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3724] with [hL] using [hCc]
  all_goals obtain ⟨hK, hTr', hc, hTl, w68, htl, w1d8, hRun, hFail, hS, hP, hlvX, hAt, hfr, hhi, hA46, hS46, hF46,
    hv46, hk46, hsubT, hSL, hsum, hab, hsum46, hb46, hok, hkey, k⟩ := stash.out
  · exact hS46
  · simp
  · rfl
  · exact slot_rd hlo hhi2 hal8 hwf.1 (o := 0x2c0) (w := sliceB * [al, tail].length)
      (by norm_num [sliceB]) (by norm_num [sliceB])
  · exact slot_off17 hlo hhi2 htop (o := 0x2c0) (w := sliceB * [al, tail].length)
      (by norm_num [sliceB]) (by norm_num [sliceB])
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hSL
  · exact slot_off17 hlo hhi2 htop (o := 0x2a8) (w := vecB) (by decide) (by decide)
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, eB,
      GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, hA46, by simp, hhi⟩
  · intro fr st r' m'
    refine stop17 hS ?_ fr st r' m'
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hsum46, htl]
    · simp only [eB]
      omega
    · rfl
  · obtain ⟨h', lv', hA1, hpr, ⟨bPt, hpmP, hfrP, hPt⟩, hcap⟩ := hret1_16
    have hfw : FrameW (StepW X.env lv (X.regs .x2)) M m1 :=
      hF46.trans hret1_14 fun a ha => outW_step hlo hhi2 rfl rfl (o := 0x2a8) (w := vecB) (by decide) (by decide) ha
    have hw46 : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2a8 ∨ 0x2c0 ≤ o) →
        m1.getMem (X.at_ o) = (stores X M (l46 X M r c')).getMem (X.at_ o) := fun o h1 h2 =>
      out_keep hlo hhi2 rfl rfl (o := 0x2a8) (w := vecB) (by decide) htop (by decide) hret1_14 h1 h2
    have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x2a8 ∨ 0x2c0 ≤ o) →
        o ∉ [0x2d8, 0x2d0, 0x2c8, 0x2c0, 0x1c0, 0x1b8, 0x1c8] → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o h1 h2 h3 => (hw46 o h1 h2).trans (hk46 o (by omega) (lookup_none h3))
    have hhi' := hi_post hA46.1 hhi hA1.1 hpr hok.2.1
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hhi' hPt hcap
    rw [hsum46 _ (by rfl), htl] at hhi'
    simp only [eB] at hhi'
    have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
    refine k _ _ ⟨h', lv', bTl, bPt, k17_keep (ex' := bTl ++ bPt)
      (δ' := scP X cfg ℓ al + allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))))
      hlo hP hK hAt.1 (fun b hb _ => hb) (hfw.mono fun a h => .inl h)
      (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2) hA1 (fun L h => perm_grow hpmP L h)
      (fun b hb hl => (List.mem_append.1 hb).elim (fun h => hfr b (by simp [h]) hl)
        (fun h => hfrP b h (hlvX b hl))) (by omega) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (fun _ => Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (hret1_17.trans (by simp only [MachineState.code_setMem])), hTr' m1 hfw, hc, Tactic.rf_get_x22 .., ?_,
      (hsl 0x68 (by norm_num) (by norm_num) (by decide)).trans w68, htl, ?_, ?_,
      ⟨(hw46 0x1c8 (by norm_num) (by norm_num)).trans (hv46 _ _ (by norm_num) rfl),
        (hsl 0x1d8 (by norm_num) (by norm_num) (by decide)).trans w1d8⟩,
      (hw46 0x1b8 (by norm_num) (by norm_num)).trans (hv46 _ _ (by norm_num) rfl),
      Tactic.rf_get_x23 .., Tactic.rf_get_x25 .., hRun, hFail⟩
    · rw [hsl 0xc8 (by norm_num) (by norm_num) (by decide)]
      exact ebody_agree hTl fun b hb => blk_agree hAt hlo' hfw (hsubT b hb)
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hPt
      exact hPt
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
      exact hcap

/-- **At label 1879** (the point rotated): `S1862`'s blocks and the rotated point `rot cfg (alphas ++ tail)` (`bRt`,
at `0x300`, its capacity its length) allocated; the point's pointer in `x9`, its length in `x18`. -/
def S1879 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' : E) (t2 : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bTl bPt bRt, K17 X cfg sc ℓ s al rs sub F false (bTl ++ bPt ++ bRt)
      (scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length)))) g lv r M ∧
    Tr X M t2 ∧ t2.checked = true ∧ r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧ tail.length = X.logN - al.length ∧
    EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
    EVecAtH M (X.at_ 0x300) ((rot cfg (al ++ tail)).map Model.limbs) bRt ∧
    M.getMem (X.at_ 0x300) = BitVec.ofNat 64 (al ++ tail).length ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧ r .x18 = BitVec.ofNat 64 (al ++ tail).length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 ∧
    (vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)

/-- The stores of labels 1870 to 1873, the last first. -/
abbrev l62 (X : Ctx) (M : MachineState) : List (Nat × Word) :=
  [(0x2d8, M.getMem (M.getMem (X.at_ 0xb8))), (0x2d0, M.getMem (X.at_ 0x2b0)),
    (0x2c8, M.getMem (X.at_ 0x2b8) - M.getMem (M.getMem (X.at_ 0xb8))),
    (0x2c0, M.getMem (X.at_ 0x2b0) + M.getMem (M.getMem (X.at_ 0xb8)) <<< 4)]

/-- The first level's folds are at most their sum. -/
theorem fold0_le (l : List Nat) : l.getD 0 0 ≤ l.sum := by
  cases l with
  | nil => simp
  | cons a t => simp [List.sum_cons]

set_option rv_sym.heap true in
/-- **Labels 1862 to 1878**: `folds[0]` against the point's length (to 2117, refuted), the slices `point[f..]`,
`point[..f]` at `0x2c0`, their concatenation into `0x300`. -/
theorem a17_c2 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ r M, S1879 X cfg sc ℓ s al rs sub F tail c' t2 r M → AtV p i Q ret top rest 3758 r M)
    (hS1 : S1862 X cfg sc ℓ s al rs sub F tail c' t2 r M) :
    AtV p i Q ret top rest 3724 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bTl, bPt, hK, hTr, hc, r22, hTl, w68, htl, hPt, w2a8, hE, w1b8, r23, r25, hRun, hFail⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by have := Fx.al; rw [hx2]; omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hp := Fx.hp
  have hL := Fx.hL
  have hCc := Fx.hCc [(al ++ tail).drop (cfg.folds.getD 0 0), (al ++ tail).take (cfg.folds.getD 0 0)] lv []
    (X.τ + (scP X cfg ℓ al + allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) +
      grownP al.length s.glued.length))
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsum := foldsSum_le hP7.1
  have hab : al.length ≤ X.logN := by
    have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hP7.1.2.2.2] at this; have := hP7.2.2.2.2.2.2.1; omega
  have hptl : (al ++ tail).length = al.length + (X.logN - al.length) := by simp only [List.length_append]; omega
  have hf0 := fold0_le cfg.folds
  -- `folds[0]` at the folds' pointer
  obtain ⟨-, ⟨capF, -, -, hBF⟩, -⟩ := hV.2.2.2.2
  have hfl : 0 < cfg.folds.length := by have := hP7.1.2.2.2; omega
  have hF0 : M.getMem (M.getMem (X.at_ 0xb8)) = BitVec.ofNat 64 (cfg.folds.getD 0 0) := by
    have := (hBF.2.2.2.2 0 hfl).2
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hfl]; rfl
  have hFb : (M.getMem (X.at_ 0xb8)).toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ (M.getMem (X.at_ 0xb8)).toNat ∧
      (M.getMem (X.at_ 0xb8)).toNat + 8 ≤ X.env.alloc.top := by
    obtain ⟨hle, -, -, hbuf, -⟩ := hBF
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    obtain ⟨hb1, hb2, hb3⟩ := allocAt_block hAt (b := b) (hpm.symm.subset (by simp))
    have hsz := le_alignSize (8 * capF)
    omega
  -- the point at `0x2a8`
  have w2b8 : M.getMem (X.at_ 0x2b8) = BitVec.ofNat 64 (al ++ tail).length := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := id hPt
    rw [X.at_add] at hl; simp only [List.length_map] at hl; exact hl
  have hBP := body_of_evec17 hPt (by rw [X.at_add]; exact w2a8)
  rw [X.at_add] at hBP
  have hsubP : ∀ b ∈ bPt, b ∈ lv := fun b hb => hpm.symm.subset (by simp [hb])
  have hl62 : ∀ e ∈ l62 X M, e.1 < 0x380 := by simp
  obtain ⟨hA62, hS62, hF62⟩ := slw_keep (lv' := lv) hlo hhi2 hAt hSt (stores_fw hlo hhi2 (M := M) _ hl62)
  have hg62 : ∀ o, o < 0x380 → (stores X M (l62 X M)).getMem (X.at_ o) =
      ((l62 X M).lookup o).getD (M.getMem (X.at_ o)) := fun o ho => stores_get hlo hhi2 ho _ hl62
  have hk62 : ∀ o, o < 0x380 → (l62 X M).lookup o = none →
      (stores X M (l62 X M)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn => by rw [hg62 o ho, hn]; rfl
  have hv62 : ∀ o v, o < 0x380 → (l62 X M).lookup o = some v →
      (stores X M (l62 X M)).getMem (X.at_ o) = v := fun o v ho hn => by rw [hg62 o ho, hn]; rfl
  have hBP' := ebody_agree hBP fun b hb => blk_agree hAt hlo' hF62 (hsubP b hb)
  have hsP := body_slice17 (sp := X.sp) (k := cfg.folds.getD 0 0) hBP' hA62 hsubP hwin (by omega)
  have e1 : (stores X M (l62 X M)).getMem (X.at_ 0x2c0) =
      M.getMem (X.at_ 0x2b0) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * cfg.folds.getD 0 0) := by
    rw [hv62 0x2c0 _ (by norm_num) rfl, hF0]
    rw [show BitVec.ofNat 64 (cfg.folds.getD 0 0) <<< 4 =
      BitVec.ofNat 64 (GenF.Layouts.E.byteSize * cfg.folds.getD 0 0) from ?_]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.shiftLeft_eq]
    simp only [GenF.Layouts.E.byteSize]
    omega
  have e2 : (stores X M (l62 X M)).getMem (X.at_ (0x2c0 + 8)) =
      BitVec.ofNat 64 ((al ++ tail).length - cfg.folds.getD 0 0) := by
    rw [hv62 (0x2c0 + 8) _ (by norm_num) rfl, w2b8, hF0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Nat.reducePow]
    omega
  have e3 : (stores X M (l62 X M)).getMem (X.at_ (0x2c0 + 16)) = M.getMem (X.at_ 0x2b0) :=
    hv62 _ _ (by norm_num) rfl
  have e4 : (stores X M (l62 X M)).getMem (X.at_ (0x2c0 + 24)) = BitVec.ofNat 64 (cfg.folds.getD 0 0) :=
    (hv62 _ _ (by norm_num) rfl).trans hF0
  have hSL := slices2 (lv := lv) hlo hhi2 (o := 0x2c0) (d := 0x300) (by norm_num)
    (by rw [e1, e2]; exact hsP.1.1) (by rw [e3, e4]; exact hsP.2.1) (by rw [e1]; exact hsP.1.2)
    (by rw [e3]; exact hsP.2.2)
  have hsum62 : ∀ m : MachineState, m = stores X M (l62 X M) →
      (List.map (fun k => (m.getMem (X.sp + 704#64 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat)
        (List.range (2#64 : Word).toNat)).sum = al.length + (X.logN - al.length) := by
    rintro m rfl
    rw [sum2 (by rw [show X.sp + 704#64 + 8#64 = X.at_ (0x2c0 + 8) from X.at_add 0x2c0 8]; exact e2)
      (by rw [show X.sp + 704#64 + 24#64 = X.at_ (0x2c0 + 24) from X.at_add 0x2c0 24]; exact e4) (by omega)
      (by omega)]
    omega
  have hb62 := a17_budget
    (δ := scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length)))) hP7
    (by unfold c15P scP c14P; omega)
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hTr' := fun (m1 : MachineState) (hf : FrameW (StepW X.env lv (X.regs .x2)) M m1) =>
    tr_keep (by omega) Fx.hae hP hA0 (hf.mono fun a h => StepW.mono h hlvX le_rfl) hTr
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ (o + 8 ≤ 0x300 ∨ 0x318 ≤ o) ∧ o ∉ [0x2d8, 0x2d0, 0x2c8, 0x2c0] := by
    decide
  have hF0' : M.getMem (M.getMem (X.sp + 184#64)) = BitVec.ofNat 64 (cfg.folds.getD 0 0) := hF0
  have w2b8' : M.getMem (X.sp + 696#64) = BitVec.ofNat 64 (al ++ tail).length := w2b8
  have stash := Stash.mk (And.intro hK <| And.intro hTr' <| And.intro hc <| And.intro hTl <| And.intro w68 <|
    And.intro htl <| And.intro hPt <| And.intro hE <| And.intro w1b8 <| And.intro hRun <| And.intro hFail <|
    And.intro hS <| And.intro hP <| And.intro hlvX <| And.intro hAt <| And.intro hfr <| And.intro hhi <|
    And.intro hA62 <| And.intro hS62 <| And.intro hF62 <| And.intro hk62 <| And.intro hSL <| And.intro hsum <|
    And.intro hab <| And.intro hptl <| And.intro hf0 <| And.intro hsum62 <| And.intro hb62 <| And.intro hok <|
    And.intro hkey <| And.intro hF0' <| And.intro w2b8' <| And.intro hFb <| And.intro hpm <| k)
  clear hK hTr hc hTl w68 htl hPt w2a8 hE w1b8 hRun hFail hEn hS hP7 hP hlvX hAt hpm hfr hhi hLc hLl k hV hRd hSb
    hFo r27 hQ hWd w1e0 hRp hJ hFr hSt hA62 hS62 hF62 hg62 hk62 hv62 hsubP hBF hBP hBP' hsP e1 e2 e3 e4 hSL hsum
    hab hptl hf0 hsum62 hb62 hA0 hTr' hok hkey hl62 hF0 hF0' w2b8 w2b8' hFb hfl
  have hR := And.intro h2 (And.intro r22 (And.intro r23 r25))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3758, 4234] with [hL] using [hCc]
  all_goals obtain ⟨hK, hTr', hc', hTl, w68, htl, hPt, hE, w1b8, hRun, hFail, hS, hP, hlvX, hAt, hfr, hhi, hA62,
    hS62, hF62, hk62, hSL, hsum, hab, hptl, hf0, hsum62, hb62, hok, hkey, hF0', w2b8', hFb, hpm, k⟩ := stash.out
  · exact hWM.heap hFb.2.1 hFb.2.2
  · exact hFb.1
  · rw [w2b8', hF0', BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : _ < 2 ^ 64)] at hc
    omega
  · exact hS62
  · simp
  · rfl
  · exact slot_rd hlo hhi2 hal8 hwf.1 (o := 0x2c0) (w := sliceB * 2) (by norm_num [sliceB]) (by norm_num [sliceB])
  · exact slot_off17 hlo hhi2 htop (o := 0x2c0) (w := sliceB * 2) (by norm_num [sliceB]) (by norm_num [sliceB])
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hSL
  · exact slot_off17 hlo hhi2 htop (o := 0x300) (w := vecB) (by decide) (by decide)
  · have e1 := Ctx.at_toNat hlo hhi2 (o := 0x300) (by norm_num)
    have e2 := Ctx.at_toNat hlo hhi2 (o := 0x2c0) (by norm_num)
    simp only [vecB, sliceB, GenF.Layouts.Vec.byteSize, GenF.Layouts.SliceE.byteSize, List.length_cons,
      List.length_nil] at e1 e2 ⊢
    unfold Ctx.at_ at e1 e2
    omega
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_drop,
      List.length_take, eB, GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, hA62, by simp, hhi⟩
  · intro fr st r' m'
    refine stop17 hS ?_ fr st r' m'
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hsum62]
    · simp only [eB]
      omega
    · rfl
  · obtain ⟨h', lv', hA1, hpr, ⟨bRt, hpmR, hfrR, hRt⟩, hcap⟩ := hret1_16
    have hfw : FrameW (StepW X.env lv (X.regs .x2)) M m1 :=
      hF62.trans hret1_14 fun a ha => outW_step hlo hhi2 rfl rfl (o := 0x300) (w := vecB) (by decide) (by decide) ha
    have hw62 : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x300 ∨ 0x318 ≤ o) →
        m1.getMem (X.at_ o) = (stores X M (l62 X M)).getMem (X.at_ o) := fun o h1 h2 =>
      out_keep hlo hhi2 rfl rfl (o := 0x300) (w := vecB) (by decide) htop (by decide) hret1_14 h1 h2
    have hsl : ∀ o, o + 8 ≤ 0x380 → (o + 8 ≤ 0x300 ∨ 0x318 ≤ o) →
        o ∉ [0x2d8, 0x2d0, 0x2c8, 0x2c0] → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o h1 h2 h3 => (hw62 o h1 h2).trans (hk62 o (by omega) (lookup_none h3))
    have hhi' := hi_post hA62.1 hhi hA1.1 hpr hok.2.1
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hhi' hRt hcap
    rw [hsum62 _ (by rfl)] at hhi'
    simp only [eB] at hhi'
    have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
    have ag : ∀ b ∈ lv, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => blk_agree hAt hlo' hfw hb
    refine k _ _ ⟨h', lv', bTl, bPt, bRt, k17_keep (ex' := bTl ++ bPt ++ bRt)
      (δ' := scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))))
      hlo hP hK hAt.1 (fun b hb _ => hb) (hfw.mono fun a h => .inl h)
      (fun o ho => hsl o (hkey o ho).1 (hkey o ho).2.1 (hkey o ho).2.2) hA1 (fun L h => perm_grow hpmR L h)
      (fun b hb hl => (List.mem_append.1 hb).elim (fun h => hfr b (by simp [h]) hl)
        (fun h => hfrR b h (hlvX b hl))) (by omega) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
      (fun _ => Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (hret1_17.trans (by simp only [MachineState.code_setMem])), hTr' m1 hfw, hc', Tactic.rf_get_x22 .., ?_,
      (hsl 0x68 (by norm_num) (by norm_num) (by decide)).trans w68, htl, ?_, ?_, ?_,
      (Tactic.rf_get_x9 ..).trans (hsl 0x2b0 (by norm_num) (by norm_num) (by decide)).symm,
      (Tactic.rf_get_x18 ..).trans w2b8',
      ⟨(hsl 0x1c8 (by norm_num) (by norm_num) (by decide)).trans hE.1,
        (hsl 0x1d8 (by norm_num) (by norm_num) (by decide)).trans hE.2⟩,
      (hsl 0x1b8 (by norm_num) (by norm_num) (by decide)).trans w1b8,
      Tactic.rf_get_x23 .., Tactic.rf_get_x25 .., hRun, hFail⟩
    · rw [hsl 0xc8 (by norm_num) (by norm_num) (by decide)]
      exact ebody_agree hTl fun b hb => ag b (hpm.symm.subset (by simp [hb]))
    · refine EVecAtH.agree hPt ?_ ?_ ?_ fun b hb => ag b (hpm.symm.subset (by simp [hb])) <;> rw [X.at_add] <;>
        exact hsl _ (by norm_num) (by norm_num) (by decide)
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hRt
      exact hRt
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_drop,
        List.length_take, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap
      rw [show al.length + tail.length - cfg.folds.getD 0 0 + min (cfg.folds.getD 0 0) (al.length + tail.length) =
        (al ++ tail).length by simp only [List.length_append]; omega] at hcap
      exact hcap

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_c1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_c1

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_c2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_c2

end Rv64mc.ProofF.Whir.StackedOpening
