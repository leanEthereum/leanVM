/-
  Rv64mcFaithful.ProofF.Layout.Tables.T19

  **T19 of `tables`** (`GT19`, labels 1564 to 1646): `store[0]`'s five summands built (`col` into `sp + 0x120`,
  four `prod`s into `sp + 0x138`, `0x150`, `0x508`, `0x520`), then the first moved to `sp + 0x478`, added to the empty
  `Form` at `sp + 0x460` (`addScaled_call`), and dropped, to `CD0` at `k = 1`. Also **the step every summand of
  `store[0]` takes** (T19 to T21): `add_scaled` of the one-term `Form` at `sp + 0x478` into the sum at `sp + 0x460`,
  then its inlined drop (its term's monomial freed where its capacity is not zero, then its terms' buffer).

  ## Main definitions

  * `T19.SD`, `T19.DJ`: a drop's states, the kept registers a predicate of the site
  * `T19.Runs`: a drop's three executor runs, from its entry, its term's body and its back-edge
  * `T19.RK`, `T19.TK`: the registers and the finished tables every state keeps
  * `T19.S1` to `T19.S5`: the states after each call; `T19.P19`: the registers the drop keeps

  ## Main results

  * `T19.drop`: a drop of a one-term `Form` at `sp + 0x478`, from its runs
  * `T19.step`: `add_scaled` of the summand at `sp + 0x478` into the sum at `sp + 0x460`, then its drop
  * `T19.mv`: the summand moved from a frame slot to `sp + 0x478` by a run of frame stores
  * `gT19`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T27

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T19

open T27 (one_termG)

/-! ## The drop of the summand at `sp + 0x478` -/

/-- **A drop's state**: the blocks `B`, the allocator's registers, the site's registers `Pr`, the words kept against
`Ms`. -/
def SD (V : Ent) (D : Nat) (Ms : MachineState) (Pr : (Reg → Word) → Prop) (B : List Hole) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ Alc r ∧ Pr r ∧ Kp V lv Ms M

/-- **A drop's terms' loop**: the terms' buffer `ptr` in `rp`, the cursor `s2` at its one term plus 8, the end in
`re`. -/
def DJ (V : Ent) (D : Nat) (Ms : MachineState) (Pr : (Reg → Word) → Prop) (B : List Hole) (rp re : Reg)
    (ptr : Word) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  SD V D Ms Pr B r M g lv ∧ r rp = ptr ∧ (r .x18).toNat = ptr.toNat + 8 ∧ (r re).toNat = ptr.toNat + 48

/-- **The drop of the one-term `Form` at `sp + 0x478` as three executor runs**: from the entry `a` into the terms'
loop at `b` (the site's registers from `Pa` to `Pb`), from `b` past the term's monomial to the back-edge `c`, from
`c` past the terms' buffer to `e`. -/
structure Runs (V : Ent) (Pa Pb : (Reg → Word) → Prop) (rp re : Reg) (a b c e : Nat) : Prop where
  d0 : ∀ {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word},
    ptr.toNat + 48 < 2 ^ 64 → Ms.getMem (sl V.sp 0x480) = ptr → Ms.getMem (sl V.sp 0x488) = 1#64 →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}, SD V D Ms Pa B r M g lv →
    (∀ r M g lv, DJ V D Ms Pb B rp re ptr r M g lv → At V b r M) → At V a r M
  d1 : ∀ {D : Nat} {Ms : MachineState} {P Q mb : List Hole} {ptr tp : Word} {tc : Nat},
    0x20000000 ≤ ptr.toNat → ptr.toNat + 16 ≤ 0x78000000 → ptr.toNat % 8 = 0 → tp.toNat + 8 * tc < 2 ^ 64 →
    BufH tp (8 * tc) mb → ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (P ++ mb ++ Q) rp re ptr r M g lv → M.getMem ptr = BitVec.ofNat 64 tc →
    M.getMem (ptr + 8#64) = tp → (∀ r M g lv, DJ V D Ms Pb (P ++ Q) rp re ptr r M g lv → At V c r M) → At V b r M
  d2 : ∀ {D : Nat} {Ms : MachineState} {X bn : List Hole} {ptr : Word} {cap : Nat},
    1 ≤ cap → ptr.toNat + 40 * cap < 2 ^ 64 → Ms.getMem (sl V.sp 0x478) = BitVec.ofNat 64 cap →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) rp re ptr r M g lv →
    (∀ r M g lv, SD V D Ms Pb (X ++ bn) r M g lv → At V e r M) → At V c r M

variable {V : Ent} {L : Link} {need : Nat}

/-- **A drop of the one-term `Form` at `sp + 0x478`**, its blocks `bs` between `X` and `Y`: `Base` without them,
the allocator's registers, the site's, the frame and the other blocks' words kept. -/
theorem drop (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {D : Nat} {X Y bs : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ bs ++ Y) r M g lv) (hA : Alc r)
    (hP : Pa r) {f : Form} {t : List Nat × LeanVM.Parameters.E} (hF : FormAtH M (sl V.sp 0x478) f bs)
    (ht : f.terms = [t]) (k : ∀ r' M' g' lv', SD V D M Pb (X ++ Y) r' M' g' lv' → At V e r' M') : At V a r M := by
  obtain ⟨cap, ptr, tc, tp, mb, hc0, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ := one_termG hF ht
  rw [sl_add8] at hp8
  rw [show sl V.sp 0x478 + 16#64 = sl V.sp 0x488 from addN _ _ _] at hl1
  have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨p1', p2', -, p4'⟩ := blk_bd hO hB.heap.1 hbl
  simp only at p1' p2' p4'
  have hal := le_alignSize' (40 * cap)
  refine hR.d0 (by omega) hp8 hl1 ⟨hB, hA, hP, Kp.refl _ _⟩ fun r1 M1 g1 lv1 hJ => ?_
  have hm : ∀ {lv' : List Hole} {M' : MachineState}, Kp V lv' M M' →
      (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv' → ∀ o, o < 40 →
      M'.getMem (ptr + BitVec.ofNat 64 o) = M.getMem (ptr + BitVec.ofNat 64 o) := fun hK hh o ho =>
    hK.2 _ hh _ (by
      have := toNat_add_ofNat (a := ptr) (k := o) (by omega)
      simp only [Hole.Mem, Hole.stop, this]; omega)
  refine hR.d1 (P := X ++ [⟨ptr.toNat, alignSize (40 * cap)⟩]) (Q := Y) p1' (by omega) p4' htw hmb
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ)
    (by rw [← hm0]; simpa using hm hJ.1.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 0 (by decide))
    (by rw [← hm8]; exact hm hJ.1.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 8 (by decide))
    fun r2 M2 g2 lv2 hJ2 => ?_
  exact hR.d2 (X := X) hc1 hw hc0
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ2) k

/-- **A summand of `store[0]` added, then dropped**: `add_scaled(sp + 0x460, sp + 0x478, ONE)` at `pc`, the sum
`acc` with `lf` terms owning the last blocks `bA`, the one-term summand `s` owning `es`; then the summand's drop by
its runs. The continuation gets `Base` at `D + asP lf deg` with `es` and `bA` replaced by the sum's blocks, the sum
at `sp + 0x460`, the allocator's and the site's registers, and the frame outside `[0x460, 0x478)` and the words of
the other blocks `X` kept. -/
theorem step (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : acc.terms.length = lf) (hg : s.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {X es bA : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ es ++ bA) r M g lv)
    (hA : Alc r) (hFa : FormAtH M (sl V.sp 0x460) acc bA) (hFs : FormAtH M (sl V.sp 0x478) s es)
    (h10 : r .x10 = sl V.sp 0x460) (h11 : r .x11 = sl V.sp 0x478) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) (hpc : pc + 1 = a) (hPa : ∀ r', AbiRegs V.sp r r' → Pa r')
    (k : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (X ++ bufs) r' M' g' lv' →
      Alc r' → Pb r' → FormAtH M' (sl V.sp 0x460) (addRust acc s) bufs → KpO V X 0x460 24 M M' → At V e r' M') :
    At V pc r M := by
  subst hpc
  refine addScaled_call hO hlf hg hd hP hS (Bo := X ++ es) hB hi hc (o := 0x460) (o2 := 0x478) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 h13 hFa hFs (fun b hb => List.mem_append_right _ hb)
    fun r1 M1 g1 lv1 bufs hB1 hF1 habi hK1 => ?_
  have hA1 : Alc r1 := ⟨habi.2.2.1.trans hA.1, habi.2.1.trans hA.2⟩
  refine drop hO hR (X := X) (Y := bufs) hB1 hA1 (hPa r1 habi)
    (hK1.form (by decide) (by decide) hFs fun b hb => List.mem_append_right _ hb) hg fun r2 M2 g2 lv2 hD => ?_
  obtain ⟨hB2, hA2, hP2, hK2⟩ := hD
  have hin : ∀ b ∈ X ++ bufs, b ∈ lv2 := fun b hb => hB2.heap.2.1.symm.subset (List.mem_append_left _ hb)
  exact k r2 M2 g2 lv2 bufs hB2 hA2 hP2 (hK2.form (by decide) hF1 fun b hb => hin b (List.mem_append_right _ hb))
    ⟨fun o' ho' hw => (hK2.1 o' ho').trans (hK1.1 o' ho' hw),
      fun c hc x hx => (hK2.2 c (hin c (List.mem_append_left _ hc)) x hx).trans
        (hK1.2 c (List.mem_append_left _ hc) x hx)⟩

/-! ## The summand moved to `sp + 0x478` -/

/-- The frame slots a summand's move stores into: the sum's header and the summand's. -/
abbrev osM : List Nat := [0x460, 0x468, 0x470, 0x478, 0x480, 0x488]

/-- **What a move keeps**: the frame outside `[0x460, 0x490)` and the words of the blocks in use. -/
theorem mvK (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) : KpO V lv 0x460 0x30 M M1 := by
  have hfr := hO.fr
  refine ⟨fun o ho hw => sw_out hO hf ho fun h => by
    simp only [osM, List.mem_cons, List.not_mem_nil, or_false] at h; omega, fun c hc a ha => hf a fun hs => ?_⟩
  have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := osM) (by decide) a hs
  have := blk_heap hO hA hc
  simp only [Hole.Mem, Hole.stop] at ha
  omega

/-- **The summand at `sp + o` moved to `sp + 0x478`** by the stores of its three header words. -/
theorem mv (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) {o : Nat} {s : Form} {es : List Hole} (hF : FormAtH M (sl V.sp o) s es)
    (hes : ∀ b ∈ es, b ∈ lv) (h0 : M1.getMem (sl V.sp 0x478) = M.getMem (sl V.sp o))
    (h8 : M1.getMem (sl V.sp 0x480) = M.getMem (sl V.sp (o + 8)))
    (h16 : M1.getMem (sl V.sp 0x488) = M.getMem (sl V.sp (o + 16))) : FormAtH M1 (sl V.sp 0x478) s es :=
  formAtH_move hF h0 (by rw [sl_add8, sl_add8]; exact h8)
    (by rw [show sl V.sp 0x478 + 16#64 = sl V.sp 0x488 from addN _ _ _, show sl V.sp o + 16#64 = sl V.sp (o + 16)
      from addN _ _ _]; exact h16) fun y ⟨b, hb, hm⟩ => (mvK hO hA hf).2 b (hes b hb) y hm

/-- **The sum at `sp + 0x460` stored back** with its own three header words. -/
theorem mvA (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp 0x460) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) (h0 : M1.getMem (sl V.sp 0x460) = M.getMem (sl V.sp 0x460))
    (h8 : M1.getMem (sl V.sp 0x468) = M.getMem (sl V.sp 0x468))
    (h16 : M1.getMem (sl V.sp 0x470) = M.getMem (sl V.sp 0x470)) : FormAtH M1 (sl V.sp 0x460) f bs :=
  formAtH_move hF h0 (by rw [sl_add8]; exact h8)
    (by rw [show sl V.sp 0x460 + 16#64 = sl V.sp 0x470 from addN _ _ _]; exact h16)
    fun y ⟨b, hb, hm⟩ => (mvK hO hA hf).2 b (hbs b hb) y hm

/-- **A summand moved, added, then dropped** (`step` after a move): from `Base` before the move's stores, the sum
`acc` at `sp + 0x460` after them, the summand at `sp + o` moved to `sp + 0x478`. The continuation gets `step`'s, with
the frame outside `[0x460, 0x490)` and the words of the other blocks `X` kept from before the move. -/
theorem mvStep (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : acc.terms.length = lf) (hg : s.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {X es bA : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ es ++ bA) r M g lv) {o : Nat}
    (hFs : FormAtH M (sl V.sp o) s es)
    {r1 : Reg → Word} {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (hFa : FormAtH M1 (sl V.sp 0x460) acc bA) (h0 : M1.getMem (sl V.sp 0x478) = M.getMem (sl V.sp o))
    (h8 : M1.getMem (sl V.sp 0x480) = M.getMem (sl V.sp (o + 8)))
    (h16 : M1.getMem (sl V.sp 0x488) = M.getMem (sl V.sp (o + 16))) (h2 : r1 .x2 = V.sp) (hA : Alc r1)
    (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = sl V.sp 0x478) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = a)
    (hPa : ∀ r', AbiRegs V.sp r1 r' → Pa r')
    (k : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (X ++ bufs) r' M' g' lv' →
      Alc r' → Pb r' → FormAtH M' (sl V.sp 0x460) (addRust acc s) bufs → KpO V X 0x460 0x30 M M' →
      At V e r' M') : At V pc r1 M1 := by
  have hfr := hO.fr
  have hin : ∀ b ∈ X ++ es ++ bA, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hK := mvK hO hB.heap.1 hf
  have hB1 := base_keepW hO hB hf (fun x hx => by
    have := sw_within (lo := 0x460) (hi := 0x490) (a := 0) (n := 0) hO (os := osM) (by decide) x hx; omega) hcd h2
  refine step hO hR hlf hg hd hP hS hB1 hA hFa
    (mv hO hB.heap.1 hf hFs (fun b hb => hin b (List.mem_append_left _ (List.mem_append_right _ hb))) h0 h8 h16)
    h10 h11 h12 h13 hi hc hpc hPa fun r' M' g' lv' bufs hB' hA' hP' hF' hK' => k r' M' g' lv' bufs hB' hA' hP' hF'
    ⟨fun o' ho' hw => (hK'.1 o' ho' (by omega)).trans (hK.1 o' ho' hw),
      fun c' hc' x hx => (hK'.2 c' hc' x hx).trans
        (hK.2 c' (hin c' (List.mem_append_left _ (List.mem_append_left _ hc'))) x hx)⟩

/-! ## The finished tables -/

/-- **The finished tables every state keeps**: the allocator's registers, the result's buffer and `KECCAK`'s table,
`XOR`, `MUL`, `SET`. -/
def TK (V : Ent) (r : Reg → Word) (M : MachineState) (bK bT : List Hole) : Prop :=
  Alc r ∧ Kept V.sp r M bK ∧ Fin3 V.sp M bT

/-- **`TK` kept** by a call or a run that keeps the frame below `o ≥ 0xf0` and the tables' blocks. -/
theorem TK.keep {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT : List Hole}
    (h : TK V r Ms bK bT) (hK : KpO V lk o n Ms M) (hw : 0xf0 ≤ o) (hbs : ∀ b ∈ bK ++ bT, b ∈ lk) (hA : Alc r')
    (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) : TK V r' M bK bT :=
  ⟨hA, hK.kept (by omega) h.2.1 (fun b hb => hbs b (List.mem_append_left _ hb)) h21 h19,
    hK.fin3 (by omega) h.2.2 fun b hb => hbs b (List.mem_append_right _ hb)⟩

/-- **`TK` kept by a call**, its callee-saved registers kept. -/
theorem TK.abi {lk : List Hole} {o n : Nat} {Ms M : MachineState} {r r' : Reg → Word} {bK bT : List Hole}
    (h : TK V r Ms bK bT) (hK : KpO V lk o n Ms M) (hw : 0xf0 ≤ o) (hbs : ∀ b ∈ bK ++ bT, b ∈ lk)
    (habi : AbiRegs V.sp r r') : TK V r' M bK bT :=
  h.keep hK hw hbs ⟨habi.2.2.1.trans h.1.1, habi.2.1.trans h.1.2⟩ habi.2.2.2.2.1 habi.2.2.2.2.2.2.1

/-- **`TK` through registers** that keep the allocator's and the tables'. -/
theorem TK.regs {M : MachineState} {r r' : Reg → Word} {bK bT : List Hole} (h : TK V r M bK bT) (h8 : r' .x8 = r .x8)
    (h9 : r' .x9 = r .x9) (h19 : r' .x19 = r .x19) (h21 : r' .x21 = r .x21) : TK V r' M bK bT :=
  h.keep (lk := bK ++ bT) (o := 0x600) (n := 0) ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (by decide) (fun _ hb => hb)
    ⟨h9.trans h.1.1, h8.trans h.1.2⟩ h19 h21

/-- A permutation of blocks, by counting. -/
macro "t19_perm" : tactic =>
  `(tactic| exact List.perm_iff_count.2 (fun a => by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append]; omega))

/-- A frame word after a move's stores. -/
macro "t19_mem" : tactic =>
  `(tactic| simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
    MachineState.getMem_setMem_eq])

/-- A frame word after a move's stores, some at offsets from a frame slot. -/
macro "t19_memA" : tactic =>
  `(tactic| simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
    getMem_sl_ne, MachineState.getMem_setMem_eq])

/-! ## T19: the five summands, the first added -/

/-- The registers the calls keep: the allocator's, the tables', `s2` (the dangling pointer `8`), `s7`. -/
def RK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x21 = r .x21 ∧ r' .x23 = r .x23

/-- **After `col`** (label 1569): `store[0]`'s first summand at `sp + 0x120`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT e0, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ e0) r M g lv ∧ TK V r M bK bT ∧
    r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ FormAtH M (sl V.sp 0x120) (dS0.getD 0 {}) e0

/-- **After the first `prod`** (label 1576): the second summand at `sp + 0x138` (`s10`). -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT e0 e1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ e0 ++ e1) r M g lv ∧ TK V r M bK bT ∧
    r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ r .x26 = sl V.sp 0x138 ∧
    FormAtH M (sl V.sp 0x120) (dS0.getD 0 {}) e0 ∧ FormAtH M (sl V.sp 0x138) (dS0.getD 1 {}) e1

/-- **After the second `prod`** (label 1583): the third summand at `sp + 0x150` (`s9`). -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT e0 e1 e2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ e0 ++ e1 ++ e2) r M g lv ∧
    TK V r M bK bT ∧ r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ r .x26 = sl V.sp 0x138 ∧ r .x25 = sl V.sp 0x150 ∧
    FormAtH M (sl V.sp 0x120) (dS0.getD 0 {}) e0 ∧ FormAtH M (sl V.sp 0x138) (dS0.getD 1 {}) e1 ∧
    FormAtH M (sl V.sp 0x150) (dS0.getD 2 {}) e2

/-- **After the third `prod`** (label 1589): the fourth summand at `sp + 0x508`. -/
def S4 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT e0 e1 e2 e3, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ e0 ++ e1 ++ e2 ++ e3) r M g lv ∧
    TK V r M bK bT ∧ r .x18 = 8#64 ∧ r .x23 = sl V.sp 0x520 ∧ r .x26 = sl V.sp 0x138 ∧ r .x25 = sl V.sp 0x150 ∧
    FormAtH M (sl V.sp 0x120) (dS0.getD 0 {}) e0 ∧ FormAtH M (sl V.sp 0x138) (dS0.getD 1 {}) e1 ∧
    FormAtH M (sl V.sp 0x150) (dS0.getD 2 {}) e2 ∧ FormAtH M (sl V.sp 0x508) (dS0.getD 3 {}) e3

/-- **After the fourth `prod`** (label 1595): the fifth summand at `sp + 0x520`. -/
def S5 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT e0 e1 e2 e3 e4, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ e0 ++ e1 ++ e2 ++ e3 ++ e4) r M g lv ∧
    TK V r M bK bT ∧ r .x18 = 8#64 ∧ r .x26 = sl V.sp 0x138 ∧ r .x25 = sl V.sp 0x150 ∧
    FormAtH M (sl V.sp 0x120) (dS0.getD 0 {}) e0 ∧ FormAtH M (sl V.sp 0x138) (dS0.getD 1 {}) e1 ∧
    FormAtH M (sl V.sp 0x150) (dS0.getD 2 {}) e2 ∧ FormAtH M (sl V.sp 0x508) (dS0.getD 3 {}) e3 ∧
    FormAtH M (sl V.sp 0x520) (dS0.getD 4 {}) e4

/-- The registers T19's drop keeps: the tables' as in `R`, `s8` (the operand's slot), `s9`, `s10`. -/
def P19 (V : Ent) (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x24 = sl V.sp 0x478 ∧ r .x25 = sl V.sp 0x150 ∧ r .x26 = sl V.sp 0x138

/-- **Labels 1564 to 1568**: `col(V3[0], 0)` into `sp + 0x120`, to `S1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {bK bT : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT) r M g lv) (hT : TK V r M bK bT)
    (h18 : r .x18 = 8#64) (h23 : r .x23 = sl V.sp 0x520) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp) (hr : RK r r1)
    (h10 : r1 .x10 = sl V.sp 0x120) (h11 : r1 .x11 = 8#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hin : ∀ b ∈ bK ++ bT, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x120) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, bc, hB',
      (hT.regs r8 r9 r19 r21).abi hK (by decide) hin habi, habi.2.2.2.1.trans (r18.trans h18),
      habi.2.2.2.2.2.2.2.2.1.trans (r23.trans h23), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Labels 1569 to 1575**: `prod(F_PC, V3[0], 0)` into `sp + 0x138`, to `S2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h26 : r1 .x26 = sl V.sp 0x138) (h10 : r1 .x10 = sl V.sp 0x138) (h11 : r1 .x11 = 5#64)
    (h12 : r1 .x12 = 8#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, e0, hB, hT, h18, h23, hF0⟩ := hC
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ e0, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x138) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, e0, bc, hB',
      (hT.regs r8 r9 r19 r21).abi hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) habi,
      habi.2.2.2.1.trans (r18.trans h18), habi.2.2.2.2.2.2.2.2.1.trans (r23.trans h23),
      habi.2.2.2.2.2.2.2.2.2.2.2.1.trans h26,
      hK.form (by decide) (by decide) hF0 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **Labels 1576 to 1582**: `prod(F_FP, V3[0], 0)` into `sp + 0x150`, to `S3`. -/
theorem tail2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h26 : r1 .x26 = r .x26) (h25 : r1 .x25 = sl V.sp 0x150) (h10 : r1 .x10 = sl V.sp 0x150)
    (h11 : r1 .x11 = 6#64) (h12 : r1 .x12 = 8#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S3 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, e0, e1, hB, hT, h18, h23, h26', hF0, hF1⟩ := hC
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ e0 ++ e1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x150) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, e0, e1, bc, hB',
      (hT.regs r8 r9 r19 r21).abi hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
        habi,
      habi.2.2.2.1.trans (r18.trans h18), habi.2.2.2.2.2.2.2.2.1.trans (r23.trans h23),
      habi.2.2.2.2.2.2.2.2.2.2.2.1.trans (h26.trans h26'), habi.2.2.2.2.2.2.2.2.2.2.1.trans h25,
      hK.form (by decide) (by decide) hF0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
      hK.form (by decide) (by decide) hF1 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **Labels 1583 to 1588**: `prod(F_PC, PC, 2)` into `sp + 0x508`, to `S4`. -/
theorem tail3 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h26 : r1 .x26 = r .x26) (h25 : r1 .x25 = r .x25) (h10 : r1 .x10 = sl V.sp 0x508)
    (h11 : r1 .x11 = 5#64) (h12 : r1 .x12 = 0#64) (h13 : r1 .x13 = 2#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S4 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, e0, e1, e2, hB, hT, h18, h23, h26', h25', hF0, hF1, hF2⟩ := hC
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ e0 ++ e1 ++ e2, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x508) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, e0, e1, e2, bc, hB',
      (hT.regs r8 r9 r19 r21).abi hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto))
        habi,
      habi.2.2.2.1.trans (r18.trans h18), habi.2.2.2.2.2.2.2.2.1.trans (r23.trans h23),
      habi.2.2.2.2.2.2.2.2.2.2.2.1.trans (h26.trans h26'), habi.2.2.2.2.2.2.2.2.2.2.1.trans (h25.trans h25'),
      hK.form (by decide) (by decide) hF0 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
      hK.form (by decide) (by decide) hF1 (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)),
      hK.form (by decide) (by decide) hF2 (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **Labels 1589 to 1594**: `prod(F_FP, FP, 0)` into `sp + 0x520`, to `S5`. -/
theorem tail4 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S4 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (h26 : r1 .x26 = r .x26) (h25 : r1 .x25 = r .x25) (h10 : r1 .x10 = r .x23)
    (h11 : r1 .x11 = 6#64) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S5 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, e0, e1, e2, e3, hB, hT, h18, h23, h26', h25', hF0, hF1, hF2, hF3⟩ := hC
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ e0 ++ e1 ++ e2 ++ e3, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hm : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ bK ++ bT ++ e0 ++ e1 ++ e2 ++ e3) → ∀ b ∈ B, b ∈ lv :=
    fun h b hb => hin b (h b hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x520) (by decide) (by decide) (by decide)
    (h10.trans h23) fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, e0, e1, e2, e3, bc, hB',
      (hT.regs r8 r9 r19 r21).abi hK (by decide) (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
        habi,
      habi.2.2.2.1.trans (r18.trans h18),
      habi.2.2.2.2.2.2.2.2.2.2.2.1.trans (h26.trans h26'), habi.2.2.2.2.2.2.2.2.2.2.1.trans (h25.trans h25'),
      hK.form (by decide) (by decide) hF0 (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
      hK.form (by decide) (by decide) hF1 (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
      hK.form (by decide) (by decide) hF2 (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
      hK.form (by decide) (by decide) hF3 (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

set_option rv_sym.heap true in
/-- **Labels 1611 to 1621**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h480 : Ms.getMem (sl V.sp 0x480) = ptr)
    (h488 : Ms.getMem (sl V.sp 0x488) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P19 V R) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (P19 V R) B .x27 .x20 ptr r M g lv → At V 3244 r M) : At V 3222 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m480 : M.getMem (V.sp + 1152#64) = ptr := (hK.1 _ (by decide)).trans h480
  have m488 : M.getMem (V.sp + 1160#64) = 1#64 := (hK.1 _ (by decide)).trans h488
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3244, 3268]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m488.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, m480, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m480, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m480, m488, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1622 to 1633**: the term's monomial freed where its capacity is not zero. -/
theorem d1A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P19 V R) (P ++ mb ++ Q) .x27 .x20 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (P19 V R) (P ++ Q) .x27 .x20 ptr r M g lv → At V 3240 r M) : At V 3244 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x18 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h18]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x18 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h18, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x18 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x18) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3240] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h18, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [m0, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [m8])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ Q = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: Q by
      simp] at hB2
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩, hrp, h18, hre⟩

set_option rv_sym.heap true in
/-- **Labels 1620 to 1646**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h478 : Ms.getMem (sl V.sp 0x478) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P19 V R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x27 .x20 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P19 V R) (X ++ bn) r M g lv → At V 3294 r M) : At V 3240 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1144#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h478
  have he : (r .x18 + 40#64).toNat = (r .x20).toNat := by rw [toNat_add_ofNat (by omega), h18, hre]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3244, 3294] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1144#64) <<< 5 + M.getMem (V.sp + 1144#64) <<< 3).toNat = 40 * cap := by
      rw [m0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hrp])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact k _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩
  · exact absurd (BitVec.eq_of_toNat_eq he) hc

theorem runsA (hO : Ok V L need) (R : Reg → Word) :
    Runs V (P19 V R) (P19 V R) .x27 .x20 3222 3244 3240 3294 :=
  ⟨d0A hO, d1A hO, d2A hO⟩


/-- **Labels 1595 to 1610**: the first summand moved to `sp + 0x478`, the empty sum at `sp + 0x460`, added, then
dropped, to `CD0` at `k = 1`. -/
theorem tailM (hO : Ok V L need) {D P : Nat} (hP : D + asP 0 1 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S5 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code) (z0 : M1.getMem (sl V.sp 0x460) = 0#64)
    (z16 : M1.getMem (sl V.sp 0x470) = 0#64) (h0 : M1.getMem (sl V.sp 0x478) = M.getMem (sl V.sp 0x120))
    (h8 : M1.getMem (sl V.sp 0x480) = M.getMem (sl V.sp 0x128))
    (h16 : M1.getMem (sl V.sp 0x488) = M.getMem (sl V.sp 0x130)) (h2 : r1 .x2 = V.sp) (hr : RK r r1)
    (h25 : r1 .x25 = r .x25) (h26 : r1 .x26 = r .x26) (h24 : r1 .x24 = sl V.sp 0x478)
    (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = sl V.sp 0x478) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = 3222)
    (k : ∀ r M g lv, V.on CD0 (D + asP 0 1) 1 r M g lv → At V 3294 r M) : At V pc r1 M1 := by
  obtain ⟨bK, bT, e0, e1, e2, e3, e4, hB, hT, h18, h26', h25', hF0, hF1, hF2, hF3, hF4⟩ := hC
  obtain ⟨r8, r9, r18, r19, r21, r23⟩ := hr
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ e1 ++ e2 ++ e3 ++ e4) ++ e0 ++ []) r M g lv :=
    base_perm hB (by t19_perm)
  have hA1 : Alc r1 := ⟨r9.trans hT.1.1, r8.trans hT.1.2⟩
  refine mvStep hO (runsA hO r1) (acc := ⟨[]⟩) (s := dS0.getD 0 {}) (t := ([8], gpowRust (BitVec.ofNat 64 0)))
    rfl rfl rfl hP hS hB' hF0 hf hcd
    (FormAtH.nil z0 (by rw [show sl V.sp 0x460 + 16#64 = sl V.sp 0x470 from addN _ _ _]; exact z16)) h0 h8 h16 h2
    hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, -, a21, -, -, a24, a25, a26, -⟩ := h
    exact ⟨a19, a21, a24.trans h24, a25.trans (h25.trans h25'), a26.trans (h26.trans h26')⟩
  have hX : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ bK ++ bT ++ e1 ++ e2 ++ e3 ++ e4) →
      ∀ b ∈ B, b ∈ bK ++ bT ++ e1 ++ e2 ++ e3 ++ e4 := fun h => h
  obtain ⟨-, hKe, hF3'⟩ := hT.keep hK2 (by decide) (hX fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (hP2.1.trans r19) (hP2.2.1.trans r21)
  refine k r' M' g' lv' ⟨Or.inl rfl, bK, bT, bufs, [e1, e2, e3, e4], base_perm hB2 (by t19_perm), hA2, hP2.2.2.1,
    fun _ => ⟨hP2.2.2.2.1, hP2.2.2.2.2⟩, fun h => absurd h (by decide), hKe, hF3', hF', rfl, fun j hj => ?_⟩
  match j, hj with
  | 0, _ => exact hK2.form (by decide) (by decide) hF1 fun b hb => by simp only [List.mem_append]; tauto
  | 1, _ => exact hK2.form (by decide) (by decide) hF2 fun b hb => by simp only [List.mem_append]; tauto
  | 2, _ => exact hK2.form (by decide) (by decide) hF3 fun b hb => by simp only [List.mem_append]; tauto
  | 3, _ => exact hK2.form (by decide) (by decide) hF4 fun b hb => by simp only [List.mem_append]; tauto
  | j + 4, h => exact absurd h (by simp)

set_option rv_sym.heap true in
/-- **Labels 1564 to 1567**: `col`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CS2 D r M g lv)
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V 3138 r M) : At V 3128 r M := by
  obtain ⟨bK, bT, hB, hAlc, h18, h23, hKe, hF3⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [3137]
  exact tail0 hO hP hS hB ⟨hAlc, hKe, hF3⟩ h18 h23 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s93 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1569 to 1574**: the first `prod`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V 3152 r M) : At V 3138 r M := by
  have h2 : r .x2 = V.sp := by obtain ⟨_, _, _, hB, -⟩ := hC; exact hB.hsp
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  unfold At
  rv_introT h2
  rv_symTH hp stop [3151]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x26 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s94 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1576 to 1581**: the second `prod`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + prodP) r M g lv → At V 3166 r M) : At V 3152 r M := by
  have h2 : r .x2 = V.sp := by obtain ⟨_, _, _, _, hB, -⟩ := hC; exact hB.hsp
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  unfold At
  rv_introT h2
  rv_symTH hp stop [3165]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x26 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s95 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1583 to 1587**: the third `prod`'s arguments. -/
theorem seg3 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv)
    (k : ∀ r M g lv, S4 V (D + prodP) r M g lv → At V 3178 r M) : At V 3166 r M := by
  have h2 : r .x2 = V.sp := by obtain ⟨_, _, _, _, _, hB, -⟩ := hC; exact hB.hsp
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  unfold At
  rv_introT h2
  rv_symTH hp stop [3177]
  exact tail3 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x26 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s96 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1589 to 1593**: the fourth `prod`'s arguments. -/
theorem seg4 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S4 V D r M g lv)
    (k : ∀ r M g lv, S5 V (D + prodP) r M g lv → At V 3190 r M) : At V 3178 r M := by
  have h2 : r .x2 = V.sp := by obtain ⟨_, _, _, _, _, _, hB, -⟩ := hC; exact hB.hsp
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  unfold At
  rv_introT h2
  rv_symTH hp stop [3189]
  exact tail4 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x26 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s97 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1595 to 1609**: the move's and `add_scaled`'s arguments. -/
theorem segM (hO : Ok V L need) {D P : Nat} (hP : D + asP 0 1 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S5 V D r M g lv)
    (k : ∀ r M g lv, V.on CD0 (D + asP 0 1) 1 r M g lv → At V 3294 r M) : At V 3190 r M := by
  have hB : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv := by
    obtain ⟨_, _, _, _, _, _, _, hB, -⟩ := hC; exact ⟨_, hB⟩
  obtain ⟨B, hB⟩ := hB
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [3221]
  exact tailM hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_mem) (by t19_mem) (by t19_mem) (by t19_mem) (by t19_mem)
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x18 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 ..,
      Tactic.rf_get_x23 ..⟩ (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s98 (Tactic.rf_get_x1 ..)) rfl k

end T19

open T19 in
theorem gT19 : GT19 := by
  intro V L need hO D hS hk r M g lv hC
  have eD : D + colP + prodP + prodP + prodP + prodP + asP 0 1 = D + cT19 := by unfold cT19; omega
  refine seg0 hO (by unfold cT19; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by unfold cT19; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT19; omega) hS h fun r M g lv h => ?_
  refine seg3 hO (by unfold cT19; omega) hS h fun r M g lv h => ?_
  refine seg4 hO (by unfold cT19; omega) hS h fun r M g lv h => ?_
  refine segM hO (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT19
