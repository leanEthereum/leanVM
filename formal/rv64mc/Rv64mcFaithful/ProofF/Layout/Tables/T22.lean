/-
  Rv64mcFaithful.ProofF.Layout.Tables.T22

  **T22 of `tables`** (`GT22`, labels 1864 to 1936): `store[0]`'s header read into `s11`, `s4`, `s6`; `store[1]`'s
  three summands built (`col` into `sp + 0x460`, two `prod`s into `sp + 0x478` and `0x490`); the first moved to
  `sp + 0x550`, added to the empty `Form` at `sp + 0x538` (`addScaled_call`), and dropped, from `CD0` at `k = 5` to
  `CD1`.

  ## Main definitions

  * `T22.Runs`: a drop's three executor runs, for the one-term `Form` at `sp + 0x550`
  * `T22.P22`: the registers the drop keeps; `T22.RK`: the registers the calls keep
  * `T22.S1` to `T22.S3`: the states after each call

  ## Main results

  * `T22.formRegH_of`, `T22.formRegH_keep`: a `Form`'s header read into registers, and kept by its blocks' words
  * `T22.drop`, `T22.step`, `T22.mvStep`: `T19`'s drop, step and move for the sum at `sp + 0x538` and the summand at
    `sp + 0x550`
  * `gT22`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T19

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T22

open T19 (SD DJ TK TK.keep TK.regs)
open T27 (one_termG)

/-! ## A `Form`'s header in registers -/

/-- **A `Form`'s header read into registers**: `FormRegH` of the three words at `a`. -/
theorem formRegH_of {M : MachineState} {a c p l : Word} {f : Form} {bs : List Hole} (h : FormAtH M a f bs)
    (h0 : M.getMem a = c) (h8 : M.getMem (a + 8#64) = p) (h16 : M.getMem (a + 16#64) = l) :
    FormRegH M c p l f bs := by
  obtain ⟨cc, p', buf, ebs, hc, hp, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len,
    BitVec.add_zero] at hc hp hl hel hov hbuf
  obtain rfl : p' = p := hp.symm.trans h8
  exact ⟨cc, buf, ebs, h0.symm.trans hc, h16.symm.trans hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩

/-- **`FormRegH` is kept** by the words of its blocks. -/
theorem formRegH_keep {M M' : MachineState} {c p l : Word} {f : Form} {bs : List Hole} (h : FormRegH M c p l f bs)
    (hk : ∀ b ∈ bs, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) : FormRegH M' c p l f bs := by
  unfold FormRegH at h ⊢
  simp only [GenF.Layouts.VecUsizeE.byteSize] at h ⊢
  obtain ⟨cc, buf, ebs, hc, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  refine ⟨cc, buf, ebs, hc, hl, hle, hlt, hov, hbuf, hlen, fun k hk1 hk2 => termAtH_congr (hel k hk1 hk2) ?_ ?_ ?_,
    rfl⟩
  · rw [toNat_add_ofNat (by omega)]; omega
  · intro y hy1 hy2
    rw [toNat_add_ofNat (by omega)] at hy1 hy2
    rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · refine hk b (List.mem_append_left _ (List.mem_singleton_self _)) y ?_
      have := le_alignSize' (40 * cc)
      simp only [Hole.Mem, Hole.stop, hba, hbs]; omega
  · intro y hy
    obtain ⟨b, hb, hm⟩ := inBlocks_flatten hk2 hy
    exact hk b (List.mem_append_right _ hb) y hm

/-- `formRegH_keep` with the registers renamed. -/
theorem formRegH_keepR {M M' : MachineState} {c p l c' p' l' : Word} {f : Form} {bs : List Hole}
    (h : FormRegH M c p l f bs) (hk : ∀ b ∈ bs, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a)
    (e1 : c' = c) (e2 : p' = p) (e3 : l' = l) : FormRegH M' c' p' l' f bs := by
  subst e1 e2 e3; exact formRegH_keep h hk

/-! ## The drop of the summand at `sp + 0x550` -/

/-- **The drop of the one-term `Form` at `sp + 0x550` as three executor runs** (`T19.Runs` at that slot). -/
structure Runs (V : Ent) (Pa Pb : (Reg → Word) → Prop) (rp re : Reg) (a b c e : Nat) : Prop where
  d0 : ∀ {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word},
    ptr.toNat + 48 < 2 ^ 64 → Ms.getMem (sl V.sp 0x558) = ptr → Ms.getMem (sl V.sp 0x560) = 1#64 →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}, SD V D Ms Pa B r M g lv →
    (∀ r M g lv, DJ V D Ms Pb B rp re ptr r M g lv → At V b r M) → At V a r M
  d1 : ∀ {D : Nat} {Ms : MachineState} {P Q mb : List Hole} {ptr tp : Word} {tc : Nat},
    0x20000000 ≤ ptr.toNat → ptr.toNat + 16 ≤ 0x78000000 → ptr.toNat % 8 = 0 → tp.toNat + 8 * tc < 2 ^ 64 →
    BufH tp (8 * tc) mb → ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (P ++ mb ++ Q) rp re ptr r M g lv → M.getMem ptr = BitVec.ofNat 64 tc →
    M.getMem (ptr + 8#64) = tp → (∀ r M g lv, DJ V D Ms Pb (P ++ Q) rp re ptr r M g lv → At V c r M) → At V b r M
  d2 : ∀ {D : Nat} {Ms : MachineState} {X bn : List Hole} {ptr : Word} {cap : Nat},
    1 ≤ cap → ptr.toNat + 40 * cap < 2 ^ 64 → Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) rp re ptr r M g lv →
    (∀ r M g lv, SD V D Ms Pb (X ++ bn) r M g lv → At V e r M) → At V c r M

variable {V : Ent} {L : Link} {need : Nat}

/-- **A drop of the one-term `Form` at `sp + 0x550`** (`T19.drop` at that slot). -/
theorem drop (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {D : Nat} {X Y bs : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ bs ++ Y) r M g lv) (hA : Alc r)
    (hP : Pa r) {f : Form} {t : List Nat × LeanVM.Parameters.E} (hF : FormAtH M (sl V.sp 0x550) f bs)
    (ht : f.terms = [t]) (k : ∀ r' M' g' lv', SD V D M Pb (X ++ Y) r' M' g' lv' → At V e r' M') : At V a r M := by
  obtain ⟨cap, ptr, tc, tp, mb, hc0, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ := one_termG hF ht
  rw [sl_add8] at hp8
  rw [show sl V.sp 0x550 + 16#64 = sl V.sp 0x560 from addN _ _ _] at hl1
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

/-- **The summand at `sp + 0x550` added into the sum at `sp + 0x538`, then dropped** (`T19.step` at those slots). -/
theorem step (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : acc.terms.length = lf) (hg : s.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {X es bA : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ es ++ bA) r M g lv)
    (hA : Alc r) (hFa : FormAtH M (sl V.sp 0x538) acc bA) (hFs : FormAtH M (sl V.sp 0x550) s es)
    (h10 : r .x10 = sl V.sp 0x538) (h11 : r .x11 = sl V.sp 0x550) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) (hpc : pc + 1 = a) (hPa : ∀ r', AbiRegs V.sp r r' → Pa r')
    (k : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (X ++ bufs) r' M' g' lv' →
      Alc r' → Pb r' → FormAtH M' (sl V.sp 0x538) (addRust acc s) bufs → KpO V X 0x538 24 M M' → At V e r' M') :
    At V pc r M := by
  subst hpc
  refine addScaled_call hO hlf hg hd hP hS (Bo := X ++ es) hB hi hc (o := 0x538) (o2 := 0x550) (by decide)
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

/-- The frame slots the move stores into: the empty sum's header and the summand's. -/
abbrev osM : List Nat := [0x538, 0x540, 0x548, 0x550, 0x558, 0x560]

/-- **What the move keeps**: the frame outside `[0x538, 0x568)` and the words of the blocks in use. -/
theorem mvK (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) : KpO V lv 0x538 0x30 M M1 := by
  have hfr := hO.fr
  refine ⟨fun o ho hw => sw_out hO hf ho fun h => by
    simp only [osM, List.mem_cons, List.not_mem_nil, or_false] at h; omega, fun c hc a ha => hf a fun hs => ?_⟩
  have := sw_within (lo := 0x538) (hi := 0x568) (a := 0) (n := 0) hO (os := osM) (by decide) a hs
  have := blk_heap hO hA hc
  simp only [Hole.Mem, Hole.stop] at ha
  omega

/-- **The summand at `sp + o` moved to `sp + 0x550`** by the stores of its three header words. -/
theorem mv (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) {o : Nat} {s : Form} {es : List Hole} (hF : FormAtH M (sl V.sp o) s es)
    (hes : ∀ b ∈ es, b ∈ lv) (h0 : M1.getMem (sl V.sp 0x550) = M.getMem (sl V.sp o))
    (h8 : M1.getMem (sl V.sp 0x558) = M.getMem (sl V.sp (o + 8)))
    (h16 : M1.getMem (sl V.sp 0x560) = M.getMem (sl V.sp (o + 16))) : FormAtH M1 (sl V.sp 0x550) s es :=
  formAtH_move hF h0 (by rw [sl_add8, sl_add8]; exact h8)
    (by rw [show sl V.sp 0x550 + 16#64 = sl V.sp 0x560 from addN _ _ _, show sl V.sp o + 16#64 = sl V.sp (o + 16)
      from addN _ _ _]; exact h16) fun y ⟨b, hb, hm⟩ => (mvK hO hA hf).2 b (hes b hb) y hm

/-- **A summand moved to `sp + 0x550`, added into the sum at `sp + 0x538`, then dropped** (`T19.mvStep` at those
slots). -/
theorem mvStep (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : acc.terms.length = lf) (hg : s.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {X es bA : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ es ++ bA) r M g lv) {o : Nat}
    (hFs : FormAtH M (sl V.sp o) s es)
    {r1 : Reg → Word} {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (hFa : FormAtH M1 (sl V.sp 0x538) acc bA) (h0 : M1.getMem (sl V.sp 0x550) = M.getMem (sl V.sp o))
    (h8 : M1.getMem (sl V.sp 0x558) = M.getMem (sl V.sp (o + 8)))
    (h16 : M1.getMem (sl V.sp 0x560) = M.getMem (sl V.sp (o + 16))) (h2 : r1 .x2 = V.sp) (hA : Alc r1)
    (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = sl V.sp 0x550) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = a)
    (hPa : ∀ r', AbiRegs V.sp r1 r' → Pa r')
    (k : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (X ++ bufs) r' M' g' lv' →
      Alc r' → Pb r' → FormAtH M' (sl V.sp 0x538) (addRust acc s) bufs → KpO V X 0x538 0x30 M M' →
      At V e r' M') : At V pc r1 M1 := by
  have hfr := hO.fr
  have hin : ∀ b ∈ X ++ es ++ bA, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hK := mvK hO hB.heap.1 hf
  have hB1 := base_keepW hO hB hf (fun x hx => by
    have := sw_within (lo := 0x538) (hi := 0x568) (a := 0) (n := 0) hO (os := osM) (by decide) x hx; omega) hcd h2
  refine step hO hR hlf hg hd hP hS hB1 hA hFa
    (mv hO hB.heap.1 hf hFs (fun b hb => hin b (List.mem_append_left _ (List.mem_append_right _ hb))) h0 h8 h16)
    h10 h11 h12 h13 hi hc hpc hPa fun r' M' g' lv' bufs hB' hA' hP' hF' hK' => k r' M' g' lv' bufs hB' hA' hP' hF'
    ⟨fun o' ho' hw => (hK'.1 o' ho' (by omega)).trans (hK.1 o' ho' hw),
      fun c' hc' x hx => (hK'.2 c' hc' x hx).trans
        (hK.2 c' (hin c' (List.mem_append_left _ (List.mem_append_left _ hc'))) x hx)⟩

/-! ## The drop's runs -/

/-- The registers the drop keeps: the tables' and `store[0]`'s header as in `R`, `s8`, `s9`. -/
def P22 (V : Ent) (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x24 = sl V.sp 0x478 ∧ r .x25 = sl V.sp 0x490 ∧ r .x27 = R .x27 ∧
    r .x20 = R .x20 ∧ r .x22 = R .x22

set_option rv_sym.heap true in
/-- **Labels 1901 to 1911**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0 (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h558 : Ms.getMem (sl V.sp 0x558) = ptr)
    (h560 : Ms.getMem (sl V.sp 0x560) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P22 V R) B r M g lv)
    (k : ∀ r M g lv, DJ V D Ms (P22 V R) B .x26 .x23 ptr r M g lv → At V 3824 r M) : At V 3802 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m558 : M.getMem (V.sp + 1368#64) = ptr := (hK.1 _ (by decide)).trans h558
  have m560 : M.getMem (V.sp + 1376#64) = 1#64 := (hK.1 _ (by decide)).trans h560
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3824, 3848]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m560.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, m558, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m558, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m558, m560, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1912 to 1923**: the term's monomial freed where its capacity is not zero. -/
theorem d1 (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P22 V R) (P ++ mb ++ Q) .x26 .x23 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJ V D Ms (P22 V R) (P ++ Q) .x26 .x23 ptr r M g lv → At V 3820 r M) : At V 3824 r M := by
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
  rv_symTH hp stop [3820] with [hL, hnD] using [hFree]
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
/-- **Labels 1910 to 1936**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2 (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h550 : Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJ V D Ms (P22 V R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x26 .x23 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P22 V R) (X ++ bn) r M g lv → At V 3874 r M) : At V 3820 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h18, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1360#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h550
  have he : (r .x18 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h18, hre]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3824, 3874] with [hL, hnD] using [hFree]
  · exact absurd ((ofNat_eq (by omega) (by decide)).1 (m0.symm.trans hc)) (by omega)
  · exact hB.static
  all_goals
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (M.getMem (V.sp + 1360#64) <<< 5 + M.getMem (V.sp + 1360#64) <<< 3).toNat = 40 * cap := by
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

theorem runs (hO : Ok V L need) (R : Reg → Word) : Runs V (P22 V R) (P22 V R) .x26 .x23 3802 3824 3820 3874 :=
  ⟨d0 hO, d1 hO, d2 hO⟩

/-! ## The states after the calls -/

/-- The registers the calls and the move keep: the allocator's, the tables', `store[0]`'s header. -/
def RK (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x19 = r .x19 ∧ r' .x21 = r .x21 ∧ r' .x27 = r .x27 ∧ r' .x20 = r .x20 ∧
    r' .x22 = r .x22

/-- **After `col`** (label 1872): `store[0]` in `s11`, `s4`, `s6`; `store[1]`'s first summand at `sp + 0x460`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 ec, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b0 ++ ec) r M g lv ∧ TK V r M bK bT ∧
    r .x24 = sl V.sp 0x478 ∧ FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧
    FormAtH M (sl V.sp 0x460) (dS1.getD 0 {}) ec

/-- **After the first `prod`** (label 1878): the second summand at `sp + 0x478`. -/
def S2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 ec e1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b0 ++ ec ++ e1) r M g lv ∧
    TK V r M bK bT ∧ r .x24 = sl V.sp 0x478 ∧ FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧
    FormAtH M (sl V.sp 0x460) (dS1.getD 0 {}) ec ∧ FormAtH M (sl V.sp 0x478) (dS1.getD 1 {}) e1

/-- **After the second `prod`** (label 1885): the third summand at `sp + 0x490` (`s9`). -/
def S3 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 ec e1 e2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b0 ++ ec ++ e1 ++ e2) r M g lv ∧
    TK V r M bK bT ∧ r .x24 = sl V.sp 0x478 ∧ r .x25 = sl V.sp 0x490 ∧
    FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧ FormAtH M (sl V.sp 0x460) (dS1.getD 0 {}) ec ∧
    FormAtH M (sl V.sp 0x478) (dS1.getD 1 {}) e1 ∧ FormAtH M (sl V.sp 0x490) (dS1.getD 2 {}) e2

/-! ## The tails, from each call -/

/-- **Label 1871**: `col(V3[1], 0)` into `sp + 0x460`, `store[0]`'s header read before it, to `S1`. -/
theorem tail0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD0 D 5 r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (r8 : r1 .x8 = r .x8) (r9 : r1 .x9 = r .x9) (r19 : r1 .x19 = r .x19)
    (r21 : r1 .x21 = r .x21) (q24 : r1 .x24 = sl V.sp 0x478) (h27 : r1 .x27 = M.getMem (sl V.sp 0x460))
    (h20 : r1 .x20 = M.getMem (sl V.sp 0x468)) (h22 : r1 .x22 = M.getMem (sl V.sp 0x470))
    (h10 : r1 .x10 = sl V.sp 0x460) (h11 : r1 .x11 = 9#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨-, bK, bT, bA, ebs, hB, hAlc, -, -, -, hKe, hF3, hFa, hlen, -⟩ := hC
  obtain rfl : ebs = [] := List.length_eq_zero_iff.1 hlen
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bA) r M g lv := base_perm hB (by simp)
  have hT : TK V r M bK bT := ⟨hAlc, hKe, hF3⟩
  have hR0 : FormRegH M (r1 .x27) (r1 .x20) (r1 .x22) (formSumRust dS0) bA :=
    formRegH_of hFa h27.symm (by rw [sl_add8]; exact h20.symm)
      (by rw [show sl V.sp 0x460 + 16#64 = sl V.sp 0x470 from addN _ _ _]; exact h22.symm)
  have hin : ∀ b ∈ bK ++ bT ++ bA, b ∈ lv := fun b hb => hB'.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine col_call hO hP hS { hB' with hsp := h2 } hi hc (o := 0x460) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB2 hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, a22, -, a24, -, -, a27⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, bA, bc, hB2,
    (hT.regs r8 r9 r19 r21).abi hK (by decide) (fun b hb => hin b (List.mem_append_left _ hb)) habi,
    a24.trans q24, formRegH_keepR hR0 (fun b hb => hK.2 b (hin b (List.mem_append_right _ hb))) a27 a20 a22, ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 1877**: `prod(F_PC, V3[1], 0)` into `sp + 0x478`, to `S2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (q24 : r1 .x24 = sl V.sp 0x478) (h10 : r1 .x10 = sl V.sp 0x478) (h11 : r1 .x11 = 5#64)
    (h12 : r1 .x12 = 9#64) (h13 : r1 .x13 = 0#64) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx)
    (hpc : pc + 1 = pc') (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b0, ec, hB, hT, -, hR0, hFc⟩ := hC
  obtain ⟨r8, r9, r19, r21, r27, r20, r22⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ b0 ++ ec, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x478) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, a22, -, a24, -, -, a27⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b0, ec, bc, hB',
    (hT.regs r8 r9 r19 r21).abi hK (by decide)
      (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) habi,
    a24.trans q24,
    formRegH_keepR hR0 (fun b hb => hK.2 b (hin b (by simp only [List.mem_append] at hb ⊢; tauto))) (a27.trans r27)
      (a20.trans r20) (a22.trans r22),
    hK.form (by decide) (by decide) hFc (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **Label 1884**: `prod(F_FP, V3[1], 0)` into `sp + 0x490`, to `S3`. -/
theorem tail2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RK r r1) (q24 : r1 .x24 = sl V.sp 0x478) (q25 : r1 .x25 = sl V.sp 0x490)
    (h10 : r1 .x10 = sl V.sp 0x490) (h11 : r1 .x11 = 6#64) (h12 : r1 .x12 = 9#64) (h13 : r1 .x13 = 0#64)
    {pc pc' : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.prod.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, S3 V (D + prodP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, b0, ec, e1, hB, hT, -, hR0, hFc, hF1⟩ := hC
  obtain ⟨r8, r9, r19, r21, r27, r20, r22⟩ := hr
  have hin : ∀ b ∈ bK ++ bT ++ b0 ++ ec ++ e1, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hm : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ bK ++ bT ++ b0 ++ ec ++ e1) → ∀ b ∈ B, b ∈ lv :=
    fun h b hb => hin b (h b hb)
  refine prod_call hO hP hS { hB with hsp := h2 } hi hc (o := 0x490) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => ?_
  obtain ⟨-, -, -, -, -, a20, -, a22, -, a24, a25, -, a27⟩ := id habi
  refine k r' M' g' lv' ⟨bK, bT, b0, ec, e1, bc, hB',
    (hT.regs r8 r9 r19 r21).abi hK (by decide) (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto) habi,
    a24.trans q24, a25.trans q25,
    formRegH_keepR hR0 (fun b hb => hK.2 b (hm (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto) b hb))
      (a27.trans r27) (a20.trans r20) (a22.trans r22),
    hK.form (by decide) (by decide) hFc (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto),
    hK.form (by decide) (by decide) hF1 (hm fun b hb => by simp only [List.mem_append] at hb ⊢; tauto), ?_⟩
  rw [h11, h12, h13] at hF'
  exact hF'

/-- **Labels 1885 to 1936**: the first summand moved from `sp + 0x460` to `sp + 0x550`, the empty sum at
`sp + 0x538`, added, then dropped, to `CD1`. -/
theorem tailM (hO : Ok V L need) {D P : Nat} (hP : D + asP 0 1 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv) {r1 : Reg → Word} {M1 : MachineState}
    (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code) (z0 : M1.getMem (sl V.sp 0x538) = 0#64)
    (z16 : M1.getMem (sl V.sp 0x548) = 0#64) (h0 : M1.getMem (sl V.sp 0x550) = M.getMem (sl V.sp 0x460))
    (h8 : M1.getMem (sl V.sp 0x558) = M.getMem (sl V.sp 0x468))
    (h16 : M1.getMem (sl V.sp 0x560) = M.getMem (sl V.sp 0x470)) (h2 : r1 .x2 = V.sp) (hr : RK r r1)
    (q24 : r1 .x24 = sl V.sp 0x478) (q25 : r1 .x25 = sl V.sp 0x490)
    (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = sl V.sp 0x550) (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64)
    {pc : Nat} {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx) (hpc : pc + 1 = 3802)
    (k : ∀ r M g lv, V.on CD1 (D + asP 0 1) r M g lv → At V 3874 r M) : At V pc r1 M1 := by
  obtain ⟨bK, bT, b0, ec, e1, e2, hB, hT, -, -, hR0, hFc, hF1, hF2⟩ := hC
  obtain ⟨r8, r9, r19, r21, r27, r20, r22⟩ := hr
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b0 ++ e1 ++ e2) ++ ec ++ []) r M g lv :=
    base_perm hB (by t19_perm)
  have hA1 : Alc r1 := ⟨r9.trans hT.1.1, r8.trans hT.1.2⟩
  refine mvStep hO (runs hO r1) (acc := ⟨[]⟩) (s := dS1.getD 0 {}) (t := ([9], gpowRust (BitVec.ofNat 64 0)))
    rfl rfl rfl hP hS hB' hFc hf hcd
    (FormAtH.nil z0 (by rw [show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]; exact z16)) h0 h8 h16 h2
    hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, a20, a21, a22, -, a24, a25, -, a27⟩ := h
    exact ⟨a19, a21, a24.trans q24, a25.trans q25, a27, a20, a22⟩
  obtain ⟨p19, p21, p24, p25, p27, p20, p22⟩ := hP2
  have hX : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ bK ++ bT ++ b0 ++ e1 ++ e2) →
      ∀ b ∈ B, b ∈ bK ++ bT ++ b0 ++ e1 ++ e2 := fun h => h
  obtain ⟨-, hKe, hF3⟩ := hT.keep hK2 (by decide) (hX fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (p19.trans r19) (p21.trans r21)
  exact k r' M' g' lv' ⟨bK, bT, b0, bufs, e1, e2, base_perm hB2 (by t19_perm), hA2, p24, p25, hKe, hF3,
    formRegH_keepR hR0 (fun b hb => hK2.2 b (by simp only [List.mem_append]; tauto)) (p27.trans r27) (p20.trans r20)
      (p22.trans r22), hF',
    hK2.form (by decide) (by decide) hF1 fun b hb => by simp only [List.mem_append]; tauto,
    hK2.form (by decide) (by decide) hF2 fun b hb => by simp only [List.mem_append]; tauto⟩

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 1864 to 1870**: `store[0]`'s header read, `col`'s arguments. -/
theorem seg0 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD0 D 5 r M g lv)
    (k : ∀ r M g lv, S1 V (D + colP) r M g lv → At V 3744 r M) : At V 3728 r M := by
  obtain ⟨B, hB, h24⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 := by
    obtain ⟨-, _, _, _, _, hB, -, h24, -⟩ := hC; exact ⟨_, hB, h24⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have hR := And.intro h2 h24'
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3743]
  exact tail0 hO hP hS hC (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
    (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x27 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (by body_at) (callee_site hL.col hL.s113 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1872 to 1876**: the first `prod`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D r M g lv)
    (k : ∀ r M g lv, S2 V (D + prodP) r M g lv → At V 3756 r M) : At V 3744 r M := by
  obtain ⟨B, hB, h24⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 := by
    obtain ⟨_, _, _, _, hB, -, h24, -⟩ := hC; exact ⟨_, hB, h24⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have hR := And.intro h2 h24'
  unfold At
  rv_introT hR
  rv_symTH hp stop [3755]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩ (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s114 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1878 to 1883**: the second `prod`'s arguments. -/
theorem seg2 (hO : Ok V L need) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D r M g lv)
    (k : ∀ r M g lv, S3 V (D + prodP) r M g lv → At V 3770 r M) : At V 3756 r M := by
  obtain ⟨B, hB, h24⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 := by
    obtain ⟨_, _, _, _, _, hB, -, h24, -⟩ := hC; exact ⟨_, hB, h24⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have hR := And.intro h2 h24'
  unfold At
  rv_introT hR
  rv_symTH hp stop [3769]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩ (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.prod hL.s115 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1885 to 1899**: the move's and `add_scaled`'s arguments. -/
theorem segM (hO : Ok V L need) {D P : Nat} (hP : D + asP 0 1 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S3 V D r M g lv)
    (k : ∀ r M g lv, V.on CD1 (D + asP 0 1) r M g lv → At V 3874 r M) : At V 3770 r M := by
  obtain ⟨B, hB, h24, h25⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 ∧
      r .x25 = sl V.sp 0x490 := by
    obtain ⟨_, _, _, _, _, _, hB, -, h24, h25, -⟩ := hC; exact ⟨_, hB, h24, h25⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have h25' : r .x25 = V.sp + 1168#64 := h25
  have hR := And.intro h2 (And.intro h24' h25')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3801]
  exact tailM hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_mem) (by t19_mem) (by t19_mem) (by t19_mem) (by t19_mem)
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩ (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s116 (Tactic.rf_get_x1 ..)) rfl k

end T22

open T22 in
theorem gT22 : GT22 := by
  intro V L need hO D hS hk r M g lv hC
  have eD : D + colP + prodP + prodP + asP 0 1 = D + cT22 := by unfold cT22; omega
  refine seg0 hO (by unfold cT22; omega) hS hC fun r M g lv h => ?_
  refine seg1 hO (by unfold cT22; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by unfold cT22; omega) hS h fun r M g lv h => ?_
  refine segM hO (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT22
