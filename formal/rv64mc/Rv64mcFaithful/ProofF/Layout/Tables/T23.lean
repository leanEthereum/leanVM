/-
  Rv64mcFaithful.ProofF.Layout.Tables.T23

  **T23 of `tables`** (`GT23`, labels 1937 to 2075): `store[1]`'s second and third summands, each moved to
  `sp + 0x550`, added into the sum at `sp + 0x538` (`addScaled_call`) and dropped; `store` written at `sp + 0x4c0`
  (`store[0]` from its header in registers, `store[1]` from `sp + 0x538`), `Flushes::default()` at `sp + 0x538`;
  `DEREF`'s `state_step`, inlined: `col(PC, 1)` into `sp + 0x580` and `col(FP, 0)` into `sp + 0xf0` (`col_call`), then
  `state_derived` on the default `Flushes` (`stateDerived_call`), from `CD1` to `CD2` at `sp + 0x538` with `dF0`.

  ## Main definitions

  * `T23.DJC`, `T23.Runs`: `T22`'s drop states and runs for the one-term `Form` at `sp + 0x550`, the terms' cursor a
    register of the site (the second drop's cursor is `s8`, not `s2`)
  * `T23.P23a`, `T23.P23b`: the registers the drops keep
  * `T23.Q1`, `T23.Q2`: the states after each drop; `T23.W1`, `T23.W2`: after each `col`

  ## Main results

  * in `T23`: `drop`, `step`, `mvA`, `mvStep` (`T22`'s over `DJC`), `formAtH_of_regH`, `storeAt_keep`, `RS`, `sK`,
    the runs `d0A` to `d2B`, `tailA`, `tailB`, `tailC`, `tail1`, `tail2`, `segA`, `segB`, `segC`, `seg1`, `seg2`
  * `gT23`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T22
import Rv64mcFaithful.ProofF.Layout.Tables.CallSD
import Rv64mcFaithful.ProofF.Layout.Tables.T26

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

namespace T23

open T19 (SD TK TK.keep TK.regs TK.abi)
open T22 (formRegH_of formRegH_keep formRegH_keepR mvK mv osM)
open T27 (one_termG)

/-! ## The drop of the summand at `sp + 0x550`, the cursor a register of the site -/

/-- **A drop's terms' loop**: the terms' buffer `ptr` in `rp`, the cursor `rc` at its one term plus 8, the end in
`re`. -/
def DJC (V : Ent) (D : Nat) (Ms : MachineState) (Pr : (Reg → Word) → Prop) (B : List Hole) (rp rc re : Reg)
    (ptr : Word) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  SD V D Ms Pr B r M g lv ∧ r rp = ptr ∧ (r rc).toNat = ptr.toNat + 8 ∧ (r re).toNat = ptr.toNat + 48

/-- **The drop of the one-term `Form` at `sp + 0x550` as three executor runs** (`T22.Runs` over `DJC`). -/
structure Runs (V : Ent) (Pa Pb : (Reg → Word) → Prop) (rp rc re : Reg) (a b c e : Nat) : Prop where
  d0 : ∀ {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word},
    ptr.toNat + 48 < 2 ^ 64 → Ms.getMem (sl V.sp 0x558) = ptr → Ms.getMem (sl V.sp 0x560) = 1#64 →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}, SD V D Ms Pa B r M g lv →
    (∀ r M g lv, DJC V D Ms Pb B rp rc re ptr r M g lv → At V b r M) → At V a r M
  d1 : ∀ {D : Nat} {Ms : MachineState} {P Q mb : List Hole} {ptr tp : Word} {tc : Nat},
    0x20000000 ≤ ptr.toNat → ptr.toNat + 16 ≤ 0x78000000 → ptr.toNat % 8 = 0 → tp.toNat + 8 * tc < 2 ^ 64 →
    BufH tp (8 * tc) mb → ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJC V D Ms Pb (P ++ mb ++ Q) rp rc re ptr r M g lv → M.getMem ptr = BitVec.ofNat 64 tc →
    M.getMem (ptr + 8#64) = tp → (∀ r M g lv, DJC V D Ms Pb (P ++ Q) rp rc re ptr r M g lv → At V c r M) →
    At V b r M
  d2 : ∀ {D : Nat} {Ms : MachineState} {X bn : List Hole} {ptr : Word} {cap : Nat},
    1 ≤ cap → ptr.toNat + 40 * cap < 2 ^ 64 → Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJC V D Ms Pb (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) rp rc re ptr r M g lv →
    (∀ r M g lv, SD V D Ms Pb (X ++ bn) r M g lv → At V e r M) → At V c r M

variable {V : Ent} {L : Link} {need : Nat}

/-- **A drop of the one-term `Form` at `sp + 0x550`** (`T22.drop` over `DJC`). -/
theorem drop (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp rc re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp rc re a b c e) {D : Nat} {X Y bs : List Hole} {r : Reg → Word} {M : MachineState}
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

/-- **The summand at `sp + 0x550` added into the sum at `sp + 0x538`, then dropped** (`T22.step` over `DJC`). -/
theorem step (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp rc re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp rc re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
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

/-- **The sum at `sp + 0x538` stored back** with its own three header words. -/
theorem mvA (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osM) M M1) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp 0x538) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) (h0 : M1.getMem (sl V.sp 0x538) = M.getMem (sl V.sp 0x538))
    (h8 : M1.getMem (sl V.sp 0x540) = M.getMem (sl V.sp 0x540))
    (h16 : M1.getMem (sl V.sp 0x548) = M.getMem (sl V.sp 0x548)) : FormAtH M1 (sl V.sp 0x538) f bs :=
  formAtH_move hF h0 (by rw [sl_add8]; exact h8)
    (by rw [show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]; exact h16)
    fun y ⟨b, hb, hm⟩ => (mvK hO hA hf).2 b (hbs b hb) y hm

/-- **A summand moved to `sp + 0x550`, added into the sum at `sp + 0x538`, then dropped** (`T22.mvStep` over
`DJC`). -/
theorem mvStep (hO : Ok V L need) {Pa Pb : (Reg → Word) → Prop} {rp rc re : Reg} {a b c e : Nat}
    (hR : Runs V Pa Pb rp rc re a b c e) {acc s : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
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

/-! ## The drops' runs -/

/-- The registers the first drop keeps: the tables' and `store[0]`'s header as in `R`, `s9` (the third summand's
slot). -/
def P23a (V : Ent) (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x25 = sl V.sp 0x490 ∧ r .x27 = R .x27 ∧ r .x20 = R .x20 ∧
    r .x22 = R .x22

/-- The registers the second drop keeps: the tables' and `store[0]`'s header as in `R`. -/
def P23b (R r : Reg → Word) : Prop :=
  r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x27 = R .x27 ∧ r .x20 = R .x20 ∧ r .x22 = R .x22

set_option rv_sym.heap true in
/-- **Labels 1955 to 1965**: the summand's length (one) and buffer read, the terms' loop entered. -/
theorem d0A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h558 : Ms.getMem (sl V.sp 0x558) = ptr)
    (h560 : Ms.getMem (sl V.sp 0x560) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P23a V R) B r M g lv)
    (k : ∀ r M g lv, DJC V D Ms (P23a V R) B .x24 .x18 .x23 ptr r M g lv → At V 3932 r M) : At V 3910 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m558 : M.getMem (V.sp + 1368#64) = ptr := (hK.1 _ (by decide)).trans h558
  have m560 : M.getMem (V.sp + 1376#64) = 1#64 := (hK.1 _ (by decide)).trans h560
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3932, 3956]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m560.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, m558, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m558, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m558, m560, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 1966 to 1977**: the term's monomial freed where its capacity is not zero. -/
theorem d1A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJC V D Ms (P23a V R) (P ++ mb ++ Q) .x24 .x18 .x23 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJC V D Ms (P23a V R) (P ++ Q) .x24 .x18 .x23 ptr r M g lv → At V 3928 r M) :
    At V 3932 r M := by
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
  rv_symTH hp stop [3928] with [hL, hnD] using [hFree]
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
/-- **Labels 1964 to 1990**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2A (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h550 : Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJC V D Ms (P23a V R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x24 .x18 .x23 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P23a V R) (X ++ bn) r M g lv → At V 3982 r M) : At V 3928 r M := by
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
  rv_symTH hp stop [3932, 3982] with [hL, hnD] using [hFree]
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

theorem runsA (hO : Ok V L need) (R : Reg → Word) :
    Runs V (P23a V R) (P23a V R) .x24 .x18 .x23 3910 3932 3928 3982 :=
  ⟨d0A hO, d1A hO, d2A hO⟩

set_option rv_sym.heap true in
/-- **Labels 2009 to 2019**: the summand's length (one) and buffer read, the terms' loop entered (the buffer in
`s2`, the cursor in `s8`). -/
theorem d0B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word}
    (hpw : ptr.toNat + 48 < 2 ^ 64) (h558 : Ms.getMem (sl V.sp 0x558) = ptr)
    (h560 : Ms.getMem (sl V.sp 0x560) = 1#64) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SD V D Ms (P23b R) B r M g lv)
    (k : ∀ r M g lv, DJC V D Ms (P23b R) B .x18 .x24 .x23 ptr r M g lv → At V 4040 r M) : At V 4018 r M := by
  obtain ⟨hB, ⟨h9, h8⟩, hP, hK⟩ := hS
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have m558 : M.getMem (V.sp + 1368#64) = ptr := (hK.1 _ (by decide)).trans h558
  have m560 : M.getMem (V.sp + 1376#64) = 1#64 := (hK.1 _ (by decide)).trans h560
  have hR := And.intro h2 (And.intro h9 h8)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4040, 4064]
  all_goals try exact sl_win hO (by decide)
  · exact absurd (m560.symm.trans hc) (by decide)
  · refine k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, m558, ?_, ?_⟩
    · simp only [Tactic.rf]; rw [m558, toNat_add_ofNat (by omega)]
    · simp only [Tactic.rf]
      rw [m558, m560, show (1#64 <<< 5 + 1#64 <<< 3 : Word) = 40#64 from by decide, BitVec.add_assoc,
        show (8#64 + 40#64 : Word) = BitVec.ofNat 64 48 from rfl, toNat_add_ofNat (by omega)]

set_option rv_sym.heap true in
/-- **Labels 2020 to 2031**: the term's monomial freed where its capacity is not zero. -/
theorem d1B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {P Q mb : List Hole}
    {ptr tp : Word} {tc : Nat} (hp1 : 0x20000000 ≤ ptr.toNat) (hp2 : ptr.toNat + 16 ≤ 0x78000000)
    (hp3 : ptr.toNat % 8 = 0) (htw : tp.toNat + 8 * tc < 2 ^ 64) (hmb : BufH tp (8 * tc) mb)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJC V D Ms (P23b R) (P ++ mb ++ Q) .x18 .x24 .x23 ptr r M g lv)
    (h0 : M.getMem ptr = BitVec.ofNat 64 tc) (h8 : M.getMem (ptr + 8#64) = tp)
    (k : ∀ r M g lv, DJC V D Ms (P23b R) (P ++ Q) .x18 .x24 .x23 ptr r M g lv → At V 4036 r M) :
    At V 4040 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h24, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have he0 : r .x24 + 0xfffffffffffffff8#64 = ptr := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, h24]; simp only [BitVec.toNat_ofNat]; omega)
  have he8 : r .x24 = ptr + 8#64 := BitVec.eq_of_toNat_eq (by rw [h24, toNat_add_ofNat (by omega)])
  have m0 : M.getMem (r .x24 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 tc := by rw [he0, h0]
  have m8 : M.getMem (r .x24) = tp := by rw [he8, h8]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4036] with [hL, hnD] using [hFree]
  · obtain rfl : tc = 0 := by
      have := congrArg BitVec.toNat (m0.symm.trans hc); rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [hmb.zero, List.append_nil] at hB
    exact k _ _ _ _ ⟨⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK⟩, hrp, h24, hre⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [m0, e])
    have hbb := buf_blk (sz := 8) hmb (by decide) htc0
    subst hbb
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (8 * tc)
    have hsh : (M.getMem (r .x24 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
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
    exact k _ _ _ _ ⟨⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, hP, hK2⟩, hrp, h24, hre⟩

set_option rv_sym.heap true in
/-- **Labels 2018 to 2044**: the loop's exit, the terms' buffer freed (its capacity is not zero). -/
theorem d2B (hO : Ok V L need) {R : Reg → Word} {D : Nat} {Ms : MachineState} {X bn : List Hole}
    {ptr : Word} {cap : Nat} (hc1 : 1 ≤ cap) (hcw : ptr.toNat + 40 * cap < 2 ^ 64)
    (h550 : Ms.getMem (sl V.sp 0x550) = BitVec.ofNat 64 cap)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : DJC V D Ms (P23b R) (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) .x18 .x24 .x23 ptr r M g lv)
    (k : ∀ r M g lv, SD V D Ms (P23b R) (X ++ bn) r M g lv → At V 4090 r M) : At V 4036 r M := by
  obtain ⟨⟨hB, ⟨h9, h8'⟩, hP, hK⟩, hrp, h24, hre⟩ := hS
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have m0 : M.getMem (V.sp + 1360#64) = BitVec.ofNat 64 cap := (hK.1 _ (by decide)).trans h550
  have he : (r .x24 + 40#64).toNat = (r .x23).toNat := by rw [toNat_add_ofNat (by omega), h24, hre]
  have hR := And.intro h2 (And.intro h9 h8')
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4040, 4090] with [hL, hnD] using [hFree]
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

theorem runsB (hO : Ok V L need) (R : Reg → Word) :
    Runs V (P23b R) (P23b R) .x18 .x24 .x23 4018 4040 4036 4090 :=
  ⟨d0B hO, d1B hO, d2B hO⟩

/-! ## `store` and `Flushes::default()`'s stores -/

/-- **A `Form` whose header words are at `a`**, from `FormRegH` of those words (the converse of `formRegH_of`). -/
theorem formAtH_of_regH {M : MachineState} {a c p l : Word} {f : Form} {bs : List Hole}
    (h : FormRegH M c p l f bs) (h0 : M.getMem a = c) (h8 : M.getMem (a + 8#64) = p)
    (h16 : M.getMem (a + 16#64) = l) : FormAtH M a f bs := by
  obtain ⟨cc, buf, ebs, hc, hl, hle, hlt, hov, hbuf, hlen, hel, rfl⟩ := h
  refine ⟨cc, p, buf, ebs, ?_, ?_, ?_, hle, hlt, hov, hbuf, hlen, hel, rfl⟩
  · simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, BitVec.add_zero]; exact h0.trans hc
  · simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.ptr, BitVec.add_zero]; exact h8
  · simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, BitVec.add_zero]; exact h16.trans hl

/-- The registers the calls and runs after the drops keep: the allocator's, the tables', `store`'s headers. -/
def RS (r r' : Reg → Word) : Prop :=
  r' .x8 = r .x8 ∧ r' .x9 = r .x9 ∧ r' .x18 = r .x18 ∧ r' .x19 = r .x19 ∧ r' .x20 = r .x20 ∧
    r' .x21 = r .x21 ∧ r' .x22 = r .x22 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26 ∧ r' .x27 = r .x27

theorem RS.abi {sp : Word} {r r' : Reg → Word} (h : AbiRegs sp r r') : RS r r' := by
  obtain ⟨-, a8, a9, a18, a19, a20, a21, a22, -, -, a25, a26, a27⟩ := h
  exact ⟨a8, a9, a18, a19, a20, a21, a22, a25, a26, a27⟩

theorem RS.trans {r r1 r2 : Reg → Word} (h1 : RS r r1) (h2 : RS r1 r2) : RS r r2 := by
  obtain ⟨a8, a9, a18, a19, a20, a21, a22, a25, a26, a27⟩ := h1
  obtain ⟨b8, b9, b18, b19, b20, b21, b22, b25, b26, b27⟩ := h2
  exact ⟨b8.trans a8, b9.trans a9, b18.trans a18, b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22,
    b25.trans a25, b26.trans a26, b27.trans a27⟩

/-- **`StoreAt` kept** by a call or a run that keeps the frame outside `[o, o + n)` and `store`'s blocks. -/
theorem storeAt_keep {lk : List Hole} {o n : Nat} {M M' : MachineState} {r r' : Reg → Word} {bs : List Hole}
    (h : StoreAt V.sp r M bs) (hK : KpO V lk o n M M') (hw : 0x4f0 ≤ o ∨ o + n ≤ 0x4c0)
    (hbs : ∀ b ∈ bs, b ∈ lk) (hr : RS r r') : StoreAt V.sp r' M' bs := by
  obtain ⟨b0, b1, hF0, hF1, rfl, e27, e20, e22, e25, e18, e26⟩ := h
  obtain ⟨-, -, r18, -, r20, -, r22, r25, r26, r27⟩ := hr
  have k : ∀ o', 0x4c0 ≤ o' → o' < 0x4f0 → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h2 => hK.1 o' (by omega) (by omega)
  refine ⟨b0, b1, hK.form (by decide) (by omega) hF0 fun b hb => hbs b (List.mem_append_left _ hb),
    hK.form (by decide) (by omega) hF1 fun b hb => hbs b (List.mem_append_right _ hb), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r27, e27, k _ (by decide) (by decide)]
  · rw [r20, e20, k _ (by decide) (by decide)]
  · rw [r22, e22, k _ (by decide) (by decide)]
  · rw [r25, e25, k _ (by decide) (by decide)]
  · rw [r18, e18, k _ (by decide) (by decide)]
  · rw [r26, e26, k _ (by decide) (by decide)]

/-- The frame slots of `store`'s and `Flushes::default()`'s stores. -/
abbrev osS : List Nat := [0x4c0, 0x4c8, 0x4d0, 0x4d8, 0x4e0, 0x4e8, 0x538, 0x540, 0x548, 0x550, 0x558, 0x560]

/-- **What those stores keep**: the frame outside `[0x4c0, 0x568)` and the words of the blocks in use. -/
theorem sK (hO : Ok V L need) {M M1 : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt V.env.alloc M g lv)
    (hf : FrameW (SW V osS) M M1) : KpO V lv 0x4c0 0xa8 M M1 := by
  have hfr := hO.fr
  refine ⟨fun o ho hw => sw_out hO hf ho fun h => by
    simp only [osS, List.mem_cons, List.not_mem_nil, or_false] at h; omega, fun c hc a ha => hf a fun hs => ?_⟩
  have := sw_within (lo := 0x4c0) (hi := 0x568) (a := 0) (n := 0) hO (os := osS) (by decide) a hs
  have := blk_heap hO hA hc
  simp only [Hole.Mem, Hole.stop] at ha
  omega

/-! ## The states after each drop and each call -/

/-- **After the first drop** (label 1991): the sum of two summands at `sp + 0x538`, the third at `sp + 0x490`. -/
def Q1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 bA e2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b0 ++ bA ++ e2) r M g lv ∧
    TK V r M bK bT ∧ r .x25 = sl V.sp 0x490 ∧ FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧
    FormAtH M (sl V.sp 0x538) (formSumRust (dS1.take 2)) bA ∧ FormAtH M (sl V.sp 0x490) (dS1.getD 2 {}) e2

/-- **After the second drop** (label 2045): `store[1]` at `sp + 0x538`. -/
def Q2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT b0 bA, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ b0 ++ bA) r M g lv ∧ TK V r M bK bT ∧
    FormRegH M (r .x27) (r .x20) (r .x22) (formSumRust dS0) b0 ∧ FormAtH M (sl V.sp 0x538) (formSumRust dS1) bA

/-- **After `col(PC, 1)`** (label 2066): `store` at `sp + 0x4c0`, `Flushes::default()` at `sp + 0x538`. -/
def W1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS n1, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ n1) r M g lv ∧ TK V r M bK bT ∧
    StoreAt V.sp r M bS ∧ FlushesAtH M (sl V.sp 0x538) {} [] ∧ FormAtH M (sl V.sp 0x580) (colRust 0 1) n1

/-- **After `col(FP, 0)`** (label 2071). -/
def W2 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bK bT bS n1 n2, Base V.env V.sp V.R0 V.m0 V.live V.τ D (bK ++ bT ++ bS ++ n1 ++ n2) r M g lv ∧
    TK V r M bK bT ∧ StoreAt V.sp r M bS ∧ FlushesAtH M (sl V.sp 0x538) {} [] ∧
    FormAtH M (sl V.sp 0x580) (colRust 0 1) n1 ∧ FormAtH M (sl V.sp 0xf0) (colRust 1 0) n2

/-! ## The tails, from each call -/

/-- **Labels 1937 to 1990**: the second summand moved from `sp + 0x478`, added, then dropped, to `Q1`. -/
theorem tailA (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD1 D r M g lv) {r1 : Reg → Word}
    {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (a0 : M1.getMem (sl V.sp 0x538) = M.getMem (sl V.sp 0x538))
    (a8 : M1.getMem (sl V.sp 0x540) = M.getMem (sl V.sp 0x540))
    (a16 : M1.getMem (sl V.sp 0x548) = M.getMem (sl V.sp 0x548))
    (h0 : M1.getMem (sl V.sp 0x550) = M.getMem (sl V.sp 0x478))
    (h8 : M1.getMem (sl V.sp 0x558) = M.getMem (sl V.sp 0x480))
    (h16 : M1.getMem (sl V.sp 0x560) = M.getMem (sl V.sp 0x488)) (h2 : r1 .x2 = V.sp) (hr : T22.RK r r1)
    (r25 : r1 .x25 = r .x25) (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = sl V.sp 0x550)
    (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx)
    (hpc : pc + 1 = 3910) (k : ∀ r M g lv, Q1 V (D + asP 1 2) r M g lv → At V 3982 r M) : At V pc r1 M1 := by
  obtain ⟨bK, bT, b0, bA, e1, e2, hB, hAlc, -, h25, hKe, hF3, hR0, hFa, hF1, hF2⟩ := hC
  obtain ⟨r8, r9, r19, r21, r27, r20, r22⟩ := hr
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b0 ++ e2) ++ e1 ++ bA) r M g lv :=
    base_perm hB (by t19_perm)
  have hT : TK V r M bK bT := ⟨hAlc, hKe, hF3⟩
  have hA1 : Alc r1 := ⟨r9.trans hAlc.1, r8.trans hAlc.2⟩
  refine mvStep hO (runsA hO r1) (t := ([5, 9], gpowRust (BitVec.ofNat 64 0))) (by decide +kernel) rfl rfl hP hS
    hB' hF1 hf hcd (mvA hO hB.heap.1 hf hFa (fun b hb => hB.heap.2.1.symm.subset (by simp [hb])) a0 a8 a16)
    h0 h8 h16 h2 hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, a20, a21, a22, -, -, a25, -, a27⟩ := h
    exact ⟨a19, a21, a25.trans (r25.trans h25), a27, a20, a22⟩
  obtain ⟨p19, p21, p25, p27, p20, p22⟩ := hP2
  obtain ⟨-, hKe', hF3'⟩ := hT.keep hK2 (by decide) (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (p19.trans r19) (p21.trans r21)
  exact k r' M' g' lv' ⟨bK, bT, b0, bufs, e2, base_perm hB2 (by t19_perm), ⟨hA2, hKe', hF3'⟩, p25,
    formRegH_keepR hR0 (fun b hb => hK2.2 b (by simp only [List.mem_append]; tauto)) (p27.trans r27)
      (p20.trans r20) (p22.trans r22), hF',
    hK2.form (by decide) (by decide) hF2 fun b hb => by simp only [List.mem_append]; tauto⟩

/-- **Labels 1991 to 2044**: the third summand moved from `sp + 0x490`, added, then dropped, to `Q2`. -/
theorem tailB (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 2 ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv) {r1 : Reg → Word}
    {M1 : MachineState} (hf : FrameW (SW V osM) M M1) (hcd : M1.code = M.code)
    (a0 : M1.getMem (sl V.sp 0x538) = M.getMem (sl V.sp 0x538))
    (a8 : M1.getMem (sl V.sp 0x540) = M.getMem (sl V.sp 0x540))
    (a16 : M1.getMem (sl V.sp 0x548) = M.getMem (sl V.sp 0x548))
    (h0 : M1.getMem (sl V.sp 0x550) = M.getMem (sl V.sp 0x490))
    (h8 : M1.getMem (sl V.sp 0x558) = M.getMem (sl V.sp 0x498))
    (h16 : M1.getMem (sl V.sp 0x560) = M.getMem (sl V.sp 0x4a0)) (h2 : r1 .x2 = V.sp) (hr : T22.RK r r1)
    (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = sl V.sp 0x550)
    (h12 : r1 .x12 = 1#64) (h13 : r1 .x13 = 0#64) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.addScaled.idx)
    (hpc : pc + 1 = 4018) (k : ∀ r M g lv, Q2 V (D + asP 2 2) r M g lv → At V 4090 r M) : At V pc r1 M1 := by
  obtain ⟨bK, bT, b0, bA, e2, hB, hT, -, hR0, hFa, hF2⟩ := hC
  obtain ⟨r8, r9, r19, r21, r27, r20, r22⟩ := hr
  have hB' : Base V.env V.sp V.R0 V.m0 V.live V.τ D ((bK ++ bT ++ b0) ++ e2 ++ bA) r M g lv :=
    base_perm hB (by t19_perm)
  have hA1 : Alc r1 := ⟨r9.trans hT.1.1, r8.trans hT.1.2⟩
  refine mvStep hO (runsB hO r1) (t := ([6, 9], gpowRust (BitVec.ofNat 64 0))) (by decide +kernel) rfl rfl hP hS
    hB' hF2 hf hcd (mvA hO hB.heap.1 hf hFa (fun b hb => hB.heap.2.1.symm.subset (by simp [hb])) a0 a8 a16)
    h0 h8 h16 h2 hA1 h10 h11 h12 h13 hi hc hpc (fun r' h => ?_) fun r' M' g' lv' bufs hB2 hA2 hP2 hF' hK2 => ?_
  · obtain ⟨-, -, -, -, a19, a20, a21, a22, -, -, -, -, a27⟩ := h
    exact ⟨a19, a21, a27, a20, a22⟩
  obtain ⟨p19, p21, p27, p20, p22⟩ := hP2
  obtain ⟨-, hKe', hF3'⟩ := hT.keep hK2 (by decide) (fun b hb => by simp only [List.mem_append] at hb ⊢; tauto)
    hA2 (p19.trans r19) (p21.trans r21)
  exact k r' M' g' lv' ⟨bK, bT, b0, bufs, hB2, ⟨hA2, hKe', hF3'⟩,
    formRegH_keepR hR0 (fun b hb => hK2.2 b (by simp only [List.mem_append]; tauto)) (p27.trans r27)
      (p20.trans r20) (p22.trans r22), hF'⟩

/-- **Labels 2045 to 2065**: `store` written at `sp + 0x4c0`, `Flushes::default()` at `sp + 0x538`, then
`col(PC, 1)` into `sp + 0x580`, to `W1`. -/
theorem tailC (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q2 V D r M g lv) {r1 : Reg → Word}
    {M1 : MachineState} (hf : FrameW (SW V osS) M M1) (hcd : M1.code = M.code) (h2 : r1 .x2 = V.sp)
    (r8 : r1 .x8 = r .x8) (r9 : r1 .x9 = r .x9) (r19 : r1 .x19 = r .x19) (r21 : r1 .x21 = r .x21)
    (r27 : r1 .x27 = r .x27) (r20 : r1 .x20 = r .x20) (r22 : r1 .x22 = r .x22)
    (q25 : r1 .x25 = M.getMem (sl V.sp 0x538)) (q18 : r1 .x18 = M.getMem (sl V.sp 0x540))
    (q26 : r1 .x26 = M.getMem (sl V.sp 0x548)) (s0 : M1.getMem (sl V.sp 0x4c0) = r .x27)
    (s8 : M1.getMem (sl V.sp 0x4c8) = r .x20) (s16 : M1.getMem (sl V.sp 0x4d0) = r .x22)
    (t0 : M1.getMem (sl V.sp 0x4d8) = M.getMem (sl V.sp 0x538))
    (t8 : M1.getMem (sl V.sp 0x4e0) = M.getMem (sl V.sp 0x540))
    (t16 : M1.getMem (sl V.sp 0x4e8) = M.getMem (sl V.sp 0x548)) (hFl : FlushesAtH M1 (sl V.sp 0x538) {} [])
    (h10 : r1 .x10 = sl V.sp 0x580) (h11 : r1 .x11 = 0#64) (h12 : r1 .x12 = 1#64) {pc pc' : Nat} {rv : Word}
    {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W1 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M1 := by
  subst hpc
  obtain ⟨bK, bT, b0, bA, hB, hT, hR0, hFa⟩ := hC
  have hfr := hO.fr
  have hin : ∀ b ∈ bK ++ bT ++ b0 ++ bA, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hK := sK hO hB.heap.1 hf
  have hB1 := base_keepW hO hB hf (fun x hx => by
    have := sw_within (lo := 0x4c0) (hi := 0x568) (a := 0) (n := 0) hO (os := osS) (by decide) x hx; omega) hcd h2
  rw [List.append_assoc (bK ++ bT)] at hB1
  have hT1 : TK V r1 M1 bK bT := hT.keep hK (by decide)
    (fun b hb => hin b (List.mem_append_left _ (List.mem_append_left _ hb))) ⟨r9.trans hT.1.1, r8.trans hT.1.2⟩ r19
    r21
  have hS0 : FormAtH M1 (sl V.sp 0x4c0) (formSumRust dS0) b0 :=
    formAtH_of_regH
      (formRegH_keep hR0 fun b hb => hK.2 b (hin b (List.mem_append_left _ (List.mem_append_right _ hb)))) s0
      (by rw [sl_add8]; exact s8) (by rw [show sl V.sp 0x4c0 + 16#64 = sl V.sp 0x4d0 from addN _ _ _]; exact s16)
  have hS1 : FormAtH M1 (sl V.sp 0x4d8) (formSumRust dS1) bA :=
    formAtH_move hFa t0 (by rw [sl_add8, sl_add8]; exact t8)
      (by rw [show sl V.sp 0x4d8 + 16#64 = sl V.sp 0x4e8 from addN _ _ _,
        show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]; exact t16)
      fun y ⟨b, hb, hm⟩ => hK.2 b (hin b (List.mem_append_right _ hb)) y hm
  have hSt : StoreAt V.sp r1 M1 (b0 ++ bA) :=
    ⟨b0, bA, hS0, hS1, rfl, r27.trans s0.symm, r20.trans s8.symm, r22.trans s16.symm, q25.trans t0.symm,
      q18.trans t8.symm, q26.trans t16.symm⟩
  have hin1 : ∀ b ∈ bK ++ bT ++ (b0 ++ bA), b ∈ lv := fun b hb =>
    hin b (by simpa only [List.append_assoc] using hb)
  refine col_call hO hP hS hB1 hi hc (o := 0x580) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB2 hF' habi hK2 => k r' M' g' lv' ⟨bK, bT, b0 ++ bA, bc, hB2,
      hT1.abi hK2 (by decide) (fun b hb => hin1 b (List.mem_append_left _ hb)) habi,
      storeAt_keep hSt hK2 (by decide) (fun b hb => hin1 b (List.mem_append_right _ hb)) (RS.abi habi),
      hK2.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 2070**: `col(FP, 0)` into `sp + 0xf0`, to `W2`. -/
theorem tail1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P) {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W1 V D r M g lv) {r1 : Reg → Word} (h2 : r1 .x2 = V.sp)
    (hr : RS r r1) (h10 : r1 .x10 = sl V.sp 0xf0) (h11 : r1 .x11 = 1#64) (h12 : r1 .x12 = 0#64) {pc pc' : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r1 tgt = some L.col.idx) (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, W2 V (D + colP) r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, n1, hB, hT, hSt, hFl, hN⟩ := hC
  have hin : ∀ b ∈ bK ++ bT ++ bS ++ n1, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hT1 := hT.regs hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1
  refine col_call hO hP hS { hB with hsp := h2 } hi hc (o := 0xf0) (by decide) (by decide) (by decide) h10
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bK, bT, bS, n1, bc, hB',
      hT1.abi hK (by decide) (fun b hb => hin b (by simp only [List.mem_append] at hb ⊢; tauto)) habi,
      storeAt_keep hSt hK (by decide) (fun b hb => hin b (by simp only [List.mem_append]; tauto))
        (hr.trans (RS.abi habi)),
      hK.flushes (by decide) (by decide) hFl (fun b hb => absurd hb List.not_mem_nil),
      hK.form (by decide) (by decide) hN (fun b hb => hin b (List.mem_append_right _ hb)), ?_⟩
  rw [h11, h12] at hF'
  exact hF'

/-- **Label 2075**: `state_derived(&mut sp[0x538], sp[0x580], sp[0xf0])` on `Flushes::default()`, to `CD2`. -/
theorem tail2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W2 V D r M g lv) {r1 : Reg → Word}
    (h2 : r1 .x2 = V.sp) (hr : RS r r1) (h10 : r1 .x10 = sl V.sp 0x538) (h11 : r1 .x11 = sl V.sp 0x580)
    (h12 : r1 .x12 = sl V.sp 0xf0) {pc pc' : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r1 tgt = some L.stateDerived.idx)
    (hpc : pc + 1 = pc')
    (k : ∀ r M g lv, V.on CD2 (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) 0x538 dF0
      r M g lv → At V pc' r M) : At V pc r1 M := by
  subst hpc
  obtain ⟨bK, bT, bS, n1, n2, hB, hT, hSt, hFl, hN, hFp⟩ := hC
  have hT1 := hT.regs hr.1 hr.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1
  refine stateDerived_call hO hP hS { hB with hsp := h2 } (Bo := bK ++ bT ++ bS) (bF := [])
    (List.Perm.of_eq (by simp)) hi hc (o := 0x538) (o1 := 0x580) (o2 := 0xf0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) h10 h11 h12 hFl hN hFp
    fun r' M' g' lv' bs hB' hF' habi hK => ?_
  obtain ⟨hA', hKe', hF3'⟩ := hT1.abi hK (by decide) (fun b hb => List.mem_append_left _ hb) habi
  exact k r' M' g' lv' ⟨bK, bT, bS, bs, hB', hA', hKe', hF3',
    storeAt_keep hSt hK (by decide) (fun b hb => List.mem_append_right _ hb) (hr.trans (RS.abi habi)), hF'⟩

/-! ## The segments, up to each call -/

set_option rv_sym.heap true in
/-- **Labels 1937 to 1953**: the second summand's move and `add_scaled`'s arguments. -/
theorem segA (hO : Ok V L need) {D P : Nat} (hP : D + asP 1 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : V.on CD1 D r M g lv)
    (k : ∀ r M g lv, Q1 V (D + asP 1 2) r M g lv → At V 3982 r M) : At V 3874 r M := by
  obtain ⟨B, hB, h24⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x24 = sl V.sp 0x478 := by
    obtain ⟨_, _, _, _, _, _, hB, -, h24, -⟩ := hC; exact ⟨_, hB, h24⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h24' : r .x24 = V.sp + 1144#64 := h24
  have hR := And.intro h2 h24'
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3909]
  exact tailA hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA)
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩ (Tactic.rf_get_x25 ..)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s119 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 1991 to 2007**: the third summand's move and `add_scaled`'s arguments. -/
theorem segB (hO : Ok V L need) {D P : Nat} (hP : D + asP 2 2 ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q1 V D r M g lv)
    (k : ∀ r M g lv, Q2 V (D + asP 2 2) r M g lv → At V 4090 r M) : At V 3982 r M := by
  obtain ⟨B, hB, h25⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ r .x25 = sl V.sp 0x490 := by
    obtain ⟨_, _, _, _, _, hB, -, h25, -⟩ := hC; exact ⟨_, hB, h25⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have h25' : r .x25 = V.sp + 1168#64 := h25
  have hR := And.intro h2 h25'
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4017]
  exact tailB hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem])
    (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA)
    (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x8 .., Tactic.rf_get_x9 .., Tactic.rf_get_x19 .., Tactic.rf_get_x21 .., Tactic.rf_get_x27 ..,
      Tactic.rf_get_x20 .., Tactic.rf_get_x22 ..⟩
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) (by body_at)
    (callee_site hL.addScaled hL.s122 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2045 to 2064**: `store`'s and `Flushes::default()`'s stores, `col(PC, 1)`'s arguments. -/
theorem segC (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : Q2 V D r M g lv)
    (k : ∀ r M g lv, W1 V (D + colP) r M g lv → At V 4132 r M) : At V 4090 r M := by
  obtain ⟨B, hB⟩ : ∃ B, Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv := by
    obtain ⟨_, _, _, _, hB, -⟩ := hC; exact ⟨_, hB⟩
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by have := hO.fr; omega)
  unfold At
  rv_introT h2
  rv_symTH hp stop [4131]
  exact tailC hO hP hS hC (by fw_tac) (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x27 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x26 ..) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA)
    (flushes_default (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA) (by t19_memA))
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s125 (Tactic.rf_get_x1 ..)) rfl k

/-- `RS` from a run's register facts. -/
theorem RS.run {r r1 : Reg → Word} (h8 : r1 .x8 = r .x8) (h9 : r1 .x9 = r .x9) (h18 : r1 .x18 = r .x18)
    (h19 : r1 .x19 = r .x19) (h20 : r1 .x20 = r .x20) (h21 : r1 .x21 = r .x21) (h22 : r1 .x22 = r .x22)
    (h25 : r1 .x25 = r .x25) (h26 : r1 .x26 = r .x26) (h27 : r1 .x27 = r .x27) : RS r r1 :=
  ⟨h8, h9, h18, h19, h20, h21, h22, h25, h26, h27⟩

set_option rv_sym.heap true in
/-- **Labels 2066 to 2069**: `col(FP, 0)`'s arguments. -/
theorem seg1 (hO : Ok V L need) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W1 V D r M g lv)
    (k : ∀ r M g lv, W2 V (D + colP) r M g lv → At V 4142 r M) : At V 4132 r M := by
  obtain ⟨_, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4141]
  exact tail1 hO hP hS hC (Tactic.rf_get_x2 ..)
    (RS.run (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.col hL.s126 (Tactic.rf_get_x1 ..)) rfl k

set_option rv_sym.heap true in
/-- **Labels 2071 to 2074**: `state_derived`'s arguments. -/
theorem seg2 (hO : OkP V L need) {D P : Nat}
    (hP : D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length ≤ P) (hS : Stops V P)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : W2 V D r M g lv)
    (k : ∀ r M g lv, V.on CD2 (D + stateDerivedP ({} : Flushes).push.length ({} : Flushes).pull.length) 0x538 dF0
      r M g lv → At V 4152 r M) : At V 4142 r M := by
  obtain ⟨_, _, _, _, _, hB, -⟩ := id hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  unfold At
  rv_introT h2
  rv_symTH hp stop [4151]
  exact tail2 hO hP hS hC (Tactic.rf_get_x2 ..)
    (RS.run (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) (by body_at)
    (callee_site hL.stateDerived hL.s127 (Tactic.rf_get_x1 ..)) rfl k

end T23

open T23 in
theorem gT23 : GT23 cT23 := by
  intro V L need hO D hS hk r M g lv hC
  have hO' := hO.toOk
  have eD : D + asP 1 2 + asP 2 2 + colP + colP + stateDerivedP ({} : Flushes).push.length
      ({} : Flushes).pull.length = D + cT23 := by unfold cT23; omega
  refine segA hO' (by unfold cT23; omega) hS hC fun r M g lv h => ?_
  refine segB hO' (by unfold cT23; omega) hS h fun r M g lv h => ?_
  refine segC hO' (by unfold cT23; omega) hS h fun r M g lv h => ?_
  refine seg1 hO' (by unfold cT23; omega) hS h fun r M g lv h => ?_
  refine seg2 hO (by omega) hS h fun r M g lv h => ?_
  rw [eD] at h
  exact hk r M g lv h

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT23
