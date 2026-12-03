/-
  Rv64mcFaithful.ProofF.Layout.Tables.T26a

  **T26's drops** (labels 2200 to 2265 of `tables`): `store: [Form; 2]` dropped, each `Form` by its terms' loop
  (each monomial's buffer freed where its capacity is not zero) and then its terms' buffer, the headers read from the
  registers `StoreAt` names, to label 2266 with the blocks left and the words kept (`Kp`).

  ## Main definitions

  * `J0`, `N0`, `X0`: the first terms' loop's head, back-edge and exit
  * `Y0`: the first `Form` dropped
  * `J1`, `N1`, `X1`: the second terms' loop's head, back-edge and exit
  * `Z0`: both dropped (label 2266)

  ## Main results

  * `loopP`: a terms' loop by its two steps, over any head, back-edge and exit predicates
  * `drops`: from `CD2`'s facts at label 2200 to `Z0` at label 2266
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T9b
import Rv64mcFaithful.ProofF.Layout.SpecExtend.Site

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A terms' loop** from its head with `m` terms left, by the term's and the back-edge's steps (`loop_gen` over
any predicates). -/
theorem loopP {n hd bk ex : Nat} {J N : Nat → (Reg → Word) → MachineState → LHeap → List Hole → Prop}
    {X : (Reg → Word) → MachineState → LHeap → List Hole → Prop}
    (hlt : ∀ j r M g lv, J j r M g lv → j < n)
    (hterm : ∀ j r M g lv, J j r M g lv → (∀ r M g lv, N j r M g lv → At V bk r M) → At V hd r M)
    (hnext : ∀ j r M g lv, N j r M g lv → (∀ r M g lv, J (j + 1) r M g lv → At V hd r M) →
      (∀ r M g lv, X r M g lv → At V ex r M) → At V bk r M)
    (kX : ∀ r M g lv, X r M g lv → At V ex r M) :
    ∀ m j r M g lv, j + m = n → J j r M g lv → At V hd r M
  | 0, j, r, M, g, lv, hm, hJ => absurd (hlt j r M g lv hJ) (by omega)
  | m + 1, j, r, M, g, lv, hm, hJ => hterm j r M g lv hJ fun r M g lv hN =>
    hnext j r M g lv hN (fun r M g lv hJ' => loopP hlt hterm hnext kX m (j + 1) r M g lv (by omega) hJ') kX

/-- **The terms' facts a step reads** (`term_rd` with the cursor any word `c`). -/
theorem term_rdC (hO : Ok V L need) {D : Nat} {Ms : MachineState} {P rest : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} (hcap0 : 0 < cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ B ++ buf ++ rest) r M g lv)
    (hK : Kp V lv Ms M) {j : Nat} (hj : j < cap) {c : Word} (hc : c.toNat = ptr.toNat + 40 * j + 8) :
    c + 0xfffffffffffffff8#64 = ptr + BitVec.ofNat 64 (40 * j) ∧ c = ptr + BitVec.ofNat 64 (40 * j + 8) ∧
      0x20000000 ≤ ptr.toNat ∧ ptr.toNat + 40 * cap ≤ 0x78000000 ∧ ptr.toNat % 8 = 0 ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j)) ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) := by
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
  · omega
  have hbl : bb ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨b1, b2, -, b4⟩ := blk_bd hO hB.heap.1 hbl
  have hal := le_alignSize' (40 * cap)
  obtain ⟨ba, bsz⟩ := bb
  simp only at hba hbs hbl b1 b2 b4
  subst hba hbs
  have t0 : (ptr + BitVec.ofNat 64 (40 * j)).toNat = ptr.toNat + 40 * j := toNat_add_ofNat (by omega)
  have t8 : (ptr + BitVec.ofNat 64 (40 * j + 8)).toNat = ptr.toNat + 40 * j + 8 := toNat_add_ofNat (by omega)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq (by rw [t8, hc]), by omega, by omega, by omega,
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega),
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  rw [t0, BitVec.toNat_add, hc]; simp only [BitVec.toNat_ofNat]; omega

/-! ## The first `Form` -/

/-- **The first terms' loop's head** (label 2209): `j` of the `n` terms done, the cursor `s6` at term `j` plus 8,
the end in `s7`; the registers the rest reads as in `R`; the blocks left: `P`, the later terms' monomials', the
terms' buffer, `rest`. -/
def J0 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ (ebs.drop j).flatten ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x27 = R .x27 ∧ r .x20 = ptr ∧ r .x25 = R .x25 ∧ r .x18 = R .x18 ∧
    r .x26 = R .x26 ∧ (r .x22).toNat = ptr.toNat + 40 * j + 8 ∧ (r .x23).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧
    Kp V lv Ms M

/-- **After term `j`** (the back-edge, label 2207): its monomial freed. -/
def N0 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ (ebs.drop (j + 1)).flatten ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x27 = R .x27 ∧ r .x20 = ptr ∧ r .x25 = R .x25 ∧ r .x18 = R .x18 ∧
    r .x26 = R .x26 ∧ (r .x22).toNat = ptr.toNat + 40 * j + 8 ∧ (r .x23).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧
    Kp V lv Ms M

/-- **The first terms' loop's exit** (label 2221): every monomial freed. -/
def X0 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x27 = R .x27 ∧ r .x20 = ptr ∧ r .x25 = R .x25 ∧ r .x18 = R .x18 ∧
    r .x26 = R .x26 ∧ Kp V lv Ms M

set_option rv_sym.heap true in
/-- **Labels 2200 to 2206**: the first terms' loop entered, or skipped. -/
theorem ent0 (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {cap n : Nat} {buf : List Hole} {ebs : List (List Hole)} (hn : n ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) (hlen : ebs.length = n)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ (buf ++ ebs.flatten) ++ rest) r M g lv) (hK : Kp V lv Ms M)
    (hA : Alc r) (h19 : r .x19 = R .x19) (h21 : r .x21 = R .x21) (h27 : r .x27 = R .x27) (h20 : r .x20 = ptr)
    (h25 : r .x25 = R .x25) (h18 : r .x18 = R .x18) (h26 : r .x26 = R .x26) (h22 : r .x22 = BitVec.ofNat 64 n)
    (kJ : ∀ r M g lv, J0 V D Ms R P rest ptr buf ebs n 0 r M g lv → At V 4418 r M)
    (kX : ∀ r M g lv, X0 V D Ms R P rest ptr buf r M g lv → At V 4442 r M) : At V 4400 r M := by
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4418, 4442]
  · obtain rfl : n = 0 := (ofNat_eq (by omega) (by decide)).1 (h22.symm.trans hc)
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact kX _ _ _ _ ⟨{ base_perm hB (by simp) with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h27, h20, h25, h18, h26,
      hK⟩
  · have hn0 : n ≠ 0 := fun e => hc (by rw [h22, e])
    have hal := le_alignSize' (40 * cap)
    have hbb := buf_blk hbuf (by decide) (by omega : cap ≠ 0)
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hbb]; simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hB.heap.1 hbl
    simp only at b2
    have t20 : (r .x20 + 8#64).toNat = ptr.toNat + 8 := by
      rw [h20, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine kJ _ _ _ _ ⟨{ base_perm hB ?_ with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h27, h20, h25, h18, h26,
      t20, ?_, by omega, hK⟩
    · simpa only [List.drop_zero, List.append_assoc] using
        ((List.perm_append_comm (l₁ := buf) (l₂ := ebs.flatten)).append_right rest).append_left P
    · show (r .x20 + 8#64 + (r .x22 <<< 5 + r .x22 <<< 3)).toNat = _
      rw [BitVec.toNat_add, t20, SpecExtend.sh53' (by rw [h22, BitVec.toNat_ofNat]; omega), h22, BitVec.toNat_ofNat]
      omega

set_option rv_sym.heap true in
/-- **Labels 2209 to 2220**: term `j`'s monomial freed where its capacity is not zero. -/
theorem tA (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : J0 V D Ms R P rest ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, N0 V D Ms R P rest ptr buf ebs ts.length j r M g lv → At V 4414 r M) : At V 4418 r M := by
  obtain ⟨hB, hA, h19, h21, h27, h20, h25, h18, h26, hc22, hc23, hj, hK⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rdC hO (by omega) hw hbuf hB hK (by omega) hc22
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4418, 4442] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hB
    exact kN _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h27, h20, h25, h18, h26, hc22, hc23, hj, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [he0, h0c, e])
    obtain ⟨-, bt, hbt, hbta, hbts⟩ := (htb.resolve_left fun h => htc0 (by
      have := h.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega))
    obtain ⟨ba, bsz⟩ := bt
    simp only at hbta hbts
    subst hbta hbts
    rw [hbt] at hsplit
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hsplit]; simp)
    have h11 : (M.getMem (r .x22)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by rw [hsplit]; simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [hsplit, show P ++ ([(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ (ebs.drop (j + 1)).flatten) ++ buf ++
      rest = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: ((ebs.drop (j + 1)).flatten ++ buf ++ rest) by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    exact kN _ _ _ _ ⟨{ base_perm hB3 (by simp only [List.append_assoc]; rfl) with hsp := rfl }, ⟨rfl, rfl⟩,
      h19, h21, h27, h20, h25, h18, h26, hc22, hc23, hj, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 2207 and 2208**: the first terms' loop's back-edge. -/
theorem nA (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hlen : ebs.length = n) (_hw : ptr.toNat + 40 * n < 2 ^ 64)
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : N0 V D Ms R P rest ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, J0 V D Ms R P rest ptr buf ebs n (j + 1) r M g lv → At V 4418 r M)
    (kX : ∀ r M g lv, X0 V D Ms R P rest ptr buf r M g lv → At V 4442 r M) : At V 4414 r M := by
  obtain ⟨hB, hA, h19, h21, h27, h20, h25, h18, h26, hc22, hc23, hj, hK⟩ := hN
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have he : (r .x22 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, hc22]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4418, 4442]
  · have e := congrArg BitVec.toNat hc
    rw [he, hc23] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.append_nil] at hB
    exact kX _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h27, h20, h25, h18, h26, hK⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, hc23, e]))
    exact kJ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h27, h20, h25, h18, h26, he, hc23, by omega, hK⟩

/-- **The first `Form` dropped** (label 2233). -/
def Y0 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (r : Reg → Word)
    (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ rest) r M g lv ∧ Alc r ∧ r .x19 = R .x19 ∧ r .x21 = R .x21 ∧
    r .x25 = R .x25 ∧ r .x18 = R .x18 ∧ r .x26 = R .x26 ∧ Kp V lv Ms M

set_option rv_sym.heap true in
/-- **Labels 2221 to 2232**: the first terms' buffer freed where its capacity is not zero. -/
theorem fA (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} (hc0 : R .x27 = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : X0 V D Ms R P rest ptr buf r M g lv)
    (kY : ∀ r M g lv, Y0 V D Ms R P rest r M g lv → At V 4466 r M) : At V 4442 r M := by
  obtain ⟨hB, hA, h19, h21, h27, h20, h25, h18, h26, hK⟩ := hX
  rw [hc0] at h27
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4466] with [hL, hnD] using [hFree]
  · obtain rfl : cap = 0 := (ofNat_eq hcap (by decide)).1 (h27.symm.trans hc)
    rw [show buf = [] from BufH.zero (by simpa using hbuf), List.append_nil] at hB
    exact kY _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, h26, hK⟩
  · exact hB.static
  all_goals
    have hc0' : cap ≠ 0 := fun e => hc (by rw [h27, e])
    have hbb := buf_blk hbuf (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (r .x27 <<< 5 + r .x27 <<< 3).toNat = 40 * cap := by
      rw [h27, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h20])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole)] ++ rest =
      P ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: rest by simp] at hB2
    exact kY _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, h26, hK2⟩

/-! ## The second `Form` -/

/-- **The second terms' loop's head** (label 2242): the cursor in `s4`, the end in `s6`. -/
def J1 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ (ebs.drop j).flatten ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x25 = R .x25 ∧ r .x18 = ptr ∧
    (r .x20).toNat = ptr.toNat + 40 * j + 8 ∧ (r .x22).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧ Kp V lv Ms M

/-- **After term `j`** (the back-edge, label 2240). -/
def N1 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ (ebs.drop (j + 1)).flatten ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x25 = R .x25 ∧ r .x18 = ptr ∧
    (r .x20).toNat = ptr.toNat + 40 * j + 8 ∧ (r .x22).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧ Kp V lv Ms M

/-- **The second terms' loop's exit** (label 2254). -/
def X1 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P rest : List Hole) (ptr : Word) (buf : List Hole)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (P ++ buf ++ rest) r M g lv ∧ Alc r ∧
    r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ r .x25 = R .x25 ∧ r .x18 = ptr ∧ Kp V lv Ms M

set_option rv_sym.heap true in
/-- **Labels 2233 to 2239**: the second terms' loop entered, or skipped. -/
theorem ent1C (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P : List Hole} {ptr : Word}
    {cap n : Nat} {buf : List Hole} {ebs : List (List Hole)} (hn : n ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) (hlen : ebs.length = n) (hl1 : R .x26 = BitVec.ofNat 64 n)
    (hp1 : R .x18 = ptr) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hY : Y0 V D Ms R P (buf ++ ebs.flatten) r M g lv)
    (kJ : ∀ r M g lv, J1 V D Ms R P [] ptr buf ebs n 0 r M g lv → At V 4484 r M)
    (kX : ∀ r M g lv, X1 V D Ms R P [] ptr buf r M g lv → At V 4508 r M) : At V 4466 r M := by
  obtain ⟨hB, hA, h19, h21, h25, h18, h26, hK⟩ := hY
  rw [hl1] at h26
  rw [hp1] at h18
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4484, 4508]
  · obtain rfl : n = 0 := (ofNat_eq (by omega) (by decide)).1 (h26.symm.trans hc)
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact kX _ _ _ _ ⟨{ base_perm hB (by simp) with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, hK⟩
  · have hn0 : n ≠ 0 := fun e => hc (by rw [h26, e])
    have hal := le_alignSize' (40 * cap)
    have hbb := buf_blk hbuf (by decide) (by omega : cap ≠ 0)
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hbb]; simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hB.heap.1 hbl
    simp only at b2
    have t20 : (r .x18 + 8#64).toNat = ptr.toNat + 8 := by
      rw [h18, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine kJ _ _ _ _ ⟨{ base_perm hB ?_ with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, t20, ?_, by omega, hK⟩
    · simpa only [List.drop_zero, List.append_assoc, List.append_nil] using
        (List.perm_append_comm (l₁ := buf) (l₂ := ebs.flatten)).append_left P
    · show (r .x18 + 8#64 + (r .x26 <<< 5 + r .x26 <<< 3)).toNat = _
      rw [BitVec.toNat_add, t20, SpecExtend.sh53' (by rw [h26, BitVec.toNat_ofNat]; omega), h26, BitVec.toNat_ofNat]
      omega

set_option rv_sym.heap true in
/-- **Labels 2242 to 2253**: term `j`'s monomial freed where its capacity is not zero. -/
theorem tB (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : J1 V D Ms R P rest ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, N1 V D Ms R P rest ptr buf ebs ts.length j r M g lv → At V 4480 r M) : At V 4484 r M := by
  obtain ⟨hB, hA, h19, h21, h25, h18, hc22, hc23, hj, hK⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rdC hO (by omega) hw hbuf hB hK (by omega) hc22
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4484, 4508] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hB
    exact kN _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, hc22, hc23, hj, hK⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [he0, h0c, e])
    obtain ⟨-, bt, hbt, hbta, hbts⟩ := (htb.resolve_left fun h => htc0 (by
      have := h.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega))
    obtain ⟨ba, bsz⟩ := bt
    simp only at hbta hbts
    subst hbta hbts
    rw [hbt] at hsplit
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hsplit]; simp)
    have h11 : (M.getMem (r .x20)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by rw [hsplit]; simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [hsplit, show P ++ ([(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ (ebs.drop (j + 1)).flatten) ++ buf ++
      rest = P ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: ((ebs.drop (j + 1)).flatten ++ buf ++ rest) by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    exact kN _ _ _ _ ⟨{ base_perm hB3 (by simp only [List.append_assoc]; rfl) with hsp := rfl }, ⟨rfl, rfl⟩,
      h19, h21, h25, h18, hc22, hc23, hj, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 2240 and 2241**: the second terms' loop's back-edge. -/
theorem nB (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P rest : List Hole} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hlen : ebs.length = n) (_hw : ptr.toNat + 40 * n < 2 ^ 64)
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : N1 V D Ms R P rest ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, J1 V D Ms R P rest ptr buf ebs n (j + 1) r M g lv → At V 4484 r M)
    (kX : ∀ r M g lv, X1 V D Ms R P rest ptr buf r M g lv → At V 4508 r M) : At V 4480 r M := by
  obtain ⟨hB, hA, h19, h21, h25, h18, hc22, hc23, hj, hK⟩ := hN
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have he : (r .x20 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, hc22]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4484, 4508]
  · have e := congrArg BitVec.toNat hc
    rw [he, hc23] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.append_nil] at hB
    exact kX _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, hK⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, hc23, e]))
    exact kJ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, h25, h18, he, hc23, by omega, hK⟩

/-- **Both dropped** (label 2266): the blocks `P` left, the words kept. -/
def Z0 (V : Ent) (D : Nat) (Ms : MachineState) (R : Reg → Word) (P : List Hole) (r : Reg → Word) (M : MachineState)
    (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D P r M g lv ∧ Alc r ∧ r .x19 = R .x19 ∧ r .x21 = R .x21 ∧ Kp V lv Ms M

set_option rv_sym.heap true in
/-- **Labels 2254 to 2265**: the second terms' buffer freed where its capacity is not zero. -/
theorem fB (hO : Ok V L need) {D : Nat} {Ms : MachineState} {R : Reg → Word} {P : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} (hc0 : R .x25 = BitVec.ofNat 64 cap) (hcap : cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : X1 V D Ms R P [] ptr buf r M g lv)
    (kZ : ∀ r M g lv, Z0 V D Ms R P r M g lv → At V 4532 r M) : At V 4508 r M := by
  obtain ⟨hB, hA, h19, h21, h25, h18, hK⟩ := hX
  rw [hc0] at h25
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr.toNat, alignSize (40 * cap)⟩
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [4532] with [hL, hnD] using [hFree]
  · obtain rfl : cap = 0 := (ofNat_eq hcap (by decide)).1 (h25.symm.trans hc)
    rw [show buf = [] from BufH.zero (by simpa using hbuf), List.append_nil, List.append_nil] at hB
    exact kZ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, hK⟩
  · exact hB.static
  all_goals
    have hc0' : cap ≠ 0 := fun e => hc (by rw [h25, e])
    have hbb := buf_blk hbuf (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap)
    have hsh : (r .x25 <<< 5 + r .x25 <<< 3).toNat = 40 * cap := by
      rw [h25, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h18]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr.toNat, alignSize (40 * cap)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h18])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show P ++ [(⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole)] ++ [] =
      P ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: [] by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    rw [List.append_nil] at hB3
    exact kZ _ _ _ _ ⟨{ hB3 with hsp := rfl }, ⟨rfl, rfl⟩, h19, h21, hK2⟩

/-- **Labels 2200 to 2265**: from `CD2`'s facts with `DEREF`'s flushes at `sp + 0xf0`, `store` dropped, to label
2266 with the blocks of `Kept`, `Fin3` and the flushes left and the words kept against the cut's memory. -/
theorem drops (hO : Ok V L need) {D : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hC : V.on CD2 D 0xf0 flushesDerefRust r M g lv)
    (k : ∀ bK bT bF, Kept V.sp r M bK → Fin3 V.sp M bT → FlushesAtH M (sl V.sp 0xf0) flushesDerefRust bF →
      ∀ r' M' g' lv', Z0 V D M r (bK ++ bT ++ bF) r' M' g' lv' → At V 4532 r' M') : At V 4400 r M := by
  obtain ⟨bK, bT, bS, bF, hB, hA, hKe, hF3, ⟨b0, b1, hf0, hf1, rfl, e27, e20, e22, e25, e18, e26⟩, hF⟩ := hC
  obtain ⟨cap0, ptr0, buf0, ebs0, h0c, h0p, h0l, hn0, hcap0, hw0, hbuf0, hlen0, hT0, rfl⟩ := hf0
  obtain ⟨cap1, ptr1, buf1, ebs1, h1c, h1p, h1l, hn1, hcap1, hw1, hbuf1, hlen1, hT1, rfl⟩ := hf1
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, sl, addN,
    Nat.add_zero, Nat.reduceAdd] at h0c h0p h0l h1c h1p h1l e27 e20 e22 e25 e18 e26
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hw0 hbuf0 hT0 hw1 hbuf1 hT1
  generalize (dStore.getD 0 {}).terms = ts0 at h0l hn0 hlen0 hT0
  generalize (dStore.getD 1 {}).terms = ts1 at h1l hn1 hlen1 hT1
  have h27 : r .x27 = BitVec.ofNat 64 cap0 := e27.trans h0c
  have h20 : r .x20 = ptr0 := e20.trans h0p
  have h22 : r .x22 = BitVec.ofNat 64 ts0.length := e22.trans h0l
  have h25 : r .x25 = BitVec.ofNat 64 cap1 := e25.trans h1c
  have h18 : r .x18 = ptr1 := e18.trans h1p
  have h26 : r .x26 = BitVec.ofNat 64 ts1.length := e26.trans h1l
  have kZ := k bK bT bF hKe hF3 hF
  have kC : ∀ r' M' g' lv', X1 V D M r (bK ++ bT ++ bF) [] ptr1 buf1 r' M' g' lv' → At V 4508 r' M' :=
    fun r' M' g' lv' hX => fB hO h25 hcap1 hbuf1 hX kZ
  have kL1 : ∀ r' M' g' lv', J1 V D M r (bK ++ bT ++ bF) [] ptr1 buf1 ebs1 ts1.length 0 r' M' g' lv' →
      At V 4484 r' M' :=
    fun r' M' g' lv' hJ => loopP (bk := 4480)
      (J := fun j => J1 V D M r (bK ++ bT ++ bF) [] ptr1 buf1 ebs1 ts1.length j)
      (N := fun j => N1 V D M r (bK ++ bT ++ bF) [] ptr1 buf1 ebs1 ts1.length j)
      (fun _ _ _ _ _ h => h.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ _ _ hJ kN => tB hO hn1 hw1 hbuf1 hlen1 hT1 hJ kN)
      (fun _ _ _ _ _ hN kJ kX => nB hO hlen1 (by omega) hN kJ kX) kC ts1.length 0 r' M' g' lv' (by omega) hJ
  have kB : ∀ r' M' g' lv', X0 V D M r (bK ++ bT ++ bF) (buf1 ++ ebs1.flatten) ptr0 buf0 r' M' g' lv' →
      At V 4442 r' M' :=
    fun r' M' g' lv' hX => fA hO h27 hcap0 hbuf0 hX fun r' M' g' lv' hY =>
      ent1C hO hn1 hw1 hbuf1 hlen1 h26 h18 hY kL1 kC
  have kL0 : ∀ r' M' g' lv', J0 V D M r (bK ++ bT ++ bF) (buf1 ++ ebs1.flatten) ptr0 buf0 ebs0 ts0.length 0
      r' M' g' lv' → At V 4418 r' M' :=
    fun r' M' g' lv' hJ => loopP (bk := 4414)
      (J := fun j => J0 V D M r (bK ++ bT ++ bF) (buf1 ++ ebs1.flatten) ptr0 buf0 ebs0 ts0.length j)
      (N := fun j => N0 V D M r (bK ++ bT ++ bF) (buf1 ++ ebs1.flatten) ptr0 buf0 ebs0 ts0.length j)
      (fun _ _ _ _ _ h => h.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun _ _ _ _ _ hJ kN => tA hO hn0 hw0 hbuf0 hlen0 hT0 hJ kN)
      (fun _ _ _ _ _ hN kJ kX => nA hO hlen0 (by omega) hN kJ kX) kB ts0.length 0 r' M' g' lv' (by omega) hJ
  refine ent0 hO hn0 hw0 hbuf0 hlen0 (base_perm hB ?_) (Kp.refl _ _) hA rfl rfl rfl h20 rfl rfl rfl h22 kL0 kB
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := buf0 ++ ebs0.flatten ++ (buf1 ++ ebs1.flatten))
    (l₂ := bF)).append_left (bK ++ bT)

end Rv64mc.ProofF.Layout.Tables
