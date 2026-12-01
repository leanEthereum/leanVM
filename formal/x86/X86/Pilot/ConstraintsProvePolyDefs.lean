module

public import X86.Pilot.ConstraintsProvePolyCall

/-!
# `constraints::prove`: the round polynomial and the challenge, the inner cuts

From `C520`: `A591` (the products by `eq(ζ_m, 0) = 1 + ζ_m`: `h`'s constant at 88 and 120, `p(1)` at 16 and 736,
`p(0)` in R13 and RBX, the quadratic coefficient's product in RAX and RDX), then `A618` (`add_round_poly` returned:
`h` at 520, the three coefficients sent). `inRounds_len`: what the rounds keep when a walk also shortens the `eq`
table's length (word 488).
-/

namespace X86.Pilot.ConstraintsProvePolyDefs

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProvePolyKit
open X86.Pilot.ConstraintsProveLen
open X86.Pilot.StackOpenDefs (at' PsBytes)

@[expose] public section

/-! ## The round's values -/

/-- `zeta_m`, the messages, `1 + zeta_m`. -/
def zmOf (m : MachineData) (j : Nat) : V := (zetaOf m).getD (mOf m j) 0
def pO (m : MachineData) (j : Nat) (s : RS) : (V × V) × List Tab × V := pOf (zetaOf m) (mOf m j) s
def eq0 (m : MachineData) (j : Nat) : V := oneE ^^^ zmOf m j

/-- `p(0)` and `p(1)` (`round_polynomial`'s `p0`, `p1`). -/
def p01 (m : MachineData) (j : Nat) (s : RS) : V × V :=
  if zmOf m j = 0 then (s.claim ^^^ (pO m j s).2.2, (pO m j s).1.1) else
    ((pO m j s).1.1, mulE (s.claim ^^^ (pO m j s).2.2 ^^^ mulE (eq0 m j) (pO m j s).1.1) (invE (zmOf m j)))

/-- `h`'s second coefficient. -/
def h2Of (m : MachineData) (j : Nat) (s : RS) : V :=
  mulE (eq0 m j) (pO m j s).1.2 ^^^ (p01 m j s).1 ^^^ (p01 m j s).2 ^^^ (pO m j s).1.2

theorem hOf_eq (m : MachineData) (j : Nat) (s : RS) : hOf (zetaOf m) (mOf m j) s =
    [mulE (eq0 m j) (p01 m j s).1, s.claim ^^^ h2Of m j s ^^^ (pO m j s).1.2, h2Of m j s, (pO m j s).1.2] := rfl

/-- The words from 591: the round's fixed ones, the variable and `16 m`, the quadratic coefficient, `u`, the claim,
`p(1)`, `h`'s constant, `1 + zeta_m`'s low limb and `zeta_m`'s high one. -/
def wsP (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) : List (Nat × BitVec 64) :=
  wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)), (680, BitVec.ofNat 64 (16 * mOf m j))] ++
    eW 296 304 (pO m j s).1.2 ++ eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim ++ eW 16 736 (p01 m j s).2 ++
    eW 88 120 (mulE (eq0 m j) (p01 m j s).1) ++
    [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))]

section
variable [XHostV] [AllocModel]

/-- **The branch on `zeta_m`** (537 when nonzero, 570 when zero): `zeta_m` in RBX (low) and R12, `1 + zeta_m`'s low
limb in R14, the claim's high limb in R11, the variable in R15; `zeta_m`'s high limb at 24; the `eq` table shrunk. -/
structure Q53 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + i)
  bd : Body K m st
  lt : j < nOf m
  regs : [reg st.data .rbx, reg st.data .r12, reg st.data .r14, reg st.data .r11, reg st.data .r15] =
    [FieldPowers.lo (zmOf m j), FieldPowers.hi (zmOf m j), FieldPowers.lo (zmOf m j) ^^^ BitVec.ofNat 64 1,
      FieldPowers.hi s.claim, BitVec.ofNat 64 (mOf m j)]
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)),
    (680, BitVec.ofNat 64 (16 * mOf m j))] ++ eW 16 736 (pO m j s).1.1 ++ eW 296 304 (pO m j s).1.2 ++
    eW 40 32 (pO m j s).2.2 ++ eW 96 128 s.claim ++ [(24, FieldPowers.hi (zmOf m j))])
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- **The products by `1 + zeta_m`** (591): `p(0)` in R13 (low) and RBX, the quadratic coefficient in R14 and R12, its
product by `1 + zeta_m` in RAX and RDX, the variable in R15; the `eq` table shrunk. -/
structure A591 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 591)
  bd : Body K m st
  lt : j < nOf m
  regs : [reg st.data .rax, reg st.data .rdx, reg st.data .r13, reg st.data .rbx, reg st.data .r14,
    reg st.data .r12, reg st.data .r15] =
    [FieldPowers.lo (mulE (eq0 m j) (pO m j s).1.2), FieldPowers.hi (mulE (eq0 m j) (pO m j s).1.2),
      FieldPowers.lo (p01 m j s).1, FieldPowers.hi (p01 m j s).1, FieldPowers.lo (pO m j s).1.2,
      FieldPowers.hi (pO m j s).1.2, BitVec.ofNat 64 (mOf m j)]
  ws : WordsAt st.data.dmem (G m) (wsP m tp j s)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) s.chi
  cont : Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) (psAt m st.data.dmem)

/-- The three coefficients `add_round_poly` sends. -/
def sentOf (m : MachineData) (j : Nat) (s : RS) : List V :=
  [(hOf (zetaOf m) (mOf m j) s).getD 0 0, (hOf (zetaOf m) (mOf m j) s).getD 2 0,
    (hOf (zetaOf m) (mOf m j) s).getD 3 0]

/-- `h` at frame 520. -/
def wsH (m : MachineData) (j : Nat) (s : RS) : List (Nat × BitVec 64) :=
  eW 520 528 ((hOf (zetaOf m) (mOf m j) s).getD 0 0) ++ eW 536 544 ((hOf (zetaOf m) (mOf m j) s).getD 1 0) ++
    eW 552 560 ((hOf (zetaOf m) (mOf m j) s).getD 2 0) ++ eW 568 576 ((hOf (zetaOf m) (mOf m j) s).getD 3 0)

/-- **`add_round_poly` returned** (618): the prover state in RBX, `h`'s address in R14, the variable in R15; `h` at
520; the three coefficients sent since the round's rest. -/
structure A618 (k K : Nat) (m : MachineData) (tp : BitVec 64) (j : Nat) (s : RS) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 618)
  bd : Body K m st
  lt : j < nOf m
  rbx : reg st.data .rbx = psP m
  r14 : reg st.data .r14 = fa m 520
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mOf m j)
  ws : WordsAt st.data.dmem (G m) (wsN m tp ++ [(192, BitVec.ofNat 64 (mOf m j)),
    (680, BitVec.ofNat 64 (16 * mOf m j))] ++ eW 40 32 (pO m j s).2.2 ++
    [(64, FieldPowers.lo (eq0 m j)), (24, FieldPowers.hi (zmOf m j))] ++ wsH m j s)
  rd : InRounds K m tp st.data.dmem (tabsAt m j s (nA m)) (fun _ => mOf m j) (fun _ => 2 ^ (nOf m - j))
    (shrink s.eqr) s.chi
  cont : ∃ σ, Cont (whole m) (s0 m) (restR (zetaOf m) (nOf m - j) s) σ ∧
    Runs (Mv.sendAll (sentOf m j s)) σ () (psAt m st.data.dmem)

/-! ## The `eq` table's length shortened -/

variable {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
/-- **A vector truncated**: its header's capacity and pointer kept, its length lowered, its block kept. -/
theorem vec_trunc {d d' : DataMem} {v : BitVec 64} {xs : List V} (h : VecAt d v 16 ∧ vecV d v = xs)
    (hk : Kept d d') (hlv : ∀ q, live d' q = live d q) (w0 : word d' v = word d v)
    (w8 : word d' (v + BitVec.ofNat 64 8) = word d (v + BitVec.ofNat 64 8)) {L : Nat} (hL : L ≤ lenAt d v)
    (w16 : word d' (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 L) (hkb : KeepB d d' (blkR d v 16))
    (hnw : NoWrap (blkR d v 16).1 (blkR d v 16).2) : VecAt d' v 16 ∧ vecV d' v = xs.take L := by
  have hle := h.1.le
  have hco := h.1.capOk
  have hc : capAt d' v = capAt d v := by unfold capAt; rw [w0]
  have hp : ptrAt d' v = ptrAt d v := w8
  have hl : lenAt d' v = L := by
    unfold lenAt; rw [w16, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨⟨by rw [hl, hc]; omega, by rw [hc]; exact hco, fun hc0 => ?_⟩, ?_⟩
  · rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨a, b, c, d1, e1, f⟩ := h.1.own hc0
    exact ⟨a, by rw [hlv]; exact b, c.of_kept hk, d1, e1, f⟩
  · rw [← h.2]
    unfold vecV elV
    rw [hp, hl, ← List.map_take, List.take_range, Nat.min_eq_left hL]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    have hc0 : capAt d v ≠ 0 := by omega
    have hbs : (blkR d v 16).2 = capAt d v * 16 := by simp only [blkR, blkAt, hc0, ↓reduceIte]
    exact keepB_word128 hnw hkb (by rw [hbs]; omega)

omit [XHostV] in
/-- **What the rounds keep, word 488 aside**: the protected frame words they read, the tables', the states', the `eq`
table's and `chi`'s blocks, the registry, the owned blocks; the `eq` table's vector given. -/
theorem inRounds_hdr {d d' : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr eqr' chi : List V} (hR : InRounds K m tp d ts kj rows eqr chi) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i)
    (hk : Kept d d')
    (hfw : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600],
      word d' (fa m o) = word d (fa m o))
    (hT : KeepB d d' (tp, 72 * nA m)) (hS : ∀ r ∈ stBlks d tp (nA m), KeepB d d' r)
    (hC : KeepB d d' (blkR d (fa m 584) 16)) (hlv : ∀ q, live d' q = live d q) (hp : Heap K m d' (blks m d tp))
    (heq : VecAt d' (fa m 472) 16 ∧ vecV d' (fa m 472) = eqr') : InRounds K m tp d' ts kj rows eqr' chi := by
  have w := hfw
  have hb : ∀ o ∈ [472, 584], blkR d' (fa m o) 16 = blkR d (fa m o) 16 := by
    intro o ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have h0 : word d' (fa m o) = word d (fa m o) := by rcases ho with rfl | rfl <;> exact w _ (by simp)
    have h8 : word d' (fa m (o + 8)) = word d (fa m (o + 8)) := by rcases ho with rfl | rfl <;> exact w _ (by simp)
    unfold blkR blkAt capAt ptrAt
    rw [fa_add, h0, h8]
  have hst : stBlks d' tp (nA m) = stBlks d tp (nA m) :=
    stBlksIn_keep (hR.hp.map (tp, 72 * nA m) (by simp [blks])).2 hT (Nat.le_refl _)
  have hbk : blks m d' tp = blks m d tp := by
    unfold blks; rw [hb 472 (by simp), hb 584 (by simp), hst]
  have hoffs : ∀ p ∈ wsS m tp, p.1 ∈ [72, 168, 176, 184, 280, 312, 608, 616, 472, 480, 584, 592, 600] := by
    intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hchi : VecAt d' (fa m 584) 16 ∧ vecV d' (fa m 584) = chi := by
    have w0 := w 584 (by simp)
    have hp8 : ptrAt d' (fa m 584) = ptrAt d (fa m 584) := by unfold ptrAt; rw [fa_add]; exact w 592 (by simp)
    have hl : lenAt d' (fa m 584) = lenAt d (fa m 584) := by unfold lenAt; rw [fa_add, w 600 (by simp)]
    refine ⟨hR.chiV.1.keep w0 hp8 hl hlv hk, ?_⟩
    rw [← hR.chiV.2]
    unfold vecV elV
    rw [hp8, hl]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    have hle := hR.chiV.1.le
    have hc0 : capAt d (fa m 584) ≠ 0 := by omega
    have hbs : (blkR d (fa m 584) 16).2 = capAt d (fa m 584) * 16 := by simp only [blkR, blkAt, hc0, ↓reduceIte]
    exact keepB_word128 (hR.hp.map (blkR d (fa m 584) 16) (by simp [blks])).2 hC (by rw [hbs]; omega)
  refine ⟨fun p hp => (w p.1 (hoffs p hp)).trans
    (hR.ws p hp), TabsAt.keep hR.tabs hR.hp hT hS h8, ?_, heq, hchi, hR.chiL⟩
  rw [hbk]
  exact hp

end

end

end X86.Pilot.ConstraintsProvePolyDefs
