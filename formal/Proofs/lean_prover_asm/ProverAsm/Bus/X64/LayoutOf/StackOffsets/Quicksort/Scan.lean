module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Pivot

/-!
# `quicksort`'s first partition: the scan's facts

`stable_partition(cur, scratch, pp, false, is_less)` scans `cur`, its words before the pivot (the scan's
end `t = pp`), the pivot, then the rest (`t = n`). After `i` words (`Scan`): the left part (`ltP`, the
words below the pivot) from the scratch's start, the right part reversed at the end of the scratch's
first `n` words (`Parts`); RDX at `cur`'s word `i` (ghost 30), RCX `8 (n - i)` past the scratch
(ghost 31), R13 the left part's length (ghost 32), R8 the scan's end (ghost 34).

The cuts of the scan: the unrolled loop's head (`a0`, its four words `i` to `i + 3`, `i + 4 ≤ t`,
R10 at `v + 8 (t - 3)`), the single-word loop's head (`b0`, `i < t`, R10 at `v + 8 t`), the pivot's
turn (`pv`, `i = t = pp`, its slot below the right part); `to_a0`, `to_b0`, `to_pv`: a leaf at each.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

theorem frameCut_a0 : FrameCut a0 := ⟨rfl, fun q hq => by simpa [a0, scanCut] using hq⟩
theorem frameCut_b0 : FrameCut b0 := ⟨rfl, fun q hq => by simpa [b0, scanCut] using hq⟩
theorem frameCut_pv : FrameCut pv := ⟨rfl, fun q hq => by simpa [pv, scanCut] using hq⟩
theorem frameCut_an : FrameCut an := ⟨rfl, fun q hq => by simpa [an] using hq⟩

/-! ## The facts -/

/-- The first partition's side for `cur`'s pivot `pp`: `is_less(x, cur[pp])`. -/
abbrev qP (sizes cur : List Nat) (pp : Nat) : Nat → Bool := ltP sizes (cur.getD pp 0)

/-- **The scratch after the words `ys`**: the left part `filter q` from its start, the right part
reversed ending at word `n`. -/
def Parts (m0 : MachineData) (q : Nat → Bool) (n : Nat) (ys : List Nat) (d : MachineData) : Prop :=
  Piece m0 d 0 (ys.filter q) ∧
    Piece m0 d (n - (ys.filter fun x => !q x).length) (ys.filter fun x => !q x).reverse

/-- **A partition's scan after `i` words** with the side `q`, its end `t`: the loop's facts, the
pivot `pp` and its word (ghost 28), `sizes` (ghosts 43, 44), the scan's registers (ghosts 30 to 32,
34), the scratch's parts. -/
def ScanW [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 43 = sp ∧ g 44 = BitVec.ofNat 64 sizes.length ∧
    g 30 = g 22 + BitVec.ofNat 64 (8 * i) ∧
    g 31 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - i)) ∧
    g 32 = BitVec.ofNat 64 ((cur.take i).filter q).length ∧
    g 34 = BitVec.ofNat 64 t ∧ i ≤ t ∧ (t = pp ∨ t = cur.length ∧ pp < i) ∧
    Parts m0 q cur.length (cur.take i) d

/-- **The first partition's scan after `i` words**: the side `is_less(x, cur[pp])`. -/
abbrev Scan [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScanW (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- At a partition's unrolled loop's head with the side `q`: four words left before the end, R10
at `v + 8 (t - 3)`. -/
def PA0W [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g d ∧ g 33 = g 22 + BitVec.ofNat 64 (8 * (t - 3)) ∧
    i + 4 ≤ t

/-- At a partition's single-word loop's head with the side `q`: a word left, R10 at `v + 8 t`. -/
def PB0W [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScanW q L ℓ m0 sizes xs A cur B e c sp pp i t g d ∧ g 33 = g 22 + BitVec.ofNat 64 (8 * t) ∧ i < t

/-- At the first partition's unrolled loop's head (`a0`). -/
abbrev PA0 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA0W (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- At the first partition's single-word loop's head (`b0`). -/
abbrev PB0 [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp i t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB0W (qP sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t g d

/-- At the pivot's turn (`pv`): the scan at the pivot, its slot below the right part (ghost 57). -/
def PPV [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Scan L ℓ m0 sizes xs A cur B e c sp pp pp pp g d ∧
    g 57 = reg m0 .rdx + BitVec.ofNat 64
      (8 * (cur.length - 1 - ((cur.take pp).filter fun x => !qP sizes cur pp x).length))

/-- At an ancestor pivot (`an`): the pivot's word, the ancestor's address (ghost 24). -/
def PAN [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LF L ℓ m0 sizes xs A cur B e c g d ∧ 1 ≤ ℓ ∧ Piv cur pp g ∧
    g 28 = BitVec.ofNat 64 (cur.getD pp 0) ∧ g 24 = reg m0 .r9 ∧ reg m0 .r9 ≠ 0

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

theorem ev_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult]

theorem ev_eq64 (a b : Sym) : (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  show CmpOp.apply .eq .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : a.eval E = b.eval E <;> simp [h]

/-- `8 pp`, the pivot's offset. -/
theorem ev_pp8 {pp : Nat} (h26 : E.vars 26 = E.vars 22 + BitVec.ofNat 64 (8 * pp)) :
    pp8S.eval E = BitVec.ofNat 64 (8 * pp) := by
  show BinOp.apply .sub .W64 (E.vars 26) (E.vars 22) = _
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [h26, add_sub_cancel_left]

/-- `pp`, the pivot's index. -/
theorem ev_ppS {pp : Nat} (h26 : E.vars 26 = E.vars 22 + BitVec.ofNat 64 (8 * pp))
    (hpp : 8 * pp < 2 ^ 64) : ppS.eval E = BitVec.ofNat 64 pp := by
  rw [ppS, ev_shr3 (ev_pp8 h26) hpp, Nat.mul_div_cancel_left _ (by decide)]

/-- `t - 3`, saturating. -/
theorem ev_sat3 {a : Sym} {t : Nat} (ha : a.eval E = BitVec.ofNat 64 t) (ht : t < 2 ^ 64) :
    (Sym.ite (.not (.cmp .ult .W64 a (.lit 3))) (.bin .sub .W64 a (.lit 3)) (.lit 0)).eval E =
      BitVec.ofNat 64 (t - 3) := by
  show (if (!(SBool.cmp .ult .W64 a (.lit 3)).eval E) then BinOp.apply .sub .W64 (a.eval E)
    (BitVec.ofNat 64 3) else BitVec.ofNat 64 0) = _
  rw [ev_ult, ha]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, show Sym.eval E (.lit 3) = BitVec.ofNat 64 3 from rfl]
  by_cases h : t < 3
  · simp only [Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide), h, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
    rw [Nat.sub_eq_zero_of_le (by omega)]
  · simp only [Nat.mod_eq_of_lt (show 3 < 2 ^ 64 by decide), h, decide_false, Bool.not_false,
      ↓reduceIte]
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega)]
    omega

/-- `v + 8 y`. -/
theorem ev_vAt {a : Sym} {y : Nat} (ha : a.eval E = BitVec.ofNat 64 y) :
    (add64 (.var 22) (.bin .mul .W64 a (.lit 8))).eval E = E.vars 22 + BitVec.ofNat 64 (8 * y) := by
  rw [ev_add, ev_mulLit ha, Nat.mul_comm]; rfl

end

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## The regions -/

/-- **`a0`'s regions**: the scan's next four words. -/
theorem a0_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length) :
    RegsOk σ S m0 a0 g ∧ BornApart a0 g := by
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 a0 5 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by decide) (by decide) (by decide) hi
    | r + 6, hbr => cases hbr
  · simp only [a0, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

/-- **`b0`'s regions**: the scan's word. -/
theorem b0_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) :
    RegsOk σ S m0 b0 g ∧ BornApart b0 g := by
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 b0 5 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | r + 6, hbr => cases hbr
  · simp only [b0, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    omega

/-- **`pv`'s regions**: the pivot's word, its slot in the scratch. -/
theorem pv_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {i j : Nat}
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length)
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 pv g ∧ BornApart pv g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 pv 5 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 pv 6 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by decide) (by decide) (by decide) (by omega)
    | r + 7, hbr => cases hbr
  · simp only [pv, scanCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 30) (8 * 1) (g 57) (8 * 1)
    rw [e30, e22, e57, cur_addr]
    exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)

/-! ## A leaf at a scan's cut -/

/-- The frame's ghost across an edge. -/
theorem e17_edge {A' B' : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    {σ' : List (Nat × Sym)} {p : Nat} {Sy : SState} (hok : edgeOkF 18 σ' A' B' p Sy (writable A') = true) :
    gOf σ' (A'.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 128 := by
  rw [← base17 hA]
  show (sv σ' 17).eval _ = _
  rw [fixed_sv (ww_of_edgeOkF hok).2 (by decide)]
  rfl

/-- The scan's register alias, `v`'s word `i` at region `r`. -/
theorem al_var {B' : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j r : Nat} (n : Nat)
    (h : B'.rs[r]? = some (j, n)) :
    (Sym.var j).eval (B'.envAt k g d) = (B'.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [base_of h]
  exact (BitVec.add_zero _).symm

/-- **A leaf at `a0`**, its facts at the leaf's state. -/
theorem to_a0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + a0.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' a0 5 Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp i t : Nat} {A cur B : List Nat}
    (hP : PA0 L ℓ m0 sizes xs A cur B e c sp pp i t (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) a0 (Pq rt σ S m0 a0 (PA0 L ℓ m0 sizes xs A cur B e c sp pp i t))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -, hpv, -, -, -, e30, -, -, -, -, ht, -⟩ := hP.1
  obtain ⟨hreg', hba'⟩ := a0_regs hpre hperm hclo e17 e22 e30
    (by have := hP.2.2; have := hpv.1; omega)
  refine next_at hpre hS hA hcA frameCut_a0 (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := a0) rfl e17 hclo hk' q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact al_var (B' := a0) (r := 5) 32 rfl

omit [Host] in
/-- The scratch before the scan. -/
theorem parts_nil {q : Nat → Bool} {n : Nat} {d : MachineData} : Parts m0 q n [] d :=
  ⟨⟨by unfold NoWrap; exact (BitVec.isLt _).le, fun _ h => absurd h (Nat.not_lt_zero _)⟩,
    ⟨by unfold NoWrap; exact (BitVec.isLt _).le, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩

/-- **`an`'s regions**: the ancestor's word, the function's own. -/
theorem an_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    (hclo : Clo m0 e c g) (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) (e24 : g 24 = reg m0 .r9)
    (h0 : reg m0 .r9 ≠ 0) : RegsOk σ S m0 an g ∧ BornApart an g := by
  obtain ⟨hall, -⟩ := rsAll_ok hpre
  have hnw := (hall (reg m0 .r9, 8) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_append_right _ (by simp [ancRegion]; exact h0))))).1.1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 _ _ => by cases hr)
  match r, hbr with
  | 5, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    show RegionOk σ S m0 an 5 (g 24) 8
    rw [e24]
    exact .inr (.inl ⟨by decide, by decide, by decide, hnw, fun i hi => mine_anc hpre h0 hi⟩)
  | r + 6, hbr => cases hbr

/-- **A leaf at `b0`**, its facts at the leaf's state. -/
theorem to_b0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + b0.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' b0 5 Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp i t : Nat} {A cur B : List Nat}
    (hP : PB0 L ℓ m0 sizes xs A cur B e c sp pp i t (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) b0 (Pq rt σ S m0 b0 (PB0 L ℓ m0 sizes xs A cur B e c sp pp i t))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -, hpv, -, -, -, e30, -, -, -, -, ht, -⟩ := hP.1
  obtain ⟨hreg', hba'⟩ := b0_regs hpre hperm hclo e17 e22 e30
    (by have := hP.2.2; have := hpv.1; omega)
  refine next_at hpre hS hA hcA frameCut_b0 (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := b0) rfl e17 hclo hk' q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact al_var (B' := b0) (r := 5) 8 rfl

/-- **A leaf at `pv`**, its facts at the leaf's state. -/
theorem to_pv (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + pv.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' pv 5 Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PPV L ℓ m0 sizes xs A cur B e c sp pp (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) pv (Pq rt σ S m0 pv (PPV L ℓ m0 sizes xs A cur B e c sp pp))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, h33, -⟩, -, hpv, -, -, -, e30, e31, e32, -, -, -, -⟩ := hP.1
  have e57 := hP.2
  have hlr := List.length_eq_length_filter_add (l := cur.take pp) (qP sizes cur pp)
  rw [List.length_take, Nat.min_eq_left hpv.1.le] at hlr
  obtain ⟨hreg', hba'⟩ := pv_regs hpre hperm hclo e17 e22 e30 hpv.1 e57 (by omega)
  refine next_at hpre hS hA hcA frameCut_pv (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := pv) rfl e17 hclo hk' q hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact al_var (B' := pv) (r := 5) 8 rfl
    · show (add64 (.var 31) (mul8 (.var 32))).eval (pv.envAt k g' st'.data) =
        (pv.envAt k g' st'.data).base 6 + BitVec.ofInt 64 8
      rw [ev_add, ev_mul8, base_of (B := pv) (r := 6) (j := 57) (n := 8) rfl]
      show g' 31 + g' 32 * BitVec.ofNat 64 8 = g' 57 + BitVec.ofNat 64 8
      rw [e31, e32, e57, ofNat_mul8', addr_add, addr_add]
      have := hpv.1
      congr 2
      omega

/-- **A leaf at `an`**, its facts at the leaf's state. -/
theorem to_an (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + an.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' A' an 5 Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PAN L ℓ m0 sizes xs A cur B e c pp (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) an (Pq rt σ S m0 an (PAN L ℓ m0 sizes xs A cur B e c pp))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  have ⟨⟨hclo, _⟩, _, _, _, e24, h0⟩ := hP
  obtain ⟨hreg', hba'⟩ := an_regs hpre hclo e17 e24 h0
  refine next_at hpre hS hA hcA frameCut_an (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := an) rfl e17 hclo hk' q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact al_var (B' := an) (r := 5) 8 rfl

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
