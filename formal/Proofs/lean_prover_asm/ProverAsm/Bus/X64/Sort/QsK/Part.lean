module

public import ProverAsm.Bus.X64.Sort.QsK.An
public import ProverAsm.Bus.X64.Sort.Qs.Turn
public import ProverAsm.Bus.X64.Sort.Rev16

/-!
# The 16-byte quicksorts: the partition's state

`partition_lomuto_branchless_cyclic` on `v[1..n)`, the pivot `p` at `v[0]`: the slice after the pivot `ys`
(`m = n - 1` elements, from `vb = v + 16`) holds `M`, `Cyc` of the turns so far with the gap `gi` and the count `k`.
The cuts of a turn (`turnCut eq κ same`): `κ = 0` the unrolled loop's first turn, `1` its second, `2` the tail loop's
on an element, `3` its last, on the copy; `same` the count at the gap.

`TurnSt`: ghost 31 the gap's address, the count (`kOf`), the pivot's words (`PivW`), the copy's (ghosts 45, 46) `ys[0]`;
the unrolled loop's end (ghost 32) and `16 n` (ghost 38); the tail loop's end (ghost 39) and next (ghost 44); the room
each cut's regions need. `to_turn`: a leaf into a turn's cut.
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

/-! ## Sums of ghosts -/

section
variable [Kraken.Labels]

theorem ev_gs {E : Env} : ∀ {x : Sym}, gs x = true → x.eval E = gev x E.vars
  | .var _, _ => rfl
  | .bin op w a b, h => by
    simp only [gs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
    rw [ev_add, ev_gs ha, ev_gs hb]; rfl
  | .lit _, h | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .un _ _ _, h
  | .tern _ _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by simp [gs] at h

/-- A sum of ghosts with the edge's ghosts substituted: its value over them. -/
theorem ev_substG {σ' : List (Nat × Sym)} {E : Env} : ∀ {x : Sym}, gs x = true →
    (substG σ' x).eval E = gev x (gOf σ' E)
  | .var _, _ => rfl
  | .bin op w a b, h => by
    simp only [gs, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha⟩, hb⟩ := h
    show (Sym.bin .add .W64 (substG σ' a) (substG σ' b)).eval E = _
    rw [ev_add, ev_substG ha, ev_substG hb]; rfl
  | .lit _, h | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .un _ _ _, h
  | .tern _ _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by simp [gs] at h

end

/-! ## The partition's cuts and state -/

/-- The cut of a turn of kind `κ`: `0` the unrolled loop's first, `1` its second, `2` the tail loop's on an element,
`3` on the copy. -/
def turnCut (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) : Cut2 :=
  if κ = 0 then t1 s eq same else if κ = 1 then t2 s eq same else tt s eq (decide (κ = 3)) same

/-- The count at a turn's cut. -/
def kOf (s : Shape) (eq : Bool) (κ : Nat) : Sym := if κ = 1 then k2Of s eq else .var 30

/-- The partition's bit: `x` goes left of the pivot `p`. -/
def Qf (Le : T → T → Prop) (eq : Bool) (p x : T) : Prop := if eq then Le x p else ¬Le p x

/-- **A turn's state**: the partition `Part` of `ys` so far `M`, `Cyc` with the gap `gi` and the count `k`; the gap's
address (ghost 31), the count, the pivot's words, the copy's; the unrolled loop's end and `16 n`; the tail loop's end
and next; the room the cut's regions need. -/
structure TurnSt [Kraken.Labels] {s : Shape} (C : Code s) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) (eq : Bool) (κ : Nat) (g : Nat → BitVec 64) (d : MachineData) (σc : RtState)
    (pre : List T) (p : T) (ys M : List T) (gi k : Nat) : Prop where
  part : Part PairAt 16 C.Le rt S L σ xs m0 eq g d σc pre p ys M
  cyc : Cyc (Qf C.Le eq p) ys M gi k
  piv : PivW C.pw2 g p
  copy : ((g 45).toNat, (g 46).toNat) = ys.getD 0 default
  gap : g 31 = g 20 + BitVec.ofNat 64 (16 * (gi + 1))
  cnt : gev (kOf s eq κ) g = BitVec.ofNat 64 k
  ends : κ ≤ 1 → g 32 = g 20 + BitVec.ofNat 64 (16 * ys.length) ∧ g 38 = BitVec.ofNat 64 (16 * (ys.length + 1))
  tail : 2 ≤ κ → g 39 = g 20 + BitVec.ofNat 64 (16 * (ys.length + 1)) ∧ g 44 = g 31 + 16
  room0 : κ = 0 → gi + 2 < ys.length
  room1 : κ = 1 ∨ κ = 2 → gi + 1 < ys.length
  room3 : κ = 3 → gi + 1 = ys.length

/-- At a turn's cut, the count at the gap when `same`, `μ` elements from the gap on. -/
def PT [Kraken.Labels] {s : Shape} (C : Code s) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T) (m0 : MachineData)
    (eq : Bool) (κ : Nat) (same : Bool) (μ : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σc pre p ys M gi k, TurnSt C rt S L σ xs m0 eq κ g d σc pre p ys M gi k ∧ (same = true ↔ k = gi) ∧
    ys.length - gi = μ

/-- A turn's cut's regions: the frame, the gap (and the next element, but on the copy), the element at the count. -/
theorem turnCut_rs (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    (turnCut s eq κ same).rs = rs0 s ++ [(31, if κ = 3 then 16 else 32)] ++ (if same then [] else [(36, 16)]) := by
  obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  all_goals cases eq <;> rfl

/-- A turn's cut's aliases: the next element (ghost 44), the count's element, the tail turn's element (ghost 37) and
gap (ghost 31). -/
theorem turnCut_aliases (s : Shape) (eq : Bool) (κ : Nat) (same : Bool) (hκ : κ ≤ 3) :
    ∀ q ∈ (turnCut s eq κ same).aliases,
      (κ ≠ 3 ∧ q = (.var 44, 1, if κ = 1 then 0 else 16)) ∨ q = (leftOf (kOf s eq κ), if same then 1 else 2, 0) ∨
        (κ = 2 ∧ q = (.var 37, 1, 16)) ∨ (κ = 3 ∧ q = (.var 37, 0, (s.copyO : Int))) ∨ (2 ≤ κ ∧ q = (.var 31, 1, 0)) := by
  intro q hq
  obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
  all_goals
    cases eq <;> cases same <;>
      simp [turnCut, t1, t2, tt, m1, m2, e1, e2, turn, tailE, tailC, kOf, k2Of] at hq ⊢ <;> omega

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {s : Shape}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
/-- The element at the count `k`, from the count's sum of ghosts. -/
theorem ev_leftOf [Kraken.Labels] {E : Env} {x : Sym} (hx : gs x = true) {k : Nat} (hk : gev x E.vars = BitVec.ofNat 64 k)
    (hk' : 16 * k < 2 ^ 64) : (leftOf x).eval E = E.vars 20 + BitVec.ofNat 64 (16 * (k + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (E.vars 20) (BitVec.ofNat 64 16))
    (BinOp.apply .shl .W64 (x.eval E) (BitVec.ofNat 64 4)) = _
  rw [ev_gs hx, hk, shl4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm 16]

/-- **A leaf into a turn's cut** `turnCut s eq κ same`, its ghosts the turn's state `TurnSt` with the gap `gi` and the
count `k'`: the count at the gap when `same`; the next element (ghost 44), the count's element (ghost 36), the tail
turn's element (ghost 37) where the cut has them. -/
theorem to_turn (C : Code s) (hs : FrameOk s) (hpre : Pre C.Le rt S L σ xs m0) (hS : s.F ≤ S)
    (hA : AtK s k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, s.F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, s.F))
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {eq : Bool} {κ : Nat} {same : Bool} (hκ : κ ≤ 3)
    (hpc : st'.pc = Host.addrOf (k + (turnCut s eq κ same).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ' A (turnCut s eq κ same) 1 Sy lim = true) (hl : LimOk 16 s.F xs m0 A g lim)
    {σc : RtState} {pre : List T} {p : T} {ys M : List T} {gi k' : Nat}
    (hT : TurnSt C rt S L σ xs m0 eq κ (gOf σ' (A.envAt k g st.data)) st'.data σc pre p ys M gi k')
    (hsame : same = true ↔ k' = gi)
    (h44 : κ ≠ 3 → gOf σ' (A.envAt k g st.data) 44 =
      gOf σ' (A.envAt k g st.data) 31 + BitVec.ofInt 64 (if κ = 1 then 0 else 16))
    (h36 : same = false → gOf σ' (A.envAt k g st.data) 36 =
      gOf σ' (A.envAt k g st.data) 20 + BitVec.ofNat 64 (16 * (k' + 1)))
    (h37 : κ = 2 → gOf σ' (A.envAt k g st.data) 37 = gOf σ' (A.envAt k g st.data) 31 + BitVec.ofInt 64 16)
    (h37c : κ = 3 → gOf σ' (A.envAt k g st.data) 37 = g 17 + BitVec.ofInt 64 s.copyO) :
    AtK s k S σ xs m0 (turnCut s eq κ same) (PT C rt S L σ xs m0 eq κ same (ys.length - gi)) (gOf σ' (A.envAt k g st.data)) st' := by
  set E := A.envAt k g st.data with hE
  set g' := gOf σ' E with hg'
  set B := turnCut s eq κ same with hB
  have hP := hT.part
  have hcy := hT.cyc
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hP.perm.length_eq
  have hgi : gi < ys.length := hcy.hg
  have hkg : k' ≤ gi := hcy.hk
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval E = _; rw [sv_low2 hok (by decide)]; rfl
  have hrs := turnCut_rs s eq κ same hκ
  have e20 : g' 20 = off (reg m0 .rdi) (16 * pre.length) := hP.v
  have ha : (if κ = 3 then 16 else 32) ≤ 16 * (ys.length - gi) := by
    have := hT.room0; have := hT.room1; have := hT.room3
    split <;> omega
  have s31 : InSl 16 xs m0 (g' 31) (if κ = 3 then 16 else 32) :=
    ⟨16 * pre.length + 16 * (gi + 1), by omega, by rw [hT.gap, e20, off, addr_add]⟩
  have s36 : InSl 16 xs m0 (g' 20 + BitVec.ofNat 64 (16 * (k' + 1))) 16 :=
    ⟨16 * pre.length + 16 * (k' + 1), by omega, by rw [e20, off, addr_add]⟩
  have hreg : ∀ j, 1 ≤ j → ∀ b n, (B.regions g')[j]? = some (b, n) →
      (j = 1 ∧ b = g' 31 ∧ n = if κ = 3 then 16 else 32) ∨ (j = 2 ∧ same = false ∧ b = g' 36 ∧ n = 16) :=
    fun j hj b n hb => by
      rw [Cut.regions_get, hrs] at hb
      cases same
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | 2, _, hb => simp only [rs0] at hb; simp at hb; exact .inr ⟨rfl, rfl, hb.1.symm, hb.2.symm⟩
        | j + 3, _, hb => simp [rs0] at hb
      · match j, hj, hb with
        | 1, _, hb => simp only [rs0] at hb; simp at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
        | j + 2, _, hb => simp [rs0] at hb
  have hborn : ∀ j, (j = 1 ∨ (j = 2 ∧ same = false)) → j ∈ B.born := fun j hj => by
    have : B.born = if same then [1] else [1, 2] := by
      obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
      all_goals cases eq <;> rfl
    rw [this]
    rcases hj with rfl | ⟨rfl, rfl⟩
    · cases same <;> simp
    · simp
  have hk16 : 16 * k' < 2 ^ 64 := by omega
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl (by rw [hrs]; rfl) (by
      obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
      all_goals cases eq <;> rfl) h17 (fun j hj b n hb => ?_)
    (fun j j2 b n b2 n2 hj hj2 hne hb hb2 _ => ?_) (fun q hq => ?_) (bd_at hs hpre hS hA (by
      obtain rfl | rfl | rfl | rfl : κ = 0 ∨ κ = 1 ∨ κ = 2 ∨ κ = 3 := by omega
      all_goals cases eq <;> rfl) h17 (by rw [hrs]; rfl)) ⟨σc, pre, p, ys, M, gi, k', hT, hsame, rfl⟩
  · rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩
    · exact regOk_of_sl hpre s31 (by split <;> decide) (hborn 1 (.inl rfl))
    · rw [h36 h2]; exact regOk_of_sl hpre s36 (by decide) (hborn 2 (.inr ⟨rfl, h2⟩))
  · have hk'g : same = false → k' < gi := fun h2 => by
      have : k' ≠ gi := fun e => by rw [← hsame] at e; rw [e] at h2; cases h2
      omega
    have t31 : (g' 31).toNat = (reg m0 .rdi).toNat + 16 * pre.length + 16 * (gi + 1) := by
      rw [hT.gap, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    have t36 : same = false → (g' 36).toNat = (reg m0 .rdi).toNat + 16 * pre.length + 16 * (k' + 1) := fun h2 => by
      rw [h36 h2, e20, off, addr_add, toNat_add_ofNat _ _ (by omega)]; omega
    rcases hreg j hj b n hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2, rfl, rfl⟩ <;>
      rcases hreg j2 hj2 b2 n2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h2', rfl, rfl⟩
    · exact absurd rfl hne
    · have := hk'g h2'; unfold Apart; rw [t31, t36 h2']; split <;> omega
    · have := hk'g h2; unfold Apart; rw [t31, t36 h2]; split <;> omega
    · exact absurd rfl hne
  · have hb : ∀ j b n, (B.regions g')[j]? = some (b, n) → (B.envAt k g' st'.data).base j = b :=
      fun j b n h => Env.base_eq h
    have b1 : (B.envAt k g' st'.data).base 1 = g' 31 := hb 1 _ _ (by rw [Cut.regions_get, hrs]; rfl)
    have z : BitVec.ofInt 64 0 = 0#64 := rfl
    rcases turnCut_aliases s eq κ same hκ q hq with ⟨h3, rfl⟩ | rfl | ⟨h2, rfl⟩ | ⟨h3, rfl⟩ | ⟨h2, rfl⟩
    · show g' 44 = _
      rw [b1, h44 h3]
    · show (leftOf (kOf s eq κ)).eval _ = _
      have hgs : gs (kOf s eq κ) = true := by unfold kOf; split; exacts [C.hk2 eq, rfl]
      rw [ev_leftOf hgs hT.cnt hk16, z, BitVec.add_zero]
      cases hsm : same
      · exact (hb 2 _ _ (by rw [Cut.regions_get, hrs, hsm]; rfl)).trans (h36 hsm) |>.symm
      · have : k' = gi := hsame.mp hsm
        subst this
        show g' 20 + _ = (B.envAt k g' st'.data).base 1
        rw [b1, hT.gap]
    · show g' 37 = _; rw [b1]; exact h37 h2
    · show g' 37 = _
      rw [hb 0 _ _ (by rw [Cut.regions_get, hrs]; rfl), h17]; exact h37c h3
    · show g' 31 = _; rw [b1, z, BitVec.add_zero]

end

end

end ProverAsm.Bus.X64.Sort.QsK
