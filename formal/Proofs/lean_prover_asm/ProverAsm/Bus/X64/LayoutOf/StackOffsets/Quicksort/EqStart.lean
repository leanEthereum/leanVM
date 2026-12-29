module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.ScanQ5
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Anc
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.WalksP3

/-!
# `quicksort`'s equal partition: its start

The equal partition scans `cur` as the first one does with the side `!is_less(cur[pp], x)` (`qE`),
the pivot to the left. Its cuts read the pivot's word again (region 5, `pvAl`), so their scan regions
start at 6. `eq0_step`: from `eq0` the scan starts at the unrolled loop (`e0`), the single-word loop
(`f0`) or the pivot's turn (`ep`); the scratch's bounds check, the pivot's and the copy at `pp = n`
are refuted.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_e0 : FrameCut e0 := ⟨rfl, fun q hq => by simpa [e0, eCut] using hq⟩
theorem frameCut_f0 : FrameCut f0 := ⟨rfl, fun q hq => by simpa [f0, eCut] using hq⟩
theorem frameCut_ep : FrameCut ep := ⟨rfl, fun q hq => by simpa [ep, eCut] using hq⟩

/-- The equal partition's side for `cur`'s pivot `pp`: `!is_less(cur[pp], x)`. -/
abbrev qE (sizes cur : List Nat) (pp : Nat) : Nat → Bool := leP sizes (cur.getD pp 0)

/-- At the equal partition's pivot's turn (`ep`): the scan at the pivot, its slot after the left
part (ghost 57). -/
def PEP [Kraken.Labels] (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ScanW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp pp pp g d ∧
    g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * ((cur.take pp).filter (qE sizes cur pp)).length)

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- The pivot's word read again (`pvAl`), at a cut with the pivot's address at region 5. -/
theorem pvAl_al {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} (h : B.rs[5]? = some (26, 8)) :
    ∀ q ∈ pvAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [pvAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact al_var 8 h
  · show (add64 (.var 22) pp8S).eval (B.envAt k g d) = (B.envAt k g d).base 5 + BitVec.ofInt 64 0
    rw [base_of h, ev_add]
    show g 22 + (g 26 - g 22) = g 26 + 0#64
    rw [BitVec.add_zero, add_sub_cancel]

/-- The loop's ghosts across an edge that reads `c` (ghost 42) again from its region. -/
theorem fix_c (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {B : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : B.rs[3]? = some (20, 8)) (hclo : Clo m0 e c g)
    (hk : Keeps σ S m0 d.dmem) {σ' : List (Nat × Sym)}
    (hf : ([22, 23, 24, 25, 26, 18, 19, 20, 21] : List Nat).all
      (fun j => decide (sv σ' j = .var j)) = true) (h42 : sv σ' 42 = .load 3 0 8) :
    ∀ j, j ∈ lfJ → gOf σ' (B.envAt k g d) j = g j := by
  intro j hj
  by_cases h : j = 42
  · subst h
    rw [gOf_sv h42]
    exact (load_c hpre hr hclo.2.2.1 hk).trans hclo.2.2.2.2.symm
  · exact fix_of hf j (by simp only [lfJ, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega)

/-- RDX's entry value, the scratch's address (ghost 3), across an edge. -/
theorem e3_edge {A' B' : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    {σ' : List (Nat × Sym)} {p : Nat} {Sy : SState} (hok : edgeOkF 18 σ' A' B' p Sy (writable A') = true) :
    gOf σ' (A'.envAt k g st.data) 3 = reg m0 .rdx := by
  show (sv σ' 3).eval _ = _
  rw [fixed_sv (ww_of_edgeOkF hok).2 (by decide)]
  exact hA.fixed.regs .rdx

/-! ## The regions -/

/-- **`e0`'s regions**: the pivot's word, the scan's next four words apart from it. -/
theorem e0_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {pp i : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i + 4 ≤ cur.length)
    (hd : i + 4 ≤ pp ∨ pp < i) : RegsOk σ S m0 e0 g ∧ BornApart e0 g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 e0 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 e0 6 (g 30) (8 * 4)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 4) (by decide) (by decide) (by decide) hi
    | r + 7, hbr => cases hbr
  · simp only [e0, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 26) (8 * 1) (g 30) (8 * 4)
    rw [hpv.2, e30, e22, cur_addr, cur_addr]
    exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)

/-- **`f0`'s regions**: the pivot's word, the scan's word apart from it. -/
theorem f0_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {pp i : Nat} (hpv : Piv cur pp g)
    (e30 : g 30 = g 22 + BitVec.ofNat 64 (8 * i)) (hi : i < cur.length) (hd : i ≠ pp) :
    RegsOk σ S m0 f0 g ∧ BornApart f0 g := by
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f0 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 f0 6 (g 30) (8 * 1)
      rw [e30, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | r + 7, hbr => cases hbr
  · simp only [f0, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 26) (8 * 1) (g 30) (8 * 1)
    rw [hpv.2, e30, e22, cur_addr, cur_addr]
    exact vv_apart hpre (by omega) (by omega) (by decide) (by decide) (by omega)

/-- **`ep`'s regions**: the pivot's word, its slot in the scratch. -/
theorem ep_regs (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64}
    {A cur B : List Nat} (hperm : (A ++ cur ++ B).Perm xs) (hclo : Clo m0 e c g)
    (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128)
    (e22 : g 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * A.length)) {pp j : Nat} (hpv : Piv cur pp g)
    (e57 : g 57 = reg m0 .rdx + BitVec.ofNat 64 (8 * j)) (hj : j < cur.length) :
    RegsOk σ S m0 ep g ∧ BornApart ep g := by
  obtain ⟨-, -, -, -, -, -, hk, -⟩ := pre_parts hpre
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hpp := hpv.1
  refine regs_of hpre hclo e17 rfl (by decide) (by decide) (fun r hr b n hbr => ?_)
    (fun r r2 b b2 n n2 hlt hr hr2 hb hb2 => ?_)
  · match r, hbr with
    | 5, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 ep 5 (g 26) (8 * 1)
      rw [hpv.2, e22]
      exact cur_born hpre hperm (m := 1) (by decide) (by decide) (by decide) (by omega)
    | 6, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      show RegionOk σ S m0 ep 6 (g 57) (8 * 1)
      rw [e57]
      exact s_born hpre (by decide) (by decide) (by decide) (by omega)
    | r + 7, hbr => cases hbr
  · simp only [ep, eCut, List.mem_cons, List.not_mem_nil, or_false] at hr hr2
    obtain ⟨rfl, rfl⟩ : r = 5 ∧ r2 = 6 := by omega
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb2).symm
    show Apart (g 26) (8 * 1) (g 57) (8 * 1)
    rw [hpv.2, e22, e57, cur_addr]
    exact vs_apart hpre (by omega) (by omega) (by decide) (by decide)

/-! ## A leaf at the equal partition's cuts -/

/-- **A leaf at `e0`**, its facts at the leaf's state. -/
theorem to_e0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + e0.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' e0 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp i t : Nat} {A cur B : List Nat}
    (hP : PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t
      (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) e0
      (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -, hpv, -, -, -, e30, -, -, -, -, ht, -⟩ := hP.1
  have hit := hP.2.2
  have hpp := hpv.1
  obtain ⟨hreg', hba'⟩ := e0_regs hpre hperm hclo e17 e22 hpv e30
    (by rcases ht with h | ⟨h, -⟩ <;> omega) (by rcases ht with h | ⟨-, h⟩ <;> omega)
  refine next_at hpre hS hA hcA frameCut_e0 (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ pvAl ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := e0) rfl e17 hclo hk' q hq
    · exact pvAl_al (B := e0) rfl q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact al_var (B' := e0) (r := 6) 32 rfl

/-- **A leaf at `f0`**, its facts at the leaf's state. -/
theorem to_f0 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + f0.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' f0 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp i t : Nat} {A cur B : List Nat}
    (hP : PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t
      (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) f0
      (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp i t))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -, hpv, -, -, -, e30, -, -, -, -, ht, -⟩ := hP.1
  have hit := hP.2.2
  have hpp := hpv.1
  obtain ⟨hreg', hba'⟩ := f0_regs hpre hperm hclo e17 e22 hpv e30
    (by rcases ht with h | ⟨h, -⟩ <;> omega) (by rcases ht with h | ⟨-, h⟩ <;> omega)
  refine next_at hpre hS hA hcA frameCut_f0 (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  change q ∈ clos2 ++ pvAl ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := f0) rfl e17 hclo hk' q hq
    · exact pvAl_al (B := f0) rfl q hq
  · simp only [List.mem_singleton] at hq
    subst hq
    exact al_var (B' := f0) (r := 6) 8 rfl

/-- **A leaf at `ep`**, its facts at the leaf's state. -/
theorem to_ep (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ep.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' ep p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {ℓ pp : Nat} {A cur B : List Nat}
    (hP : PEP L ℓ m0 sizes xs A cur B e c sp pp (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ep (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  have e17 := e17_edge hA hok
  have e3 := e3_edge hA hok
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨hclo, ⟨e22, -, -, hperm, -⟩, -⟩, -, hpv, -, -, -, e30, -, e32, -, -, -, -⟩ := hP.1
  have e57 := hP.2
  have hpp := hpv.1
  have hll : ((cur.take pp).filter (qE sizes cur pp)).length ≤ pp := by
    have := List.length_filter_le (qE sizes cur pp) (cur.take pp)
    rw [List.length_take, Nat.min_eq_left hpp.le] at this
    exact this
  obtain ⟨hreg', hba'⟩ := ep_regs hpre hperm hclo e17 e22 hpv e57 (by omega)
  refine next_at hpre hS hA hcA frameCut_ep (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq) hP
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  change q ∈ clos2 ++ pvAl ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact clos2_al hpre (B := ep) rfl e17 hclo hk' q hq
    · exact pvAl_al (B := ep) rfl q hq
  simp only [dAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [base_of (B := ep) (r := 5) (j := 26) (n := 8) rfl, z0, BitVec.add_zero]
    show g' 30 = g' 26
    rw [e30, hpv.2]
  · rw [ev_add, ev_mul8, base_of (B := ep) (r := 6) (j := 57) (n := 8) rfl, z0, BitVec.add_zero]
    show g' 3 + g' 32 * BitVec.ofNat 64 8 = g' 57
    rw [e3, e32, e57, ofNat_mul8']

/-! ## The equal partition's start -/

/-- **The equal partition's start** (`eq0`): the scan from `cur`'s word `0` at the unrolled loop
(`e0`, at least four words before the pivot), the single-word loop (`f0`) or the pivot's turn (`ep`,
the pivot `cur`'s word `0`). The scratch's bounds check, the pivot's and the copy at `pp = n`
refuted. -/
theorem eq0_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) eq0
      (Pq rt σ S m0 eq0 (PEQ0 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) e0
        (Pq rt σ S m0 e0 (PA0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0 pp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) f0
        (Pq rt σ S m0 f0 (PB0W (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0 pp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ep
        (Pq rt σ S m0 ep (PEP L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨-, -, hreg, -, ⟨hlf, hℓ0, hpv, e28, -, e43, e44⟩⟩ := hA.p
  obtain ⟨hclo, ⟨e22, -, hv, hperm, -⟩, -⟩ := _root_.id hlf
  have hkeep := keeps_at hpre hS hA frameCut_eq0
  set E := eq0.envAt k g st.data with hE
  have hpe : PE E cur.length pp := pe_of hpre hA hlf hpv
  have hvc : UsizesAt st.data.dmem (g 22) cur := by
    rw [e22]; exact (UsizesAt.split (UsizesAt.split hv).1).2
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (cur.getD pp 0) :=
    Sort4.load_elem (show E.regions[5]? = some (g 22 + BitVec.ofNat 64 (8 * pp), 8) by
      rw [← hpv.2]; rfl) hvc hpv.1
  have hw := cur_word hpre hperm (getD_mem hpv.1)
  have hpanic : (E.load 5 0 8).toNat < (E.load 4 8 8).toNat := by
    rw [L5, load_slen hpre rfl hclo.2.2.2.1 hkeep, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw.2, Nat.mod_eq_of_lt (slen_lt hpre)]
    exact hw.1
  have hfr : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → LF L ℓ m0 sizes xs A cur B e c g st'.data :=
    fun hm hw => hlf.keep hpre fun a ha => frame_kept hpre hS hA frameCut_eq0 hm hw (a := a) ha
  have hfix : ∀ {σ'}, ([22, 23, 24, 25, 26, 18, 19, 20, 21] : List Nat).all
      (fun j => decide (sv σ' j = .var j)) = true → sv σ' 42 = .load 3 0 8 →
      ∀ j, j ∈ lfJ → gOf σ' E j = g j :=
    fun hf h42 => fix_c hpre rfl hclo hkeep hf h42
  have hg : ∀ {σ'}, ([22, 23, 24, 25, 26, 18, 19, 20, 21] : List Nat).all
      (fun j => decide (sv σ' j = .var j)) = true → sv σ' 42 = .load 3 0 8 →
      sv σ' 28 = .load 5 0 8 → sv σ' 43 = .load 4 0 8 → sv σ' 44 = .load 4 8 8 →
      sv σ' 30 = .var 22 → sv σ' 31 = add64 (.var 3) (.bin .mul .W64 (.var 23) (.lit 8)) →
      sv σ' 32 = .lit 0 → sv σ' 34 = ppS → StartG cur sizes sp pp g E (gOf σ' E) :=
    fun hf h42 h28 => startG_of hpre rfl hclo hkeep (hfix hf h42) ((gOf_sv h28).trans L5)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEq0
    ⟨trivial, rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (hpe.short hc.1).elim
  · exact (hpe.ppn hc.1).elim
  · -- the pivot `cur`'s word `0`: its turn (`ep`)
    have c' : posC.eval E = true := hc.2.1
    rw [hpe.pos] at c'
    obtain rfl : pp = 0 := of_decide_eq_true c'
    have hk' := keeps_leaf hpre hS hA frameCut_eq0 hreg.bornVS hm (ww_of_edgeOkF okEq0Ep).1
    have f : ∀ j, j ∈ [28, 43, 44] → gOf σEq0Ep E j = g j := fix_of (by decide)
    have hst : StartG cur sizes sp 0 g E (gOf σEq0Ep E) :=
      ⟨(f 28 (by decide)).trans e28, (f 43 (by decide)).trans e43, (f 44 (by decide)).trans e44,
        gOf_sv (s := .var 22) rfl, gOf_sv rfl, gOf_sv (s := .lit 0) rfl, gOf_sv rfl,
        hfix (by decide) rfl⟩
    refine .done _ (.inr (.inr (.inl ⟨_, to_ep hpre hS hA frameCut_eq0 hm hpc okEq0Ep hk'
      ⟨scan_start hpre hA (hfr hm wrEq0.2.2.1) hℓ0 hpv hst, ?_⟩⟩)))
    rw [gOf_sv (s := add64 (.var 3) (.bin .mul .W64 (.lit 0) (.lit 8))) rfl, ev_add,
      ev_mulLit (a := .lit 0) (y := 0) rfl, show (Sym.var 3).eval E = reg m0 .rdx from hA.fixed.regs .rdx,
      List.take_zero, List.filter_nil, List.length_nil]
  · exact (panic_false hc.1 hpanic).elim
  · -- fewer than four words before the pivot: the single-word loop (`f0`)
    have c' : posC.eval E = false := hc.2.1
    rw [hpe.pos] at c'
    have hk' := keeps_leaf hpre hS hA frameCut_eq0 hreg.bornVS hm (ww_of_edgeOkF okEq0F0).1
    have hst := hg (σ' := σEq0F0) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    exact .done _ (.inr (.inl ⟨_, to_f0 hpre hS hA frameCut_eq0 hm hpc okEq0F0 hk'
      ⟨scan_start hpre hA (hfr hm wrEq0.2.2.2.2.1) hℓ0 hpv hst, by
        rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 ppS (.lit 8))) rfl, ev_vAt hpe.2.2.1,
          hst.2.2.2.2.2.2.2 22 (by simp)]; rfl,
        Nat.pos_of_ne_zero (of_decide_eq_false c')⟩⟩))
  · exact (panic_false hc.1 hpanic).elim
  · -- at least four words before the pivot: the unrolled loop (`e0`)
    have c' : fourC.eval E = false := hc.2.1
    rw [hpe.four] at c'
    have hk' := keeps_leaf hpre hS hA frameCut_eq0 hreg.bornVS hm (ww_of_edgeOkF okEq0E0).1
    have hst := hg (σ' := σEq0E0) (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    exact .done _ (.inl ⟨_, to_e0 hpre hS hA frameCut_eq0 hm hpc okEq0E0 hk'
      ⟨scan_start hpre hA (hfr hm wrEq0.2.2.2.2.2.2) hℓ0 hpv hst, by
        rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64
            (Sym.ite (.not (.cmp .ult .W64 ppS (.lit 3))) (.bin .sub .W64 ppS (.lit 3)) (.lit 0))
            (.lit 8))) rfl,
          ev_vAt (ev_sat3 hpe.2.2.1 (by have := hpe.1; have := hpe.2.1; omega)),
          hst.2.2.2.2.2.2.2 22 (by simp)]; rfl,
        Nat.le_of_not_lt (of_decide_eq_false c')⟩⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
