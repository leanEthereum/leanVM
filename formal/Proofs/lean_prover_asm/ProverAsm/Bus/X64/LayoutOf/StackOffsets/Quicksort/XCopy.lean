module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.RqStep
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.EqStore4

/-!
# `quicksort`'s equal partition: the right part's copy and back to the loop

After `memcpy` of the equal partition's left part (`cp2`), the right part is copied back reversed by
sixteen, four and one words (`x16`, `x4`, `x1`), as the first partition's (`rev_store`), with `v`
past the left part at ghost 69. The left part is the pivot alone (an ancestor at most every word is
not below it, `leP_left`), so it is in place: the loop goes on with the right part as `cur`, no
ancestor and the limit less one, at its head (`lp`) or at the small sort (`ss`) (`XDone`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- **The equal partition's copy by sixteen words** (`x16`): the first partition's, `v` past the left
part (ghost 69). -/
def PX16 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW16 q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 69 = g 22 + BitVec.ofNat 64 (8 * (cur.filter q).length)

/-- **By four words** (`x4`) after `cc` words: the scratch's `4` words before the copied ones (ghosts
61, 67), `cc` (62), `v` past the left part (69), the multiple of `4` (65), `v`'s `4` words after the
copied ones (68). -/
def PX4 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRW q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 4)) ∧ g 62 = BitVec.ofNat 64 cc ∧
    g 69 = g 22 + BitVec.ofNat 64 (8 * (cur.filter q).length) ∧
    g 65 = BitVec.ofNat 64 (4 * ((cur.filter fun x => !q x).length / 4)) ∧ g 67 = g 61 ∧
    g 68 = g 22 + BitVec.ofNat 64 (8 * ((cur.filter q).length + cc)) ∧
    cc % 4 = 0 ∧ cc + 4 ≤ 4 * ((cur.filter fun x => !q x).length / 4)

/-- **By one word** (`x1`): the first partition's, `v` past the left part (ghost 69). -/
def PX1 [Kraken.Labels] (q : Nat → Bool) (L ℓ : Nat) (m0 : MachineData) (sizes xs A cur B : List Nat)
    (e c sp : BitVec 64) (pp cc : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PW1 q L ℓ m0 sizes xs A cur B e c sp pp cc g d ∧
    g 69 = g 22 + BitVec.ofNat 64 (8 * (cur.filter q).length)

theorem frameCut_x16 : FrameCut x16 := ⟨rfl, fun q hq => by simpa [x16, cpCut] using hq⟩
theorem frameCut_x4 : FrameCut x4 := ⟨rfl, fun q hq => by simpa [x4, cpCut] using hq⟩
theorem frameCut_x1 : FrameCut x1 := ⟨rfl, fun q hq => by simpa [x1, cpCut] using hq⟩

/-- `b + c - 8 M + 8 n` with the code's literal `c` for `-8 m`. -/
theorem lit_sub_words (b : BitVec 64) {n m M c : Nat} (h : M + m ≤ n)
    (hc : BitVec.ofNat 64 c = -(BitVec.ofNat 64 8 * BitVec.ofNat 64 m)) :
    b + BitVec.ofNat 64 c - BitVec.ofNat 64 (M * 8) + BitVec.ofNat 64 (n * 8) =
      b + BitVec.ofNat 64 (8 * (n - M - m)) := by
  rw [← lit_words_sub b h hc]
  ring

/-- The equal partition's left part, the pivot alone, sorted. -/
theorem keySort_eqP {sizes cur : List Nat} {pp : Nat}
    (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0]) :
    keySort sizes cur = cur.filter (qE sizes cur pp) ++
      keySort sizes (cur.filter fun x => !qE sizes cur pp x) := by
  rw [keySort_leP (cur.getD pp 0) cur]
  congr 1
  rw [hl1]
  exact keySort_short sizes (by simp)

/-- **The right part as `cur`**: `v` holds `(A ++ l) ++ R ++ B`, the left part `l` the pivot alone. -/
theorem sub_right [Kraken.Labels] {m0 : MachineData} {sizes xs A cur B : List Nat} {pp : Nat}
    {g g' : Nat → BitVec 64} {d : MachineData}
    (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    (h : SubW m0 sizes xs A cur B (rcopy (qE sizes cur pp) cur
      (cur.filter fun x => !qE sizes cur pp x).length) g d)
    (e22 : g' 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ cur.filter (qE sizes cur pp)).length))
    (e23 : g' 23 = BitVec.ofNat 64 (cur.filter fun x => !qE sizes cur pp x).length) :
    Sub m0 sizes xs (A ++ cur.filter (qE sizes cur pp)) (cur.filter fun x => !qE sizes cur pp x) B g' d := by
  obtain ⟨-, -, hv, hperm, hks⟩ := h
  rw [rcopy_all] at hv
  refine ⟨e22, e23, by simpa only [List.append_assoc] using hv, ?_, ?_⟩
  · have h1 := List.Perm.append_left A ((split_perm (qE sizes cur pp) cur).append_right B)
    simp only [List.append_assoc] at h1 hperm ⊢
    exact h1.trans hperm
  · rw [hks, keySort_eqP hl1]
    simp only [List.append_assoc]

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The equal partition's copy done**: the loop on the right part, at its head or the small sort,
or stopped. -/
def XDone (Stp : MachineState → Prop)
    (k : Nat) (rt : Runtime) (σ : RtState) (S L : Nat) (m0 : MachineData)
    (sizes xs : List Nat) (e c : BitVec 64) (ℓ pp : Nat) (A cur B : List Nat) (st : MachineState) :
    Prop :=
  (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L (ℓ - 1) m0 sizes xs
      (A ++ cur.filter (qE sizes cur pp)) (cur.filter fun x => !qE sizes cur pp x) B e c)) g st (rtRel σ.own)) ∨
    (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PSL m0 sizes xs
      (A ++ cur.filter (qE sizes cur pp)) (cur.filter fun x => !qE sizes cur pp x) B e c)) g st (rtRel σ.own)) ∨
    Stp st

/-- **A leaf at `x4`**, its facts at the leaf's state. -/
theorem to_x4 (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + x4.i)) {σ' : List (Nat × Sym)} {p : Nat}
    (hok : edgeOkF 18 σ' A' x4 p Sy (writable A') = true) (hk' : Keeps σ S m0 st'.data.dmem)
    {q : Nat → Bool} {ℓ pp cc : Nat} {A cur B : List Nat}
    (hP : PX4 q L ℓ m0 sizes xs A cur B e c sp pp cc (gOf σ' (A'.envAt k g st.data)) st'.data) :
    At2 k m0 128 (Out σ S m0) (Hv m0) x4 (Pq rt σ S m0 x4 (PX4 q L ℓ m0 sizes xs A cur B e c sp pp cc))
      (gOf σ' (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  set g' := gOf σ' (A'.envAt k g st.data) with hg'
  obtain ⟨⟨⟨-, ⟨-, -, -, hperm, -⟩, -⟩, -, hcr⟩, e61, e62, e69, -, e67, e68, -, hc4⟩ := _root_.id hP
  have hlr := List.length_eq_length_filter_add (l := cur) q
  have hrl : 4 * ((cur.filter fun x => !q x).length / 4) ≤ (cur.filter fun x => !q x).length :=
    Nat.mul_div_le _ _
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  refine to_cpc hpre hS hA hcA frameCut_x4 (by decide) rfl (w := 4) (by decide) rfl rfl (by decide) rfl
    hm hpc hok hk' hP.1 (e67.trans e61) e68 (by omega) (by omega) (fun a ha => ?_) hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine al_eq (j := 67) (n := 32) rfl ?_
    show g' 61 = g' 67 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e67]
  · refine al_eq (j := 68) (n := 32) rfl ?_
    rw [ev_add, ev_mul8]
    show g' 69 + g' 62 * BitVec.ofNat 64 8 = g' 68 + BitVec.ofInt 64 0
    rw [z0, BitVec.add_zero, e69, e62, e68, ofNat_mul8', addr_add, ← Nat.mul_add]

/-- **The copy done to the loop's head**: the right part as `cur`, from `33` words. -/
theorem x_lp (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + lp.i)) (hok : edgeOkF 18 σX16Lp A' lp 5 Sy (writable A') = true)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    (hP : PRW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
      (cur.filter fun x => !qE sizes cur pp x).length g st'.data)
    (e69 : g 69 = g 22 + BitVec.ofNat 64 (8 * (cur.filter (qE sizes cur pp)).length))
    (h33 : 33 ≤ (cur.filter fun x => !qE sizes cur pp x).length) :
    At2 k m0 128 (Out σ S m0) (Hv m0) lp (Pq rt σ S m0 lp (PLP L (ℓ - 1) m0 sizes xs
      (A ++ cur.filter (qE sizes cur pp)) (cur.filter fun x => !qE sizes cur pp x) B e c))
      (gOf σX16Lp (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hreg, -, -⟩ := hA.p
  obtain ⟨⟨hclo, hsub, -, e25, hℓ, hℓL, -, hℓ0, -⟩, e66, -⟩ := hP
  set E := A'.envAt k g st.data with hE
  set lft := cur.filter (qE sizes cur pp)
  set R := cur.filter fun x => !qE sizes cur pp x
  have hperm := hsub.2.2.2.1
  have hlen : (A ++ cur ++ B).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have hn := v_end hpre
  have hRl : R.length ≤ cur.length := List.length_filter_le _ _
  have hR64 : R.length < 2 ^ 64 := by omega
  have hk' := keeps_leaf hpre hS hA hcA hreg.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  have f : ∀ j, j ∈ [18, 19, 20, 21, 42] → gOf σX16Lp E j = g j := fix_of (by decide)
  have hclo' : Clo m0 e c (gOf σX16Lp E) := by
    obtain ⟨a, b, c', d', e'⟩ := hclo
    exact ⟨(f 18 (by decide)).trans a, (f 19 (by decide)).trans b, (f 20 (by decide)).trans c',
      (f 21 (by decide)).trans d', (f 42 (by decide)).trans e'⟩
  have g22 : gOf σX16Lp E 22 = g 69 := gOf_sv (s := .var 69) rfl
  have g23 : gOf σX16Lp E 23 = BitVec.ofNat 64 R.length := (gOf_sv (s := .var 66) rfl).trans e66
  have e22' : gOf σX16Lp E 22 = reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ lft).length) := by
    rw [g22, e69, hsub.1, addr_add, List.length_append, Nat.mul_add]
  have hs := sub_right hl1 hsub e22' g23
  have v66 : (Sym.var 66).eval E = BitVec.ofNat 64 R.length := e66
  have hq : (Sym.bin .shr .W64 (.var 66) (.lit 3)).eval E = BitVec.ofNat 64 (R.length / 8) :=
    ev_shr3 v66 hR64
  have e45 : gOf σX16Lp E 45 = gOf σX16Lp E 22 + BitVec.ofNat 64 (8 * (4 * (R.length / 8))) := by
    rw [gOf_sv (s := add64 (.var 69) (.bin .shl .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 5))) rfl,
      ev_add, ev_shl5 hq (by omega), g22]
    show g 69 + _ = _
    congr 2
    omega
  have e46 : gOf σX16Lp E 46 = gOf σX16Lp E 22 + BitVec.ofNat 64 (8 * (7 * (R.length / 8))) := by
    rw [gOf_sv (s := add64 (.var 69) (.bin .mul .W64 (.bin .shr .W64 (.var 66) (.lit 3)) (.lit 56))) rfl,
      ev_add, ev_mulLit hq, g22]
    show g 69 + _ = _
    congr 2
    omega
  have g25 : gOf σX16Lp E 25 = BitVec.ofNat 64 (ℓ - 1) :=
    (gOf_sv (s := lim1S) rfl).trans (ev_lim1 e25 hℓ0 hℓ)
  have g24 : gOf σX16Lp E 24 = 0 := gOf_sv (s := .lit 0) rfl
  obtain ⟨hreg', hba'⟩ := lp_regs hpre (cur := R) hs.2.2.2.1 (by omega) hclo' e17' hs.1 e45 e46
  refine next_at hpre hS hA hcA frameCut_lp (by decide) hm hpc hok hreg' hba' (fun q hq => ?_)
    (fun q hq => by cases hq)
    ⟨⟨hclo', hs, h33, g25, by omega, by omega, .inl g24⟩, e45, e46⟩
  set E' := lp.envAt k (gOf σX16Lp E) st'.data
  have h22' : E'.vars 22 = gOf σX16Lp E 22 := rfl
  have h23' : E'.vars 23 = BitVec.ofNat 64 R.length := g23
  change q ∈ clos2 ++ _ at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact clos2_al hpre (B := lp) rfl e17' hclo' hk' q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact al_var (B' := lp) (r := 5) 8 rfl
  · show vBS.eval E' = E'.base 6 + BitVec.ofInt 64 0
    rw [base_of (B := lp) (r := 6) (j := 45) (n := 8) rfl, ev_vBS h22' h23' (by omega), e45]
    exact (BitVec.add_zero _).symm
  · show vCS.eval E' = E'.base 7 + BitVec.ofInt 64 0
    rw [base_of (B := lp) (r := 7) (j := 46) (n := 8) rfl, ev_vCS h22' h23' (by omega), e46]
    exact (BitVec.add_zero _).symm

/-- **The copy done to the small sort**: the right part as `cur`, below `33` words. -/
theorem x_ss (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A' : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A' (Pq rt σ S m0 A' Q) g st (rtRel σ.own))
    (hcA : FrameCut A') (hm : Match (A'.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ss.i)) (hok : edgeOkF 18 σX16Ss A' ss 5 Sy (writable A') = true)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    (hP : PRW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp
      (cur.filter fun x => !qE sizes cur pp x).length g st'.data)
    (e69 : g 69 = g 22 + BitVec.ofNat 64 (8 * (cur.filter (qE sizes cur pp)).length))
    (h33 : (cur.filter fun x => !qE sizes cur pp x).length < 33) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PSL m0 sizes xs
      (A ++ cur.filter (qE sizes cur pp)) (cur.filter fun x => !qE sizes cur pp x) B e c))
      (gOf σX16Ss (A'.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hreg, -, -⟩ := hA.p
  obtain ⟨⟨hclo, hsub, hc33, -⟩, e66, -⟩ := hP
  set E := A'.envAt k g st.data with hE
  have hlr := List.length_eq_length_filter_add (l := cur) (qE sizes cur pp)
  have hl : (cur.filter (qE sizes cur pp)).length = 1 := by rw [hl1]; rfl
  have hk' := keeps_leaf hpre hS hA hcA hreg.bornVS hm (ww_of_edgeOkF hok).1
  have e17' := e17_edge hA hok
  have f : ∀ j, j ∈ [18, 19, 20, 21, 42] → gOf σX16Ss E j = g j := fix_of (by decide)
  have hclo' : Clo m0 e c (gOf σX16Ss E) := by
    obtain ⟨a, b, c', d', e'⟩ := hclo
    exact ⟨(f 18 (by decide)).trans a, (f 19 (by decide)).trans b, (f 20 (by decide)).trans c',
      (f 21 (by decide)).trans d', (f 42 (by decide)).trans e'⟩
  have e22' : gOf σX16Ss E 22 =
      reg m0 .rdi + BitVec.ofNat 64 (8 * (A ++ cur.filter (qE sizes cur pp)).length) := by
    rw [gOf_sv (s := .var 69) rfl]
    show g 69 = _
    rw [e69, hsub.1, addr_add, List.length_append, Nat.mul_add]
  have hs := sub_right hl1 hsub e22' ((gOf_sv (s := .var 66) rfl).trans e66)
  obtain ⟨hreg', hba'⟩ := rs0_regsOk hpre (B := ss) (g := gOf σX16Ss E) rfl (by decide) rfl e17' hclo'
  exact next_at hpre hS hA hcA frameCut_ss (by decide) hm hpc hok hreg' hba'
    (clos2_al hpre rfl e17' hclo' hk') (fun q hq => by cases hq) ⟨hclo', hs, by omega, by omega⟩

/-! ## The rounds -/

/-- **A round of the copy by sixteen words** (`x16`). -/
theorem x16_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp cc : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) x16
      (Pq rt σ S m0 x16 (PX16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x16
        (Pq rt σ S m0 x16 (PX16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x4
        (Pq rt σ S m0 x4 (PX4 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x1
        (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16))) g st (rtRel σ.own)) ∨
      XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hR, e61, e62, e63, e65, e64, e67, e68, hcm, hcb⟩, e69⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := x16.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qE sizes cur pp)).length
  set R := (cur.filter fun x => !qE sizes cur pp x).length
  have hM : 16 * (R / 16) ≤ R := Nat.mul_div_le _ _
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have v66 : (Sym.var 66).eval E = BitVec.ofNat 64 R := e66
  have cX : (SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E =
      decide (16 * (R / 16) = cc + 16) := by
    rw [ev_eq64, ev_add]
    show decide (g 64 = BitVec.ofNat 64 18446744073709551600 + g 62) = _
    rw [e64, e62, lit16]
    exact decide_eq_decide.mpr (neg_inj.trans (ofNat_inj' (by omega) (by omega)))
  have cE : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = decide (R = 16 * (R / 16)) :=
    ev_eqN e66 e65 (by omega) (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have c33 : (SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E = decide (R < 33) :=
    ev_ultN v66 rfl (by omega) (by decide)
  have c12 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E =
      decide (R % 16 < 4) := ev_and12 e66 (by omega)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 16)), 8 * 16) := by
    show (x16.regions g)[5]? = _
    rw [Cut.regions_get, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 16) := by
    show (x16.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 16)] = true → RevW Sy 16 →
      PRW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_x16 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX16
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) = true :=
      hc.1
    rw [cX] at h
    have hne : 16 * (R / 16) ≠ cc + 16 := by simpa using h
    have hP' := hround hm wrX16.1 revX16.1
    have hk' := keeps_leaf hpre hS hA frameCut_x16 hreg.bornVS hm (ww_of_edgeOkF okX16X16).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σX16X16 E j = g j := fix_of (by decide)
    have f' : ∀ j, j ∈ [61, 64, 65, 69] → gOf σX16X16 E j = g j := fix_of (by decide)
    have hw16 : PW16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16) (gOf σX16X16 E)
        st'.data := by
      refine ⟨hP'.ghosts f, (f' 61 (by decide)).trans e61, ?_, ?_, (f' 65 (by decide)).trans e65,
        (f' 64 (by decide)).trans e64, ?_, ?_, by omega, by omega⟩
      · rw [gOf_sv (s := add64 (.lit 18446744073709551600) (.var 62)) rfl, ev_add]
        show BitVec.ofNat 64 18446744073709551600 + g 62 = _
        rw [e62, lit16]
      · rw [gOf_sv (s := .bin .sub .W64 (.var 63) (.lit 18446744073709551488)) rfl, ev_sub,
          f 22 (by decide)]
        show g 63 - BitVec.ofNat 64 18446744073709551488 = _
        rw [e63, sub128, show 8 * (l + cc + 12) + 128 = 8 * (l + (cc + 16) + 12) by omega]
      · rw [gOf_sv (s := add64 (add64 (.var 61) (mul8 (add64 (.lit 18446744073709551600) (.var 62))))
          (.lit 18446744073709551520)) rfl, ev_add, ev_add, ev_mul8, ev_add]
        show g 61 + (BitVec.ofNat 64 18446744073709551600 + g 62) * BitVec.ofNat 64 8 +
          BitVec.ofNat 64 18446744073709551520 = _
        rw [e61, e62]
        exact loop16_67 _ (by omega)
      · rw [gOf_sv (s := add64 (.bin .sub .W64 (.var 63) (.lit 18446744073709551488))
          (.lit 18446744073709551520)) rfl, ev_add, ev_sub, f 22 (by decide)]
        show g 63 - BitVec.ofNat 64 18446744073709551488 + BitVec.ofNat 64 18446744073709551520 = _
        rw [e63, sub128_96, show 8 * (l + cc + 12) + 32 = 8 * (l + (cc + 16)) by omega]
    exact .done _ (.inl ⟨_, to_c16 hpre hS hA frameCut_x16 frameCut_x16 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okX16X16 hk' hw16
      ⟨hw16, (f' 69 (by decide)).trans (by rw [e69, f 22 (by decide)])⟩⟩)
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done, from `33` words: the loop's head
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.2.1
    rw [c33] at h1; rw [cE] at h2; rw [cX] at h3'
    have hR33 : 33 ≤ R := by simpa using h1
    have hRM : R = 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrX16.2.2.1 revX16.2.2.1
    rw [show cc + 16 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inr (.inl ⟨_, x_lp hpre hS hA frameCut_x16 hm hpc okX16Lp hl1 hP' e69 hR33⟩))))
  · -- the copy done, below `33` words: the small sort
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.2.1
    rw [c33] at h1; rw [cE] at h2; rw [cX] at h3'
    have hR33 : R < 33 := by simpa using h1
    have hRM : R = 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrX16.2.2.2.1 revX16.2.2.2.1
    rw [show cc + 16 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inr (.inr (.inl ⟨_, x_ss hpre hS hA frameCut_x16 hm hpc okX16Ss hl1 hP' e69
      hR33⟩)))))
  · -- fewer than four words left: the copy by one word
    have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = false := hc.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.1
    rw [c12] at h1; rw [cE] at h2; rw [cX] at h3'
    have hRM : R ≠ 16 * (R / 16) := by simpa using h2
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrX16.2.2.2.2.1 revX16.2.2.2.2.1
    have hk' := keeps_leaf hpre hS hA frameCut_x16 hreg.bornVS hm (ww_of_edgeOkF okX16X1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66, 69] → gOf σX16X1 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 16) := by rw [← hMc]; exact e65
    have v61 : gOf σX16X1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 16) - 1)) := by
      rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_sub,
        ev_shl3, ev_add, ev_mulLit v23, h3, v65, ← BitVec.ofNat_mul]
      exact lit_sub_words _ (by omega) rfl
    have hw1 : PW1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 16) (gOf σX16X1 E) st'.data := by
      refine ⟨hP'.ghosts (fun j hj => f j (List.mem_append.mpr ((List.mem_append.mp hj).imp _root_.id
        fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))), v61, ?_, ?_,
        ?_, by omega⟩
      · rw [gOf_sv (s := add64 (.var 65) (.var 32)) rfl, ev_add, v65, v32, ← BitVec.ofNat_add,
          Nat.add_comm]
      · rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551608))
          (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
        exact (gOf_sv (σ' := σX16X1) (j := 61) rfl).symm
      · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 65) (.var 32)) (.lit 8))) rfl, ev_add,
          ev_mulLit (y := l + (cc + 16)) (by rw [ev_add, v65, v32, ← BitVec.ofNat_add, Nat.add_comm]),
          f 22 (by decide), Nat.mul_comm]
        rfl
    refine .done _ (.inr (.inr (.inl ⟨_, to_c1 hpre hS hA frameCut_x16 frameCut_x1 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okX16X1 hk' hw1 ⟨hw1, (f 69 (by simp)).trans (by rw [e69, f 22 (by simp)])⟩⟩)))
  · -- four words or more left: the copy by four words
    have h1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 66) (.lit 12)) (.lit 0)).eval E = false := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 64) (add64 (.lit 18446744073709551600) (.var 62))).eval E) =
      false := hc.2.2.1
    rw [c12] at h1; rw [cX] at h3'
    have h4 : ¬R % 16 < 4 := by simpa using h1
    have hMc : 16 * (R / 16) = cc + 16 := by simpa using h3'
    have hP' := hround hm wrX16.2.2.2.2.2 revX16.2.2.2.2.2
    have hk' := keeps_leaf hpre hS hA frameCut_x16 hreg.bornVS hm (ww_of_edgeOkF okX16X4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66, 69] → gOf σX16X4 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 16) := by rw [← hMc]; exact e65
    have v61 : gOf σX16X4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 16) - 4)) := by
      rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 65) (.lit 8))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_sub,
        ev_mulLit v65, ev_add, ev_mulLit v23, h3]
      exact lit_sub_words _ (by omega) rfl
    refine .done _ (.inr (.inl ⟨_, to_x4 hpre hS hA frameCut_x16 hm hpc okX16X4 hk'
      ⟨hP'.ghosts (fun j hj => f j (List.mem_append.mpr ((List.mem_append.mp hj).imp _root_.id
        fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))), v61, ?_,
            (f 69 (by simp)).trans (by rw [e69, f 22 (by simp)]), ?_,
        ?_, ?_, by omega, by omega⟩⟩))
    · rw [gOf_sv (s := .var 65) rfl]; exact v65
    · rw [gOf_sv (s := .bin .and .W64 (.var 66) (.lit 18446744073709551612)) rfl, ev_and, v66,
        show (Sym.lit 18446744073709551612).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2) from rfl,
        and_low (by omega) (by decide)]
      rfl
    · rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 65) (.lit 8))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
      exact (gOf_sv (σ' := σX16X4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 69) (.bin .mul .W64 (.var 65) (.lit 8))) rfl, ev_add, ev_mulLit v65,
        f 22 (by simp)]
      show g 69 + _ = _
      rw [e69]
      exact words_add _ _ _

/-- **A round of the copy by four words** (`x4`). -/
theorem x4_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp cc : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) x4
      (Pq rt σ S m0 x4 (PX4 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x4
        (Pq rt σ S m0 x4 (PX4 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4))) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x1
        (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4))) g st (rtRel σ.own)) ∨
      XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨hR, e61, e62, e69, e65, e67, e68, hcm, hcb⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := x4.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qE sizes cur pp)).length
  set R := (cur.filter fun x => !qE sizes cur pp x).length
  have hM : 4 * (R / 4) ≤ R := Nat.mul_div_le _ _
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have v62 : (Sym.var 62).eval E = BitVec.ofNat 64 cc := e62
  have v66 : (Sym.var 66).eval E = BitVec.ofNat 64 R := e66
  have v4 : (add64 (.lit 4) (.var 62)).eval E = BitVec.ofNat 64 (cc + 4) := by
    rw [ev_add, v62]
    show BitVec.ofNat 64 4 + _ = _
    rw [← BitVec.ofNat_add, Nat.add_comm]
  have cX : (SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E =
      decide (4 * (R / 4) = cc + 4) := ev_eqN e65 v4 (by omega) (by omega)
  have cE : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = decide (R = 4 * (R / 4)) :=
    ev_eqN e66 e65 (by omega) (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have c33 : (SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E = decide (R < 33) :=
    ev_ultN v66 rfl (by omega) (by decide)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 4)), 8 * 4) := by
    show (x4.regions g)[5]? = _
    rw [Cut.regions_get, ← e61, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 4) := by
    show (x4.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 4)] = true → RevW Sy 4 →
      PRW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_x4 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX4
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = true := hc.1
    rw [cX] at h
    have hne : 4 * (R / 4) ≠ cc + 4 := by simpa using h
    have hP' := hround hm wrX4.1 revX4.1
    have hk' := keeps_leaf hpre hS hA frameCut_x4 hreg.bornVS hm (ww_of_edgeOkF okX4X4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66] → gOf σX4X4 E j = g j := fix_of (by decide)
    have f' : ∀ j, j ∈ [65, 69] → gOf σX4X4 E j = g j := fix_of (by decide)
    have v61 : gOf σX4X4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 4) - 4)) := by
      rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 61)) rfl, ev_add]
      show BitVec.ofNat 64 18446744073709551584 + g 61 = _
      have h8 : cc + 8 ≤ n := by omega
      rw [e61, lit_add _ (x := 8 * (n - cc - 4)) (m := 32) (c := 18446744073709551584) (by omega) rfl,
        show 8 * (n - cc - 4) - 32 = 8 * (n - (cc + 4) - 4) by omega]
    refine .done _ (.inl ⟨_, to_x4 hpre hS hA frameCut_x4 hm hpc okX4X4 hk'
      ⟨hP'.ghosts f, v61, ?_, (f' 69 (by decide)).trans (by rw [e69, f 22 (by decide)]),
        (f' 65 (by decide)).trans e65, ?_, ?_, by omega, by omega⟩⟩)
    · rw [gOf_sv (s := add64 (.lit 4) (.var 62)) rfl, v4]
    · rw [gOf_sv (s := add64 (.lit 18446744073709551584) (.var 61)) rfl]
      exact (gOf_sv (σ' := σX4X4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (.var 69) (.bin .mul .W64 (add64 (.lit 4) (.var 62)) (.lit 8))) rfl, ev_add,
        ev_mulLit v4, f 22 (by decide)]
      show g 69 + _ = _
      rw [e69]
      exact words_add _ _ _
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done, from `33` words: the loop's head
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = true := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.2.2.1
    rw [c33] at h1; rw [cE] at h2; rw [cX] at h3'
    have hR33 : 33 ≤ R := by simpa using h1
    have hRM : R = 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrX4.2.2.1 revX4.2.2.1
    rw [show cc + 4 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inl ⟨_, x_lp hpre hS hA frameCut_x4 hm hpc okX4Lp hl1 hP' e69 hR33⟩)))
  · -- the copy done, below `33` words: the small sort
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = false := hc.1
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = true := hc.2.2.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.2.2.1
    rw [c33] at h1; rw [cE] at h2; rw [cX] at h3'
    have hR33 : R < 33 := by simpa using h1
    have hRM : R = 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrX4.2.2.2.1 revX4.2.2.2.1
    rw [show cc + 4 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inr (.inl ⟨_, x_ss hpre hS hA frameCut_x4 hm hpc okX4Ss hl1 hP' e69 hR33⟩))))
  · -- one to three words left: the copy by one word
    have h2 : (SBool.cmp .eq .W64 (.var 66) (.var 65)).eval E = false := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 65) (add64 (.lit 4) (.var 62))).eval E) = false := hc.2.1
    rw [cE] at h2; rw [cX] at h3'
    have hRM : R ≠ 4 * (R / 4) := by simpa using h2
    have hMc : 4 * (R / 4) = cc + 4 := by simpa using h3'
    have hP' := hround hm wrX4.2.2.2.2 revX4.2.2.2.2
    have hk' := keeps_leaf hpre hS hA frameCut_x4 hreg.bornVS hm (ww_of_edgeOkF okX4X1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66, 69] → gOf σX4X1 E j = g j := fix_of (by decide)
    have v65 : (Sym.var 65).eval E = BitVec.ofNat 64 (cc + 4) := by rw [← hMc]; exact e65
    have v61 : gOf σX4X1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 4) - 1)) := by
      rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_sub,
        ev_shl3, ev_add, ev_mulLit v23, h3, v65, ← BitVec.ofNat_mul]
      exact lit_sub_words _ (by omega) rfl
    have hw1 : PW1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 4) (gOf σX4X1 E) st'.data := by
      refine ⟨hP'.ghosts (fun j hj => f j (List.mem_append.mpr ((List.mem_append.mp hj).imp _root_.id
        fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))), v61, ?_, ?_,
        ?_, by omega⟩
      · rw [gOf_sv (s := add64 (.var 65) (.var 32)) rfl, ev_add, v65, v32, ← BitVec.ofNat_add,
          Nat.add_comm]
      · rw [gOf_sv (s := add64 (.bin .sub .W64 (add64 (.var 3) (.lit 18446744073709551608))
          (.bin .shl .W64 (.var 65) (.lit 3))) (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
        exact (gOf_sv (σ' := σX4X1) (j := 61) rfl).symm
      · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 65) (.var 32)) (.lit 8))) rfl, ev_add,
          ev_mulLit (y := l + (cc + 4)) (by rw [ev_add, v65, v32, ← BitVec.ofNat_add, Nat.add_comm]),
          f 22 (by decide), Nat.mul_comm]
        rfl
    refine .done _ (.inr (.inl ⟨_, to_c1 hpre hS hA frameCut_x4 frameCut_x1 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okX4X1 hk' hw1 ⟨hw1, (f 69 (by simp)).trans (by rw [e69, f 22 (by simp)])⟩⟩))

/-- **A round of the copy by one word** (`x1`). -/
theorem x1_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp cc : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) x1
      (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x1
        (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 1))) g st (rtRel σ.own)) ∨
      XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B st) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨⟨hR, e61, e62, e67, e68, hcb⟩, e69⟩ := hP
  obtain ⟨e23, e32, e66, hn, hlr, -⟩ := rw_counts hpre hR
  set E := x1.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qE sizes cur pp)).length
  set R := (cur.filter fun x => !qE sizes cur pp x).length
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have v62 : (Sym.var 62).eval E = BitVec.ofNat 64 (l + cc) := e62
  have v66 : (Sym.var 66).eval E = BitVec.ofNat 64 R := e66
  have v621 : (add64 (.var 62) (.lit 1)).eval E = BitVec.ofNat 64 (l + cc + 1) := by
    rw [ev_add, v62]
    show _ + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]
  have cX : (SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E = decide (n = l + cc + 1) :=
    ev_eqN v23 v621 hn (by omega)
  have cU : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = decide (n < l) := ev_ultN v23 v32 hn (by omega)
  have c33 : (SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E = decide (R < 33) :=
    ev_ultN v66 rfl (by omega) (by decide)
  have r5 : E.regions[5]? = some (reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - cc - 1)), 8 * 1) := by
    show (x1.regions g)[5]? = _
    rw [Cut.regions_get, ← e61, ← e67]; rfl
  have r6 : E.regions[6]? = some (g 22 + BitVec.ofNat 64 (8 * (l + cc)), 8 * 1) := by
    show (x1.regions g)[6]? = _
    rw [Cut.regions_get, ← e68]; rfl
  have hround : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128), (6, 0, 8 * 1)] = true → RevW Sy 1 →
      PRW (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 1) g st'.data :=
    fun hm hw hW => rev_store hpre hS hA frameCut_x1 hm hw hW hR (by omega) r5 r6
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX1 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- another round
    have h : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = true := hc.1
    rw [cX] at h
    have hne : n ≠ l + cc + 1 := by simpa using h
    have hP' := hround hm wrX1.1 revX1.1
    have hk' := keeps_leaf hpre hS hA frameCut_x1 hreg.bornVS hm (ww_of_edgeOkF okX1X1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44, 66, 69] → gOf σX1X1 E j = g j := fix_of (by decide)
    have v61 : gOf σX1X1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (cur.length - (cc + 1) - 1)) := by
      rw [gOf_sv (s := add64 (.lit 18446744073709551608) (.var 61)) rfl, ev_add]
      show BitVec.ofNat 64 18446744073709551608 + g 61 = _
      have h2 : cc + 2 ≤ n := by omega
      rw [e61, lit_add _ (x := 8 * (n - cc - 1)) (m := 8) (c := 18446744073709551608) (by omega) rfl,
        show 8 * (n - cc - 1) - 8 = 8 * (n - (cc + 1) - 1) by omega]
    have hw1 : PW1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp (cc + 1) (gOf σX1X1 E) st'.data := by
      refine ⟨hP'.ghosts (fun j hj => f j (List.mem_append.mpr ((List.mem_append.mp hj).imp _root_.id
        fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; omega))), v61, ?_, ?_,
        ?_, by omega⟩
      · rw [gOf_sv (s := add64 (.var 62) (.lit 1)) rfl, v621, Nat.add_assoc]
      · rw [gOf_sv (s := add64 (.lit 18446744073709551608) (.var 61)) rfl]
        exact (gOf_sv (σ' := σX1X1) (j := 61) rfl).symm
      · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (add64 (.var 62) (.lit 1)) (.lit 8))) rfl, ev_add,
          ev_mulLit v621, f 22 (by decide), show (l + cc + 1) * 8 = 8 * (l + (cc + 1)) by omega]
        rfl
    refine .done _ (.inl ⟨_, to_c1 hpre hS hA frameCut_x1 frameCut_x1 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okX1X1 hk' hw1 ⟨hw1, (f 69 (by simp)).trans (by rw [e69, f 22 (by simp)])⟩⟩)
  · -- `n < l`: refuted
    have h : (SBool.cmp .ult .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [cU] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- the copy done, from `33` words: the loop's head
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = true := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = false := hc.2.2.1
    rw [c33] at h1; rw [cX] at h3'
    have hR33 : 33 ≤ R := by simpa using h1
    have hMc : n = l + cc + 1 := by simpa using h3'
    have hP' := hround hm wrX1.2.2.1 revX1.2.2.1
    rw [show cc + 1 = R by omega] at hP'
    exact .done _ (.inr (.inl ⟨_, x_lp hpre hS hA frameCut_x1 hm hpc okX1Lp hl1 hP' e69 hR33⟩))
  · -- the copy done, below `33` words: the small sort
    have h1 : (!(SBool.cmp .ult .W64 (.var 66) (.lit 33)).eval E) = false := hc.1
    have h3' : (!(SBool.cmp .eq .W64 (.var 23) (add64 (.var 62) (.lit 1))).eval E) = false := hc.2.2.1
    rw [c33] at h1; rw [cX] at h3'
    have hR33 : R < 33 := by simpa using h1
    have hMc : n = l + cc + 1 := by simpa using h3'
    have hP' := hround hm wrX1.2.2.2 revX1.2.2.2
    rw [show cc + 1 = R by omega] at hP'
    exact .done _ (.inr (.inr (.inl ⟨_, x_ss hpre hS hA frameCut_x1 hm hpc okX1Ss hl1 hP' e69 hR33⟩)))

/-! ## The loops -/

/-- **The copy by one word** runs to the copy's end. -/
theorem x1_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0]) :
    ∀ d cc, (cur.filter fun x => !qE sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) x1
        (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.1.2.2.2.2.2
    refine Eventually.bind (x1_step (Stp := Stp) hp hS hpre hl1 hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 1) rfl hA'
    · exact .done _ h

/-- **The copy by four words** runs to the copy's end. -/
theorem x4_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0]) :
    ∀ d cc, (cur.filter fun x => !qE sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) x4
        (Pq rt σ S m0 x4 (PX4 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.2.2.2.2.2.2.2
    have hM : 4 * ((cur.filter fun x => !qE sizes cur pp x).length / 4) ≤
        (cur.filter fun x => !qE sizes cur pp x).length := Nat.mul_div_le _ _
    refine Eventually.bind (x4_step (Stp := Stp) hp hS hpre hl1 hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 4) rfl hA'
    · exact x1_loop hp hS hpre hl1 _ (cc + 4) rfl hA'
    · exact .done _ h

/-- **The copy by sixteen words** runs to the copy's end. -/
theorem x16_loop (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0]) :
    ∀ d cc, (cur.filter fun x => !qE sizes cur pp x).length - cc = d → ∀ {g : Nat → BitVec 64}
      {st : MachineState}, At2 k m0 128 (Out σ S m0) (Hv m0) x16
        (Pq rt σ S m0 x16 (PX16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp cc)) g st (rtRel σ.own) →
      Eventually (step1 Host.exe) (XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B) st := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro cc hd g st hA
    have hcb := hA.p.2.2.2.2.1.2.2.2.2.2.2.2.2.2
    have hM : 16 * ((cur.filter fun x => !qE sizes cur pp x).length / 16) ≤
        (cur.filter fun x => !qE sizes cur pp x).length := Nat.mul_div_le _ _
    refine Eventually.bind (x16_step (Stp := Stp) hp hS hpre hl1 hA) fun st' h => ?_
    rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | ⟨g', hA'⟩ | h
    · exact ih _ (by omega) (cc + 16) rfl hA'
    · exact x4_loop hp hS hpre hl1 _ (cc + 16) rfl hA'
    · exact x1_loop hp hS hpre hl1 _ (cc + 16) rfl hA'
    · exact .done _ h

/-! ## After the left part's copy -/

/-- **After the equal partition's left part's copy** (`cp2`): the right part's reversed copy by
sixteen, four or one words. The left part is the pivot alone, shorter than `cur`: the return is
refuted. -/
theorem cp2_step (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) cp2
      (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x16
        (Pq rt σ S m0 x16 (PX16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x4
        (Pq rt σ S m0 x4 (PX4 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x1
        (Pq rt σ S m0 x1 (PX1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0)) g st (rtRel σ.own))) st := by
  obtain ⟨-, -, hreg, -, hP⟩ := hA.p
  obtain ⟨e23, e32, hn, hlr⟩ := cp_counts hpre hP
  have h33 := hP.2.2.1
  set E := cp2.envAt k g st.data with hE
  set n := cur.length
  set l := (cur.filter (qE sizes cur pp)).length
  set R := (cur.filter fun x => !qE sizes cur pp x).length
  have hl : l = 1 := by simp only [l, hl1]; rfl
  have h3 : (Sym.var 3).eval E = reg m0 .rdx := hA.fixed.regs .rdx
  have v23 : (Sym.var 23).eval E = BitVec.ofNat 64 n := e23
  have v32 : (Sym.var 32).eval E = BitVec.ofNat 64 l := e32
  have hsub : (Sym.bin .sub .W64 (.var 23) (.var 32)).eval E = BitVec.ofNat 64 R := by
    rw [ev_rlen e23 e32 (by omega)]; congr 1; omega
  have c16 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 16)).eval E = decide (R < 16) :=
    ev_ultN hsub rfl (by omega) (by decide)
  have c4 : (SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 4)).eval E = decide (R < 4) :=
    ev_ultN hsub rfl (by omega) (by decide)
  have hkept : ∀ {st' : MachineState} {Sy : SState}, Match E Sy st'.data →
      writesWithin Sy [(0, 0, 128)] = true → ∀ a, VS m0 a → st'.data.dmem.get? a = st.data.dmem.get? a :=
    fun hm hw a ha => frame_kept hpre hS hA frameCut_cp2 hm hw ha
  have v69 : ∀ {σ' : List (Nat × Sym)}, sv σ' 69 = add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)) →
      sv σ' 22 = .var 22 → gOf σ' E 69 = gOf σ' E 22 + BitVec.ofNat 64 (8 * l) := fun h h22 => by
    rw [gOf_sv h, gOf_sv h22, ev_add, ev_mulLit v32, Nat.mul_comm]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCp2
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n = l`: refuted
    have h : (SBool.cmp .eq .W64 (.var 23) (.var 32)).eval E = true := hc.1
    rw [ev_eqN v23 v32 hn (by omega)] at h
    exact absurd (of_decide_eq_true h) (by omega)
  · -- sixteen words or more
    have h1 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 16)).eval E) = true := hc.1
    rw [c16] at h1
    have hR16 : 16 ≤ R := by simpa using h1
    have hk' := keeps_leaf hpre hS hA frameCut_cp2 hreg.bornVS hm (ww_of_edgeOkF okCp2X16).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp2X16 E j = g j := fix_of (by decide)
    have h66 : gOf σCp2X16 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have hand : (Sym.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)).eval E =
        BitVec.ofNat 64 (16 * (R / 16)) := by
      rw [ev_and, hsub, show (Sym.lit 18446744073709551600).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 4) from rfl,
        and_low (by omega) (by decide)]
      rfl
    have e22' : gOf σCp2X16 E 22 = g 22 := f 22 (by decide)
    have hvl : (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))).eval E =
        g 22 + BitVec.ofNat 64 (8 * l) := by
      rw [ev_add, ev_mulLit v32, Nat.mul_comm]; rfl
    have hw16 : PW16 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0 (gOf σCp2X16 E) st'.data := by
      refine ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm wrCp2.2.1), ?_, ?_, ?_,
        (gOf_sv (s := .bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551600)) rfl).trans hand,
        ?_, ?_, ?_, rfl, by omega⟩
      · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
          (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3]
        exact add_lit_words _ (by omega) rfl
      · rw [gOf_sv (s := .lit 0) rfl]; rfl
      · rw [gOf_sv (s := add64 (.lit 96) (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))) rfl,
          ev_add, hvl, e22']
        show BitVec.ofNat 64 96 + _ = _
        rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * l + 96 = 8 * (l + 0 + 12) by omega]
      · rw [gOf_sv (s := .un .neg .W64 (.bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32))
          (.lit 18446744073709551600))) rfl, ev_neg, hand]
      · rw [gOf_sv (s := add64 (add64 (add64 (add64 (.var 3)
          (.lit 18446744073709551584)) (.bin .mul .W64 (.var 23) (.lit 8))) (.bin .mul .W64 (.lit 0) (.lit 8)))
          (.lit 18446744073709551520)) rfl, ev_add, ev_add, ev_add, ev_add, ev_mulLit v23,
          ev_mulLit (a := .lit 0) (y := 0) rfl, h3]
        show reg m0 .rdx + BitVec.ofNat 64 18446744073709551584 + BitVec.ofNat 64 (n * 8) +
          BitVec.ofNat 64 (0 * 8) + BitVec.ofNat 64 18446744073709551520 = _
        rw [add_lit_words _ (m := 4) (c := 18446744073709551584) (by omega) rfl, Nat.zero_mul,
          show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
          add_lit _ (m := 96) (c := 18446744073709551520) (by omega) rfl,
          show 8 * (n - 4) - 96 = 8 * (cur.length - 0 - 16) by omega]
      · rw [gOf_sv (s := add64 (add64 (.lit 96) (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))))
          (.lit 18446744073709551520)) rfl, ev_add, ev_add, hvl, e22']
        show BitVec.ofNat 64 96 + _ + BitVec.ofNat 64 18446744073709551520 = _
        rw [show BitVec.ofNat 64 18446744073709551520 = -BitVec.ofNat 64 96 from rfl, Nat.add_zero]
        ring
    exact .done _ (.inl ⟨_, to_c16 hpre hS hA frameCut_cp2 frameCut_x16 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okCp2X16 hk' hw16 ⟨hw16, (v69 rfl rfl).trans (by rw [e22'])⟩⟩)
  · -- four to fifteen words
    have h2 : (!(SBool.cmp .ult .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 4)).eval E) = true := hc.2.1
    rw [c4] at h2
    have hR4 : 4 ≤ R := by simpa using h2
    have hk' := keeps_leaf hpre hS hA frameCut_cp2 hreg.bornVS hm (ww_of_edgeOkF okCp2X4).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp2X4 E j = g j := fix_of (by decide)
    have h66 : gOf σCp2X4 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have v61 : gOf σCp2X4 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n - 0 - 4)) := by
      rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3, Nat.sub_zero]
      exact add_lit_words _ (by omega) rfl
    refine .done _ (.inr (.inl ⟨_, to_x4 hpre hS hA frameCut_cp2 hm hpc okCp2X4 hk'
      ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm wrCp2.2.2.1), v61, ?_,
        (v69 rfl rfl).trans (by rw [f 22 (by decide)]), ?_, ?_, ?_, rfl, by omega⟩⟩))
    · rw [gOf_sv (s := .lit 0) rfl]; rfl
    · rw [gOf_sv (s := .bin .and .W64 (.bin .sub .W64 (.var 23) (.var 32)) (.lit 18446744073709551612)) rfl,
        ev_and, hsub, show (Sym.lit 18446744073709551612).eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ 2) from rfl,
        and_low (by omega) (by decide)]
      rfl
    · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551584))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
      exact (gOf_sv (σ' := σCp2X4) (j := 61) rfl).symm
    · rw [gOf_sv (s := add64 (add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8)))
        (.bin .mul .W64 (.lit 0) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v32,
        ev_mulLit (a := .lit 0) (y := 0) rfl, f 22 (by decide), Nat.zero_mul,
        show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero, Nat.mul_comm]
      rfl
  · -- one to three words
    have hk' := keeps_leaf hpre hS hA frameCut_cp2 hreg.bornVS hm (ww_of_edgeOkF okCp2X1).1
    have f : ∀ j, j ∈ lfJ ++ [28, 32, 43, 44] → gOf σCp2X1 E j = g j := fix_of (by decide)
    have h66 : gOf σCp2X1 E 66 = BitVec.ofNat 64 R :=
      (gOf_sv (s := .bin .sub .W64 (.var 23) (.var 32)) rfl).trans hsub
    have v61 : gOf σCp2X1 E 61 = reg m0 .rdx + BitVec.ofNat 64 (8 * (n - 0 - 1)) := by
      rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551608))
        (.bin .mul .W64 (.var 23) (.lit 8))) rfl, ev_add, ev_add, ev_mulLit v23, h3, Nat.sub_zero]
      exact add_lit_words _ (by omega) rfl
    have hw1 : PW1 (qE sizes cur pp) L ℓ m0 sizes xs A cur B e c sp pp 0 (gOf σCp2X1 E) st'.data := by
      refine ⟨(PRW.of_pcp hP f h66).keep hpre (hkept hm wrCp2.2.2.2), v61, ?_, ?_, ?_, by omega⟩
      · rw [gOf_sv (s := .var 32) rfl, Nat.add_zero]; exact e32
      · rw [gOf_sv (s := add64 (add64 (.var 3) (.lit 18446744073709551608))
          (.bin .mul .W64 (.var 23) (.lit 8))) rfl]
        exact (gOf_sv (σ' := σCp2X1) (j := 61) rfl).symm
      · rw [gOf_sv (s := add64 (.var 22) (.bin .mul .W64 (.var 32) (.lit 8))) rfl, ev_add,
          ev_mulLit v32, f 22 (by decide), Nat.add_zero, Nat.mul_comm]
        rfl
    exact .done _ (.inr (.inr ⟨_, to_c1 hpre hS hA frameCut_cp2 frameCut_x1 (by decide) rfl rfl rfl
      (by decide) rfl hm hpc okCp2X1 hk' hw1 ⟨hw1, (v69 rfl rfl).trans (by rw [f 22 (by decide)])⟩⟩))

/-- **After the equal partition's left part's copy** (`cp2`): the right part's copy runs to its end,
the loop on the right part. -/
theorem cp2_done (hp : Placed code k) (hS : 128 ≤ S) (hpre : QuicksortPre rt S σ L sizes xs e c sp m0)
    {ℓ pp : Nat} {A cur B : List Nat} (hl1 : cur.filter (qE sizes cur pp) = [cur.getD pp 0])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) cp2
      (Pq rt σ S m0 cp2 (PCP2 L ℓ m0 sizes xs A cur B e c sp pp)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (XDone Stp k rt σ S L m0 sizes xs e c ℓ pp A cur B) st := by
  refine Eventually.bind (cp2_step hp hS hpre hl1 hA) fun st' h => ?_
  rcases h with ⟨g', hA'⟩ | ⟨g', hA'⟩ | ⟨g', hA'⟩
  · exact x16_loop hp hS hpre hl1 _ 0 rfl hA'
  · exact x4_loop hp hS hpre hl1 _ 0 rfl hA'
  · exact x1_loop hp hS hpre hl1 _ 0 rfl hA'

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
