module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Ins2

/-!
# `quicksort`'s small sort: from the presort to the insertions

When the presort is done (`k6`: `8` words of each half, `j2`: `4`, `t1`: `1`), the code inserts the
first half's other words (`ia`), else the second half's (`ja`), else merges the halves (`x`).
`to_ia` and `to_ja` take a leaf of any cut to the insertions' heads, `pres_x` a leaf of a cut
without born regions through the final merge. `t1`'s leaves first copy `v[0]` and `v[n / 2]` to the
scratch's words `0` and `n / 2` (`t1_leaf`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_k6 : FrameCut k6 := ⟨rfl, fun q hq => by simpa [k6, smallCut] using hq⟩
theorem frameCut_j2 : FrameCut j2 := ⟨rfl, fun q hq => by simpa [j2, j1] using hq⟩

/-- One word of `xs`, sorted. -/
theorem keySort_W1 (sizes : List Nat) {xs : List Nat} {o : Nat} (h : o < xs.length) :
    keySort sizes (W xs o 1) = [xs.getD o 0] := by
  rw [keySort_short sizes (by simp), W, List.drop_eq_getElem_cons h, List.take_succ_cons,
    List.take_zero, getD_eq h]

/-! ## The conditions on the halves -/

section
variable [Kraken.Labels] {E : Env} {n : Nat}

theorem cond_half (h : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {p : Nat} (hp : p < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit p) half).eval E = decide (p < n / 2) := by
  show CmpOp.apply .ult .W64 (BitVec.ofNat 64 p) (half.eval E) = _
  rw [ev_half h hn, ult_nat hp (by omega)]

/-- `n - n / 2`, the second half's length. -/
theorem ev_rest (h : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (Sym.bin .sub .W64 (.var 23) half).eval E = BitVec.ofNat 64 (n - n / 2) := by
  show BinOp.apply .sub .W64 (E.vars 23) (half.eval E) = _
  have hs : BitVec.ofNat 64 n = BitVec.ofNat 64 (n - n / 2) + BitVec.ofNat 64 (n / 2) := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel (Nat.div_le_self _ _)]
  rw [ev_half h hn, h, Coarsen.sub64, hs, BitVec.add_sub_cancel]

/-- `p < n - n / 2`, `p` the value of `a`. -/
theorem cond_rest_of (h : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {a : Sym} {p : Nat}
    (ha : a.eval E = BitVec.ofNat 64 p) (hp : p < 2 ^ 64) :
    (SBool.cmp .ult .W64 a (.bin .sub .W64 (.var 23) half)).eval E = decide (p < n - n / 2) := by
  show CmpOp.apply .ult .W64 (a.eval E) ((Sym.bin .sub .W64 (.var 23) half).eval E) = _
  rw [ha, ev_rest h hn, ult_nat hp (by omega)]

theorem cond_rest (h : E.vars 23 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) {p : Nat} (hp : p < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.lit p) (.bin .sub .W64 (.var 23) half)).eval E =
      decide (p < n - n / 2) :=
  cond_rest_of h hn rfl hp

end

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-! ## Into the insertions -/

/-- **A leaf into the first half's insertion**, `p` words of each half presorted. -/
theorem to_ia (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hAs : A.rs.take 5 = rs0) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ia.i)) {p : Nat}
    (hok : edgeOkF 18 (σIa p) A ia 5 Sy (writable A) = true) (hsf : SF m0 xs e c g st'.data)
    (h1 : 1 ≤ p) (h8 : p ≤ 8) (hp : p < xs.length / 2)
    (h0 : Piece m0 st'.data 0 (keySort sizes (W xs 0 p)))
    (hH : Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA p p m0 sizes xs e c sp))
      (gOf (σIa p) (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_edgeOkF hok
  have hkeep := keeps_at hpre hS hA hcA
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  obtain ⟨hclo, e22, e23, h2, hN, hv⟩ := hsf
  have hr4 : A.rs[4]? = some (21, 16) := by
    rw [← List.getElem?_take_of_lt (show 4 < 5 by decide), hAs]; rfl
  set E := A.envAt k g st.data
  set g' := gOf (σIa p) E
  have hclo' : Clo m0 e c g' := hclo
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
  have e3 : g' 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have e22' : g' 22 = reg m0 .rdi := e22
  have hx : Idx1 m0 p g' := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show (add64 (.var 22) (.lit (8 * p))).eval E = _
      rw [ev_add]; show g 22 + _ = _; rw [e22]; rfl
    · show (add64 (.var 3) (.lit (8 * p - 8))).eval E = _
      rw [ev_add]; show g' 3 + _ = _; rw [e3, show 8 * p - 8 = 8 * (p - 1) by omega]; rfl
  obtain ⟨hreg, hba⟩ := ia_regs hpre hclo' e17 hN h1 hp hx
  exact next_at hpre hS hA hcA frameCut_ia (by decide) hm hpc hok hreg hba
    (ia_al (k := k) hpre hclo' e17 e22' e3 h1 hx hk' (B := ia) rfl) (fun q hq => by cases hq)
    ⟨⟨⟨hclo', e22, e23, h2, hN, hv⟩, h1, by omega, h8, rfl, load_sp hpre hr4 hclo.2.2.2.1 hkeep,
      load_slen hpre hr4 hclo.2.2.2.1 hkeep⟩, hx, le_rfl, hp, h0, hH⟩

/-- **A leaf into the second half's insertion**, `p` words of each half presorted (`pres`, its bytes
`pres8`), the first half sorted. -/
theorem to_ja (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hAs : A.rs.take 5 = rs0) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + ja.i)) {p : Nat} {pres pres8 : Sym}
    (hpr : pres.eval (A.envAt k g st.data) = BitVec.ofNat 64 p)
    (hpr8 : pres8.eval (A.envAt k g st.data) = BitVec.ofNat 64 (8 * p))
    (hok : edgeOkF 18 (σJa pres pres8) A ja 5 Sy (writable A) = true)
    (hsf : SF m0 xs e c g st'.data) (h1 : 1 ≤ p) (h8 : p ≤ 8) (hpH : p ≤ xs.length / 2)
    (hp : p < xs.length - xs.length / 2)
    (h0 : Piece m0 st'.data 0 (keySort sizes (W xs 0 (xs.length / 2))))
    (hH : Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) p))) :
    At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA p p m0 sizes xs e c sp))
      (gOf (σJa pres pres8) (A.envAt k g st.data)) st' (rtRel σ.own) := by
  obtain ⟨-, -, hregA, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_edgeOkF hok
  have hkeep := keeps_at hpre hS hA hcA
  have hk' := keeps_leaf hpre hS hA hcA hregA.bornVS hm hww
  obtain ⟨hclo, e22, e23, h2, hN, hv⟩ := hsf
  have hr4 : A.rs[4]? = some (21, 16) := by
    rw [← List.getElem?_take_of_lt (show 4 < 5 by decide), hAs]; rfl
  set E := A.envAt k g st.data
  set g' := gOf (σJa pres pres8) E
  have hclo' : Clo m0 e c g' := hclo
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 128 := by have := base17 hA; exact this
  have e3 : g' 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have e22' : g' 22 = reg m0 .rdi := e22
  have e23' : g' 23 = reg m0 .rsi := e23
  have ehalf : (mul8 half).eval E = BitVec.ofNat 64 (8 * (xs.length / 2)) := by
    rw [ev_mul8, ev_half (by rw [Coarsen.envAt_vars, e23, rsi_eq hpre]) (by omega), ofNat_mul8']
  have hx : Idx2 m0 xs.length p p g' := by
    refine ⟨hpr, hpr8, ?_, ?_, ?_, ?_⟩
    · show BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 + 8 * p) - BitVec.ofNat 64 (8 * p)
      rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
    · show (add64 (.var 3) (mul8 half)).eval E = _
      rw [ev_add, ehalf, Nat.sub_self, Nat.add_zero]; show g' 3 + _ = _; rw [e3]
    · show (add64 (add64 (.var 22) (mul8 half)) (mul8 pres)).eval E = _
      rw [ev_add, ev_add, ehalf, ev_mul8, hpr]
      show g 22 + _ + BitVec.ofNat 64 p * _ = _
      rw [e22, ofNat_mul8', BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    · show (add64 (add64 (add64 (.var 3) (mul8 half)) (mul8 pres)) m8).eval E = _
      rw [ev_add, ev_add, ev_add, ehalf, ev_mul8, hpr]
      show g' 3 + _ + BitVec.ofNat 64 p * _ + BitVec.ofNat 64 18446744073709551608 = _
      rw [e3, ofNat_mul8', BitVec.add_assoc (reg m0 .rdx), ← BitVec.ofNat_add, ← Nat.mul_add,
        add_m8 _ (by omega)]
  obtain ⟨hreg, hba⟩ := ja_regs hpre hclo' e17 hN h1 hp hx
  exact next_at hpre hS hA hcA frameCut_ja (by decide) hm hpc hok hreg hba
    (ja_al (k := k) hpre hclo' e17 e22' e3 e23' hN h1 hx hk' (B := ja) rfl) (fun q hq => by cases hq)
    ⟨⟨⟨hclo', e22, e23, h2, hN, hv⟩, h1, hpH, h8, hpr, load_sp hpre hr4 hclo.2.2.2.1 hkeep,
      load_slen hpre hr4 hclo.2.2.2.1 hkeep⟩, hx, le_rfl, hp, h0, hH⟩

/-! ## The final merge -/

/-- **The final merge from a cut of the small sort**, both halves sorted after the leaf. -/
theorem ins_merge (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hargs : Args Sy (.var 3) (.var 23) (.var 22) cAddr) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call mergeLabel i)) (hi : x.i = i)
    {clim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] [] A x 1 Sy (writable A) clim [] = true)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InRange (reg m0 .rdi) (8 * xs.length) (b + BitVec.ofNat 64 i) →
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a) (hsf : SF m0 xs e c g st.data)
    (hl : Piece m0 st1.data 0 (keySort sizes (W xs 0 (xs.length / 2))))
    (hr : Piece m0 st1.data (xs.length / 2)
      (keySort sizes (W xs (xs.length / 2) (xs.length - xs.length / 2)))) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g' st2 (rtRel σ.own)) ∨
        Stp st2) st1 := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hdf, hinv, hreg, -, -⟩ := hA.p
  obtain ⟨hww, -⟩ := ww_of_callOk2 hok
  obtain ⟨hclo, e22, e23, h2, hN, -⟩ := hsf
  obtain ⟨a1, a2, a3, a4, a5⟩ := hargs
  refine final_merge hS hmg hpre hA hcA hm a1 hpc hi hok hcl hclv ?_ ?_ ?_ ?_ h2 hN hl hr
    (inv_leaf hpre hS128 hA hcA hreg.bornVS hm hww hinv) ((Coarsen.df_leaf hm).trans hdf)
    (keeps_leaf hpre hS128 hA hcA hreg.bornVS hm hww) (hA.kept.trans (hm.kept_ro hA.wf))
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ a2]; exact hA.fixed.regs .rdx
  · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ a3]; show g 23 = _; rw [e23, rsi_eq hpre]
  · rw [show reg st1.data .rdx = _ from hm.regs .rdx _ a4]; exact e22
  · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ a5]; exact hclo.2.2.2.2

/-- **The merge of the presorted halves**, both of `p` words, from a cut without born regions. -/
theorem pres_x (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hAb : A.born = []) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hargs : Args Sy (.var 3) (.var 23) (.var 22) cAddr) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call mergeLabel i)) (hi : x.i = i)
    (hok : callOk2 [] [] [] A x 1 Sy (writable A) [] [] = true) {p : Nat}
    (hpp : PP p m0 sizes xs e c g st.data) (hlo : xs.length / 2 = p)
    (hhi : xs.length - xs.length / 2 = p) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g' st2 (rtRel σ.own)) ∨
        Stp st2) st1 := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨hsf, -, h0, hH⟩ := hpp
  obtain ⟨hww, -⟩ := ww_of_callOk2 hok
  have hroom := room hpre hsf.2.2.2.2.1
  refine ins_merge hS hmg hpre hA hcA hm hargs hpc hi hok
    (fun r b n _ hb => by rw [hAb] at hb; cases hb) (fun a ⟨_, hq, _⟩ => by cases hq) hsf ?_ ?_
  · rw [hlo]
    exact piece_leaf hpre hS128 hA hcA hAb hm hww (by rw [length_keySort_W _ _ (by omega)]; omega) h0
  · rw [hhi]
    exact piece_leaf hpre hS128 hA hcA hAb hm hww (by rw [length_keySort_W _ _ (by omega)]; omega) hH

/-! ## The steps -/

/-- **`k6`**: the presort done with `8` words of each half. -/
theorem k6_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) k6 (Pq rt σ S m0 k6 (PK6 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA 8 8 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA 8 8 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hpp, h16⟩ := hA.p
  obtain ⟨hsf, hpH, h0, hH⟩ := hpp
  have ⟨_, _, e23, _, hN, _⟩ := hsf
  have hroom := room hpre hN
  have hn64 : xs.length < 2 ^ 64 := by omega
  have h23 : (k6.envAt k g st.data).vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have hl8 : (keySort sizes (W xs 0 8)).length = 8 := length_keySort_W _ _ (by omega)
  have hh8 : (keySort sizes (W xs (xs.length / 2) 8)).length = 8 := length_keySort_W _ _ (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wK6 ⟨trivial, rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · have c0 : (SBool.cmp .ult .W64 (.lit 8) half).eval (k6.envAt k g st.data) = true := hc.1
    rw [cond_half h23 hn64 (by decide), decide_eq_true_eq] at c0
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okK6Ia
    obtain ⟨-, -, -, hsf', -⟩ := sf_leaf hpre hS128 hA frameCut_k6 rfl hm hww hsf
    exact .done _ (.inl ⟨_, to_ia hpre hS128 hA frameCut_k6 rfl hm hpc okK6Ia hsf' (by decide) le_rfl
      c0 (piece_leaf hpre hS128 hA frameCut_k6 rfl hm hww (by omega) h0)
      (piece_leaf hpre hS128 hA frameCut_k6 rfl hm hww (by omega) hH)⟩)
  · have c0 : (SBool.not (.cmp .ult .W64 (.lit 8) (.bin .sub .W64 (.var 23) half))).eval
        (k6.envAt k g st.data) = true := hc.1
    have c1 : (SBool.cmp .ult .W64 (.lit 8) half).eval (k6.envAt k g st.data) = false := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c0
    rw [cond_half h23 hn64 (by decide), decide_eq_false_iff_not] at c1
    exact Eventually.mono (pres_x hS hmg hpre hA frameCut_k6 rfl hm argsK6 hpc rfl okK6X
      ⟨hsf, hpH, h0, hH⟩ (by omega) (by omega)) fun _ h => h.elim (fun h => .inr (.inr (.inl h)))
        fun h => .inr (.inr (.inr h))
  · have c0 : (SBool.not (.cmp .ult .W64 (.lit 8) (.bin .sub .W64 (.var 23) half))).eval
        (k6.envAt k g st.data) = false := hc.1
    have c1 : (SBool.cmp .ult .W64 (.lit 8) half).eval (k6.envAt k g st.data) = false := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c0
    rw [cond_half h23 hn64 (by decide), decide_eq_false_iff_not] at c1
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okK6Ja
    obtain ⟨-, -, -, hsf', -⟩ := sf_leaf hpre hS128 hA frameCut_k6 rfl hm hww hsf
    have h0' := piece_leaf hpre hS128 hA frameCut_k6 rfl hm hww (by omega) h0
    rw [show 8 = xs.length / 2 by omega] at h0'
    exact .done _ (.inr (.inl ⟨_, to_ja hpre hS128 hA frameCut_k6 rfl hm hpc rfl rfl okK6Ja hsf'
      (by decide) le_rfl hpH c0 h0' (piece_leaf hpre hS128 hA frameCut_k6 rfl hm hww (by omega) hH)⟩))

/-- **`j2`**: the presort done with `4` words of each half. -/
theorem j2_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) j2 (Pq rt σ S m0 j2 (PJ2 m0 sizes xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA 4 4 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA 4 4 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hpp, h8, h16⟩ := hA.p
  obtain ⟨hsf, hpH, h0, hH⟩ := hpp
  have ⟨_, _, e23, _, hN, _⟩ := hsf
  have hroom := room hpre hN
  have hn64 : xs.length < 2 ^ 64 := by omega
  have h23 : (j2.envAt k g st.data).vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  have hl4 : (keySort sizes (W xs 0 4)).length = 4 := length_keySort_W _ _ (by omega)
  have hh4 : (keySort sizes (W xs (xs.length / 2) 4)).length = 4 := length_keySort_W _ _ (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wJ2 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · have c0 : (SBool.not (.cmp .ult .W64 (.lit 4) (.bin .sub .W64 (.var 23) half))).eval
        (j2.envAt k g st.data) = true := hc.1
    have c1 : (SBool.not (.cmp .ult .W64 (.lit 4) half)).eval (j2.envAt k g st.data) = true := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c0
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    exact Eventually.mono (pres_x hS hmg hpre hA frameCut_j2 rfl hm argsJ2 hpc rfl okJ2X
      ⟨hsf, hpH, h0, hH⟩ (by omega) (by omega)) fun _ h => h.elim (fun h => .inr (.inr (.inl h)))
        fun h => .inr (.inr (.inr h))
  · have c0 : (SBool.not (.cmp .ult .W64 (.lit 4) (.bin .sub .W64 (.var 23) half))).eval
        (j2.envAt k g st.data) = false := hc.1
    have c1 : (SBool.not (.cmp .ult .W64 (.lit 4) half)).eval (j2.envAt k g st.data) = true := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c0
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okJ2Ja
    obtain ⟨-, -, -, hsf', -⟩ := sf_leaf hpre hS128 hA frameCut_j2 rfl hm hww hsf
    have h0' := piece_leaf hpre hS128 hA frameCut_j2 rfl hm hww (by omega) h0
    rw [show 4 = xs.length / 2 by omega] at h0'
    exact .done _ (.inr (.inl ⟨_, to_ja hpre hS128 hA frameCut_j2 rfl hm hpc rfl rfl okJ2Ja hsf'
      (by decide) (by decide) hpH c0 h0' (piece_leaf hpre hS128 hA frameCut_j2 rfl hm hww (by omega) hH)⟩))
  · have c0 : (SBool.not (.cmp .ult .W64 (.lit 4) half)).eval (j2.envAt k g st.data) = false := hc.1
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c0
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okJ2Ia
    obtain ⟨-, -, -, hsf', -⟩ := sf_leaf hpre hS128 hA frameCut_j2 rfl hm hww hsf
    exact .done _ (.inl ⟨_, to_ia hpre hS128 hA frameCut_j2 rfl hm hpc okJ2Ia hsf' (by decide)
      (by decide) c0 (piece_leaf hpre hS128 hA frameCut_j2 rfl hm hww (by omega) h0)
      (piece_leaf hpre hS128 hA frameCut_j2 rfl hm hww (by omega) hH)⟩)

/-! ## Below `8` words -/

/-- A byte of the scratch's words `[w, w + m)` is not in `v`. -/
theorem s_not_v (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {w m : Nat}
    (hw : w + m ≤ (reg m0 .rcx).toNat) {i : Nat} (hi : i < 8 * m) :
    ¬InRange (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) := by
  obtain ⟨-, hpw⟩ := rsAll_ok hpre
  have hnwv := (v_region hpre).1.1
  have hnws := (s_region hpre).1.1
  obtain ⟨-, -, hn, -⟩ := pre_parts hpre
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  unfold NoWrap at hnwv hnws
  unfold Apart at hap
  rw [hn] at hnwv
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A leaf of `t1`**: `v[0]` and `v[n / 2]` copied to the scratch's words `0` and `n / 2`, the
small sort's facts kept. -/
theorem t1_leaf (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) (hS : 128 ≤ S)
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) t1 (Pq rt σ S m0 t1 (PT1 m0 xs e c)) g st (rtRel σ.own))
    (hm : Match (t1.envAt k g st.data) Sy st'.data)
    (hw : WritesW Sy 7 0 (.load 5 0 8) ∧ WritesW Sy 8 0 (.load 6 0 8) ∧
      writesWithin Sy [(0, 0, 128), (7, 0, 8), (8, 0, 8)] = true)
    (hww : writesWithin Sy (writable t1) = true) :
    st'.data.df = false ∧ rt.Inv σ st'.data.dmem ∧ Keeps σ S m0 st'.data.dmem ∧
      SF m0 xs e c g st'.data ∧ KeptRel (rtRel σ.own) m0.dmem st'.data.dmem ∧
      Piece m0 st'.data 0 (keySort sizes (W xs 0 1)) ∧
      Piece m0 st'.data (xs.length / 2) (keySort sizes (W xs (xs.length / 2) 1)) := by
  obtain ⟨hdf, hinv, hreg, -, hsf, h8, e24, e25⟩ := hA.p
  obtain ⟨hclo, e22, e23, h2, hN, hv⟩ := hsf
  obtain ⟨w7, w8, hw3⟩ := hw
  have hroom := room hpre hN
  have hnws := (s_region hpre).1.1
  unfold NoWrap at hnws
  have e3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  set E := t1.envAt k g st.data
  have hso := hm.sameOutside_within hA.wf hw3
  have hR : ∀ a, InLim E [(0, 0, 128), (7, 0, 8), (8, 0, 8)] a →
      (∃ w, w + 1 ≤ (reg m0 .rcx).toNat ∧ InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * w)) 8 a) ∨
        FrameByte m0 a := fun a h => by
    rcases inLim_append.mp (show InLim E ([(0, 0, 128)] ++ ([(7, 0, 8)] ++ [(8, 0, 8)])) a from h)
      with h | h
    · exact .inr (dirty_frame hA frameCut_t1 h)
    · rcases inLim_append.mp h with h | h
      · refine .inl ⟨0, by omega, ?_⟩
        have := inLim_word hpre (r := 7) (lo := 0) (b := 0) (by decide) (by omega)
          (show E.regions[7]? = some (_, 8) from (by show some (g 3, 8) = _; rw [e3]; simp)) h
        simpa using this
      · refine .inl ⟨xs.length / 2, by omega, ?_⟩
        have := inLim_word hpre (r := 8) (lo := 0) (b := xs.length / 2) (by decide) (by omega)
          (show E.regions[8]? = some (_, 8) from (by show some (g 25, 8) = _; rw [e25])) h
        simpa using this
  have hn0 : 0 < xs.length := by omega
  have hnh : xs.length / 2 < xs.length := by omega
  have L5 : E.load 5 0 8 = BitVec.ofNat 64 (xs.getD 0 0) :=
    Sort4.load_elem (show E.regions[5]? = _ from (by show some (g 22, 8) = _; rw [e22]; simp)) hv hn0
  have L6 : E.load 6 0 8 = BitVec.ofNat 64 (xs.getD (xs.length / 2) 0) :=
    Sort4.load_elem (show E.regions[6]? = _ from (by show some (g 24, 8) = _; rw [e24])) hv hnh
  have word : ∀ {r s o j : Nat} {b : BitVec 64} (hr : E.regions[r]? = some (b, 8))
      (hb : b = reg m0 .rdx + BitVec.ofNat 64 (8 * o)) (hj : j < xs.length)
      (hL : E.load s 0 8 = BitVec.ofNat 64 (xs.getD j 0))
      (hwr : WritesW Sy r 0 (.load s 0 8)) (ho : o + 1 ≤ (reg m0 .rcx).toNat),
      Piece m0 st'.data o [xs.getD j 0] := fun {r s o j b} hr hb hj hL hwr ho => by
    have hu := Coarsen.usize_leaf (off := 0) hm hr (by decide) hwr
    rw [show (Sym.load s 0 8).eval E = E.load s 0 8 from rfl, hL, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (word_ok hpre (getD_mem hj)).2, hb, BitVec.add_zero] at hu
    exact usizes_one (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hu
  refine ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS hA frameCut_t1 hreg.bornVS hm hww hinv,
    keeps_leaf hpre hS hA frameCut_t1 hreg.bornVS hm hww,
    ⟨hclo, e22, e23, h2, hN, v_keep' hpre hso hR hS hv⟩, hA.kept.trans (hm.kept_ro hA.wf), ?_, ?_⟩
  · rw [keySort_W1 sizes hn0]
    exact word (r := 7) (b := g 3) rfl (by rw [e3]; simp) hn0 L5 w7 (by omega)
  · rw [keySort_W1 sizes hnh]
    exact word (r := 8) (b := g 25) rfl e25 hnh L6 w8 (by omega)

/-- **`t1`**: below `8` words, each half's first word presorted. -/
theorem t1_step (hp : Placed code k) (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) t1 (Pq rt σ S m0 t1 (PT1 m0 xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ia (Pq rt σ S m0 ia (PIA 1 1 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) ja (Pq rt σ S m0 ja (PJA 1 1 m0 sizes xs e c sp)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  have hS128 : 128 ≤ S := by omega
  obtain ⟨-, -, -, -, hsf, h8, e24, e25⟩ := hA.p
  obtain ⟨hclo, e22, e23, h2, hN, -⟩ := hsf
  have hroom := room hpre hN
  have hn64 : xs.length < 2 ^ 64 := by omega
  have h23 : (t1.envAt k g st.data).vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, e23, rsi_eq hpre]
  obtain ⟨w0, w1, w2⟩ := wrT1
  have hl1 : (keySort sizes (W xs 0 1)).length = 1 := length_keySort_W _ _ (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wT1 ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- two words: the merge
    have c0 : (SBool.not (.cmp .ult .W64 (.lit 1) (.bin .sub .W64 (.var 23) half))).eval
        (t1.envAt k g st.data) = true := hc.1
    have c1 : (SBool.not (.cmp .ult .W64 (.lit 1) half)).eval (t1.envAt k g st.data) = true := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c0
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hww, -⟩ := ww_of_callOk2 okT1X
    obtain ⟨-, -, -, -, -, hp0, hpH⟩ := t1_leaf (sizes := sizes) hpre hS128 hA hm w0 hww
    have hnwv := (v_region hpre).1.1
    obtain ⟨-, -, hn, -⟩ := pre_parts hpre
    unfold NoWrap at hnwv
    rw [hn] at hnwv
    have hvb : ∀ {j : Nat} {b : BitVec 64}, j < xs.length → b = reg m0 .rdi + BitVec.ofNat 64 (8 * j) →
        ∀ i < 8, (b + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + 8 * j + i ∧
          b.toNat = (reg m0 .rdi).toNat + 8 * j := fun {j b} hj hb i hi => by
      subst hb
      exact ⟨by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
        toNat_add_ofNat _ _ (by omega)], toNat_add_ofNat _ _ (by omega)⟩
    refine Eventually.mono (ins_merge hS hmg hpre hA frameCut_t1 hm argsT1 hpc rfl okT1X
      (fun r b n hbr hb i hi hin => ?_) (fun a ⟨q, hq, b, sz, hbq, hlo, hhi⟩ => ?_)
      ⟨hclo, e22, e23, h2, hN, hA.p.2.2.2.2.1.2.2.2.2.2⟩ ?_ ?_)
      fun _ h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
    · simp only [t1, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        obtain ⟨h1, h2⟩ := hvb (j := 0) (b := g 22) (by omega) (by rw [e22]; simp) i hi
        exact ⟨(5, 0, 8), by simp, _, _, rfl, by simp only; omega, by simp only; omega⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        obtain ⟨h1, h2⟩ := hvb (j := xs.length / 2) (by omega) e24 i hi
        exact ⟨(6, 0, 8), by simp, _, _, rfl, by simp only; omega, by simp only; omega⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        exact absurd hin (by
          rw [show g 3 = reg m0 .rdx + BitVec.ofNat 64 (8 * 0) by
            rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; simp]
          exact s_not_v hpre (m := 1) (by omega) hi)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
        exact absurd hin (by rw [e25]; exact s_not_v hpre (m := 1) (by omega) hi)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have hv : ∀ {j : Nat} {b' : BitVec 64}, j < xs.length → b' = reg m0 .rdi + BitVec.ofNat 64 (8 * j) →
          b = b' → b.toNat ≤ a.toNat → a.toNat < b.toNat + 8 → VS m0 a := fun {j b'} hj hb' hbb h1 h2 => by
        subst hbb hb'
        rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
        exact .inl (by rw [inRange_iff (by rw [hn]; omega)]; rw [hn]; omega)
      rcases hq with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
        exact hv (j := 0) (by omega) (by rw [e22]; simp) rfl (by simpa using hlo) hhi
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbq)
        exact hv (j := xs.length / 2) (by omega) e24 rfl (by simpa using hlo) hhi
    · rw [show xs.length / 2 = 1 by omega]; exact hp0
    · rw [show xs.length - xs.length / 2 = 1 by omega]; exact hpH
  · -- the second half's insertion
    have c0 : (SBool.not (.cmp .ult .W64 (.lit 1) (.bin .sub .W64 (.var 23) half))).eval
        (t1.envAt k g st.data) = false := hc.1
    have c1 : (SBool.not (.cmp .ult .W64 (.lit 1) half)).eval (t1.envAt k g st.data) = true := hc.2.1
    rw [SBool.eval, cond_rest h23 hn64 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c0
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okT1Ja
    obtain ⟨-, -, -, hsf', -, hp0, hpH⟩ := t1_leaf (sizes := sizes) hpre hS128 hA hm w1 hww
    exact .done _ (.inr (.inl ⟨_, to_ja hpre hS128 hA frameCut_t1 rfl hm hpc rfl rfl okT1Ja hsf'
      le_rfl (by decide) (by omega) c0 (by rw [show xs.length / 2 = 1 by omega]; exact hp0) hpH⟩))
  · -- the first half's insertion
    have c0 : (SBool.not (.cmp .ult .W64 (.lit 1) half)).eval (t1.envAt k g st.data) = false := hc.1
    rw [SBool.eval, cond_half h23 hn64 (by decide), Bool.not_eq_false', decide_eq_true_eq] at c0
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okT1Ia
    obtain ⟨-, -, -, hsf', -, hp0, hpH⟩ := t1_leaf (sizes := sizes) hpre hS128 hA hm w2 hww
    exact .done _ (.inl ⟨_, to_ia hpre hS128 hA frameCut_t1 rfl hm hpc okT1Ia hsf' le_rfl
      (by decide) c0 hp0 hpH⟩)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
