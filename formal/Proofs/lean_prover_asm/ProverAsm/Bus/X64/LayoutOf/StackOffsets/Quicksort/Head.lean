module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Small

/-!
# `quicksort`'s small sort: its head

`ss_step`: below `2` words the slice is sorted and the function returns (`x`); below `16` to the
8-word presort (`s4`); else the 16-word presort's first `sort4_stable` (`k1`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

/-- The facts at `s4`: below `16` words. -/
def PS4 [Kraken.Labels] (m0 : MachineData) (xs : List Nat) (e c : BitVec 64) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ xs.length < 16

/-- The facts at `k1`: from `16` words, the first four sorted into the scratch's word `n`. -/
def PK1 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (e c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SF m0 xs e c g d ∧ 16 ≤ xs.length ∧ Piece m0 d xs.length (keySort sizes (W xs 0 4))

theorem frameCut_s4 : FrameCut s4 := ⟨rfl, fun q hq => by simpa [s4, smallCut] using hq⟩
theorem frameCut_k1 : FrameCut k1 := ⟨rfl, fun q hq => by simpa [k1, smallCut] using hq⟩

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

omit [Host] in
/-- The return cut's regions: the frame. -/
theorem x_regsOk {g : Nat → BitVec 64} (e17 : g 17 = rspOf m0 - BitVec.ofNat 64 128) :
    RegsOk σ S m0 x g ∧ BornApart x g := by
  refine ⟨fun r b n hbr => ?_, fun r _ _ _ _ _ _ hr => by cases hr⟩
  match r, hbr with
  | 0, hbr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
    exact e17 ▸ frame_regionOk (by decide) (by decide)
  | r + 1, hbr => cases hbr

/-- A range of the scratch's words is the scratch's. -/
theorem inRange_piece (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {o m : Nat}
    (hm : 0 < m) (h : o + m ≤ (reg m0 .rcx).toNat) {a : BitVec 64}
    (ha : InRange (reg m0 .rdx + BitVec.ofNat 64 (8 * o)) (8 * m) a) : VS m0 a := by
  have hnw := (s_region hpre).1.1
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at ha
  refine .inr ?_
  rw [inRange_iff hnw]
  omega

/-- The closure's ghosts after an edge that reads `c` again. -/
theorem clo_σSc (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A : Cut2} {g : Nat → BitVec 64}
    {d : MachineData} (hr : A.rs[3]? = some (20, 8)) (hclo : Clo m0 e c g)
    (hk : Keeps σ S m0 d.dmem) : Clo m0 e c (gOf σSc (A.envAt k g d)) :=
  ⟨hclo.1, hclo.2.1, hclo.2.2.1, hclo.2.2.2.1, load_c hpre hr hclo.2.2.1 hk⟩

/-- **The small sort's head.** -/
theorem ss_step (hp : Placed code k) (hS : 200 ≤ S) (h4 : Sort4S Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ S m0) (Hv m0) ss (Pq rt σ S m0 ss (PS m0 xs e c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) s4 (Pq rt σ S m0 s4 (PS4 m0 xs e c)) g st (rtRel σ.own)) ∨
      (∃ g, At2 k m0 128 (Out σ S m0) (Hv m0) k1 (Pq rt σ S m0 k1 (PK1 m0 sizes xs e c)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  obtain ⟨hdf, hinv, hreg, -, hclo, e22, e23, hN, hv⟩ := hA.p
  have hS128 : 128 ≤ S := by omega
  have hS' : S - 128 + 128 ≤ S := by omega
  obtain ⟨-, -, hn, -, -, -, -, h48, -⟩ := pre_parts hpre
  have e17 := base17 hA
  have hrsi := rsi_eq hpre
  have hn64 : xs.length < 2 ^ 64 := by omega
  have hkeep := keeps_at hpre hS128 hA frameCut_ss
  have h23 : (ss.envAt k g st.data).vars 23 = BitVec.ofNat 64 xs.length := by
    rw [Coarsen.envAt_vars, e23, hrsi]
  -- the facts a leaf keeps
  have leaf : ∀ {st' : MachineState} {Sy : SState}, Match (ss.envAt k g st.data) Sy st'.data →
      writesWithin Sy (writable ss) = true →
      st'.data.df = false ∧ rt.Inv σ st'.data.dmem ∧ Keeps σ S m0 st'.data.dmem ∧
        UsizesAt st'.data.dmem (reg m0 .rdi) xs ∧ KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := fun hm hw =>
    ⟨(Coarsen.df_leaf hm).trans hdf, inv_leaf hpre hS128 hA frameCut_ss hreg.bornVS hm hw hinv,
      keeps_leaf hpre hS128 hA frameCut_ss hreg.bornVS hm hw,
      v_leaf hpre hS128 hA frameCut_ss rfl hm hw hv, hA.kept.trans (hm.kept_ro hA.wf)⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wSs ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below two words: sorted
    have h2 : xs.length < 2 := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, h23, ult_nat (m := 2) hn64 (by decide), decide_eq_true_eq] at this
      exact this
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okSsX
    obtain ⟨-, -, -, hv', -⟩ := leaf hm hww
    obtain ⟨hreg', hba'⟩ := x_regsOk (σ := σ) (S := S) (m0 := m0) (g := gOf [] (ss.envAt k g st.data)) e17
    refine .done _ (.inl ⟨_, next_at hpre hS128 hA frameCut_ss frameCut_x (by decide) hm hpc okSsX
      hreg' hba' (fun q hq => by cases hq) (fun q hq => by cases hq) ?_⟩)
    show UsizesAt _ _ (keySort sizes xs)
    rw [keySort_short sizes (by omega)]
    exact hv'
  · -- below sixteen words: the 8-word presort
    have h16 : 2 ≤ xs.length ∧ xs.length < 16 := by
      have h1 := hc.1
      have h2 := hc.2.1
      simp only [SBool.eval, Sym.eval, h23, ult_nat (m := 2) hn64 (by decide),
        ult_nat (m := 15) hn64 (by decide), eq_nat (m := 15) hn64 (by decide),
        Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
      omega
    obtain ⟨hww, -⟩ := ww_of_edgeOkF okSsS4
    obtain ⟨-, -, hk', hv', -⟩ := leaf hm hww
    have hclo' := clo_σSc (k := k) hpre (A := ss) (d := st.data) rfl hclo hkeep
    have e17' : gOf σSc (ss.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 128 := e17
    obtain ⟨hreg', hba'⟩ := rs0_regsOk hpre (B := s4) rfl (by decide) rfl e17' hclo'
    exact .done _ (.inr (.inl ⟨_, next_at hpre hS128 hA frameCut_ss frameCut_s4 (by decide) hm hpc
      okSsS4 hreg' hba' (clos2_al hpre rfl e17' hclo' hk') (fun q hq => by cases hq)
      ⟨⟨hclo', e22, e23, h16.1, hN, hv'⟩, h16.2⟩⟩))
  · -- from sixteen words: `sort4_stable` of the first four into the scratch's word `n`
    have h16 : 16 ≤ xs.length := by
      have h1 := hc.1
      have h2 := hc.2.1
      simp only [SBool.eval, Sym.eval, h23, ult_nat (m := 2) hn64 (by decide),
        ult_nat (m := 15) hn64 (by decide), eq_nat (m := 15) hn64 (by decide),
        Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1 h2
      omega
    obtain ⟨hww, -⟩ := ww_of_callOk2 okSsK1
    obtain ⟨hdf1, hinv1, hk1, hv1, hkm1⟩ := leaf hm hww
    obtain ⟨a1, a2, a3, a4, a5⟩ := argsSs
    have hclo' := clo_σSc (k := k) hpre (A := ss) (d := st.data) rfl hclo hkeep
    have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ a1]
      show (ss.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [base_of (B := ss) (j := 17) (n := 136) rfl, e17]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (8 * 0) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ a2]
      show (ss.envAt k g st.data).vars 22 = _
      rw [Coarsen.envAt_vars, e22]; simp
    have hrsi1 : reg st1.data .rsi = reg m0 .rdx + BitVec.ofNat 64 (8 * xs.length) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ a3]
      show (add64 (.var 3) (mul8 (.var 23))).eval (ss.envAt k g st.data) = _
      rw [ev_add, ev_mul8]
      show g 3 + (ss.envAt k g st.data).vars 23 * _ = _
      rw [h23, ofNat_mul8', show (3 : Nat) = Reg64.rdx.idx from rfl, hA.fixed.regs .rdx]
    have hrdx : reg st1.data .rdx = sp := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ a4]
      exact load_sp hpre (B := ss) rfl hclo.2.2.2.1 hkeep
    have hrcx : reg st1.data .rcx = BitVec.ofNat 64 sizes.length := by
      rw [show reg st1.data .rcx = _ from hm.regs .rcx _ a5]
      exact load_slen hpre (B := ss) rfl hclo.2.2.2.1 hkeep
    have hG : ∀ a, InRange (reg st1.data .rsi) 32 a → VS m0 a := fun a ha =>
      inRange_piece hpre (o := xs.length) (m := 4) (by decide) (by omega) (by rw [← hrsi1]; exact ha)
    refine Eventually.mono (kcall hpre hS128 hS' rfl rfl rfl rfl rfl rfl rfl rfl rfl hA hm a1 hpc
      (h4 σ sizes (W xs 0 4))
      (sort4_pre hpre hS' hrsp1 hkm1 hinv1 hdf1 hk1 hv1 (by omega) (by omega) hrdi hrsi1 hrdx hrcx)
      rfl okSsK1 hclo' hG (fun d2 h => ⟨h.1, h.2.2⟩) fun d2 h _ hso => ?_)
      fun st2 h => h.elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inr (.inr h))
    refine ⟨⟨hclo', e22, e23, by omega, hN, vs_keep hpre hS' hrsp1 hkm1 hso hv1
      (fun i hi => v_vs hpre hi) fun i hi => ?_⟩, h16, ?_⟩
    · rw [hrsi1]; exact v_not_piece hpre (o' := xs.length) (m' := 4) (by decide) (by omega) hi
    · have := h.2.1
      rw [hrsi1] at this
      exact this

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
