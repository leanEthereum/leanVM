module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailInv
public meta import ProverAsm.Commit.X64.RunLayers.Oct.TailInv
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: the tail's head (`c367`)

`w367s`'s and `w367n`'s leaves, `r = n - c` lanes left: with `r = 0` the group's end `c287`; with
`r < 4` the `memcpy` of row `0`'s first half into the frame's buffer, on to `cL s 0`; with `r ≥ 4`
the first whole load, `cW s`. Every other leaf is a panic or another count's path, refuted by the
readings `tB` (`unreached`). Each leaf is checked by one Boolean (`hdLive`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (writes_of_edgeOkF)
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

/-- The leaves' writes: the frame. -/
def frL : List (Nat × Nat × Nat) := [(4, 0, 1384)]

/-- The buffer `memcpy` writes. -/
def bufL : List (Nat × Nat × Nat) := [(4, 40, 72)]

/-- `8 min(r, 4)`, the bytes of row `0`'s first half `memcpy` copies. -/
def lenS : Sym := .bin .shl .W32 minR (.lit 3)

/-- A leaf's `memcpy` into the buffer: its registers and the zeroed buffer. -/
def bufCall (lf : Leaf) (src len : Sym) : Bool :=
  lf.S.reg .rsp == some (.ptr 4 0) && lf.S.reg .rdi == some (.ptr 4 40) &&
    lf.S.reg .rsi == some src && lf.S.reg .rdx == some len &&
    (List.range 4).all fun t => (List.range 8).all fun u =>
      findWrite 4 (40 + 8 * t + u) lf.S.mem == some (.lit 0, u)

/-- **The leaves of the head's walk** handled: the group's end (`r = 0`), the `memcpy` of row `0`'s
first half (`r < 4`), the first whole load (`r ≥ 4`), each refuting the other counts. -/
def hdLive (s : Bool) (lf : Leaf) : Bool :=
  (lf.stop == .at 287 && Dead0 s [1, 2, 3, 4, 5, 6, 7] lf.conds &&
      edgeOkF 18 [] (c367 s) (c287 s) 14 lf.S frL &&
      ((c367 s).dirty ++ frL).all (covered [] [] (c367 s) (c287 s))) ||
  (lf.stop == .call "memcpy" (cL s 0).i && Dead0 s [0, 4, 5, 6, 7] lf.conds &&
      callOk2 σ367 [] [] (c367 s) (cL s 0) 14 lf.S frL bufL [] &&
      ((c367 s).dirty ++ frL ++ bufL).all (covered σ367 (exOf [] []) (c367 s) (cL s 0)) &&
      bufCall lf (a8 (rowV s 0)) lenS) ||
  (lf.stop == .at (cW s).i && Dead0 s [0, 1, 2, 3] lf.conds &&
      edgeOkF 18 (σW s) (c367 s) (cW s) 14 lf.S frL &&
      ((c367 s).dirty ++ frL).all (covered (σW s) [] (c367 s) (cW s)))

sym_walk w367s := run code (jumpTable code) (cutsFor (c367 true).ret) (c367 true).i (c367 true).S
sym_walk w367n := run code (jumpTable code) (cutsFor (c367 false).ret) (c367 false).i (c367 false).S

theorem k367s : ((run code (jumpTable code) (cutsFor (c367 true).ret) (c367 true).i
    (c367 true).S).getD []).all (fun lf => retB (c367 true) lf.stop &&
      (Dead0 true (List.range 8) lf.conds || hdLive true lf)) = true := by
  rw [w367s]
  heavy_decide
theorem k367n : ((run code (jumpTable code) (cutsFor (c367 false).ret) (c367 false).i
    (c367 false).S).getD []).all (fun lf => retB (c367 false) lf.stop &&
      (Dead0 false (List.range 8) lf.conds || hdLive false lf)) = true := by
  rw [w367n]
  heavy_decide

/-- The tail's ghosts, read for every count. -/
theorem rd367 (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) σ367 tD) = true := by
  cases s <;> decide
theorem rdW (s : Bool) :
    (List.range 8).all (fun r => readsOk (tB s r) (tA s r) (nzOf s) (σW s) tD) = true := by
  cases s <;> decide

/-- `memcpy`'s length: `8 r` with `r < 4`. -/
theorem len367 (s : Bool) : ∀ r ∈ [1, 2, 3], affS (tB s r) (nzOf s) lenS = some (false, 8 * r) := by
  cases s <;> decide

/-- The keys of the head's edges: the chunks', the tail's. -/
theorem σ367_keys : ∀ q ∈ σ367, 94 ≤ q.1 ∧ (q.1 < 117 ∨ 200 ≤ q.1) := by decide
theorem σW_keys (s : Bool) : ∀ q ∈ σW s, 94 ≤ q.1 ∧ (q.1 < 117 ∨ 200 ≤ q.1) := by
  cases s <;> decide

/-- The words of `σW`: the rows' first halves at lane `c`. -/
theorem svW_blk (s : Bool) : ∀ j < 8, sv (σW s) (94 + j) = a8 (60 + j) := by
  cases s <;> decide
theorem svW_src : ∀ j < 8, sv (σW true) (102 + j) = a8 (rowV true j) := by decide

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The cuts `c367`'s walk reaches, below the measure `M`. -/
def After367 (k S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (M : Nat)
    (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g st ∧ μ a g (Wo a - 2) < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (cW s) (PW S a m0 s) g st ∧ μT 16 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) (cL s 0) (PL S a m0 s 0) g st ∧ μT 17 a g < M)

set_option maxHeartbeats 1000000 in
/-- **The tail's head's walk** `lv`, each leaf refuted for every count or handled (`hdLive`). -/
theorem hd_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st) {lv : List Leaf}
    (hw : run code (jumpTable code) (cutsFor (c367 s).ret) (c367 s).i (c367 s).S = some lv)
    (hchk : lv.all (fun lf => retB (c367 s) lf.stop &&
      (Dead0 s (List.range 8) lf.conds || hdLive s lf)) = true) :
    Eventually (step1 Host.exe) (After367 k S a m0 s (μLane 15 a g)) st := by
  obtain ⟨hP, i, hi, c, hcn, hnc, hL, hrows⟩ := hA.p
  have hb0 : OctBase S a m0 st.data := hP.1.1.1.1.1.1
  have hG : G11 a m0 g := hP.1.1.1.1.1.2
  have h47 : g 47 = BitVec.ofNat 64 a.n := hP.2.2.1
  have h76 : g 76 = BitVec.ofNat 64 c := hL.2.2.1
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hn0 : 0 < a.n := Nat.pos_of_mul_pos_left hP.2.2.2.2.2.2
  have hc32 := tail_c32 h hi hcn
  have hR := su_R h (B := (c367 s).toCut) rfl hA.fixed hG (g' := g) fun _ _ => rfl
  let E := (c367 s).envAt k g st.data
  have hR4 : ((c367 s).regions g)[4]? = some (fBase 1384 m0, 1384) := by rw [hR]; rfl
  have hRE : E.regions = R14 a m0 ++ [] := hR.trans (List.append_nil _).symm
  have hscr := frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := frL) (by decide)
  have hdir : ∀ x, InLim E (c367 s).dirty x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inr (frames_scr (R := R14 a m0) h hS rfl rfl hRE (lim := (c367 s).dirty)
      (by cases s <;> decide) x hx)
  have hr8 : a.n - c < 8 := by omega
  have hv : Reads (tB s (a.n - c)) c g := reads_tB hr8 (by rw [h47]; congr 1; omega) h76
    fun hs => by
      subst hs
      have hs := hL.src_none
      obtain ⟨-, -, -, hsx⟩ := hL
      rw [hs] at hsx
      exact hsx.2.1
  have hnz : s = true → g 59 ≠ 0 := hL.nz h hi hn0
  have hnot : ∀ {cs : List (SBool × Bool)} {R : List Nat}, Dead0 s R cs = true → CondsOk E cs →
      a.n - c ∉ R := fun hd hcs hr =>
    unreached (A := tB s) hd hr hv (nzOf_ok hnz) hc32 hcs
  have hlt : ∀ g' : Nat → BitVec 64, g' 57 = g 57 → ∀ p, 16 ≤ p → p < 500 →
      μT p a g' < μLane 15 a g := fun g' e57 p hp hp' => μT_lt e57 h76 hnw hcn hp hp'
  refine At2.walkT hp hA hw hchk
    (fun lf _ hd => unreached (A := tB s) hd (List.mem_range.mpr hr8) hv (nzOf_ok hnz) hc32)
    fun lf _ hl st' ⟨hm, hcs, hpc⟩ => ?_
  unfold hdLive at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hl
  rcases hl with (⟨⟨⟨hst, hd⟩, hok⟩, hcov⟩ | ⟨⟨⟨⟨hst, hd⟩, hok⟩, hcov⟩, hbc⟩) | ⟨⟨⟨hst, hd⟩, hok⟩, hcov⟩
  · -- `r = 0`: the group's end
    rw [beq_iff_eq.mp hst] at hpc
    have hr := hnot hd hcs
    have hcn' : c = a.n := by simp at hr; omega
    subst hcn'
    obtain ⟨g', hA', e57⟩ := Lone.At2.split (to_lp0 h hS hA hR hb0 hG hm (B := c287 s) hpc hok
      (by decide) hcov rfl rfl rfl (fun _ _ => rfl)
      (Q := fun g' d => P287 S a m0 s g' d ∧ g' 57 = g 57) fun hb' hscr' =>
        ⟨⟨hP.of_low (fun _ _ => rfl) hb', i, hi, hL.of_low fun _ _ => rfl,
          (rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr' hrows).next⟩, rfl⟩)
    refine .done _ (.inl ⟨g', hA', ?_⟩)
    unfold μLane
    rw [h76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnw]
    exact μ_same e57 (by unfold Wo; omega) (by unfold Wo; omega)
  · -- `r < 4`: the `memcpy` of row `0`'s first half
    rw [beq_iff_eq.mp hst] at hpc
    have hr := hnot hd hcs
    have hrR : a.n - c ∈ [1, 2, 3] := by simp at hr ⊢; omega
    have hr3 : 0 < a.n - c ∧ a.n - c < 4 := by simp at hrR; omega
    unfold bufCall at hbc
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hbc
    obtain ⟨⟨⟨⟨hrsp, hrdi⟩, hrsi⟩, hrdx⟩, hzw⟩ := hbc
    have hlow : ∀ d2 : MachineData, ∀ j < 30, gC σ367 [] [] E d2 j = g j := fun d2 j hj =>
      show gOf σ367 E j = g j from gOf_below hj fun q hq => by have := σ367_keys q hq; omega
    refine (ld_call hmc (by omega) h hS (bo := 40) (by decide) hA hb0 hR4
      (fun r b n hr i hi hx => R_outB h hS R14_ok (by rw [← hR]; exact hr) hi (.inl hx)) hdir hm hpc
      rfl hok hscr (fun d2 x hx => .inl (covered_all (gC_gok _ _ _ _ _) hcov hx))
      (fun d2 hb2 _ => b14_facts h hS hA rfl rfl rfl (hlow d2) hG hb2) hrsp hrdi hrsi hrdx
      (fun t ht u hu => hzw t ht u hu)
      (Q := fun g' d => PL S a m0 s 0 g' d ∧ g' 57 = g 57)
      (j := 0) (l := c) (r := a.n - c) hi (by simp) hrows le_rfl hr3.1 (by omega) (by simp; omega)
      (a8_eval (rowV_eq hL (j := 0) (by decide)) h76)
      ((aff_eval hv (nzOf_ok hnz) hc32 (len367 s _ hrR)).trans (by simp [Aff.val]))
      fun d2 hb2 hrows2 hbuf => ⟨⟨i, c, TailG.of_edge rfl hP hi hcn hnc hL hv hnz σ367_keys
          (List.all_eq_true.mp (rd367 s) _ (List.mem_range.mpr hr8)) hc32 hb2,
        fun _ => ⟨by omega, by omega⟩, fun h1 => absurd h1 (by decide), hrows2,
        fun e he => by simp [halfL] at he,
        fun t ht htn => by
          simp only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.zero_div] at htn ⊢
          exact hbuf t (by omega)⟩,
        show gOf σ367 E 57 = g 57 from gOf_below (m := 94) (by decide)
          fun q hq => (σ367_keys q hq).1⟩).mono
      fun st2 hs2 => .inr (.inr (by
        obtain ⟨g'', hA'', e57⟩ := Lone.At2.split hs2
        exact ⟨g'', hA'', hlt _ e57 17 (by decide) (by decide)⟩))
  · -- `r ≥ 4`: the first whole load
    rw [beq_iff_eq.mp hst] at hpc
    have hr := hnot hd hcs
    have hc4 : c + 4 ≤ a.n := by simp at hr; omega
    have hkeep : ∀ j < 94, gOf (σW s) E j = g j := fun j hj =>
      gOf_not_mem fun q hq he => by have := (σW_keys s q hq).1; omega
    have hch : ChunkG a (gOf (σW s) E) i c := fun j hj => by
      show (sv (σW s) (94 + j)).eval E = _
      rw [svW_blk s j hj]
      exact a8_eval (hL.2.1 j hj) h76
    have hsg : s = true → SrcG a (gOf (σW s) E) i c := fun hs => by
      subst hs
      obtain ⟨p, len, hs, -⟩ := hL.src_some
      refine ⟨p, len, hs, fun j hj => ?_⟩
      show (sv (σW true) (102 + j)).eval E = _
      rw [svW_src j hj, a8_eval (rowV_eq hL hj) h76]
      unfold inRow
      rw [hs]
    obtain ⟨g'', hA'', e57⟩ := Lone.At2.split (to_half h hS hA hb0 hG hm hpc hok
      (fun x hx => .inr (hscr x hx))
      (fun x hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx)) (s := s) rfl rfl rfl rfl
      rfl (fun j hj => hkeep j (by omega)) hi hc4 (hL.of_low hkeep) hch hsg
      (Q := fun g' d => PW S a m0 s g' d ∧ g' 57 = g 57) fun hb' =>
        ⟨⟨i, c, TailG.of_edge rfl hP hi hcn hnc hL hv hnz (σW_keys s)
            (List.all_eq_true.mp (rdW s) _ (List.mem_range.mpr hr8)) hc32 hb',
          hc4, hch, hsg, rows_of_scr h hA.wf hm (writes_of_edgeOkF hok) hscr hrows⟩,
          hkeep 57 (by omega)⟩)
    exact .done _ (.inr (.inl ⟨g'', hA'', hlt _ e57 16 (by decide) (by decide)⟩))

/-- **The tail's head**: the group's end, or the loads by `memcpy` (`r < 4`) or whole (`r ≥ 4`). -/
theorem c367_step (hp : Placed code k) {Sm : Nat} (hmc : MemcpySpecDf Sm) (hSm : Sm + 1464 ≤ S)
    (h : OctPre S a m0) (hS : 1600 ≤ S) {s : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) (c367 s) (P367 S a m0 s) g st) :
    Eventually (step1 Host.exe) (After367 k S a m0 s (μLane 15 a g)) st := by
  cases s with
  | true =>
    have hc := k367s
    rw [w367s, Option.getD_some] at hc
    exact hd_step hp hmc hSm h hS hA w367s hc
  | false =>
    have hc := k367n
    rw [w367n, Option.getD_some] at hc
    exact hd_step hp hmc hSm h hS hA w367n hc

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
