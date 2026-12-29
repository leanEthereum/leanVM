module

public import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Step
public meta import ProverX64V3Clmul.Shim.Start.Callees.FromUtf8.Cuts

/-!
# `from_utf8`'s loop: the head, the word loop and the ASCII loop

The walks from the head (`.LBB86_3`), the word loop (`.LBB86_8` and past its bound check) and the
ASCII loop (`.LBB86_11`), their leaves literal, checked by the kernel, each leaf's edge to the cut
at its stop (`edgeChk`); then each cut's step (`Next`): the word loop's sixteen ASCII bytes
(`win16_ascii`, the fast path) and the ASCII loop's byte are core's characters of width one
(`ascii_run`), which keeps the invariant.
-/

namespace ProverX64V3Clmul.Shim.Start.FromUtf8

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ConvertsFromUtf8 (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false


@[expose] public section

sym_walk wHead := run code (jumpTable code) cuts head.i head.S
sym_walk wBlk := run code (jumpTable code) cuts blk.i blk.S
sym_walk wBlkRd := run code (jumpTable code) cuts blkRd.i blkRd.S
sym_walk wAsc := run code (jumpTable code) cuts asc.i asc.S

theorem head_edges : (leavesOf (run code (jumpTable code) cuts head.i head.S)).all
    (edgeChk head) = true := by rw [wHead]; decide +kernel

theorem blk_edges : (leavesOf (run code (jumpTable code) cuts blk.i blk.S)).all
    (edgeChk blk) = true := by rw [wBlk]; decide +kernel

theorem blkRd_edges : (leavesOf (run code (jumpTable code) cuts blkRd.i blkRd.S)).all
    (edgeChk blkRd) = true := by rw [wBlkRd]; decide +kernel

theorem asc_edges : (leavesOf (run code (jumpTable code) cuts asc.i asc.S)).all
    (edgeChk asc) = true := by rw [wAsc]; decide +kernel


/-! ## The steps -/

section
variable [Host] {k S : Nat} {bs : List UInt8} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The head**: the end with `i = n` (core's loop at the end), else `.LBB86_4` with a window of
`min (n - i) 4` bytes. -/
theorem head_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH head (LP bs m0) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs .head g)) st := by
  obtain ⟨hdf, hfr, hile, hinv, h20⟩ := hA.p
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hsz : (ba bs).size = bs.length := size_ba bs
  have h3 := g3_eq hpre hA
  have h19 := g_ofNat (g 19)
  have hE := head_edges
  rw [wHead] at hE
  simp only [leavesOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, edgeChk] at hE
  obtain ⟨hE0, hE1, hE2, hE3, hE4⟩ := hE
  refine At2.walk hp hA wHead ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `i = n`: valid.
    have hc0 : belowN.eval (head.envAt k g st.data) = true := hc.1
    rw [belowN_eval (env := head.envAt k g st.data) h19 h3 (g 19).isLt (Nat.lt_trans hlt (by decide))] at hc0
    have hn : (g 19).toNat = bs.length := by simp at hc0; omega
    obtain ⟨g', h⟩ := to_fin hpre hA (dirty1 rfl) rfl hm hpc hE0 hdf hfr (v := true)
      (inv_end (by rw [hsz, ← hn]; exact hinv))
    exact .done _ (.inl (.inl ⟨g', h⟩))
  · -- `i < n`: `.LBB86_4`.
    have hc0 : belowN.eval (head.envAt k g st.data) = false := hc.1
    rw [belowN_eval (env := head.envAt k g st.data) h19 h3 (g 19).isLt (Nat.lt_trans hlt (by decide))] at hc0
    have hin : (g 19).toNat < bs.length := by simp at hc0; omega
    obtain ⟨K, hK⟩ : ∃ K, K = min (bs.length - (g 19).toNat) 4 := ⟨_, rfl⟩
    have hK1 : 1 ≤ K := by omega
    have hK4 : K ≤ 4 := by omega
    have go : ∀ K, 1 ≤ K → K ≤ 4 → (K = 4 ∨ (g 19).toNat + K = bs.length) →
        (g 19).toNat + K ≤ bs.length →
        edgeOk2 (σOf wHead.S0) head (byte K) 2 wHead.S0 lim = true →
        Eventually (step1 Host.exe) (Next k bs m0 (μ bs .head g)) st' := by
      intro K hK1 hK4 hKe hKn he
      obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc he (c := 0) (adv_toNat rfl rfl (by omega) hlt)
        (fun _ ↦ by omega) (F := ByteP K bs m0) fun g' h19' h22' h20' ↦
          ⟨⟨⟨hm.df.trans hdf, fr_next hpre hA rfl hfr hm (wr_of_edge he), by omega,
            by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩, by omega, h22'⟩, by omega,
            by omega, by omega⟩
      refine .done _ (.inr ⟨.byte K, g', hA', ?_⟩)
      simp only [μ, h19', Nat.add_zero]
      repeat' split
      all_goals omega
    interval_cases K
    · exact go 1 (by decide) (by decide) (by omega) (by omega) hE1
    · exact go 2 (by decide) (by decide) (by omega) (by omega) hE2
    · exact go 3 (by decide) (by decide) (by omega) (by omega) hE3
    · exact go 4 (by decide) (by decide) (by omega) (by omega) hE4

/-- **The word loop's head**: to the head at `i ≥ n`, to the ASCII loop past `n - 15`, else past the
bound check. -/
theorem blk_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH blk (LP bs m0) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs .blk g)) st := by
  obtain ⟨hdf, hfr, hile, hinv, h20⟩ := hA.p
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hlt64 : bs.length < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  have h3 := g3_eq hpre hA
  have h19 := g_ofNat (g 19)
  have hE := blk_edges
  rw [wBlk] at hE
  simp only [leavesOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, edgeChk] at hE
  obtain ⟨hE0, hE1, hE2⟩ := hE
  have hb := belowN_eval (env := blk.envAt k g st.data) h19 h3 (g 19).isLt hlt64
  have hr := geq_eval (env := blk.envAt k g st.data) (j1 := 19) (j2 := 20) h19 h20 (g 19).isLt
    (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt64)
  have hfr' : ∀ {st' : MachineState} {L : SState}, Match (blk.envAt k g st.data) L st'.data →
      writesWithin L lim = true → Fr m0 st'.data := fun hm hw ↦ fr_next hpre hA rfl hfr hm hw
  refine At2.walk hp hA wBlk ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `i ≥ n`: the head.
    have hc0 : belowN.eval (blk.envAt k g st.data) = true := hc.1
    rw [hb] at hc0
    simp only [decide_eq_true_eq] at hc0
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE0 (c := 0) (adv_toNat rfl rfl (by omega) hlt)
      (fun h ↦ by simp at h) (F := LP bs m0) fun g' h19' _ h20' ↦
        ⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE0), by omega,
          by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩
    refine .done _ (.inr ⟨.head, g', hA', ?_⟩)
    simp only [μ, h19', Nat.add_zero]
    rw [ite_eq_left (by omega)]
    omega
  · -- `n - 15 ≤ i < n`: the ASCII loop.
    have hc0 : belowN.eval (blk.envAt k g st.data) = false := hc.1
    rw [hb] at hc0
    simp only [decide_eq_false_iff_not] at hc0
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE1 (c := 0) (adv_toNat rfl rfl (by omega) hlt)
      (fun _ ↦ by omega) (F := WinP 1 bs m0) fun g' h19' h22' h20' ↦
        ⟨⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE1), by omega,
          by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩, by omega, h22'⟩
    refine .done _ (.inr ⟨.asc, g', hA', ?_⟩)
    simp only [μ, h19', Nat.add_zero]
    omega
  · -- `i < n - 15`: past the bound check.
    have hc0 : (SBool.not (.cmp .ult .W64 (.var 19) (.var 20))).eval (blk.envAt k g st.data) = false :=
      hc.1
    rw [hr] at hc0
    simp only [decide_eq_false_iff_not] at hc0
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE2 (c := 0) (adv_toNat rfl rfl (by omega) hlt)
      (fun _ ↦ by omega)
      (F := fun g d ↦ WinP 16 bs m0 g d ∧ (g 19).toNat + 15 < bs.length) fun g' h19' h22' h20' ↦
        ⟨⟨⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE2), by omega,
          by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩, by omega, h22'⟩, by omega⟩
    refine .done _ (.inr ⟨.blkRd, g', hA', ?_⟩)
    simp only [μ, h19', Nat.add_zero]
    omega

/-- **The word test's sixteen bytes are ASCII.** -/
theorem win16_ascii (hpre : StartK.FromUtf8Pre S bs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 24 NoOut NoH c P g st) (hd : c.dirty = [(0, 0, 24)])
    (h0 : c.rs[0]? = some (17, 32)) (h2 : c.rs[2]? = some (22, 16))
    (h22 : g 22 = g Reg64.rsi.idx + g 19)
    (hw : ((c.envAt k g st.data).load 2 8 8 ||| (c.envAt k g st.data).load 2 0 8) &&&
      BitVec.ofNat 64 highs = 0#64) :
    ∀ j (hj : j < (ba bs).size), (g 19).toNat ≤ j → j < (g 19).toNat + 16 →
      ((ba bs)[j]).toNat < 0x80 := by
  intro j hj h1 h2'
  have hsz : (ba bs).size = bs.length := size_ba bs
  have hb : (c.envAt k g st.data).base 2 = reg m0 .rsi + BitVec.ofNat 64 (g 19).toNat := by
    rw [Env.base_eq (n := 16) (by show (c.regions g)[2]? = _; rw [Cut.regions_get, h2]; rfl), h22,
      hA.fixed.regs .rsi, ← g_ofNat]
  have hbyte : ∀ off t, t < 8 → off + t + (g 19).toNat = j →
      (byteOf ((c.envAt k g st.data).load 2 off 8) t).toNat = ((ba bs)[j]).toNat := by
    intro off t ht he
    rw [byteOf_load ht (by decide), hb, addr_add]
    show ((st.data.dmem.get? _).getD 0).toNat = _
    rw [show (g 19).toNat + (off + t) = j by omega,
      byte_kept hpre hA hd h0 (by rw [← hsz]; exact hj), getElem_ba]
    rfl
  by_cases hlo : j < (g 19).toNat + 8
  · rw [← hbyte 0 (j - (g 19).toNat) (by omega) (by omega)]
    exact (word_ascii hw (t := j - (g 19).toNat) (by omega)).2
  · rw [← hbyte 8 (j - (g 19).toNat - 8) (by omega) (by omega)]
    exact (word_ascii hw (t := j - (g 19).toNat - 8) (by omega)).1

/-- **Past the word loop's bound check**: sixteen ASCII bytes back to its head at `i + 16`, else
the ASCII loop at `i`. -/
theorem blkRd_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH blkRd (fact bs m0 .blkRd) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs .blkRd g)) st := by
  obtain ⟨⟨⟨hdf, hfr, hile, hinv, h20⟩, hiw, h22⟩, h15⟩ := hA.p
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hlt64 : bs.length < 2 ^ 64 := Nat.lt_trans hlt (by decide)
  have hsz : (ba bs).size = bs.length := size_ba bs
  have h3 := g3_eq hpre hA
  have h19 := g_ofNat (g 19)
  have hE := blkRd_edges
  rw [wBlkRd] at hE
  simp only [leavesOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, edgeChk] at hE
  obtain ⟨hE0, hE1, hE2⟩ := hE
  have hfr' : ∀ {st' : MachineState} {L : SState}, Match (blkRd.envAt k g st.data) L st'.data →
      writesWithin L lim = true → Fr m0 st'.data := fun hm hw ↦ fr_next hpre hA rfl hfr hm hw
  refine At2.walk hp hA wBlkRd ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- Sixteen ASCII bytes: the word loop's head at `i + 16`.
    have hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .or .W64 (.load 2 8 8) (.load 2 0 8))
      (.lit highs)) (.lit 0)).eval (blkRd.envAt k g st.data) = true := hc.1
    rw [word_eval, beq_iff_eq] at hc0
    have hinv' : Inv (ba bs) ((g 19).toNat + 16) :=
      ascii_run hinv 16 (by rw [hsz]; omega) (win16_ascii hpre hA rfl rfl rfl h22 hc0)
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE0 (c := 16) (adv_toNat rfl rfl (by omega) hlt)
      (fun h ↦ by simp at h) (F := LP bs m0) fun g' h19' _ h20' ↦
        ⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE0), by omega, by rw [h19']; exact hinv',
          h20'.trans h20⟩
    refine .done _ (.inr ⟨.blk, g', hA', ?_⟩)
    simp only [μ, h19']
    omega
  · -- `i ≥ n`: no such leaf, `i + 16 ≤ n`.
    have hc0 : belowN.eval (blkRd.envAt k g st.data) = true := hc.1
    rw [belowN_eval (env := blkRd.envAt k g st.data) h19 h3 (g 19).isLt hlt64] at hc0
    simp only [decide_eq_true_eq] at hc0
    omega
  · -- A byte not ASCII among the sixteen: the ASCII loop at `i`.
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE2 (c := 0) (adv_toNat rfl rfl (by omega) hlt)
      (fun _ ↦ by omega) (F := WinP 1 bs m0) fun g' h19' h22' h20' ↦
        ⟨⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE2), by omega,
          by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩, by omega, h22'⟩
    refine .done _ (.inr ⟨.asc, g', hA', ?_⟩)
    simp only [μ, h19', Nat.add_zero]
    omega

/-- **The ASCII loop**: back to the head at a byte not ASCII, else past the byte, to the end at
the last. -/
theorem asc_step (hp : Placed code k) (hpre : StartK.FromUtf8Pre S bs m0)
    (hA : At2 k m0 24 NoOut NoH asc (WinP 1 bs m0) g st) :
    Eventually (step1 Host.exe) (Next k bs m0 (μ bs .asc g)) st := by
  obtain ⟨⟨hdf, hfr, hile, hinv, h20⟩, hiw, h22⟩ := hA.p
  have hlt := hpre.2.2.2.2.2.2.2.2.1
  have hsz : (ba bs).size = bs.length := size_ba bs
  have hin : (g 19).toNat < bs.length := by omega
  have h3 := g3_eq hpre hA
  have h19 := g_ofNat (g 19)
  have hx : (asc.envAt k g st.data).load 2 0 1 = BitVec.ofNat 64 (bAt bs (g 19).toNat) := by
    rw [load_win hpre hA rfl rfl rfl h22 (o := 0) (by omega)]
    simp only [Nat.add_zero]
    show _ = BitVec.ofNat 64 (bt (ba bs) _)
    rw [bt_of (by rw [hsz]; exact hin), getElem_ba]
  have hhi := ascHigh_eval hx (bt_lt _ _)
  have hne := neq1_eval (env := asc.envAt k g st.data) h19 h3 hlt hin
  have hbyte : ((ba bs)[(g 19).toNat]'(by rw [hsz]; exact hin)).toNat = bAt bs (g 19).toNat := by
    show _ = bt (ba bs) _
    rw [bt_of]
  have hE := asc_edges
  rw [wAsc] at hE
  simp only [leavesOf, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, edgeChk] at hE
  obtain ⟨hE0, hE1, hE2⟩ := hE
  have hfr' : ∀ {st' : MachineState} {L : SState}, Match (asc.envAt k g st.data) L st'.data →
      writesWithin L lim = true → Fr m0 st'.data := fun hm hw ↦ fr_next hpre hA rfl hfr hm hw
  have hasc : ¬ 128 ≤ bAt bs (g 19).toNat → Inv (ba bs) ((g 19).toNat + 1) := fun h ↦
    ascii_run hinv 1 (by rw [hsz]; omega) fun j hj h1 h2 ↦ by
      obtain rfl : j = (g 19).toNat := by omega
      rw [hbyte]; omega
  refine At2.walk hp hA wAsc ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- A byte not ASCII: the head at `i`.
    have hc0 : (SBool.msb .W8 (.bin .sub .W8 (.load 2 0 1) (.lit 0))).eval (asc.envAt k g st.data) =
      true := hc.1
    rw [hhi, decide_eq_true_eq] at hc0
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE0 (c := 0) (adv_toNat rfl rfl (by omega) hlt)
      (fun h ↦ by simp at h) (F := LP bs m0) fun g' h19' _ h20' ↦
        ⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE0), by omega,
          by rw [h19', Nat.add_zero]; exact hinv, h20'.trans h20⟩
    refine .done _ (.inr ⟨.head, g', hA', ?_⟩)
    simp only [μ, h19', Nat.add_zero]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · -- An ASCII byte, not the last: the ASCII loop at `i + 1`.
    have hc0 : (SBool.not (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 19) (.lit 1)))).eval
      (asc.envAt k g st.data) = true := hc.1
    have hc1 : (SBool.msb .W8 (.bin .sub .W8 (.load 2 0 1) (.lit 0))).eval (asc.envAt k g st.data) =
      false := hc.2.1
    rw [hne, decide_eq_true_eq] at hc0
    rw [hhi, decide_eq_false_iff_not] at hc1
    obtain ⟨g', hA', h19'⟩ := to_loop hpre hA (dirty1 rfl) rfl hm hpc hE1 (c := 1) (adv_toNat rfl rfl (by omega) hlt)
      (fun _ ↦ by omega) (F := WinP 1 bs m0) fun g' h19' h22' h20' ↦
        ⟨⟨hm.df.trans hdf, hfr' hm (wr_of_edge hE1), by omega,
          by rw [h19']; exact hasc hc1, h20'.trans h20⟩, by omega, h22'⟩
    refine .done _ (.inr ⟨.asc, g', hA', ?_⟩)
    simp only [μ, h19']
    omega
  · -- The last byte, ASCII: valid.
    have hc0 : (SBool.not (.cmp .eq .W64 (.var 3) (.bin .add .W64 (.var 19) (.lit 1)))).eval
      (asc.envAt k g st.data) = false := hc.1
    have hc1 : (SBool.msb .W8 (.bin .sub .W8 (.load 2 0 1) (.lit 0))).eval (asc.envAt k g st.data) =
      false := hc.2.1
    rw [hne, decide_eq_false_iff_not, Decidable.not_not] at hc0
    rw [hhi, decide_eq_false_iff_not] at hc1
    have hinv' := hasc hc1
    obtain ⟨g', h⟩ := to_fin hpre hA (dirty1 rfl) rfl hm hpc hE2 hdf hfr (v := true)
      (inv_end (by rw [hsz, hc0]; exact hinv'))
    exact .done _ (.inl (.inl ⟨g', h⟩))

end

end

end ProverX64V3Clmul.Shim.Start.FromUtf8
