module

public import ProverAsm.Layout.FillJob.Tramp.NtLoop

/-!
# The fills' trampolines: a column's middle and tail

- `c786_step`: after the head's copy (`c786`), the aligned middle by the streaming loop (`ntLoop_spec`), or
  nothing when it is empty, to the tail (`c745`) with the head and the middle in the window;
- `c745_step`: the tail's `memcpy` (`Ok.colMemcpy`), to `c755` with the column done.

The middle's values: its bound `B` the rest rounded down to `64` (`bnd_toNat`), its destination `dstOf + head`
(64-aligned: a nonempty middle follows a head up to the boundary), its source `srcOf + head`.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (Copied eq_add_of_inRange)
open ProverAsm.Witness.X64.Lanes (or_eq_add)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

/-! ## Values -/

section
variable [Kraken.Labels]

/-- `min L h` as the code computes it: `L` when it is below `h`. -/
theorem eval_iteMin {env : Env} {j : Nat} {X : Sym} {L h : Nat} (hj : env.vars j = BitVec.ofNat 64 L)
    (hL : L < 2 ^ 64) (hX : (X.eval env).toNat = h) :
    ((Sym.ite (.cmp .ult .W64 (.var j) X) (.var j) X).eval env).toNat = min L h := by
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
  rw [hj]
  split
  · next hlt =>
    rw [toNat_ofNat_lt hL]
    simp only [BitVec.ult, toNat_ofNat_lt hL, hX, decide_eq_true_eq] at hlt
    omega
  · next hlt =>
    rw [hX]
    simp only [BitVec.ult, toNat_ofNat_lt hL, hX, decide_eq_true_eq] at hlt
    omega

/-- **The middle's bound**: the rest rounded down to `64`. -/
theorem bnd_toNat {env : Env} : (bndS.eval env).toNat = (env.vars 43).toNat / 64 * 64 := by
  show (BinOp.apply .and .W64 (env.vars 43) (BitVec.ofNat 64 m64)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64]
  exact ProverAsm.Witness.X64.Lanes.and_m64 _

omit [Kraken.Labels] in
/-- The tail's length: the rest modulo `64`. -/
theorem and63_toNat (v : BitVec 64) : (BinOp.apply .and .W32 v (BitVec.ofNat 64 63)).toNat = v.toNat % 64 := by
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show Width.W32.bits = 32 from rfl, show (63 % 2 ^ 64 % 2 ^ 32 : Nat) = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  have := v.isLt
  omega

omit [Kraken.Labels] in
/-- The frame's words of the cuts from a task's head on: values of ghosts and literals; in the frame, or `memcpy`'s
GOT slot. -/
theorem baseWords_ok {O : Offs} (hb : BufOk O) {ws : List Write}
    (hws : ∀ w ∈ ws, symAvoids [] w.v = true ∧ w.r = 0 ∧ w.off + w.n ≤ O.fsz + 8) :
    ∀ w ∈ savedWords O ++ [gotW] ++ envWords O ++ taskWords O ++ ws, symAvoids [] w.v = true ∧
      ((w.r = 0 ∧ w.off + w.n ≤ O.fsz + 8) ∨ (w.r = 2 ∧ w.off = 0 ∧ w.n = 8)) := by
  have hbi := hb.bufIn
  have hs := hb.slots
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, -, -, -, -, -⟩ := hs
  intro w hw
  simp only [savedWords, gotW, envWords, taskWords, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at hw
  rcases hw with ((((h | h) | h) | h) | h)
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, .inl ⟨rfl, by dsimp only; omega⟩⟩
  · subst h; exact ⟨rfl, .inr ⟨rfl, rfl, rfl⟩⟩
  · rcases h with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨e, he, rfl⟩
    all_goals first
      | exact ⟨rfl, .inl ⟨rfl, by simp only [fw]; omega⟩⟩
      | exact ⟨rfl, .inl ⟨rfl, by have := hb.extra e he; simp only [fw]; omega⟩⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, .inl ⟨rfl, by simp only [fw]; omega⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hws w h
    exact ⟨h1, .inl ⟨h2, h3⟩⟩

omit [Kraken.Labels] in
theorem copyWords_ok {O : Offs} (hb : BufOk O) :
    ∀ w ∈ copyWords O, symAvoids [] w.v = true ∧ w.r = 0 ∧ w.off + w.n ≤ O.fsz + 8 := by
  have hbi := hb.bufIn
  have hs := hb.slots
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, s12, s13, s14, s15, s16⟩ := hs
  intro w hw
  simp only [copyWords, colWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl | rfl) | rfl <;> exact ⟨rfl, rfl, by simp only [fw]; omega⟩

omit [Kraken.Labels] in
theorem colWords_ok {O : Offs} (hb : BufOk O) :
    ∀ w ∈ colWords O, symAvoids [] w.v = true ∧ w.r = 0 ∧ w.off + w.n ≤ O.fsz + 8 := fun w hw ↦
  copyWords_ok hb w (List.mem_append_left _ hw)

end

/-! ## The middle -/

section
variable [Host] {O : Offs} {x : Ctx} {k : Nat}

/-- A cut's word is off the windows: in the frame, or `memcpy`'s GOT slot. -/
theorem Ok.word_notWin (hx : Ok O x) {env : Env} (h0 : env.base 0 = x.fr O) (h2 : env.base 2 = gotAddr "memcpy")
    {w : Write} (hw : (w.r = 0 ∧ w.off + w.n ≤ O.fsz + 8) ∨ (w.r = 2 ∧ w.off = 0 ∧ w.n = 8)) {i : Nat}
    (hi : i < w.n) : ¬ InRegions (fillColRegions x.kind x.a) (env.base w.r + BitVec.ofNat 64 (w.off + i)) := by
  rcases hw with ⟨hr, hn⟩ | ⟨hr, ho, hn⟩
  · rw [hr, h0]
    exact fun hwin ↦ (hx.win_notStk hwin).1 (hx.frameByte (by omega)).1
  · rw [hr, h2, ho, Nat.zero_add]
    exact fun hwin ↦ ((hx.gotRegion.2.2 i (by rw [hn] at hi; exact hi)).2.2) (.inr (.inr (.inr hwin)))

/-- **The middle**: from after the head's copy, the aligned middle copied (by the streaming loop, or nothing), to
the tail. -/
theorem c786_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c786 O) (P786 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c745 O) (P745 O x) g' st' ∧
      tk g' = tk g ∧ col g' = col g) st := by
  obtain ⟨⟨hR, hT, hC, hM, hW, hBuf⟩, hCp⟩ := hA.p
  obtain ⟨S0, S1, hrun, hok0, hchk⟩ := hw.w786
  have hcol : col g < O.nCols := hC.1
  have h35 : g 35 = BitVec.ofNat 64 (col g) := by rw [col, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hreg := regions_rsC (c := c786 O) rfl hR hC.2.1
  have hreg5 := regions_rsC (c := c745 O) rfl hR hC.2.1
  have hd : ∀ q ∈ (c786 O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by simpa [c786, base] using hq
  have h0 : ((c786 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  set E := (c786 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  obtain ⟨hne, h40, h41, h42, h43, h44⟩ := hCp
  have hbnd : (bndS.eval E).toNat = (g 43).toNat / 64 * 64 := bnd_toNat
  refine At2.walk hp hA hrun ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no middle
    have hcb : cB.eval E = true := hc.1
    have hz : (g 43).toNat / 64 * 64 = 0 := by
      have h := hcb
      simp only [cB, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at h
      have := congrArg BitVec.toNat h
      rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl] at this
      rw [← hbnd]; exact this
    obtain ⟨hM', hW', hBuf'⟩ := hx.edgeB hb hA h0 hm (edgeOk2_writes hok0) hM hW hBuf
    have hW'' : WinOk x (tk g) (col g) ((g 42).toNat + (g 43).toNat / 64 * 64) st'.data.dmem := by
      rw [hz, Nat.add_zero]; exact hW'
    exact .done _ ⟨_, hx.next (B := c745 O) (σ := []) hA hm hpc (p := 8) (by decide) hok0 (limB_ok hb) h0 hd rfl rfl
      hreg5 (hx.colRegs_ok hcol) roC_ok (colCut_aliases rfl hreg5 hR h35 hC.2.1) rfl
      ⟨⟨hR, hT, hC, hM', hW'', hBuf'⟩, hne, h40, h41, h42, h43, h44⟩, rfl, rfl⟩
  · -- the streaming loop
    have hcb : cB.eval E = false := hc.1
    simp only [chk802, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hbx, hcx⟩, hdx⟩, hax⟩, hem⟩, hsp, hbp, h12, h13, h14, h15⟩ := hchk
    set t := tk g with ht
    set c := col g with hc'
    have hts : t < x.cl.stop := hT.2.1
    have hlen := hx.winLen
    have hci : c < x.a.windows.length := by rw [hlen]; exact hcol
    have hne' : x.a.windows[c].2 ≠ 0 := by rwa [← winAt_eq hci]
    obtain ⟨hL0, hL32, hrow⟩ := hx.rows_le hts
    have hwnw := hx.win_ok hci hne'
    unfold NoWrap at hwnw
    set D := dstOf x t c with hD
    have hDn : D.toNat = x.a.windows[c].1.toNat + 256 * t := by
      rw [hx.dst_toNat hci hne' (by omega), winAt_eq hci]
    have e41 : g 41 = D := h41
    set hd0 := (g 42).toNat with hhd0
    have hh : hd0 = min (8 * x.L t) (hOf D.toNat) := by rw [← e41]; exact h42
    set B := (g 43).toNat / 64 * 64 with hB
    have hBpos : 0 < B := by
      have h := hcb
      simp only [cB, SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at h
      have : (bndS.eval E).toNat ≠ 0 := fun h0 ↦ h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
      rw [hbnd] at this; omega
    have hrest : (g 43).toNat = 8 * x.L t - hd0 := h43
    have hhd : hd0 = hOf D.toNat := by
      have := Nat.min_le_left (8 * x.L t) (hOf D.toNat); omega
    have hh64 : hOf D.toNat < 64 := by unfold hOf; omega
    have hBle : hd0 + B ≤ 8 * x.L t := by omega
    -- the loop's values
    have e29 : g 29 + g 40 = BitVec.ofNat 64 63 + D := by
      rw [hT.2.2.2.2.1, h40, hD, dstOf, BitVec.ofNat_add]
      simp only [ht, hc', tk, col]
      ac_rfl
    have eX : (Sym.bin .sub .W64 (.bin .add .W64 (.var 30) (.bin .and .W64 (.bin .add .W64 (.var 29) (.var 40))
        (.lit m64))) (.var 40)).eval E = ((BitVec.ofNat 64 63 + D) &&& BitVec.ofNat 64 m64) - D := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show g 30 + ((g 29 + g 40) &&& BitVec.ofNat 64 m64) - g 40 = _
      rw [e29, hT.2.2.2.2.2.1, h40, hD, dstOf, BitVec.zero_sub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg,
        BitVec.neg_add, BitVec.sub_eq_add_neg]
      simp only [ht, hc', tk, col]
      ac_rfl
    have hoff : (offS.eval E) = g 42 := by
      apply BitVec.eq_of_toNat_eq
      rw [show offS = Sym.ite (.cmp .ult .W64 (.var 38) _) (.var 38) _ from rfl,
        eval_iteMin (L := 8 * x.L t) (h := hOf D.toNat) hC.2.2.2.1 (by omega) (by rw [eX]; exact align_sub D), ← hh]
    have hA_ : loopDst.eval E = D + BitVec.ofNat 64 hd0 := by
      show offS.eval E + (g 31 + g 40) = _
      rw [hoff, hT.2.2.2.2.2.2, h40, hD, dstOf,
        show BitVec.ofNat 64 hd0 = g 42 by rw [hhd0, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
      simp only [ht, hc', tk, col]
      ac_rfl
    set Sv := srcOf O x c + BitVec.ofNat 64 hd0 with hSv
    have hS_ : loopSrc.eval E = Sv + BitVec.ofNat 64 32 := by
      show g 37 + offS.eval E = _
      rw [hoff, hC.2.2.1, hSv, srcOf,
        show BitVec.ofNat 64 hd0 = g 42 by rw [hhd0, BitVec.ofNat_toNat, BitVec.setWidth_eq],
        show BitVec.ofNat 64 (O.buf + 32 + 256 * c) = BitVec.ofNat 64 (O.buf + 256 * c) + BitVec.ofNat 64 32 by
          rw [← BitVec.ofNat_add]; congr 1; omega]
      simp only [hc', col]
      ac_rfl
    have hB_ : bndS.eval E = BitVec.ofNat 64 B := by
      apply BitVec.eq_of_toNat_eq; rw [hbnd, toNat_ofNat_lt (by omega)]
    -- the facts of the loop
    have hfr := hx.frame_ok
    have hbi := hb.bufIn
    have hfsz := hx.fsz56
    have hk1 : Kept x.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have winB : ∀ j < 8 * x.L t, InRegions (fillColRegions x.kind x.a) (D + BitVec.ofNat 64 j) :=
      fun j hj ↦ hx.winByte hci hne' (by omega)
    have srcE : ∀ j, j < 256 → srcOf O x c + BitVec.ofNat 64 j =
        x.fr O + BitVec.ofNat 64 (O.buf + 8 + 256 * c + j) := fun j _ ↦ by
      rw [srcOf, Ctx.rsp, show (8#64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, add_add_ofNat]
      congr 2; omega
    have srcB : ∀ j < 256, scratchRet x.m0 x.S (srcOf O x c + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [srcE j hj]; exact (hx.frameByte (by omega)).1
    have srcN : (srcOf O x c).toNat = (x.fr O).toNat + (O.buf + 8 + 256 * c) := by
      have e := srcE 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at e
      rw [e, hx.frameByte_toNat (by omega)]
    have AN : (D + BitVec.ofNat 64 hd0).toNat = D.toNat + hd0 := by rw [toNat_add_ofNat _ _ (by omega)]
    have SN : Sv.toNat = (srcOf O x c).toNat + hd0 := by
      rw [hSv, toNat_add_ofNat _ _ (by have := hfr.1; unfold NoWrap at this; omega)]
    have aB : ∀ j < B, InRegions (fillColRegions x.kind x.a) (D + BitVec.ofNat 64 hd0 + BitVec.ofNat 64 j) :=
      fun j hj ↦ by rw [add_add_ofNat]; exact winB _ (by omega)
    have sBy : ∀ j < B, scratchRet x.m0 x.S (Sv + BitVec.ofNat 64 j) :=
      fun j hj ↦ by rw [hSv, add_add_ofNat]; exact srcB _ (by omega)
    have hl : NOk (D + BitVec.ofNat 64 hd0) Sv B := by
      refine ⟨by rw [AN, hhd]; unfold hOf; omega, by omega, by unfold NoWrap; rw [AN, hDn]; omega,
        by unfold NoWrap; rw [SN, srcN]; have := hfr.1; unfold NoWrap at this; omega, ?_, by omega⟩
      exact apart_of_bytes' (P := fun p ↦ ¬ scratchRet x.m0 x.S p) hBpos hBpos (le_refl _) (le_refl _)
        (fun j hj ↦ (hx.win_notStk (aB j hj)).1) fun j hj h ↦ h (sBy j hj)
    have hreg1 : ∀ r v, S1.reg r = some v → st1.data.regs.get64 r = v.eval E := fun r v h ↦ hm.regs r v h
    have hh0 : NHead (D + BitVec.ofNat 64 hd0) Sv B 0 st1.data := by
      refine ⟨by rw [hreg1 _ _ hbx, hA_], by rw [hreg1 _ _ hdx]; rfl, by rw [hreg1 _ _ hcx, hS_],
        by rw [hreg1 _ _ hax, hB_], rfl, fun j hj ↦ hk1 _ (hx.jMapped (hx.winJ (aB j hj))),
        fun j hj ↦ hk1 _ (hx.stackMapped (sBy j hj))⟩
    have hst1 : st1 = ⟨st1.data, Host.addrOf (k + O.i802)⟩ := by
      obtain ⟨d, pc⟩ := st1
      exact congrArg (fun q ↦ (⟨d, q⟩ : MachineState)) hpc
    rw [hst1]
    refine (ntLoop_spec hp hw hl hBpos hh0).mono fun st2 ⟨hpc2, hcp, hso, hk, hkeep⟩ ↦ ?_
    -- the walk to the loop writes nothing
    have hem' : S1.mem = [] := List.isEmpty_iff.mp hem
    have hs01 : SameOutside st.data.dmem st1.data.dmem (fun _ ↦ False) :=
      (hm.sameOutside_within hA.wf (lim := []) (by simp only [writesWithin, hem', List.all_nil])).mono
        fun _ ⟨_, hq, _⟩ ↦ by cases hq
    have hso' : SameOutside st.data.dmem st2.data.dmem (InRange (D + BitVec.ofNat 64 hd0) B) :=
      fun p hp ↦ (hso p hp).trans (hs01 p id)
    have hkk : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hk
    have hWl : ∀ p, InRange (D + BitVec.ofNat 64 hd0) B p → WinLow O x p := fun p h ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
      exact .inl (aB j hj)
    have hdf2 : st2.data.df = false := by rw [hkeep.2, hm.df]; exact hM.df
    have hreg5' := regions_rsC (c := c745 O) rfl hR hC.2.1
    have hb0 : ∀ d, ((c786 O).envAt k g d).base 0 = x.fr O := fun _ ↦ base_of hreg (r := 0) rfl
    have hb0' : ∀ d, ((c745 O).envAt k g d).base 0 = x.fr O := fun _ ↦ base_of hreg5' (r := 0) rfl
    have hb2 : ∀ d, ((c786 O).envAt k g d).base 2 = gotAddr "memcpy" := fun _ ↦ base_of hreg (r := 2) rfl
    have hwords := baseWords_ok hb (copyWords_ok hb)
    refine ⟨g, At2.ofPiece (B := c745 O) (H' := NoH) (P' := P745 O x) hA hpc2 rfl rfl rfl
      (fun q hq ↦ by simpa [c786, c745, base] using hq) (fun _ h ↦ h) hkk hso' (fun a ha ↦ ?_) (fun p hp ↦ ?_)
      (fun w hw ↦ ⟨hw, eval_avoids (J := []) (env := (c745 O).envAt k g st2.data) (env' := (c786 O).envAt k g st.data)
        (fun _ _ ↦ rfl) w.v (hwords w hw).1, fun i hi hwi ↦ ?_⟩)
      (fun p hp ↦ ?_) (colCut_aliases rfl hreg5' hR h35 hC.2.1) (fun q hq ↦ by simp [c745, base] at hq) rfl ?_,
      rfl, rfl⟩
    · exact .inr (.inr (.inl (.inr (.inr (.inr (hWl a ha |>.elim id fun hlo ↦ absurd hlo (by
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange ha
        exact (hx.win_notStk (aB j hj)).2)))))))
    · -- the registers: the loop keeps them from the walk's leaf
      have hk2 : ∀ r, r ≠ .rdx → r ≠ .rsi → st2.data.regs.get64 r = st1.data.regs.get64 r := hkeep.1
      simp only [c745, base, colRegs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (hsp.trans rfl)]
        show (Sym.ptr 0 8).eval E = (Sym.ptr 0 8).eval _
        simp only [Sym.eval, hb0']
        rw [hE, hb0]
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (h15.trans rfl)]; rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (h14.trans rfl)]; rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (h13.trans rfl)]; rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (h12.trans rfl)]; rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ (hbp.trans rfl)]; rfl
      · rw [hk2 _ (by decide) (by decide), hreg1 _ _ hax]; rfl
    · obtain ⟨j, hj, e⟩ := eq_add_of_inRange hwi
      exact hx.word_notWin (hb0 _) (hb2 _) (hwords w hw).2 hi (by rw [e]; exact aB j hj)
    · simp only [c745, base, labs, List.mem_singleton] at hp
      subst hp; rfl
    · -- the facts at the tail
      have hWin : WinOk x t c (hd0 + B) st2.data.dmem :=
        hx.winCopy hT.1 hts hcol hne hBle hW hBuf
          (Copied.pre hs01 hcp (fun _ _ h ↦ h)) hso' fun p hp _ ↦ hp
      exact ⟨⟨hR, hT, hC, hx.memKeep hM hkk hso' hWl hdf2, hWin, hx.bufKeepW hb hBuf hso' hWl⟩,
        hne, h40, h41, h42, h43, h44⟩

/-- **The tail**: `memcpy` of the rest modulo `64`, to `c755` with the column done. -/
theorem c745_step {code : List Directive} (hp : Placed code k) (hw : WalksOk O code (jumpTable code))
    (hb : BufOk O) (hx : Ok O x) (hspec : MemcpySpec x.Sm) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 O.fsz (x.Out O) NoH (c745 O) (P745 O x) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 O.fsz (x.Out O) NoH (c755 O) (P755 O x) g' st' ∧
      tk g' = tk g ∧ col g' = col g) st := by
  obtain ⟨⟨hR, hT, hC, hM, hW, hBuf⟩, hne, h40, h41, h42, h43, h44⟩ := hA.p
  obtain ⟨S, hrun, hchk⟩ := hw.w745
  have hcol : col g < O.nCols := hC.1
  have h35 : g 35 = BitVec.ofNat 64 (col g) := by rw [col, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hreg := regions_rsC (c := c745 O) rfl hR hC.2.1
  have hreg5 := regions_rsC (c := c755 O) rfl hR hC.2.1
  have hd : ∀ q ∈ (c745 O).dirty, q = (0, 0, O.fsz) := fun q hq ↦ by simpa [c745, base] using hq
  have h0 : ((c745 O).regions g)[0]? = some (x.fr O, O.fsz + 8) := by rw [hreg]; rfl
  refine At2.walk hp hA hrun ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  set E := (c745 O).envAt k g st.data with hE
  have h0E : E.regions[0]? = some (x.fr O, O.fsz + 8) := h0
  simp only [chk745, Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨hdi, hsi⟩, hdx⟩, hsp⟩, hok⟩ := hchk
  set t := tk g with ht
  set c := col g with hc'
  have hts : t < x.cl.stop := hT.2.1
  obtain ⟨hL0, hL32, hrow⟩ := hx.rows_le hts
  set hd0 := (g 42).toNat with hhd0
  have hh : hd0 = min (8 * x.L t) (hOf (g 41).toNat) := h42
  have hh64 : hd0 < 64 := by
    have : hOf (g 41).toNat < 64 := by unfold hOf; omega
    omega
  set B := (g 43).toNat / 64 * 64 with hB
  have hrest : (g 43).toNat = 8 * x.L t - hd0 := h43
  have hbnd : (bndS.eval E).toNat = B := bnd_toNat
  have hoff : tailOff.eval E = BitVec.ofNat 64 (hd0 + B) := by
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .or .W64 (bndS.eval E) (g 42)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_or, hbnd, ← hhd0, or_eq_add (by omega) hh64, toNat_ofNat_lt (by omega)]
    omega
  have rdi : reg st1.data .rdi = dstOf x t c + BitVec.ofNat 64 (hd0 + B) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hdi]
    show BinOp.apply .add .W64 (tailOff.eval E) (g 41) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hoff, h41, BitVec.add_comm]; rfl
  have rsi : reg st1.data .rsi = srcOf O x c + BitVec.ofNat 64 (hd0 + B) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hsi]
    show BinOp.apply .add .W64 (tailOff.eval E) (g 44) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hoff, h44, BitVec.add_comm]; rfl
  have rdx : (reg st1.data .rdx).toNat = (g 43).toNat % 64 := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hdx]
    exact and63_toNat (g 43)
  have rsp : rspOf st1.data = x.fr O := by
    show reg st1.data .rsp = _
    rw [show reg st1.data .rsp = _ from hm.regs .rsp _ hsp, show (0 : Int) = ((0 : Nat) : Int) from rfl,
      eval_ptr h0E, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine (hx.colMemcpy (t := t) (c := c) hb hspec hA hreg hd rfl hm hpc rfl hok (le_refl _) rfl
    (by show ((c755 O).regions g)[0]? = _; rw [hreg5]; rfl) rfl
    (fun st2 ↦ colCut_aliases rfl hreg5 hR h35 hC.2.1) hT.1 hts hcol hne (by omega) rdi rsi rdx rsp hM hW hBuf
    fun d2 hM2 hW2 hBuf2 ↦ ?_).mono fun st2 h ↦ ⟨_, h, rfl, rfl⟩
  have e : hd0 + B + (g 43).toNat % 64 = 8 * x.L t := by omega
  rw [e] at hW2
  exact ⟨hR, hT, hC, hM2, winOk_colDone hW2, hBuf2⟩

end

end

end ProverAsm.Contract.Layout.FillTramp
