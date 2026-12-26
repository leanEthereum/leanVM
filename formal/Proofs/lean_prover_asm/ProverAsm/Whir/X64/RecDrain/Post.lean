module

public import ProverAsm.Whir.X64.RecDrain.Loop
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: the slot taken

From `post`: `WORKER_ID` past the view's slots panics (`panic_bounds_check`, a stop entry); the
worker's slot read and its tag zeroed; an empty claim writes the slot back (not reached: a claim is
not empty); else the chunks' loop head at the claim's first chunk (`post_step`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Whir.X64.FoldRows (shl64 mul64 add64 ult64 envAt_vars')
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk wPost := run code (jumpTable code) cuts post.i post.S

/-- `3 · (x << 14)`, as the code computes `49152 x`. -/
def m49 (x : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 x (.lit 14)) (.bin .mul .W64 (.bin .shl .W64 x (.lit 14)) (.lit 2))

/-- The edge from `post` to `oh`: the claim's first chunk, the slot's words, the frame's words. -/
def σC : List (Nat × Sym) :=
  [(30, .var 4), (31, .bin .add .W64 (.bin .shl .W64 (.var 4) (.lit 11)) (.lit 2048)),
    (32, .un .neg .W64 (.bin .shl .W64 (.var 4) (.lit 11))), (33, .un .neg .W64 (m49 (.var 4))),
    (34, .lit 0), (35, .load 9 0 8), (36, .load 9 8 8), (37, .load 9 16 8), (38, .load 9 24 8),
    (39, .load 5 8 8), (40, .load 6 8 8), (41, .bin .add .W64 (.lit 16) (m49 (.var 4))),
    (42, .load 5 0 8), (43, .load 3 0 8), (44, iS)]

/-! ## Arithmetic -/

/-- A word of memory is below `2^64`. -/
theorem wordOf_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (digits_lt (fun j => ((d.get? (a + BitVec.ofNat 64 j)).getD 0).toNat)
    (fun j => UInt8.toNat_lt _) 8) (by decide)

/-- **The slot's value at the entry**, from its words. -/
theorem cur_old [Kraken.Labels] {d : DataMem} {a : BitVec 64} {g : Nat → BitVec 64}
    (h35 : g 35 = BitVec.ofNat 64 (wordOf d a 8))
    (h36 : g 36 = BitVec.ofNat 64 (wordOf d (a + 8#64) 8))
    (h37 : g 37 = BitVec.ofNat 64 (wordOf d (a + 16#64) 8))
    (h38 : g 38 = BitVec.ofNat 64 (wordOf d (a + 24#64) 8)) : Cur (optOf d a) g := by
  have hlt := wordOf_lt d a
  have e35 : (g 35).toNat = wordOf d a 8 := by rw [h35, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold optOf
  split
  · show (g 35).toNat % 2 = 0; rw [e35]; assumption
  · refine ⟨by rw [e35]; omega, ?_, ?_, ?_⟩
    · rw [h36]; rfl
    · rw [h37]; rfl
    · rw [h38]; rfl

theorem shl11 (x : BitVec 64) : BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 11))
    (BitVec.ofNat 64 2048) = BitVec.ofNat 64 (2048 * (x.toNat + 1)) := by
  rw [add64, shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem neg11 (x : BitVec 64) : UnOp.apply .neg .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 11)) =
    -BitVec.ofNat 64 (2048 * x.toNat) := by
  rw [shl64 _ (by decide)]
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem m49_eval [Kraken.Labels] {env : Env} {x : Sym} :
    (m49 x).eval env = BitVec.ofNat 64 (49152 * (x.eval env).toNat) := by
  simp only [m49, Sym.eval, add64, mul64, shl64 _ (show 14 < 64 by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem neg_eval (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp [UnOp.apply, low, ext]

/-- The worker's offset `WORKER_ID · 1 << 7`. -/
theorem iS_eval (w : Nat) :
    BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 7) =
      BitVec.ofNat 64 (slotBytes * w) := by
  rw [mul64, shl64 _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, slotBytes]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- The rows' count is below `2^60`. -/
theorem n_lt (hpre : Pre rt S P c σ0 m0) : P.p.length < 2 ^ 60 := by
  have := (inv_rows hpre.2.2.2.2.2.2.1).2.1.1
  unfold NoWrap at this
  have := P.pp.isLt
  omega

/-- A chunk of the claim starts below the rows' count. -/
theorem chunk_lt (hpre : Pre rt S P c σ0 m0) {t : Nat} (ht : t < c.stop) : 2048 * t < P.p.length := by
  have h := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Prm.tasks roundChunk at h
  have : t + 1 ≤ (P.p.length + 2048 - 1) / 2048 := by omega
  rw [Nat.le_div_iff_mul_le (by decide)] at this
  omega

/-- The slots' offsets fit. -/
theorem slots_lt (hpre : Pre rt S P c σ0 m0) : slotBytes * P.T < 2 ^ 64 + 1 := by
  have := (inv_slots hpre.2.2.2.2.2.2.1).1
  unfold NoWrap at this
  have := P.base.isLt
  omega

/-- **A word of the slot** as a walk loads it, at a cut whose memory there is the entry's. -/
theorem slot_word (hpre : Pre rt S P c σ0 m0) {cu : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hc : Std0 cu = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 112) (h5 : g 5 = P.data)
    (h18 : g 18 = tabA) (hb : Bases P c g)
    (hd : ∀ j < 32, d.dmem.get? (P.slot c.worker + BitVec.ofNat 64 j) =
      m0.dmem.get? (P.slot c.worker + BitVec.ofNat 64 j)) {off : Nat} (hoff : off + 8 ≤ 32) :
    (cu.envAt k g d).load 9 off 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (P.slot c.worker + BitVec.ofNat 64 off) 8) := by
  have hr : (cu.envAt k g d).regions[9]? = some (P.slot c.worker, 32) := by
    show (cu.regions g)[9]? = _; rw [regions_eq hc h17 h5 h18 hb (by decide)]; rfl
  have hm := (inv_slots hpre.2.2.2.2.2.2.1).2 _ hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine load_word hr (WordAt.of_agree ⟨fun j hj => ?_, rfl⟩ fun j hj => ?_)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm.2 _ (by omega)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hd _ (by omega)

/-- **The slot taken**: a panic, or the chunks' loop head at the claim's first chunk. -/
theorem post_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH post (PC rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH oh (POh rt σ0 m0 P c) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩ := hA.p
  have hc : Std0 post = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans hpre.1
  have h18 := base18 hA hc
  have h4 : (g 4).toNat = c.start := by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact hpre.2.1
  have h3 : (g 3).toNat = c.stop := by rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx]; exact hpre.2.2.1
  have hlt := hpre.2.2.2.2.2.2.2.2.2.2.2.1
  have hkr := keptR hpre hS hA hc hb (by decide +kernel)
  set E0 := post.envAt k g st.data with hE0
  have hslot : ∀ j < 32, st.data.dmem.get? (P.slot c.worker + BitVec.ofNat 64 j) =
      m0.dmem.get? (P.slot c.worker + BitVec.ofNat 64 j) := fun j hj =>
    mine_kept_f hpre hS hA hc hb (by decide +kernel)
      (((regs0_cases (i := 9) hpre (by decide) rfl).resolve_left (by omega)).2.2 j hj)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · -- an empty claim: not reached
    have h1 := hcd.1
    simp only [SBool.eval, Sym.eval, ult64, envAt_vars'] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, h4, h3] at h1
    omega
  · -- the claim's first chunk
    have hw : ∀ {i : Nat} {b : BitVec 64} {n off v : Nat}, 0 < i → i < 9 → (regs0 m0 P c)[i]? = some (b, n) →
        off + 8 ≤ n → WordAt m0.dmem (b + BitVec.ofNat 64 off) 8 v → E0.load i off 8 = BitVec.ofNat 64 v :=
      fun hi0 hi hbi hoff hwd => region_word hpre hS hc h17 h5 h18 hb hkr hi0 hi hbi hoff hwd
    obtain ⟨-, -, hv0, hv8, -, -, hmc0, hmc8, -, hpv16, -⟩ := hpre.2.2.2.2.2.2.1
    have gO : ∀ j, (σC.lookup j).isNone → gOf σC E0 j = g j := fun j hj => by
      show ((σC.lookup j).getD (.var j)).eval E0 = _
      rw [Option.isNone_iff_eq_none.mp hj]; rfl
    have hb' : Bases P c (gOf σC E0) := by
      obtain ⟨b20, b21, b22, b23, b24, b25, b26⟩ := hb
      exact ⟨(gO 20 rfl).trans b20, (gO 21 rfl).trans b21, (gO 22 rfl).trans b22,
        (gO 23 rfl).trans b23, (gO 24 rfl).trans b24, (gO 25 rfl).trans b25, (gO 26 rfl).trans b26⟩
    have e39 : gOf σC E0 39 = P.ev := by
      show E0.load 5 8 8 = _
      rw [hw (i := 5) (by decide) (by decide) rfl (by decide) hmc8]; simp
    have e42 : gOf σC E0 42 = P.pv := by
      show E0.load 5 0 8 = _
      rw [hw (i := 5) (by decide) (by decide) rfl (by decide) (by simpa using hmc0)]; simp
    have hbase : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, i < 10 → (regs0 m0 P c)[i]? = some (b, n) →
        (oh.envAt k (gOf σC E0) st'.data).base i = b := fun {i b n} hi h =>
      Env.base_eq (n := n) (show (oh.regions (gOf σC E0))[i]? = _ by
        rw [regions_eq (by decide +kernel) ((gO 17 rfl).trans h17) ((gO 5 rfl).trans h5)
          ((gO 18 rfl).trans h18) hb' hi, h])
    refine .done _ (.inr ⟨_, hA.next (B := oh) hm hpc (σ := σC) (p := 10) (lim := [(0, 0, 112), (9, 0, 8)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim) ⟨⟨hm.df.trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := [(0, 0, 112), (9, 0, 8)]) (by decide +kernel)
          (by decide) hrt, hlive⟩, hb'⟩, c.start, ⟨le_refl _, hlt, ?_, ?_, ?_, ?_, ?_, e39, ?_, ?_, e42,
          ?_, ?_⟩, ?_⟩⟩)
    · -- the frame's pointers
      simp only [oh, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show gOf σC E0 39 = _ + BitVec.ofInt 64 (-8)
        rw [e39, hbase (i := 7) (by decide) rfl]; bv_omega
      · show gOf σC E0 42 = _ + BitVec.ofInt 64 (-8)
        rw [e42, hbase (i := 6) (by decide) rfl]; bv_omega
    · show g 4 = _; rw [← h4]; simp
    · show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 4) (BitVec.ofNat 64 11)) (BitVec.ofNat 64 2048) = _
      rw [shl11, h4]
    · show UnOp.apply .neg .W64 (BinOp.apply .shl .W64 (g 4) (BitVec.ofNat 64 11)) = _
      rw [neg11, h4]
    · show UnOp.apply .neg .W64 ((m49 (.var 4)).eval E0) = _
      rw [neg_eval, m49_eval]
      show -BitVec.ofNat 64 (49152 * (g 4).toNat) = _
      rw [h4]
    · show BitVec.ofNat 64 0 = _; simp
    · show E0.load 6 8 8 = _
      exact hw (i := 6) (by decide) (by decide) rfl (by decide) (by
        rw [show P.pv + 8#64 + BitVec.ofNat 64 8 = P.pv + 16#64 by bv_omega]; exact hpv16)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) ((m49 (.var 4)).eval E0) = _
      rw [add64, m49_eval]
      show BitVec.ofNat 64 16 + BitVec.ofNat 64 (49152 * (g 4).toNat) = _
      rw [h4, BitVec.add_comm, ← BitVec.ofNat_add]
    · show E0.load 3 0 8 = _
      rw [hw (i := 3) (by decide) (by decide) rfl (by decide) (by simpa using hv0)]; simp
    · show BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E0.load 8 0 8) (E0.load 3 8 8)) (BitVec.ofNat 64 7) = _
      rw [hw (i := 8) (by decide) (by decide) rfl (by decide) (by simpa using hpre.2.2.2.2.2.1),
        hw (i := 3) (by decide) (by decide) rfl (by decide) hv8, iS_eval]
    · rw [slotSum_self]
      refine cur_old (d := m0.dmem) (a := P.slot c.worker) ?_ ?_ ?_ ?_
      · show E0.load 9 0 8 = _
        rw [slot_word hpre hc h17 h5 h18 hb hslot (by decide)]; simp
      · exact slot_word hpre hc h17 h5 h18 hb hslot (off := 8) (by decide)
      · exact slot_word hpre hc h17 h5 h18 hb hslot (off := 16) (by decide)
      · exact slot_word hpre hc h17 h5 h18 hb hslot (off := 24) (by decide)

end

end

end ProverAsm.Whir.X64.RecDrain
