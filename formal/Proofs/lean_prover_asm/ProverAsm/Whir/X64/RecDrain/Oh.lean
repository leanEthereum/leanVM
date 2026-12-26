module

public import ProverAsm.Whir.X64.RecDrain.Count
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: a chunk's first row

From the chunks' loop head (`oh`): a chunk past `p`'s or `eq`'s rows panics (`slice_index_fail`;
not reached past `eq`'s, a chunk ends within `p`); a chunk without rows goes on to the next (not
reached); else the chunk's first row, at `.LBB677_8` (`h8`) when the slot holds a value, at
`.LBB677_15` (`h15`) when it holds none (`oh_step`).
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Whir.X64.FoldRows (add64 sub64 and64 eq64 ult64)
open ProverAsm.Field.Lanes (lw0 lw1 lw2)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk wOh := run code (jumpTable code) cuts oh.i oh.S

/-- A row's base from its pointer `x`: `x + 49152 (t - start) + 49152 start + 16 - 16`. -/
def rowS (x : Sym) : Sym :=
  .bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.var 34) x) (.var 41)) (.lit 16)

/-- The edge from `oh` to `h8` or `h15`: the rows' pointers, the offset, the counter, the sum `0`,
the rows' bases. -/
def σR : List (Nat × Sym) :=
  [(45, .bin .add .W64 (.var 34) (.load 7 0 8)), (46, .bin .add .W64 (.var 34) (.load 6 0 8)),
    (47, .var 41), (48, r13S), (49, .lit 0), (50, .lit 0), (51, .lit 0), (52, rowS (.load 6 0 8)),
    (53, rowS (.load 7 0 8))]

/-- The slot's tag as `.LBB677_3` tests it: its low bit. -/
theorem tag_eval (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, BitVec.toNat_eq]
  simp [BitVec.toNat_and, BitVec.toNat_setWidth, Nat.and_one_is_mod]

/-- A chunk's rows are not `0`. -/
theorem and_ne_zero {L : Nat} (h0 : 0 < L) (h1 : L ≤ 2048) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 L))
      (BitVec.ofNat 64 0) = false := by
  rw [and64, eq64]
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : L < 2 ^ 64)] at this
  omega

/-- A chunk's first row of a vector at `q`. -/
theorem row_base (q : BitVec 64) {s t : Nat} (h : s ≤ t) :
    BitVec.ofNat 64 (49152 * (t - s)) + q + BitVec.ofNat 64 (49152 * s + 16) - BitVec.ofNat 64 16 =
      q + BitVec.ofNat 64 (24 * (chunkLo t + 0)) := by
  rw [show 24 * (chunkLo t + 0) = 49152 * (t - s) + 49152 * s by unfold chunkLo roundChunk; omega,
    BitVec.ofNat_add, BitVec.ofNat_add]
  ring

theorem cur_none {o : Option E} {g : Nat → BitVec 64} (h : Cur o g) (h0 : (g 35).toNat % 2 = 0) :
    o = none := by
  cases o with
  | none => rfl
  | some x => have := h.1; omega

theorem cur_some {o : Option E} {g : Nat → BitVec 64} (h : Cur o g) (h1 : ¬(g 35).toNat % 2 = 0) :
    ∃ x, o = some x ∧ Cur (some x) g := by
  cases o with
  | none => exact absurd h h1
  | some x => exact ⟨x, rfl, h⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-- **A chunk's first row**: a panic, or the chunk's first row at `.LBB677_8` (a value in the slot)
or at `.LBB677_15` (none). -/
theorem oh_step (hp : Placed code k) (hpre : Pre rt S P c σ0 m0) (hS : 112 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH oh (POh rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (∃ g', At2 k m0 112 (Out σ0 S m0) noH h8 (P8 rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ g' 30 = g 30) ∨
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH h15 (P15 rt σ0 m0 P c) g' st' (rtRel σ0.own) ∧ g' 30 = g 30) st := by
  obtain ⟨⟨hdf, ⟨σ1, hrt, hlive⟩, hb⟩, t, hLp, hcur⟩ := hA.p
  obtain ⟨hst, htl, h30, h31, h32, h33, h34, h39, h40, h41, h42, h43, h44⟩ := hLp
  have hc : Std0 oh = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans hpre.1
  have h18 := base18 hA hc
  have hn := n_lt hpre
  have ht := chunk_lt hpre htl
  have hkr := keptR hpre hS hA hc hb (by decide +kernel)
  obtain ⟨hpe, -, hes, -, -⟩ := inv_rows hpre.2.2.2.2.2.2.1
  have heq : P.eq.length < 2 ^ 64 := by
    have := hes.1
    unfold NoWrap at this
    omega
  obtain ⟨-, -, -, -, -, -, -, -, hpv8, -, hev8, hev16, -⟩ := hpre.2.2.2.2.2.2.1
  set E0 := oh.envAt k g st.data with hE0
  have hw : ∀ {i : Nat} {b : BitVec 64} {n off v : Nat}, 0 < i → i < 9 → (regs0 m0 P c)[i]? = some (b, n) →
      off + 8 ≤ n → WordAt m0.dmem (b + BitVec.ofNat 64 off) 8 v → E0.load i off 8 = BitVec.ofNat 64 v :=
    fun hi0 hi hbi hoff hwd => region_word hpre hS hc h17 h5 h18 hb hkr hi0 hi hbi hoff hwd
  have e78 : E0.load 7 8 8 = BitVec.ofNat 64 P.eq.length :=
    hw (i := 7) (by decide) (by decide) rfl (by decide) (by
      rw [show P.ev + 8#64 + BitVec.ofNat 64 8 = P.ev + 16#64 by bv_omega]; exact hev16)
  have e70 : E0.load 7 0 8 = P.ep := by
    rw [hw (i := 7) (by decide) (by decide) rfl (by decide) (by simpa using hev8)]; simp
  have e60 : E0.load 6 0 8 = P.pp := by
    rw [hw (i := 6) (by decide) (by decide) rfl (by decide) (by simpa using hpv8)]; simp
  have hhi := hiS_eval (env := E0) h30 h40 hn ht
  have hcnt := cntS_eval (env := E0) h30 h40 hn ht
  have hr13 := r13S_eval (env := E0) h31 h32 h33 h40 hn ht
  obtain ⟨L, hL, hL0, hL1⟩ := rows_pos (n := P.p.length) ht
  obtain ⟨hlo, hhin⟩ := chunk_facts (n := P.p.length) ht
  -- the chunk has rows
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval E0 = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (cntS.eval E0) (cntS.eval E0))
      (BitVec.ofNat 64 0) = false
    rw [hcnt, show chunkHi P.p.length t - chunkLo t = L by omega]
    exact and_ne_zero hL0 hL1
  -- the chunk ends within `eq`
  have hq : (SBool.and (.not (.cmp .ult .W64 hiS (.load 7 8 8)))
      (.not (.cmp .eq .W64 hiS (.load 7 8 8)))).eval E0 = false := by
    show (!CmpOp.apply .ult .W64 (hiS.eval E0) (E0.load 7 8 8) &&
      !CmpOp.apply .eq .W64 (hiS.eval E0) (E0.load 7 8 8)) = false
    rw [hhi, e78, ult64, eq64]
    rcases Nat.lt_or_ge (chunkHi P.p.length t) P.eq.length with h | h
    · have : (BitVec.ofNat 64 (chunkHi P.p.length t)).toNat < (BitVec.ofNat 64 P.eq.length).toNat := by
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt heq]
        exact h
      rw [decide_eq_true this]
      rfl
    · rw [show chunkHi P.p.length t = P.eq.length by omega]
      simp
  have htag : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 35) (.lit 1)) (.lit 0)).eval E0 =
      decide ((g 35).toNat % 2 = 0) := tag_eval (g 35)
  -- the edge to either inner loop
  have gO : ∀ j, (σR.lookup j).isNone → gOf σR E0 j = g j := fun j hj => by
    show ((σR.lookup j).getD (.var j)).eval E0 = _
    rw [Option.isNone_iff_eq_none.mp hj]; rfl
  have hb' : Bases P c (gOf σR E0) := by
    obtain ⟨b20, b21, b22, b23, b24, b25, b26⟩ := hb
    exact ⟨(gO 20 rfl).trans b20, (gO 21 rfl).trans b21, (gO 22 rfl).trans b22,
      (gO 23 rfl).trans b23, (gO 24 rfl).trans b24, (gO 25 rfl).trans b25, (gO 26 rfl).trans b26⟩
  have hLp' : Lp P c (gOf σR E0) t :=
    ⟨hst, htl, (gO 30 rfl).trans h30, (gO 31 rfl).trans h31, (gO 32 rfl).trans h32,
      (gO 33 rfl).trans h33, (gO 34 rfl).trans h34, (gO 39 rfl).trans h39, (gO 40 rfl).trans h40,
      (gO 41 rfl).trans h41, (gO 42 rfl).trans h42, (gO 43 rfl).trans h43, (gO 44 rfl).trans h44⟩
  have e45 : gOf σR E0 45 = g 34 + P.ep := by
    show BinOp.apply .add .W64 (g 34) (E0.load 7 0 8) = _; rw [add64, e70]
  have e46 : gOf σR E0 46 = g 34 + P.pp := by
    show BinOp.apply .add .W64 (g 34) (E0.load 6 0 8) = _; rw [add64, e60]
  have e52 : gOf σR E0 52 = g 34 + P.pp + g 41 - BitVec.ofNat 64 16 := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 34) (E0.load 6 0 8))
      (g 41)) (BitVec.ofNat 64 16) = _
    rw [sub64, add64, add64, e60]
  have e53 : gOf σR E0 53 = g 34 + P.ep + g 41 - BitVec.ofNat 64 16 := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 34) (E0.load 7 0 8))
      (g 41)) (BitVec.ofNat 64 16) = _
    rw [sub64, add64, add64, e70]
  have hRw' : Rw P c (gOf σR E0) t 0 := by
    refine ⟨show 0 < chunkHi P.p.length t - chunkLo t by omega, by rw [e45, h34, BitVec.add_comm], by rw [e46, h34, BitVec.add_comm],
      by show g 41 = _; rw [h41], ?_⟩
    show r13S.eval E0 = _
    rw [hr13, Nat.sub_zero]
  have hRowB' : RowB P (gOf σR E0) t 0 :=
    ⟨by rw [e52, h34, h41]; exact row_base P.pp hst, by rw [e53, h34, h41]; exact row_base P.ep hst⟩
  have hAcc' : Acc (dotPart P.p P.eq t 0) (gOf σR E0) := ⟨rfl, rfl, rfl⟩
  have hi : chunkLo t + 0 < P.p.length := by omega
  have hal : ∀ {B : Cut2} {st' : MachineState}, B.aliases = alRow →
      (B.regions (gOf σR E0))[10]? = some (gOf σR E0 52, 24) →
      (B.regions (gOf σR E0))[11]? = some (gOf σR E0 53, 24) →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σR E0) st'.data) =
        (B.envAt k (gOf σR E0) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro B st' hB h10 h11 q hq
    rw [hB] at hq
    simp only [alRow, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (gOf σR E0 46) (gOf σR E0 47) = _
      rw [Env.base_eq (n := 24) (env := B.envAt k (gOf σR E0) st'.data) h10, add64, e46, e52,
        show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.sub_add_cancel]
      rfl
    · show BinOp.apply .add .W64 (gOf σR E0 45) (gOf σR E0 47) = _
      rw [Env.base_eq (n := 24) (env := B.envAt k (gOf σR E0) st'.data) h11, add64, e45, e53,
        show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.sub_add_cancel]
      rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOh
    ⟨rfl, trivial, trivial, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_,
    fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨_, _, hpc⟩ => ?_,
    fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · exact absurd (hq.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true
  · exact absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true
  · -- no value in the slot: `.LBB677_15`
    have h0 : (g 35).toNat % 2 = 0 := of_decide_eq_true (htag.symm.trans hcd.2.2.2.1)
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ (.inr (.inr ⟨_, hA.next (B := h15) hm hpc (σ := σR) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_rows hpre hS hk (by decide +kernel) rfl rfl rfl ((gO 17 rfl).trans h17)
        ((gO 5 rfl).trans h5) ((gO 18 rfl).trans h18) hb' hi
        (by show some (gOf σR E0 52, 24) = _; rw [hRowB'.1])
        (by show some (gOf σR E0 53, 24) = _; rw [hRowB'.2]))
      (hal rfl rfl rfl) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim)
      ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
          (by decide) hrt, hlive⟩, hb'⟩, t, 0, hLp', hRw', hRowB', cur_none hcur h0, hAcc', trivial⟩, rfl⟩))
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · exact absurd (hq.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true
  · exact absurd (hz.symm.trans hcd.2.1) Bool.false_ne_true
  · -- a value in the slot: `.LBB677_8`
    have h1 : ¬(g 35).toNat % 2 = 0 := of_decide_eq_false (htag.symm.trans hcd.2.2.2.1)
    obtain ⟨x, hx, hcx⟩ := cur_some hcur h1
    have hcx' : Cur (some x) (gOf σR E0) := by
      obtain ⟨c35, c36, c37, c38⟩ := hcx
      exact ⟨by rw [gO 35 rfl]; exact c35, (gO 36 rfl).trans c36, (gO 37 rfl).trans c37, (gO 38 rfl).trans c38⟩
    have hk : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ (.inr (.inl ⟨_, hA.next (B := h8) hm hpc (σ := σR) (p := 10) (lim := [])
      (by decide +kernel)
      (fresh_rows hpre hS hk (by decide +kernel) rfl rfl rfl ((gO 17 rfl).trans h17)
        ((gO 5 rfl).trans h5) ((gO 18 rfl).trans h18) hb' hi
        (by show some (gOf σR E0 52, 24) = _; rw [hRowB'.1])
        (by show some (gOf σR E0 53, 24) = _; rw [hRowB'.2]))
      (hal rfl rfl rfl) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        fun h => h.elim)
      ⟨⟨(df_leaf hm).trans hdf, ⟨σ1, rtAt_lim hpre hS hA hc hb hm (lim := []) (by decide +kernel)
          (by decide) hrt, hlive⟩, hb'⟩, t, 0, hLp', hRw', hRowB', ⟨x, hx, hcx'⟩, hAcc', trivial⟩, rfl⟩))

end

end

end ProverAsm.Whir.X64.RecDrain
