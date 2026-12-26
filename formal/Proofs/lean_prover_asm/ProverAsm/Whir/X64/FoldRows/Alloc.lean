module

public import ProverAsm.Whir.X64.FoldRows.Prologue
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.FoldRows.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesFoldRows

/-!
# `fold_rows`: the block

`malloc(24 · cap)` through the GOT when the capacity is not zero (`c5_step`), the dangling pointer
`8` when it is; a null block ends at `handle_error`, a stop entry (`pm_step`). Both reach the `Vec`
about to be stored (`vs`), whose frame slots `vmovdqa` moves are `16`-aligned (`alignW_ok`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverX64V3Clmul.Whir.WhirLanesFoldRows

set_option Elab.async false

@[expose] public section

sym_walk wC5 := run code (jumpTable code) cuts c5.i c5.S

sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-! ## The frame's aligned slots -/

omit [Host] in
/-- The low four bits of a word. -/
theorem and15_toNat (x : BitVec 64) : (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat = x.toNat % 16 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

omit [Host] in
/-- A frame offset `o` from a base at `8` mod `16`. -/
theorem frame_al {b : BitVec 64} {o : Nat} (hb : b.toNat + o < 2 ^ 64) :
    (b + BitVec.ofInt 64 (o : Int)).toNat = b.toNat + o := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **The frame's `16`-byte slots are aligned** at a cut with the regions every cut has. -/
theorem alignW_ok (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {c : Cut2}
    (hc : Std0 c = true) {g : Nat → BitVec 64} {d : MachineData}
    (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 176) :
    ∀ q ∈ alignW, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h16 := (pre_parts hpre).2.1
  have hb : (c.envAt k g d).base 0 = rspOf m0 - BitVec.ofNat 64 176 := by
    rw [Env.base_eq (region_get (k := k) (g := g) (d := d) hc (i := 0) (by decide))]
    exact h17
  have hlo := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  intro q hq
  simp only [alignW, alignFactAt, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;>
  · show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 _) (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, hb, frame_al (by rw [hlo]; omega), hlo]
    omega

/-! ## A callee's stack -/

/-- A callee's stack, entered 176 bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hpre : FoldRowsPre rt S σ0 rows w r m0) (hSr : Sr + 176 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 176) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 168 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h176 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 176 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 176 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h176]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hpre : FoldRowsPre rt S σ0 rows w r m0) (hSr : Sr + 176 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 176) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 176 ∧ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h176 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 176 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 176 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h176]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered 176 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : FoldRowsPre rt S σ0 rows w r m0) (hSr : Sr + 176 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 176)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h176 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
  refine ⟨⟨by rw [hd, h176]; omega, by rw [hd, h176]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun a ha ho => ?_, hrt.got,
    fun l hl i hi h => (pre_rt hpre).2.2.2.2.2 l hl i hi (callee_stack hpre hSr hd h).1⟩
  · have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 176 - Sr + i)) := by
      unfold scratchRet
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
        toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
      omega
    have := hk.getRt ((pre_rt hpre).2.2.2.1 _ hsr) ((pre_rt hpre).1.2.2 (S - 176 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 176 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h176]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h176]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
    obtain ⟨hm, hn⟩ := stack_ok hpre hs
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-! ## `malloc` -/

omit [Host] in
/-- The `Vec`'s invariant for no capacity, at the dangling pointer `8`. -/
theorem vInv_nil [Kraken.Labels] {d : MachineData} (hrt : RtAt rt σ0 m0 σ0 d) :
    VInv rt σ0 m0 rows w r 0 (BitVec.ofNat 64 8) 0 d :=
  ⟨σ0, hrt, fun _ h => h, by decide, by decide, le_refl _,
    ⟨by unfold NoWrap; simp, fun i hi => by simp at hi⟩, fun h => absurd h (by decide)⟩

/-- **The block**: no capacity, the dangling pointer; else `malloc(24 · cap)`. -/
theorem c5_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 176 ≤ S)
    (hpre : FoldRowsPre rt S σ0 rows w r m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c5 (PC5 rt σ0 m0 rows.length w) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) vs (PVs rt σ0 m0 rows w r) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 rows.length w) g' st' (rtRel σ0.own)) st := by
  have hS : 176 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hdf, hrt, h24, hlt⟩ := hA.p
  have h17 := base17 hA
  have h24S := c24S_eval (env := c5.envAt k g st.data) h24 hlt
  have hz : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 c24S c24S) (.lit 0)).eval
      (c5.envAt k g st.data) = b → (b = true ↔ capOf rows.length w = 0) := fun b hb => by
    rw [← hb]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (c24S.eval _) (c24S.eval _)) (BitVec.ofNat 64 0) = true ↔ _
    rw [eq64, and64, beq_iff_eq]
    constructor
    · intro h; rw [h] at h24S; simp at h24S; omega
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h24S, h]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wC5 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no capacity: the dangling pointer
    have h0 : capOf rows.length w = 0 := (hz true hc.1).mp rfl
    refine .done _ (.inl ⟨_, hA.next (B := vs) hm hpc (σ := [(25, .lit 8), (24, .lit 0)]) (p := 5)
      (lim := [(0, 0, 176)]) (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (alignW_ok hpre hS (by decide +kernel) h17)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, by rw [h0]; rfl, by rw [h0]; decide, ?_⟩⟩)
    rw [h0]
    exact vInv_nil (rtAt_frame hpre hS hA (by decide +kernel) hm (lim := [(0, 0, 176)]) (by decide +kernel)
      rfl hrt)
  · -- `malloc(24 · cap)`
    have hc0 : capOf rows.length w ≠ 0 := fun h => by
      have := (hz false hc.1).mpr h
      cases this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have h176 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 176) (by omega)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 176 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (c5.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (kept_frame hA (by decide +kernel))]
      exact BitVec.add_zero _
    have hrdi : (reg st1.data .rdi).toNat = 24 * capOf rows.length w := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi c24S rfl]; exact h24S
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data :=
      rtAt_frame hpre hS hA (by decide +kernel) hm (lim := [(0, 0, 176)]) (by decide +kernel) rfl hrt
    have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; omega, (df_leaf hm).trans hdf⟩ rfl
      (σ := [(27, c24S)]) (res := [(.rax, 25)]) (resM := []) (p := 5) (lim := [(0, 0, 176)])
      (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost hk0 (fun a h => .inl h) (fun a h => .inl (.inl h))
        (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
        (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 25)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's footprint misses the regions
      have hr5 : r < 5 := by
        have := regions_lt (B := c5.toCut) hr
        simpa [c5, rs0] using this
      rcases reg0_cases hpre hA (by decide +kernel) hr5 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, -, hmine⟩
      · have hfr : (rspOf m0 - BitVec.ofNat 64 176 + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - 176 + i := by rw [toNat_add_ofNat _ _ (by omega), h176]
        rcases h with h | h | h
        · exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.1 h
        · have := (callee_out hpre hSr hrsp h).2.1; rw [hfr] at this; omega
        · exact h
      · rcases h with h | h | h
        · exact (hmine i hi).2.1 h
        · exact (hmine i hi).2.2 (callee_out hpre hSr hrsp h).2.2
        · exact h
    · -- after the call
      have e24 : gC [(27, c24S)] [(.rax, 25)] [] (c5.envAt k g st.data) st2.data 24 = g 24 := rfl
      have e25 : gC [(27, c24S)] [(.rax, 25)] [] (c5.envAt k g st.data) st2.data 25 = reg st2.data .rax :=
        rfl
      refine ⟨hdf2, by rw [e24]; exact h24, Nat.pos_of_ne_zero hc0, hlt, σ1,
        ⟨hpost.inv, ⟨hpost.apart, hpost.got, hpost.threads⟩, fun a h => ?_⟩, ?_⟩
      · rcases hpost.owns a h with h | h | h
        · exact .inl h
        · exact hk0.isNoneRt h
        · exact h.elim
      · rw [e25]
        rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, hal16, hl⟩
        · exact .inl ⟨h0, hl⟩
        · rw [hrdi] at hl hH hal16
          refine .inr ⟨h0, hl, ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩,
            hal16 4 (by decide) (by omega)⟩
          rcases (hH.2.2 i hi).1 with h | h | h
          · exact .inl h
          · exact hk0.isNoneRt h
          · exact h.elim

/-- **After `malloc`**: a null block ends at `handle_error`; a block is the `Vec`'s. -/
theorem pm_step (hp : Placed code k) (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 rows.length w) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) vs (PVs rt σ0 m0 rows w r) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h24, hc0, hlt, σ1, hrt, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have hc1 : (BinOp.apply .and .W64 (g 25) (g 25) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars'] using this
    have h0 : g 25 ≠ 0#64 := by simpa [and64] using hc1
    obtain ⟨-, hl, hnb, h16⟩ := hcase.resolve_left fun h => h0 h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := vs) hm hpc (σ := []) (p := 5) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (alignW_ok hpre hS (by decide +kernel) (base17 hA))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, h24, hlt, σ1,
        rtAt_frame hpre hS hA (by decide +kernel) hm (lim := []) rfl rfl hrt,
        fun b hb => by rw [hl]; exact List.mem_cons_of_mem _ hb, h0, show (g 25).toNat % 8 = 0 by omega, Nat.zero_le _,
        ⟨by unfold NoWrap; have := (g 25).isLt; simp; omega, fun i hi => by simp at hi⟩,
        fun _ => ⟨hl, hnb.kept hk⟩⟩⟩)

end

end

end ProverAsm.Whir.X64.FoldRows
