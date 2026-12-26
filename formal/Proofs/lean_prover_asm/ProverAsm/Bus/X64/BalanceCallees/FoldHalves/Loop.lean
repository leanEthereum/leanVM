module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Blk

/-!
# `from_iter<F192>`: after `malloc`, and the loop

A null block ends at `handle_error`, a stop entry; else `r`'s address (`pm_step`), its limbs (`rc_step`); the
product of pair `i` (`hd_step`: `lo`'s limbs and the coefficients' networks, `net_red`); the output stored, then the
next pair or the `Vec` returned (`rq_step`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Bus.Closure7Closure0FromIter (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Bus.X64.ProductsInto.Kernel (sameNet_eval net_red lwk net cl ch xor64)
open ProverAsm.Bus.X64.LayoutTables (usize_leaf esAt_of_limbs exitOk_within)

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- **After `malloc`**: a null block ends at `handle_error`; else `r`'s address. -/
theorem pm_step (hp : Placed code k) (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) pm (PPm rt σ0 m0 v ptr) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 v r m0 st' ∨
      ∃ g', At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) rc (PRc rt σ0 m0 v r ptr rp) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h20, h22, hn, σ1, hrt, hcase⟩ := hA.p
  have hstd : Std0 pm = true := by decide +kernel
  have hdo : DirtyOk pm = true := by decide +kernel
  obtain ⟨-, -, -, -, -, -, h16, -⟩ := pre_parts hpre
  have l16 := it_load hpre hS hA hstd hdo (o := 16) (by decide) h16
  obtain ⟨h17, h5, -, -, h19⟩ := base0 hA hstd
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wPm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have hc1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 25) (g 25)) (BitVec.ofNat 64 0) = false at hc1
    rw [and64, ProverAsm.Bus.X64.LayoutTables.eq64] at hc1
    have h0 : g 25 ≠ 0#64 := fun h => by rw [h] at hc1; simp at hc1
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st'.data.dmem := hA.kept.trans hk
    have e21 : gOf σRc (pm.envAt k g st.data) 21 = rp := by
      show (pm.envAt k g st.data).load 2 16 8 = rp
      rw [l16]; simp
    refine .done _ (.inr ⟨_, hA.next (B := rc) hm hpc (σ := σRc) (p := 5) (lim := []) okPmRc
      (fresh_rc hpre hS hk0 h17 h5 e21) (fun q hq => by cases hq) (fun q hq => ?_)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hm.df.trans hdf, h20, h22, hn, e21, σ1, rtAt_frame hpre hS hA hstd hm wwPm (by decide) hrt, hl,
        hnb.kept hk, h0, h8, ⟨by unfold NoWrap; have := (g 25).isLt; simp; omega, fun j hj => by simp at hj⟩⟩⟩)
    simp only [rc, List.mem_singleton] at hq
    subst hq
    exact tab_bound hpre (by
      show (rc.regions (gOf σRc (pm.envAt k g st.data)))[4]? = some (tabAddr, 16)
      rw [Cut.regions_get]
      show some (g 19, 16) = _
      rw [h19])

/-- **`r`'s limbs**, then the loop's head with no output done. -/
theorem rc_step (hp : Placed code k) (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) rc (PRc rt σ0 m0 v r ptr rp) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) hd (PHd rt σ0 m0 v r ptr) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hdf, h20, h22, hn, h21, hblk⟩ := hA.p
  have hstd : Std0 rc = true := by decide +kernel
  have hdo : DirtyOk rc = true := by decide +kernel
  obtain ⟨h17, h5, h4, h18, h19⟩ := base0 hA hstd
  have hb5 : (rc.envAt k g st.data).base 5 = rp := by
    rw [Env.base_eq (b := g 21) (n := 24) rfl]; exact h21
  have r0 := r_load hpre hS hA hdo hb5 0
  have r1 := r_load hpre hS hA hdo hb5 1
  have r2 := r_load hpre hS hA hdo hb5 2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRc ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hblk' : BlkInv rt σ0 m0 v r (g 25) 0 st'.data :=
    blkInv_core hpre hS hblk (Nat.zero_le _) (hm.sameOutside_within hA.wf wwRc) hk
      fun a ha => by obtain ⟨q, hq, -⟩ := ha; cases hq
  obtain ⟨σ, -, -, hnb, -⟩ := id hblk'
  refine .done _ ⟨_, hA.next (B := hd) hm hpc (σ := σHd) (p := 5) (lim := []) okRcHd
    (fresh_hd hpre hS (hA.kept.trans hk) h17 h5 h4 h18 h19 hn hnb (i := 0)
      (by show g 20 = ptr + BitVec.ofNat 64 (48 * 0); rw [h20]; simp)
      (by show g 25 = g 25 + BitVec.ofNat 64 (24 * 0); simp))
    (loop_aliases rfl rfl
      (by
        show g 20 = BinOp.apply .add .W64 (g 20) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 2))
        rw [add64, mul64]; simp)
      (by show g 25 = BinOp.apply .add .W64 (g 25) (BitVec.ofNat 64 0); rw [add64]; simp))
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨0, hm.df.trans hdf, h20, h22, r0, r1, r2, hn, rfl, by show (g 22).toNat = _; rw [h22]; rfl,
      by show g 20 = ptr + BitVec.ofNat 64 (48 * 0); rw [h20]; simp,
      by show g 25 = g 25 + BitVec.ofNat 64 (24 * 0); simp, hblk'⟩⟩

/-- **The product of pair `i`**: `lo`'s limbs and the coefficients of `r · (lo + hi)`, unreduced. -/
theorem hd_step (hp : Placed code k) (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) hd (PHd rt σ0 m0 v r ptr) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 48 (Ou σ0 S m0) (Hp σ0 m0) rq (PRq rt σ0 m0 v r ptr) g' st' (rtRel σ0.own) ∧ g' 28 = g 28) st := by
  obtain ⟨i, hdf, h20, h22, h30, h31, h34, hi, h27, h28, h40, h41, hblk⟩ := hA.p
  have hdo : DirtyOk hd = true := by decide +kernel
  have hb5 : (hd.envAt k g st.data).base 5 = ptr + BitVec.ofNat 64 (48 * i) := by
    rw [Env.base_eq (b := g 40) (n := 48) rfl]; exact h40
  have hpl := pair_load hpre hS hA hdo hi hb5
  have hx : ∀ m < 3, (rL m).eval (hd.envAt k g st.data) = lwk m r := fun m hm => by
    match m, hm with
    | 0, _ => exact h30
    | 1, _ => exact h31
    | 2, _ => exact h34
  have hy : ∀ m < 3, (sL m).eval (hd.envAt k g st.data) = lwk m (loOf v i + hiOf v i) := fun m hm => by
    match m, hm with
    | 0, _ =>
      show BinOp.apply .xor .W64 ((hd.envAt k g st.data).load 5 (0 + 8 * (0 : Fin 3).val) 8)
        ((hd.envAt k g st.data).load 5 (24 + 8 * (0 : Fin 3).val) 8) = lw0 _
      rw [xor64, (hpl 0).1, (hpl 0).2, lw0_add]; rfl
    | 1, _ =>
      show BinOp.apply .xor .W64 ((hd.envAt k g st.data).load 5 (0 + 8 * (1 : Fin 3).val) 8)
        ((hd.envAt k g st.data).load 5 (24 + 8 * (1 : Fin 3).val) 8) = lw1 _
      rw [xor64, (hpl 1).1, (hpl 1).2, lw1_add]; rfl
    | 2, _ =>
      show BinOp.apply .xor .W64 ((hd.envAt k g st.data).load 5 (0 + 8 * (2 : Fin 3).val) 8)
        ((hd.envAt k g st.data).load 5 (24 + 8 * (2 : Fin 3).val) 8) = lw2 _
      rw [xor64, (hpl 2).1, (hpl 2).2, lw2_add]; rfl
  have hnet := netHd
  simp only [netOk, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hnet
  obtain ⟨⟨n00, n01⟩, ⟨n10, n11⟩, n20, n21⟩ := hnet
  have c0 : red ((laneOf wHd.S0 .mm8 0).eval (hd.envAt k g st.data))
      ((laneOf wHd.S0 .mm8 1).eval (hd.envAt k g st.data)) = lw0 (r * (loOf v i + hiOf v i)) := by
    rw [sameNet_eval n00, sameNet_eval n01]; exact net_red (k := 0) (by decide) hx hy
  have c1 : red ((laneOf wHd.S0 .mm5 0).eval (hd.envAt k g st.data))
      ((laneOf wHd.S0 .mm5 1).eval (hd.envAt k g st.data)) = lw1 (r * (loOf v i + hiOf v i)) := by
    rw [sameNet_eval n10, sameNet_eval n11]; exact net_red (k := 1) (by decide) hx hy
  have c2 : red ((laneOf wHd.S0 .mm6 0).eval (hd.envAt k g st.data))
      ((laneOf wHd.S0 .mm6 1).eval (hd.envAt k g st.data)) = lw2 (r * (loOf v i + hiOf v i)) := by
    rw [sameNet_eval n20, sameNet_eval n21]; exact net_red (k := 2) (by decide) hx hy
  have l50 : gOf (σRq wHd.S0) (hd.envAt k g st.data) 50 = lw0 (loOf v i) := by
    show (sv (σRq wHd.S0) 50).eval _ = _; rw [loRq.1]; exact (hpl 0).1
  have l51 : gOf (σRq wHd.S0) (hd.envAt k g st.data) 51 = lw1 (loOf v i) := by
    show (sv (σRq wHd.S0) 51).eval _ = _; rw [loRq.2.1]; exact (hpl 1).1
  have l52 : gOf (σRq wHd.S0) (hd.envAt k g st.data) 52 = lw2 (loOf v i) := by
    show (sv (σRq wHd.S0) 52).eval _ = _; rw [loRq.2.2]; exact (hpl 2).1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wHd ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine .done _ ⟨_, hA.next (B := rq) hm hpc (σ := σRq wHd.S0) (p := 7) (lim := []) okHdRq
    (fresh2_none (by decide))
    (loop_aliases rfl rfl (by
      show g 40 = BinOp.apply .add .W64 (g 20) (BinOp.apply .mul .W64 (g 27) (BitVec.ofNat 64 2))
      rw [add64, mul64, h40, h20, h27, ← BitVec.ofNat_mul, show 24 * i * 2 = 48 * i by ring])
      (by show g 41 = BinOp.apply .add .W64 (g 25) (g 27); rw [add64, h41, h27]))
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨i, ⟨hm.df.trans hdf, h20, h22, h30, h31, h34, hi, h27, h28, h40, h41,
      blkInv_core hpre hS hblk hi.le (hm.sameOutside_within hA.wf wwHd) hk
        fun a ha => by obtain ⟨q, hq, -⟩ := ha; cases hq⟩, l50, l51, l52, c0, c1, c2⟩, rfl⟩

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
