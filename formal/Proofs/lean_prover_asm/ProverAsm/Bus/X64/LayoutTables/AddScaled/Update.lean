module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Value
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Ret
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the value added in

At `v2` the product `E::ONE * c` is at `176(%rsp)` (ghosts 52 to 54); the leaf XORs it into the entry's
value (region 6), limb by limb, which is `E` addition (`add_limb`): `self` holds `fk f g (k + 1)`
(`world_setVal`). With entries left the loop goes on at `o1`, the front's leaf; with none the function
returns (`v2_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count nodeBlocks frontEdge Step Step.blk stepAt path_split
  split_len leaf_facts gOf_some gOf_cut c_zero load_usize base_of usize_wrote)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- A limb XORed: the product's word `w` into the value's limb `u`. -/
theorem xor_lane (w : BitVec 64) (u : UInt64) :
    (w ^^^ BitVec.ofNat 64 u.toNat).toNat = (u ^^^ UInt64.ofBitVec w).toNat := by
  rw [show BitVec.ofNat 64 u.toNat = u.toBitVec from BitVec.eq_of_toNat_eq (by simp), BitVec.xor_comm]
  rfl

sym_walk wV2 := run code jt cuts v2.i v2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- **The product added in**: the next entry `o1`, or the return. -/
theorem v2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) v2 (PV2 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 f g tf m0 st' ∨ ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) o1 (PO1 rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .o1 g'' < μ .v2 g') st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  have hC := ctx hpre hS'
  have hc : Std0 v2 = true := by decide
  obtain ⟨t, h, kk, c, T, ctx', nd, ⟨kb, m, σ, fc, hG, hW, hfc, hplug, h30, ⟨hl, hPS, hsh⟩, hi, hm, hent⟩,
    hL, h50, h51, h55⟩ := hA.p
  obtain ⟨a, ks, es⟩ := nd
  set i := (g' 49).toNat with hi_def
  replace hi : i < ks.length := hi
  replace hm : ks[i].2.1 = m := hm
  replace hent : (plug ctx' ((Node.mk a ks es).setKey i (ks[i].1, m, ks[i].2.2 + 1 * c))).entries =
      (fk f g (kk + 1)).terms := hent
  have hnd := hit_node hW hplug hPS hsh
  rw [NodeAt.eq_def] at hnd
  have hold : EsAt st.data.dmem (off a (272 + 24 * i)) [ks[i].2.2] := (hnd.2.2.2.1 i hi).2
  let env := v2.envAt k g' st.data
  have hb6 : env.regions[6]? = some (off a (272 + 24 * i), 24) := by
    show (some (g' 51, 24) : Option (BitVec 64 × Nat)) = _
    rw [h51]; rfl
  -- the value's old limbs
  have hld : ∀ j : Fin 3, env.load 6 (8 * j.val) 8 = BitVec.ofNat 64 (ks[i].2.2.limb j).lane.toNat := fun j =>
    load_usize (by rw [base_of hb6]; exact esAt_limb hold j)
  have hpr : ∀ j : Fin 3, ((1 * c).limb j).lane = UInt64.ofBitVec (g' (52 + j.val)) := fun j => by
    rw [hL]; match j with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  have hk1 : Kept st.data.dmem st.data.dmem := fun _ h => h
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wV2 ⟨trivial, trivial, trivial⟩ ?_
  have common : ∀ (st' : MachineState) (Sy : SState), Match env Sy st'.data →
      Sy.mem = [⟨0, 208, 8, .var 55⟩, ⟨6, 16, 8, .bin .xor .W64 (.load 6 16 8) (.var 54)⟩,
        ⟨6, 8, 8, .bin .xor .W64 (.var 53) (.load 6 8 8)⟩, ⟨6, 0, 8, .bin .xor .W64 (.var 52) (.load 6 0 8)⟩] →
      World rt σ0 m0 tf σ (fk f g (kk + 1))
        (some (plug ctx' ((Node.mk a ks es).setKey i (ks[i].1, m, ks[i].2.2 + 1 * c)))) [] st'.data := by
    intro st' Sy hm' hmem
    have hw : writesWithin Sy [(0, 208, 216), (6, 0, 24)] = true := by rw [writesWithin, hmem]; decide
    have hs := hm'.sameOutside_within hA.wf hw
    have hk : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hA.wf
    have hwr : ∀ j : Fin 3, UsizeAt st'.data.dmem (off (off a (272 + 24 * i)) (8 * j.val))
        ((ks[i].2.2 + 1 * c).limb j).lane.toNat := fun j => by
      rw [add_limb, hpr j]
      match j with
      | ⟨0, _⟩ =>
        have := usize_wrote hm' hb6 (o := 0) (by omega) (v := .bin .xor .W64 (.var 52) (.load 6 0 8))
          (by rw [hmem]; decide)
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq] at this
        rw [show env.load 6 0 8 = _ from hld 0, xor_lane] at this
        exact this
      | ⟨1, _⟩ =>
        have := usize_wrote hm' hb6 (o := 8) (by omega) (v := .bin .xor .W64 (.var 53) (.load 6 8 8))
          (by rw [hmem]; decide)
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq] at this
        rw [show env.load 6 8 8 = _ from hld 1, xor_lane] at this
        exact this
      | ⟨2, _⟩ =>
        have := usize_wrote hm' hb6 (o := 16) (by omega) (v := .bin .xor .W64 (.load 6 16 8) (.var 54))
          (by rw [hmem]; decide)
        simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq] at this
        rw [show env.load 6 16 8 = _ from hld 2, BitVec.xor_comm, xor_lane] at this
        exact this
    have hv : EsAt st'.data.dmem (off a (272 + 24 * i)) [ks[i].2.2 + 1 * c] :=
      esAt_of_limbs (by simpa using hold.1) fun j => by simpa [off] using hwr j
    obtain ⟨hf, -⟩ := (pre_parts hpre).2.2.2.2
    refine world_setVal hpre hS' hA.kept hi (x := (m, ks[i].2.2 + 1 * c)) hm.symm hW hfc hplug hPS hsh hk hs
      (holeKept_of_match hm' hA.wf rfl)
      (fun p hp => ?_) hv ((df_leaf hm').trans hW.2.1) hent (FormRs.addScaled_sorted hf _ _)
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only at h1 h2
    · refine .inr ?_
      have hb' : (v2.regions g')[0]? = some (b, sz) := hb
      rw [Cut.regions_get, rs0_of_std hc] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨hS0, -⟩ := hC.stack
      rw [base17 hA, rsp_sub (by omega)] at h1 h2
      have hfr := frame_free hpre hS' hW (p := p) (by omega) (by omega)
      exact ⟨hfr.1, hfr.2.1, hfr.2.2.1, hfr.2.2.2⟩
    · rw [hb6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ((ProverX64V3Clmul.Runtime.inRange_iff (hA.wf.noWrap 6 _ _ hb6)).mpr ⟨by omega, h2⟩)
  -- the entries left
  obtain ⟨hO, hlt, -, -, -, hfe, h22⟩ := hG
  have hcnt : count t < 2 ^ 64 := by
    unfold count; rw [hO.2.2.2.2.2]; exact hO.2.2.2.1.1
  have e55 : (g' 55).toNat = count t - kk - 1 := by
    rw [h55, h22, BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]
    omega
  have hz := c_zero (env := env) (x := .var 55)
  refine ⟨fun st' ⟨hm', hcd, hpc⟩ => ?_, fun st' ⟨hm', hcd, hpc⟩ => ?_, trivial⟩
  · -- none left: the return
    have a0 := hcd.1
    dsimp only at a0
    rw [hz] at a0
    have hk1 : kk + 1 = count t := by
      have : ((Sym.var 55).eval env).toNat = 0 := by simpa using a0
      have : (g' 55).toNat = 0 := this
      omega
    have hW' := common st' _ hm' rfl
    rw [hk1, fk_count hO.2.2.2.2.2] at hW'
    exact .done _ (.inl (ret_world hpre hS' hA (rs0_of_std hc) hm' hpc (lim := [(0, 208, 216), (6, 0, 24)])
      (by decide +kernel) (by decide +kernel) hW'))
  · -- the next entry
    have a0 := hcd.1
    dsimp only at a0
    rw [hz] at a0
    have hlt1 : kk + 1 < count t := by
      have : ((Sym.var 55).eval env).toNat ≠ 0 := by simpa using a0
      have : (g' 55).toNat ≠ 0 := this
      omega
    have hF := other_front hO (k := kk + 1) hlt1.le
    obtain ⟨pre, s, post, hsp⟩ := path_split t h (kk + 1) none hF hlt1
    obtain ⟨ha, -, hsz, -⟩ := leaf_facts hF hsp
    have h0 : 0 < (ProverAsm.Bus.X64.LayoutOf.DyingNext.path t (kk + 1)).length := by
      have := split_len hsp; omega
    have hb0 : ((frontEdge t (kk + 1)).1, 544) ∈ nodeBlocks t := by
      have := (step_info hF h0).1; simp only [Step.blk, ha, hsz] at this; exact this
    have g23 : g' 23 = (frontEdge t (kk + 1)).1 := by rw [hfe]
    have hW' := common st' _ hm' rfl
    obtain ⟨b17, b5, -⟩ := base0 hA hc
    have hcov : ((v2.dirty ++ [(0, 208, 216), (6, 0, 24)]).filter fun q : Nat × Nat × Nat => q.1 != 6).all
        (covered [(22, .var 55)] [] v2 o1) = true := by decide +kernel
    refine .done _ (.inr ⟨_, next_out (B := o1) (σ := [(22, .var 55)]) (p := 6)
      (lim := [(0, 208, 216), (6, 0, 24)]) hA hm' hpc (by decide +kernel)
      (fresh_other hpre hS' (hA.kept.trans (hm'.kept_ro hA.wf)) (by decide) (by rw [gOf_cut rfl]; exact b17)
        (by rw [gOf_cut rfl]; exact b5) (by decide) fun r hr b n hb => ?_)
      (fun q hq => by simp [o1, mk] at hq) (fun q hq => by simp [o1, mk] at hq)
      (fun p hp => hp.elim (fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_) fun h => .inr (.inl h))
      ⟨t, h, kk + 1, ⟨hO, hlt1, ?_, σ, _, hW'⟩, by omega, by rw [gOf_cut rfl, gOf_cut rfl]; exact hfe⟩, mu_entry
          (by rw [gOf_some rfl]; show (g' 55).toNat + 1 = _; rw
              [e55, h22, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by simp [Pos.Ok])⟩)
    · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := o1) (x := 23) (n0 := 544) rfl hr hb
      exact ⟨by decide, by decide, by decide, _, node_blk hO.1 hb0, 0, le_rfl,
        by rw [gOf_cut rfl, g23, BitVec.add_zero]⟩
    · by_cases hq6 : q.1 = 6
      · have hb' : (v2.regions g')[6]? = some (b, sz) := by rw [← hq6]; exact hb
        have hb'' := hb'
        rw [show (v2.regions g')[6]? = env.regions[6]? from rfl, hb6, Option.some.injEq, Prod.mk.injEq] at hb''
        obtain ⟨rfl, rfl⟩ := hb''
        have hq24 : q.2.2 ≤ 24 := by
          have : ∀ q ∈ v2.dirty ++ [(0, 208, 216), (6, 0, 24)], q.1 = 6 → q.2.2 ≤ 24 := by decide +kernel
          exact this q hq hq6
        obtain ⟨j, hj, rfl⟩ := addr_of_range (b := off a (272 + 24 * i)) (a := p) (n := 24)
          (by omega) (by omega)
        rcases hA.born 6 (by decide) _ _ hb' j hj with h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (by unfold Unm; rw [h]; rfl)))
      · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov
          ⟨q, List.mem_filter.mpr ⟨hq, by simp [hq6]⟩, b, sz, hb, h1, h2⟩)
    · rw [gOf_some rfl]
      apply BitVec.eq_of_toNat_eq
      show (g' 55).toNat = _
      rw [e55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
