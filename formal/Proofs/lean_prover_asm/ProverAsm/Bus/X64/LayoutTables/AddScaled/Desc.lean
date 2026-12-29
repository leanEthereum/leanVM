module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb

/-!
# `Form::add_scaled`: `other`'s front, the descent below the entry

From the edge after the entry, in the entry's node, down the first edges to the next leaf edge: a step
at a time while the steps done (ghost 35) are below the height's low three bits (34, `ed_step`), then
by 8 (`ex0_step` the edge word's node, `ex_mid` a step, `ex7_step` the last load of 8). At the leaf the
entry is handed out (`kv`), the front after it the leaf's first edge (`kv_of_desc`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count NodeD SlotD nodeBlocks frontEdge Split Step Step.blk
  nodeD_succ nodeD_zero slot_next slot_node gOf_some gOf_cut envAt_vars c_lt8 add_one add_eq sub_toNat
  add_neg8 not_dec_true not_dec_false sb_not)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- **`kv` at the end of the descent**: the entry `kk` in its node `s`, the front after it the leaf
`a`'s first edge. -/
theorem kv_of_desc (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 368 Out0 (Hp σ0 m0) A P g' st (rtRel σ0.own))
    (hc : Std0 A = true) {t : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step}
    (hBE : BaseE rt σ0 m0 f g tf tg t h kk pre s post g' st.data) {a : BitVec 64}
    (hfe : frontEdge t (kk + 1) = (a, 0)) {σ : List (Nat × Sym)} {st' : MachineState} {Sy : SState}
    (hm : Match (A.envAt k g' st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + kv.i))
    (hok : edgeOk2 σ A kv 6 Sy [] = true) (hcov : (A.dirty ++ []).all (covered σ [] A kv) = true)
    (hww : writesWithin Sy [] = true) (h17 : σ.lookup 17 = none) (h5 : σ.lookup 5 = none)
    (h22 : σ.lookup 22 = none) (h32 : σ.lookup 32 = none) (h33 : σ.lookup 33 = none)
    (g34 : (gOf σ (A.envAt k g' st.data) 34).toNat = 3 * s.idx)
    (g23 : gOf σ (A.envAt k g' st.data) 23 = a) (g24 : (gOf σ (A.envAt k g' st.data) 24).toNat = 0) :
    At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) (gOf σ (A.envAt k g' st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hB, hsp, hne, e32, e33, -⟩ := hBE
  have hF := other_front hB.1 (k := kk) (by have := hB.2.1; omega)
  obtain ⟨hsb, -, hslt, hs11, hs640⟩ := s_info hF hsp
  refine next_oth (B := kv) (P' := PKv rt σ0 m0 f g tf tg) hpre hS hA hc hm hpc h17 h5 hok hcov
    (by decide) (by decide) (fun r hr b n hb => ?_) rfl
    (kv_bd hpre hS (by rw [gOf_cut h17]; exact (base0 hA hc).1) (by rw [g34]; omega))
    ⟨t, h, kk, base_leaf hpre hS hA hc hm hww hB (gOf_cut h22), ?_, by rw [g34, gOf_cut h33, e33], ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := kv) (x := 32) (n0 := 544) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hsb, 0, by simp [Step.blk, hs640 hne],
      by rw [gOf_cut h32, e32, BitVec.add_zero]; rfl⟩
  · rw [hsp.2.2.2.1, gOf_cut h32, gOf_cut h33, e32, e33]
  · rw [hfe, g23, g24]

/-- The entry's index is at most ten. -/
theorem idx_le {t : Node} {h kk : Nat} {pre : List Step} {s : Step} {post : List Step} {d : MachineData}
    (hBE : BaseE rt σ0 m0 f g tf tg t h kk pre s post g' d) : s.idx ≤ 10 := by
  have hF := other_front hBE.1.1 (k := kk) (by have := hBE.1.2.1; omega)
  have := s_info hF hBE.2.1
  omega

end

/-! ## The walks -/

sym_walk wEd := run code jt cuts ed.i ed.S
sym_walk wEx0 := run code jt cuts (ex 0).i (ex 0).S
sym_walk wEx1 := run code jt cuts (ex 1).i (ex 1).S
sym_walk wEx2 := run code jt cuts (ex 2).i (ex 2).S
sym_walk wEx3 := run code jt cuts (ex 3).i (ex 3).S
sym_walk wEx4 := run code jt cuts (ex 4).i (ex 4).S
sym_walk wEx5 := run code jt cuts (ex 5).i (ex 5).S
sym_walk wEx6 := run code jt cuts (ex 6).i (ex 6).S
sym_walk wEx7 := run code jt cuts (ex 7).i (ex 7).S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- **The descent a step at a time**: another step, the loop by 8, or the leaf. -/
theorem ed_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) ed (PEd rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) ed (PEd rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .ed g'' < μ .ed g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .kv g'' < μ .ed g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) (ex 0) (PEx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.ex 0) g'' < μ .ed g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, pre, s, post, hBE, h3534, h34, hSD⟩ := hA.p
  have hc : Std0 ed = true := by decide
  have hB := hBE.1
  have e31 : (g' 31).toNat = pre.length := hBE.2.2.2.2.2
  have e33 : (g' 33).toNat = s.idx := hBE.2.2.2.2.1
  have hi10 := idx_le hBE
  have hpl : (g' 35).toNat < pre.length := by have := Nat.mod_le pre.length 8; omega
  rw [show pre.length - (g' 35).toNat = (pre.length - (g' 35).toNat - 1) + 1 by omega] at hSD
  obtain ⟨c, hcu, hND, b, hbL, o, ho, hba⟩ := slot_node hSD
  have hr6 : (ed.regions g')[6]? = some (g' 36, 8) := rfl
  have e0 : off (g' 36) 0 = g' 36 := BitVec.add_zero _
  have hload : (ed.envAt k g' st.data).load 6 0 8 = c.addr :=
    (other_load hpre hS' hA hc hr6 (node_blk hB.1.1 hbL.1) (o := 0) (o' := o) (by rw [e0]; exact hba) ho
      (by rw [e0]; exact hcu)).trans (by simp)
  have g36 : ∀ σ : List (Nat × Sym), σ.lookup 36 = some (.bin .add .W64 (.load 6 0 8) (.lit 544)) →
      gOf σ (ed.envAt k g' st.data) 36 = c.addr + BitVec.ofNat 64 544 := fun σ hσ => by
    rw [gOf_some hσ]; simp only [Sym.eval]; rw [hload, add_eq]
  have h35 : (g' 35).toNat + 1 < 2 ^ 64 := by have := Nat.mod_lt pre.length (show 8 > 0 by decide); omega
  have cs := c_succ (env := ed.envAt k g' st.data) (x := .var 35) (y := .var 34) h35
  have c8 := c_lt8 (env := ed.envAt k g' st.data) (x := .var 31)
  simp only [Sym.eval, envAt_vars, e31] at cs c8
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    trivial⟩
  · -- another step
    have hne : ¬(g' 34).toNat = (g' 35).toNat + 1 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_true a
    rw [show pre.length - (g' 35).toNat - 1 = (pre.length - (g' 35).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hL := (nodeD_succ hND).1
    have e35 : (gOf [(36, .bin .add .W64 (.load 6 0 8) (.lit 544)), (35, .bin .add .W64 (.var 35) (.lit 1))]
        (ed.envAt k g' st.data) 35).toNat = (g' 35).toNat + 1 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_one h35
    refine .done _ ⟨_, .inl ⟨next_oth (B := ed) (P' := PEd rt σ0 m0 f g tf tg)
      (σ := [(36, .bin .add .W64 (.load 6 0 8) (.lit 544)), (35, .bin .add .W64 (.var 35) (.lit 1))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ed, mk] at hq)
      ⟨t, h, kk, pre, s, post, baseE_leaf hpre hS' hA hc hm (by decide +kernel) hBE fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e35, gOf_cut rfl]; omega, by rw [gOf_cut rfl]; exact h34,
        by rw [g36 _ rfl, e35, show pre.length - ((g' 35).toNat + 1) = pre.length - (g' 35).toNat - 2 + 1 by omega]
           exact hSD'⟩, mu_loc rfl rfl (by simp only [loc, upC]; rw [e35]; omega)⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ed) (x := 36) (n0 := 8) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL.1, 544, by simp, g36 _ rfl⟩
  · -- the leaf
    have h8 : pre.length < 8 := by have a := hcd.1; dsimp only at a; rw [c8] at a; simpa using a
    have heq : (g' 34).toNat = (g' 35).toNat + 1 := by
      have a := hcd.2.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    rw [show pre.length - (g' 35).toNat - 1 = 0 by rw [Nat.mod_eq_of_lt h8] at h34; omega] at hND
    obtain ⟨hfe, -⟩ := nodeD_zero hND
    exact .done _ ⟨_, .inr (.inl ⟨kv_of_desc (σ := [(34, .bin .add .W64 (.var 33)
      (.bin .mul .W64 (.var 33) (.lit 2))), (23, .load 6 0 8), (24, .lit 0)]) hpre hS' hA hc hBE hfe hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
      (by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [triple_toNat (by omega), e33])
      (by rw [gOf_some rfl]; exact hload) (by rw [gOf_some rfl]; rfl), mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)⟩
  · -- the loop by 8
    have h8 : 8 ≤ pre.length := by
      have a := hcd.1; dsimp only at a; rw [c8] at a; exact Nat.le_of_not_lt (by simpa using a)
    have heq : (g' 34).toNat = (g' 35).toNat + 1 := by
      have a := hcd.2.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    have hr8 : 8 ≤ pre.length - (g' 35).toNat - 1 := by omega
    have hd8 : 8 ∣ pre.length - (g' 35).toNat - 1 := by omega
    rw [show pre.length - (g' 35).toNat - 1 = (pre.length - (g' 35).toNat - 2) + 1 by omega] at hND
    have hSD' := slot_next hND
    have hL := (nodeD_succ hND).1
    have e35 : (gOf [(36, .bin .add .W64 (.load 6 0 8) (.lit 544)),
        (35, .bin .sub .W64 (.var 31) (.bin .add .W64 (.var 35) (.lit 1)))]
        (ed.envAt k g' st.data) 35).toNat = pre.length - (g' 35).toNat - 1 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]
      rw [sub_toNat (by rw [add_one h35, e31]; omega), add_one h35, e31]
      omega
    refine .done _ ⟨_, .inr (.inr ⟨next_oth (B := ex 0) (P' := PEx rt σ0 m0 f g tf tg 0)
      (σ := [(36, .bin .add .W64 (.load 6 0 8) (.lit 544)),
        (35, .bin .sub .W64 (.var 31) (.bin .add .W64 (.var 35) (.lit 1)))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ex, mk] at hq)
      ⟨t, h, kk, pre, s, post, baseE_leaf hpre hS' hA hc hm (by decide +kernel) hBE fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e35]; exact hd8, by rw [e35]; exact hr8,
        by simp only [↓reduceIte]; rw [g36 _ rfl, e35,
          show pre.length - (g' 35).toNat - 1 = pre.length - (g' 35).toNat - 2 + 1 by omega]
           exact hSD'⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ex 0) (x := 36) (n0 := 8) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL.1, 544, by simp, g36 _ rfl⟩

/-- **The loop by 8's first load**: the edge word's node. -/
theorem ex0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 0) (PEx rt σ0 m0 f g tf tg 0) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 1) (PEx rt σ0 m0 f g tf tg 1) g'' st' (rtRel σ0.own) ∧
        μ (.ex 1) g'' < μ (.ex 0) g') st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, pre, s, post, hBE, h8d, h8le, hSD⟩ := hA.p
  simp only [↓reduceIte] at hSD
  have hc : Std0 (ex 0) = true := by decide
  have hB := hBE.1
  rw [show (g' 35).toNat = ((g' 35).toNat - 1) + 1 by omega] at hSD
  obtain ⟨c, hcu, hND, b, hbL, o, ho, hba⟩ := slot_node hSD
  have hND0 := hND
  have hr6 : ((ex 0).regions g')[6]? = some (g' 36, 8) := rfl
  have e0 : off (g' 36) 0 = g' 36 := BitVec.add_zero _
  have hload : ((ex 0).envAt k g' st.data).load 6 0 8 = c.addr :=
    (other_load hpre hS' hA hc hr6 (node_blk hB.1.1 hbL.1) (o := 0) (o' := o) (by rw [e0]; exact hba) ho
      (by rw [e0]; exact hcu)).trans (by simp)
  rw [show (g' 35).toNat - 1 = ((g' 35).toNat - 2) + 1 by omega] at hND
  have hL := (nodeD_succ hND).1
  have g36 : gOf [(36, .load 6 0 8)] ((ex 0).envAt k g' st.data) 36 = c.addr := by
    rw [gOf_some rfl]; exact hload
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEx0 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ⟨next_oth (B := ex 1) (P' := PEx rt σ0 m0 f g tf tg 1)
    (σ := [(36, .load 6 0 8)]) hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ex, mk] at hq)
    ⟨t, h, kk, pre, s, post, baseE_leaf hpre hS' hA hc hm (by decide +kernel) hBE fun j hj => by
        rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
      by rw [gOf_cut rfl]; exact h8d, by rw [gOf_cut rfl]; exact h8le,
      by simp only [Nat.one_ne_zero, ↓reduceIte]; rw [g36, gOf_cut rfl]; exact hND0⟩, mu_loc rfl rfl
          (by simp only [loc]; rw [gOf_cut rfl]; omega)⟩⟩, trivial⟩
  obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ex 1) (x := 36) (n0 := 552) rfl hr hb
  exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL.1, 0, by simp, by rw [g36, BitVec.add_zero]⟩

/-- **A load of the loop by 8 before the last**: the next node. -/
theorem ex_mid (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    {j : Nat} (hj : 1 ≤ j ∧ j < 7) {Sy : SState}
    (hw : run code jt cuts (ex j).i (ex j).S = some [⟨[], Sy, .at (ex (j + 1)).i⟩])
    (hok : edgeOk2 [(36, .load 6 544 8)] (ex j) (ex (j + 1)) 6 Sy [] = true)
    (hcov : ((ex j).dirty ++ []).all (covered [(36, .load 6 544 8)] [] (ex j) (ex (j + 1))) = true)
    (hww : writesWithin Sy [] = true) (hc : Std0 (ex j) = true) (hcB : Std0 (ex (j + 1)) = true)
    (hr6 : ∀ g'' : Nat → BitVec 64, ((ex j).regions g'')[6]? = some (g'' 36, 552))
    (hrs : (ex (j + 1)).rs = rs0 ++ [(36, 552)])
    (hnro : ∀ r, r < (ex (j + 1)).rs.length → r ∉ (ex (j + 1)).ro → r = 0 ∨ r = 5)
    (hrob : 6 ∈ (ex (j + 1)).ro ∧ 6 ∉ (ex (j + 1)).born) (hbd : (ex (j + 1)).bounds = [])
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex j) (PEx rt σ0 m0 f g tf tg j) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex (j + 1)) (PEx rt σ0 m0 f g tf tg (j + 1)) g'' st' (rtRel σ0.own) ∧
        μ (.ex (j + 1)) g'' < μ (.ex j) g') st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, pre, s, post, hBE, h8d, h8le, hND⟩ := hA.p
  simp only [show j ≠ 0 by omega, ↓reduceIte] at hND
  have hB := hBE.1
  rw [show (g' 35).toNat - j = ((g' 35).toNat - j - 1) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := lazy_child hND
  have hr0 : (g' 35).toNat - j - 1 ≠ 0 := by omega
  simp only [hr0, ↓reduceIte] at hL'
  have hload : ((ex j).envAt k g' st.data).load 6 544 8 = a' :=
    (node_load hpre hS' hA hc hB.1 hL (r := 6) (n := 552) (hr6 g') (by simp) h544).trans (by simp)
  have g36 : gOf [(36, .load 6 544 8)] ((ex j).envAt k g' st.data) 36 = a' := by
    rw [gOf_some rfl]; exact hload
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, ⟨next_oth (B := ex (j + 1)) (P' := PEx rt σ0 m0 f g tf tg (j + 1))
    hpre hS' hA hc hm hpc rfl rfl hok hcov hcB hnro (fun r hr b n hb => ?_) rfl
    (fun q hq => by rw [hbd] at hq; cases hq)
    ⟨t, h, kk, pre, s, post, baseE_leaf hpre hS' hA hc hm hww hBE fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
      by rw [gOf_cut rfl]; exact h8d, by rw [gOf_cut rfl]; exact h8le, by
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [gOf_cut rfl, g36, show (g' 35).toNat - (j + 1) = (g' 35).toNat - j - 1 by omega]; exact hND'⟩,
            mu_loc rfl rfl (by simp only [loc]; rw [gOf_cut rfl]; omega)⟩⟩,
    trivial⟩
  obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ex (j + 1)) (x := 36) (n0 := 552) hrs hr hb
  exact ⟨hrob.1, hrob.2, by decide, _, node_blk hB.1.1 hL', 0, by simp, by rw [g36, BitVec.add_zero]⟩

theorem ex1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 1) (PEx rt σ0 m0 f g tf tg 1) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 2) (PEx rt σ0 m0 f g tf tg 2) g'' st' (rtRel σ0.own) ∧
        μ (.ex 2) g'' < μ (.ex 1) g') st :=
  ex_mid hp hpre hS (by decide) wEx1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

theorem ex2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 2) (PEx rt σ0 m0 f g tf tg 2) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 3) (PEx rt σ0 m0 f g tf tg 3) g'' st' (rtRel σ0.own) ∧
        μ (.ex 3) g'' < μ (.ex 2) g') st :=
  ex_mid hp hpre hS (by decide) wEx2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

theorem ex3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 3) (PEx rt σ0 m0 f g tf tg 3) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 4) (PEx rt σ0 m0 f g tf tg 4) g'' st' (rtRel σ0.own) ∧
        μ (.ex 4) g'' < μ (.ex 3) g') st :=
  ex_mid hp hpre hS (by decide) wEx3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

theorem ex4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 4) (PEx rt σ0 m0 f g tf tg 4) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 5) (PEx rt σ0 m0 f g tf tg 5) g'' st' (rtRel σ0.own) ∧
        μ (.ex 5) g'' < μ (.ex 4) g') st :=
  ex_mid hp hpre hS (by decide) wEx4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

theorem ex5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 5) (PEx rt σ0 m0 f g tf tg 5) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 6) (PEx rt σ0 m0 f g tf tg 6) g'' st' (rtRel σ0.own) ∧
        μ (.ex 6) g'' < μ (.ex 5) g') st :=
  ex_mid hp hpre hS (by decide) wEx5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

theorem ex6_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 6) (PEx rt σ0 m0 f g tf tg 6) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) (ex 7) (PEx rt σ0 m0 f g tf tg 7) g'' st' (rtRel σ0.own) ∧
        μ (.ex 7) g'' < μ (.ex 6) g') st :=
  ex_mid hp hpre hS (by decide) wEx6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) (fun _ => rfl) rfl (by decide) (by decide) rfl hA

/-- **The loop by 8's last load**: 8 more steps from the next edge word, or the leaf. -/
theorem ex7_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : addScaledStack Sr ≤ S)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) (ex 7) (PEx rt σ0 m0 f g tf tg 7) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      (At2 k m0 368 Out0 (Hp σ0 m0) (ex 0) (PEx rt σ0 m0 f g tf tg 0) g'' st' (rtRel σ0.own) ∧
        μ (.ex 0) g'' < μ (.ex 7) g') ∨
      (At2 k m0 368 Out0 (Hp σ0 m0) kv (PKv rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .kv g'' < μ (.ex 7) g')) st := by
  have hS' : 368 ≤ S := by unfold addScaledStack at hS; omega
  obtain ⟨t, h, kk, pre, s, post, hBE, h8d, h8le, hND⟩ := hA.p
  simp only [show (7 : Nat) ≠ 0 by decide, ↓reduceIte] at hND
  have hc : Std0 (ex 7) = true := by decide
  have hB := hBE.1
  have e33 : (g' 33).toNat = s.idx := hBE.2.2.2.2.1
  have hi10 := idx_le hBE
  rw [show (g' 35).toNat - 7 = ((g' 35).toNat - 8) + 1 by omega] at hND
  obtain ⟨hL, a', h544, hND', hL'⟩ := lazy_child hND
  have hload : ((ex 7).envAt k g' st.data).load 6 544 8 = a' :=
    (node_load hpre hS' hA hc hB.1 hL (r := 6) (n := 552) rfl (by simp) h544).trans (by simp)
  have cs := c_sub8 (env := (ex 7).envAt k g' st.data) (x := .var 35) h8le
  simp only [Sym.eval, envAt_vars] at cs
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wEx7 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- 8 more steps
    have hne : (g' 35).toNat - 8 ≠ 0 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_true a
    simp only [hne, ↓reduceIte] at hL'
    rw [show (g' 35).toNat - 8 = ((g' 35).toNat - 9) + 1 by omega] at hND'
    have hSD' := slot_next hND'
    have g36 : gOf [(36, .bin .add .W64 (.load 6 544 8) (.lit 544)),
        (35, .bin .add .W64 (.lit 18446744073709551608) (.var 35))] ((ex 7).envAt k g' st.data) 36 =
        a' + BitVec.ofNat 64 544 := by
      rw [gOf_some rfl]; simp only [Sym.eval]; rw [hload, add_eq]
    have e35 : (gOf [(36, .bin .add .W64 (.load 6 544 8) (.lit 544)),
        (35, .bin .add .W64 (.lit 18446744073709551608) (.var 35))] ((ex 7).envAt k g' st.data) 35).toNat =
        (g' 35).toNat - 8 := by
      rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; exact add_neg8 h8le
    refine .done _ ⟨_, .inl ⟨next_oth (B := ex 0) (P' := PEx rt σ0 m0 f g tf tg 0)
      (σ := [(36, .bin .add .W64 (.load 6 544 8) (.lit 544)),
        (35, .bin .add .W64 (.lit 18446744073709551608) (.var 35))])
      hpre hS' hA hc hm hpc rfl rfl (by decide +kernel) (by decide +kernel) (by decide) (by decide)
      (fun r hr b n hb => ?_) rfl (fun q hq => by simp [ex, mk] at hq)
      ⟨t, h, kk, pre, s, post, baseE_leaf hpre hS' hA hc hm (by decide +kernel) hBE fun j hj => by
          rcases hj with rfl | rfl | rfl | rfl <;> exact gOf_cut rfl,
        by rw [e35]; omega, by rw [e35]; omega,
        by simp only [↓reduceIte]; rw [g36, e35, show (g' 35).toNat - 8 = (g' 35).toNat - 9 + 1 by omega]
           exact hSD'⟩, mu_loc rfl rfl (by simp only [loc]; rw [e35]; omega)⟩⟩
    obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := ex 0) (x := 36) (n0 := 8) rfl hr hb
    exact ⟨by decide, by decide, by decide, _, node_blk hB.1.1 hL', 544, by simp, g36⟩
  · -- the leaf
    have he : (g' 35).toNat - 8 = 0 := by
      have a := hcd.1; dsimp only at a; rw [sb_not, cs] at a; exact not_dec_false a
    rw [he] at hND'
    obtain ⟨hfe, -⟩ := nodeD_zero hND'
    exact .done _ ⟨_, .inr ⟨kv_of_desc (σ := [(34, .bin .add .W64 (.var 33)
      (.bin .mul .W64 (.var 33) (.lit 2))), (23, .load 6 544 8), (24, .lit 0)]) hpre hS' hA hc hBE hfe hm hpc
      (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl
      (by rw [gOf_some rfl]; simp only [Sym.eval, envAt_vars]; rw [triple_toNat (by omega), e33])
      (by rw [gOf_some rfl]; exact hload) (by rw [gOf_some rfl]; rfl), mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
