module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round4
public import X86.Cfg.SpecWNC7Round1
public import X86.Cfg.SpecWNC7Round2
public import X86.Cfg.SpecWNC7Spec
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps13
public import X86.Cfg.SpecWNC7Steps14
public import X86.Cfg.SpecWNC7Steps15
public import X86.Cfg.SpecWNC7Steps16
public import X86.Cfg.SpecWNC7Steps17
public import X86.Cfg.SpecWNC7Steps18
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps20
public import X86.Cfg.SpecWNC7Steps21
public import X86.Cfg.SpecWNC7Steps22
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Round4`

`d366`, `d383`, `dz`, `d397`, `dx` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Turns X86.Pilot.NC7Round1
  X86.Pilot.NC7Round2 X86.Pilot.NC7RoundV
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The setup of `x`** (366 to 383). -/
theorem d366W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x : Nat} (st : MachineState) (hD : D366 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (D383 k m g sP uP oP r x 0) st := by
  have hP := hpre.toPre
  have htf := hD.rb.rf.tf
  have hcf := htf.cf
  have hx := hD.x5
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr15 : reg st.data .r15 = BitVec.ofNat 64 NC7Walks.mag5 := hD.tk.r15
  have hm : Match E (SD x) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨htf.rsp.trans (eval_ptr rfl 8).symm, hD.rsi, hD.rdx,
      hD.rax.trans (ptr_eval' rfl (by omega)).symm, hD.rcx.trans (ptr_eval' rfl (by omega)).symm, hD.tk.rbx, hr15,
      trivial⟩ trivial trivial trivial
  have hok : dsOk x = true := List.all_eq_true.mp ds_ok x (List.mem_range.mpr hx)
  unfold dsOk at hok
  split at hok
  · next lf hw =>
    ok_split hok with hstop hcond hdi hr8 hcx hr9 hr10 hsi hdx hax hsp hbx hr15 hkp hmm hrg
    refine walk_casesWX hp hw hwf (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      rw [hstop]
      exact trivial)
      (fun l hl => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        subst hl
        exact written_none hmm) hD.pc hm fun l hl st1 ⟨hm1, hc1, hpc1⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    subst hl
    rw [hstop] at hpc1
    simp only [Stop.Ok] at hpc1
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmm
    have hrg' : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 hkp ?_; simp; done) |
        (rw [show st1.data.regs.get64 .rbx = _ from reg_of hm1 hbx]; exact hD.tk.rbx.symm) |
        (rw [show st1.data.regs.get64 .r15 = _ from reg_of hm1 hr15]; exact hD.tk.r15.symm) |
        (exfalso; revert hq; decide)
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hD.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    refine .done _ ⟨hpc1, RB.next hD.rb hrf1 (by rw [hd]) (by rw [hd]) (hrg' .r14 rfl) (hd ▸ hD.rb.out),
      TK.next hD.tk hrg', hx, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd ▸ hD.sat, hd ▸ hD.c, hd ▸ hD.dd⟩
    · rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]
      rfl
    · rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]
      rfl
    · rw [show reg st1.data .rax = _ from reg_of hm1 hax]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .rcx = _ from reg_of hm1 hcx]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .rdi = _ from reg_of hm1 hdi]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .r8 = _ from reg_of hm1 hr8]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .r9 = _ from reg_of hm1 hr9]
      rfl
    · rw [show reg st1.data .r10 = _ from reg_of hm1 hr10]
      rfl
  · exact absurd hok (by simp)

/-- **The turn at `z`** (383): `D[x][z]` written, to the next `z` or the end of `x`. -/
theorem d383W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x z : Nat} (st : MachineState) (hD : D383 k m g sP uP oP r x z st) :
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => D383 k m g sP uP oP r x (z + 1) st' ∨ D397 k m g sP uP oP r x st') st := by
  have hP := hpre.toPre
  have htf := hD.rb.rf.tf
  have hcf := htf.cf
  have hx := hD.x5
  have hz := hD.z64
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hq1 : (x + 1) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hq4 : (x + 4) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hq63 : (63 + z) % 64 < 64 := Nat.mod_lt _ (by decide)
  have hmA : Mapped st.data.dmem (G m + BitVec.ofNat 64 (704 + 4096 * ((x + 1) % 5) + 64 * ((63 + z) % 64))) 64 :=
    hmG.shift (by omega)
  have hmB : Mapped st.data.dmem (G m + BitVec.ofNat 64 (704 + 4096 * ((x + 4) % 5) + 64 * z)) 64 :=
    hmG.shift (by omega)
  have hmC : Mapped st.data.dmem (G m + BitVec.ofNat 64 (21184 + 4096 * x + 64 * z)) 64 := hmG.shift (by omega)
  have hcA : (G m + BitVec.ofNat 64 (704 + 4096 * ((x + 1) % 5) + 64 * ((63 + z) % 64))).toNat =
      (G m).toNat + (704 + 4096 * ((x + 1) % 5) + 64 * ((63 + z) % 64)) := toNat_add_ofNat _ _ (by omega)
  have hcB : (G m + BitVec.ofNat 64 (704 + 4096 * ((x + 4) % 5) + 64 * z)).toNat =
      (G m).toNat + (704 + 4096 * ((x + 4) % 5) + 64 * z) := toNat_add_ofNat _ _ (by omega)
  have hcC : (G m + BitVec.ofNat 64 (21184 + 4096 * x + 64 * z)).toNat = (G m).toNat + (21184 + 4096 * x + 64 * z) :=
    toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (704 + 4096 * ((x + 1) % 5) + 64 * ((63 + z) % 64)), 64),
    (G m + BitVec.ofNat 64 (704 + 4096 * ((x + 4) % 5) + 64 * z), 64),
    (G m + BitVec.ofNat 64 (21184 + 4096 * x + 64 * z), 64)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SDt st.data := by
    have h0 : Match E (init [64, 64, 64] []) st.data := by match_auto []
    have hzm := zmS_eval (E := E) hD.r9 (by omega)
    have h10 : E.regs .r10 = BitVec.ofNat 64 (64 * z) := hD.r10
    unfold SDt
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq rfl]
      simp only [Sym.eval]
      rw [hzm]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .r8 = _ from hD.r8, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_assoc,
        ← BitVec.ofNat_add]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rdi = _ from hD.rdi, h10, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rcx = _ from hD.rcx, h10, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide]
      exact add_off3 _ (by omega)
  have hcw : ∀ x' z', x' < 5 → z' < 64 → ∀ w < 8,
      word st.data.dmem (G m + BitVec.ofNat 64 (704 + 4096 * x' + 64 * z') + BitVec.ofNat 64 (8 * w)) =
        cOf (stateAt (inpOf m) g (r - 1)) x' z' w := fun x' z' hx' hz' w hw => by
    rw [← add_ofNat_add, hD.c x' hx' z' hz' w hw]
    split
    · rfl
    · next h => exact absurd (.inl hx') h
  walk_leavesWX hp wDt hwf
    (allWithin_box wDt wDt_w (r := 2) (lo := 0) (hi := 64) rfl (by decide)
      (covGo7 hP (o := 21184 + 4096 * x + 64 * z) (n := 64) (by omega_only [hx, hz]))) hD.pc hm [] as st1 hm1 hc1 hpc1
  all_goals
    ok_split wDt_0 with hds r9 r10 k1 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (InRange (G m + BitVec.ofNat 64 (21184 + 4096 * x + 64 * z)) 64) := by
      have h := hm1.sameOutside_range hwf ww (r := 2) (sz := 64) (lo := 0) (hi := 64) rfl
        (by unfold NoWrap; omega) (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hXs : ∀ q, InRange (G m + BitVec.ofNat 64 (21184 + 4096 * x + 64 * z)) 64 q →
        InRange (WB m) (WIN + 41712) q := fun q h => fr_in0 hP h (by omega)
    have hk1 := hm1.kept hwf
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
      hcf.keep hf1 (fun p hp j hj h => ws_off hP (wsR_off m g sP uP oP) (o := 21184 + 4096 * x + 64 * z) (n := 64)
        (by omega) (by omega) (by decide) p hp j hj h) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf1 : RF m g sP uP oP st1.data := RF.step hP hD.rb.rf hcf1 hsp1 hf1 (fun q h => .inl (hXs q h)) hk1
      (notIn_fr2 hP (by omega) (by omega) (by decide))
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    have hrb : RB m g sP uP oP r st1.data := RB.next hD.rb hrf1
      (fw_keep hP hf1 (by omega) (by omega) (by decide)) (fw_keep hP hf1 (by omega) (by omega) (by decide))
      (hrg .r14 rfl) (OutAt.keepF hP hD.rb.rf.oB hD.rb.out hf1 hXs)
    have hsat : SAt m g sP (r - 1) st1.data.dmem := SAt.keepF hP htf.sB hD.sat hf1 hXs
    have hcc : CAt m (stateAt (inpOf m) g (r - 1)) 5 0 st1.data.dmem := fun x' hx' z' hz' w hw => by
      rw [hf1.word fun j hj h => notIn_fr2 hP (lo := 21184 + 4096 * x + 64 * z) (n := 64)
        (o := 704 + 4096 * x' + 64 * z' + 8 * w + j) (by omega) (by omega) (by omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
      exact hD.c x' hx' z' hz' w hw
    have hdd : DAt m (stateAt (inpOf m) g (r - 1)) x (z + 1) st1.data.dmem := by
      intro x' hx' z' hz' w hw
      by_cases he : x' = x ∧ z' = z
      · obtain ⟨rfl, rfl⟩ := he
        split
        · rw [add_ofNat_add, hm1.word hwf (r := 2) (sz := 64) (o := 8 * w) (by rw [rg]; rfl) rfl (by omega)]
          have hci := List.all_eq_true.mp hds w (List.mem_range.mpr hw)
          simp only [beq_iff_eq] at hci
          rw [hci]
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          rw [load_eq (r := 0) rfl hmA (by omega), load_eq (r := 1) rfl hmB (by omega), hcw _ _ hq1 hq63 w hw,
            hcw _ _ hq4 hz' w hw]
          exact dOf_turn _ _ _ _
        · next h => exact absurd (.inr ⟨rfl, by omega⟩) h
      · have hiff : (x' < x ∨ x' = x ∧ z' < z + 1) ↔ (x' < x ∨ x' = x ∧ z' < z) := by
          constructor <;> intro h <;> omega
        simp only [hiff]
        rw [hf1.word fun j hj h => notIn_fr2 hP (lo := 21184 + 4096 * x + 64 * z) (n := 64)
          (o := 21184 + 4096 * x' + 64 * z' + 8 * w + j) (by omega) (by omega) (by omega)
          (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
        exact hD.dd x' hx' z' hz' w hw
    have hr9 : (Sym.reg .r9).eval E = BitVec.ofNat 64 (63 + z) := hD.r9
  · -- the next `z`
    have hz1 : 63 + z + 1 ≠ 127 := cnt_ne hc1.1 hr9
    refine .done _ (.inl ⟨hpc1, hrb, TK.next hD.tk hrg, hx, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsat, hcc,
      hdd⟩)
    · show st1.data.regs.get64 .rsi = _
      reg_auto [hD.rsi]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hD.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hD.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hD.rcx]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [hD.rdi]
    · show st1.data.regs.get64 .r8 = _
      reg_auto [hD.r8]
    · show st1.data.regs.get64 .r9 = _
      reg_auto [hD.r9]
    · show st1.data.regs.get64 .r10 = _
      reg_auto [hD.r10]
  · -- the end of `x`
    have hz1 : 63 + z + 1 = 127 := cnt_eq hc1.1 hr9 (by omega) (by decide)
    refine .done _ (.inr ⟨hpc1, hrb, TK.next hD.tk hrg, hx, ?_, ?_, ?_, ?_, hsat, hcc,
      fun x' hx' z' hz' w hw => ?_⟩)
    · show st1.data.regs.get64 .rsi = _
      reg_auto [hD.rsi]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hD.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hD.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hD.rcx]
    · have h := hdd x' hx' z' hz' w hw
      have hiff : (x' < x + 1 ∨ x' = x + 1 ∧ z' < 0) ↔ (x' < x ∨ x' = x ∧ z' < z + 1) := by
        constructor <;> intro h <;> omega
      simp only [hiff]
      exact h

/-- **The turns of `x`** (383 to 397). -/
theorem dzW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x z : Nat} (st : MachineState) (hD : D383 k m g sP uP oP r x z st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (D397 k m g sP uP oP r x) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := D397 k m g sP uP oP r x) (fun n st => ∃ z, D383 k m g sP uP oP r x z
      st ∧ n = 64 - z)
    (fun _ st ⟨z, hD, hn⟩ => Eventually.monoWX (d383W hp hpre st hD) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (z + 1), by have := h'.z64; have := hD.z64; omega, z + 1, h', rfl⟩) .inl)
    ⟨z, hD, rfl⟩

/-- **The end of `x`** (397): the next `x`, or ρ and π's first lane (406). -/
theorem d397W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x : Nat} (st : MachineState) (hD : D397 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => D366 k m g sP uP oP r (x + 1) st' ∨ P406 k m g sP uP oP r 0 st') st := by
  have hP := hpre.toPre
  have htf := hD.rb.rf.tf
  have hcf := htf.cf
  have hx := hD.x5
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have hsi : (Sym.reg .rsi).eval E = BitVec.ofNat 64 (x + 1) := hD.rsi
  have l176 : E.load 0 176 8 = sP + BitVec.ofNat 64 32 :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR]))
  walk_leavesWX hp wDe hwf
    (allWithin_box wDe wDe_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hD.pc hm [] as
        st1 hm1 hc1 hpc1
  · -- the next `x`
    ok_split wDe_0 with ax cxW dxW sp k1 mm rg
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hD.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have hx1 : x + 1 ≠ 5 := val_ne hc1.1 hsi
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    refine .done _ (.inl ⟨hpc1, RB.next hD.rb hrf1 (by rw [hd]) (by rw [hd]) (hrg .r14 rfl) (hd ▸ hD.rb.out),
      TK.next hD.tk hrg, by omega, ?_, ?_, ?_, ?_, hd ▸ hD.sat, hd ▸ hD.c, hd ▸ hD.dd⟩)
    · show st1.data.regs.get64 .rsi = _
      reg_auto [hD.rsi]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hD.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hD.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hD.rcx]
  · -- ρ and π's first lane
    ok_split wDe_1 with ax cxW dxW sp k1 mm rg
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hD.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have hx4 : x + 1 = 5 := val_eq hc1.1 hsi (by omega) (by decide)
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    refine .done _ (.inr ⟨hpc1, RB.next hD.rb hrf1 (by rw [hd]) (by rw [hd]) (hrg .r14 rfl) (hd ▸ hD.rb.out),
      (hrg .r12 rfl).trans hD.tk.r12, (hrg .r15 rfl).trans hD.tk.r15, by decide, ?_, ?_, ?_, hd ▸ hD.sat, ?_, ?_⟩)
    · rw [show reg st1.data .rdx = _ from reg_of hm1 dxW]
      rfl
    · rw [show 21216 + 4096 * 0 = 21216 from rfl]
      show st1.data.regs.get64 .rax = _
      reg_auto [hD.tk.rbp]
    · rw [show 32 + 4096 * 0 = 32 from rfl]
      show st1.data.regs.get64 .rcx = _
      reg_auto [l176]
    · rw [hd, ← hx4]
      exact hD.dd
    · intro k _ hc
      rcases hc with ⟨l', hl', -⟩ | ⟨-, h⟩
      · exact absurd hl' (Nat.not_lt_zero _)
      · exact absurd h (Nat.not_lt_zero _)

/-- **θ's `D`** (366 to 406). -/
theorem dxW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x : Nat} (st : MachineState) (hD : D366 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (P406 k m g sP uP oP r 0) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := P406 k m g sP uP oP r 0) (fun n st => ∃ x, D366 k m g sP uP oP r
      x st ∧ n = 5 - x)
    (fun _ st ⟨x, hD, hn⟩ => Eventually.bindWX (d366W hp hpre st hD) fun s1 h1 =>
      Eventually.bindWX (dzW hp hpre s1 h1) fun s2 h2 =>
      Eventually.monoWX (d397W hp hpre s2 h2) fun _ h => h.elim
        (fun h' => .inr ⟨5 - (x + 1), by have := h'.x5; have := hD.x5; omega, x + 1, h', rfl⟩) .inl)
    ⟨x, hD, rfl⟩

end

end X86.Pilot.NC7Round4

end
