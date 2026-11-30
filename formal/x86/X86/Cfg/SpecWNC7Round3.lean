module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Round3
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
# The Keccak permutation's pool task, every step's writes confined: `NC7Round3`

`c327`, `c333`, `cz`, `c352`, `cx` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Round3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps12
  X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Facts3 X86.Pilot.NC7Turns
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The head of `x`** (327 to 333). -/
theorem c327W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x : Nat} (st : MachineState) (hC : C327 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C333 k m g sP uP oP r x 0) st := by
  have hP := hpre.toPre
  have htf := hC.rb.rf.tf
  have hcf := htf.cf
  have hx := hC.x5
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  ok_split wCx_0 with dx si di sp k1 mm rg
  walk_leavesWX hp wCx hwf
    (allWithin_box wCx wCx_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hC.pc hm [] as
        st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
  have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hC.rb.rf hd hm1.df (by reg_auto [htf.rsp])
  refine .done _ ⟨hpc1, RB.next hC.rb hrf1 (by rw [hd]) (by rw [hd]) (hrg .r14 rfl) (hd ▸ hC.rb.out),
    TK.next hC.tk hrg, hx, by decide, ?_, ?_, ?_, ?_, ?_, hd ▸ hC.sat, hd ▸ hC.c⟩
  · show st1.data.regs.get64 .rcx = _
    reg_auto [hC.rcx]
  · show st1.data.regs.get64 .rax = _
    reg_auto [hC.rax]
  · rw [show reg st1.data .rdx = _ from reg_of hm1 dx]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    rw [shl_eq _ rfl, show st.data.regs.get64 .rcx = _ from hC.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [show reg st1.data .rdi = _ from reg_of hm1 di]
    rfl
  · rw [show 20512 + 4096 * x + 64 * 0 = 20512 + 4096 * x from rfl]
    show st1.data.regs.get64 .rsi = _
    reg_auto [hC.rax]

/-- **The turn at `z`** (333): `C[x][z]` written, to the next `z` or the end of `x`. -/
theorem c333W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x z : Nat} (st : MachineState) (hC : C333 k m g sP uP oP r x z st) :
    Eventually (wstepX Alloc.Reg (Wt m))
      (fun st' => C333 k m g sP uP oP r x (z + 1) st' ∨ C352 k m g sP uP oP r x st') st := by
  have hP := hpre.toPre
  have htf := hC.rb.rf.tf
  have hcf := htf.cf
  have hx := hC.x5
  have hz := hC.z64
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := htf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hc0 : (G m + BitVec.ofNat 64 (704 + 4096 * x + 64 * z)).toNat = (G m).toNat + (704 + 4096 * x + 64 * z) :=
    toNat_add_ofNat _ _ (by omega)
  have hc1 : (sP + BitVec.ofNat 64 (4096 * x + 64 * z)).toNat = sP.toNat + (4096 * x + 64 * z) :=
    toNat_add_ofNat _ _ (by omega)
  have hmA : Mapped st.data.dmem (G m + BitVec.ofNat 64 (704 + 4096 * x + 64 * z)) 64 := hmG.shift (by omega)
  have hmB : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * x + 64 * z)) 81984 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (704 + 4096 * x + 64 * z), 64),
    (sP + BitVec.ofNat 64 (4096 * x + 64 * z), 81984)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SCt st.data := by
    have h0 : Match E (init [64, 81984] []) st.data := by match_auto []
    have hr8 := r8S_eval (E := E) hC.rdi hC.rdx hz hx
    unfold SCt
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hr8, show E.regs .rsp = G m + BitVec.ofNat 64 8 from htf.rsp,
        show 704 + 4096 * x + 64 * z = 704 + (64 * z + 4096 * x) by omega]
      exact neg696 _ _
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hr8, show E.regs .r12 = sP from hC.tk.r12, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero,
        show 64 * z + 4096 * x = 4096 * x + 64 * z by omega]
    · rw [Env.base_eq rfl]
      simp only [Sym.eval]
      rw [show E.regs .rsi = _ from hC.rsi, show BitVec.ofInt 64 20512 = BitVec.ofNat 64 20512 by decide]
      exact add_off2 _ (by omega)
  have hL : ∀ o j, j < 12800 → o + 8 ≤ 81984 → 4096 * x + 64 * z + o = 8 * j →
      E.load 1 o 8 = stateAt (inpOf m) g (r - 1) j := fun o j hj ho he => by
    rw [load_eq (r := 1) rfl hmB (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, he]
    exact hC.sat j hj
  have hcS : ∀ w < 8, (cS w).eval E = cOf (stateAt (inpOf m) g (r - 1)) x z w := fun w hw => by
    unfold cS cOf
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Sym.eval, BinOp.apply, low_W64, ext_W64]
    refine xor_congr (xor_congr (xor_congr (xor_congr ?_ ?_) ?_) ?_) ?_ <;>
      exact hL _ _ (by omega) (by omega) (by omega)
  walk_leavesWX hp wCt hwf
    (allWithin_box wCt wCt_w (r := 0) (lo := 0) (hi := 64) rfl (by decide) (covGo7 hP (o := 704 + 4096 * x + 64 * z) (n
        := 64) (by omega_only [hx, hz]))) hC.pc hm [] as st1 hm1 hc1' hpc1
  all_goals
    ok_split wCt_0 with hcs di si k1 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (InRange (G m + BitVec.ofNat 64 (704 + 4096 * x + 64 * z)) 64) := by
      have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 64) (lo := 0) (hi := 64) rfl
        (by unfold NoWrap; omega) (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hXs : ∀ q, InRange (G m + BitVec.ofNat 64 (704 + 4096 * x + 64 * z)) 64 q →
        InRange (WB m) (WIN + 41712) q := fun q h => fr_in0 hP h (by omega)
    have hk1 := hm1.kept hwf
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
      hcf.keep hf1 (fun p hp j hj h => ws_off hP (wsR_off m g sP uP oP) (o := 704 + 4096 * x + 64 * z) (n := 64)
        (by omega) (by omega) (by decide) p hp j hj h) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf1 : RF m g sP uP oP st1.data := RF.step hP hC.rb.rf hcf1 hsp1 hf1 (fun q h => .inl (hXs q h)) hk1
      (notIn_fr2 hP (by omega) (by omega) (by decide))
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    have hrb : RB m g sP uP oP r st1.data := RB.next hC.rb hrf1
      (fw_keep hP hf1 (by omega) (by omega) (by decide)) (fw_keep hP hf1 (by omega) (by omega) (by decide))
      (hrg .r14 rfl) (OutAt.keepF hP hC.rb.rf.oB hC.rb.out hf1 hXs)
    have hsat : SAt m g sP (r - 1) st1.data.dmem := SAt.keepF hP hsB hC.sat hf1 hXs
    have hcc : CAt m (stateAt (inpOf m) g (r - 1)) x (z + 1) st1.data.dmem := by
      intro x' hx' z' hz' w hw
      by_cases he : x' = x ∧ z' = z
      · obtain ⟨rfl, rfl⟩ := he
        split
        · rw [add_ofNat_add, hm1.word hwf (r := 0) (sz := 64) (o := 8 * w) (by rw [rg]; rfl) rfl (by omega)]
          have hci := List.all_eq_true.mp hcs w (List.mem_range.mpr hw)
          simp only [beq_iff_eq] at hci
          rw [hci]
          exact hcS w hw
        · next h => exact absurd (.inr ⟨rfl, by omega⟩) h
      · have hiff : (x' < x ∨ x' = x ∧ z' < z + 1) ↔ (x' < x ∨ x' = x ∧ z' < z) := by
          constructor <;> intro h <;> omega
        simp only [hiff]
        rw [hf1.word fun j hj h => notIn_fr2 hP (lo := 704 + 4096 * x + 64 * z) (n := 64)
          (o := 704 + 4096 * x' + 64 * z' + 8 * w + j) (by omega) (by omega) (by omega)
          (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
        exact hC.c x' hx' z' hz' w hw
    have hr8 : (Sym.reg .rdi).eval E = BitVec.ofNat 64 z := hC.rdi
  · -- the next `z`
    have hz1 : z + 1 ≠ 64 := cnt_ne hc1'.1 hr8
    refine .done _ (.inl ⟨hpc1, hrb, TK.next hC.tk hrg, hx, by omega, ?_, ?_, ?_, ?_, ?_, hsat, hcc⟩)
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hC.rcx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hC.rax]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hC.rdx]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [hC.rdi]
    · show st1.data.regs.get64 .rsi = _
      reg_auto [hC.rsi]
  · -- the end of `x`
    have hz1 : z + 1 = 64 := cnt_eq hc1'.1 hr8 (by omega) (by decide)
    refine .done _ (.inr ⟨hpc1, hrb, TK.next hC.tk hrg, hx, ?_, ?_, hsat, fun x' hx' z' hz' w hw => ?_⟩)
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hC.rcx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hC.rax]
    · have h := hcc x' hx' z' hz' w hw
      have hiff : (x' < x + 1 ∨ x' = x + 1 ∧ z' < 0) ↔ (x' < x ∨ x' = x ∧ z' < z + 1) := by
        constructor <;> intro h <;> omega
      simp only [hiff]
      exact h

/-- **The turns of `x`** (333 to 352). -/
theorem czW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r x z : Nat} (st : MachineState) (hC : C333 k m g sP uP oP r x z st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (C352 k m g sP uP oP r x) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := C352 k m g sP uP oP r x) (fun n st => ∃ z, C333 k m g sP uP oP r x z
      st ∧ n = 64 - z)
    (fun _ st ⟨z, hC, hn⟩ => Eventually.monoWX (c333W hp hpre st hC) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (z + 1), by have := h'.z64; have := hC.z64; omega, z + 1, h', rfl⟩) .inl)
    ⟨z, hC, rfl⟩

/-- **The end of `x`** (352): the next `x`, or `memset(D)` and `D`'s first `x` (366). -/
theorem c352W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) {g : Nat} {sP uP oP :
        BitVec 64} {r x : Nat}
    (st : MachineState) (hC : C352 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => C327 k m g sP uP oP r (x + 1) st' ∨ D366 k m g sP uP oP
        r 0 st') st := by
  have hP := hpre.toPre
  have htf := hC.rb.rf.tf
  have hcf := htf.cf
  have hx := hC.x5
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 361)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have hrc : (Sym.reg .rcx).eval E = BitVec.ofNat 64 x := hC.rcx
  walk_leavesWX hp wCe hwf
    (allWithin_box wCe wCe_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hC.pc hm [] as
        st1 hm1 hc1 hpc1
  · -- the next `x`
    ok_split wCe_0 with ax cxW sp k1 mm rg
    have hx1 : x + 1 ≠ 5 := cnt_ne hc1.1 hrc
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hC.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    refine .done _ (.inl ⟨hpc1, RB.next hC.rb hrf1 (by rw [hd]) (by rw [hd]) (hrg .r14 rfl) (hd ▸ hC.rb.out),
      TK.next hC.tk hrg, by omega, ?_, ?_, hd ▸ hC.sat, hd ▸ hC.c⟩)
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hC.rcx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hC.rax]
  · -- `memset(D)`, then `D`'s setup
    ok_split wCe_1 with di si dx sp k1 ra ww rg
    have hx4 : x + 1 = 5 := cnt_eq hc1.1 hrc (by omega) (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 0) (8 - 0)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data := by cf_walk hcf hm1 hwf ww
    have hsp1 : rspOf st1.data = G m := by reg_auto []
    have hdi1 : reg st1.data .rdi = G m + BitVec.ofNat 64 21184 := by
      show st1.data.regs.get64 .rdi = _
      reg_auto []
    have hsi1 : reg st1.data .rsi = 0 := by rw [show reg st1.data .rsi = _ from reg_of hm1 si]; rfl
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 20480 := by
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx]; rfl
    have hws : InFrame (wsR m g sP uP oP) := inFrame_of (by simp [wsR, wsB, wsG, wsE, wsX])
    have hrg : ∀ q, calleeSaved q = true → st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (exfalso; revert hq; decide)
    refine mset_callW (E := E) hpre hms hws hcf1 hpc1 hsp1 hdi1 hsi1 hdx1 (by decide) (by decide)
      (by simp [wsOff, wsR, wsB, wsG, wsE, wsX]) fun st2 hpc2 hsp2 hcf2 hf2 hk2 hdf2 hcs hz => ?_
    have hX : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨ (InRange (G m + BitVec.ofNat 64 21184) 20480 q ∨
        InRange (G m - BitVec.ofNat 64 40) 40 q)) → InRange (WB m) (WIN + 41712) q := fun q h => by
      rcases h with h | h | h
      · exact fr_in0 hP h (by decide)
      · exact fr_in0 hP h (by decide)
      · exact below_in' hP (by decide) h
    have hf12 := hf1.trans hf2
    have hrf2 : RF m g sP uP oP st2.data := RF.step hP hC.rb.rf hcf2 hsp2 hf12 (fun q h => .inl (hX q h))
      ((hm1.kept hwf).trans hk2) (by
        rintro (h | h | h)
        · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
        · exact notIn_fr2 hP (by decide) (by decide) (by decide) h
        · exact below_notIn' hP (by decide) (by decide) h)
    have hcs2 : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q hq).trans (hrg q hq)
    have hfw : ∀ o, o + 8 ≤ 21184 → 8 ≤ o →
        word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o h1 h2 =>
      (fw_mset hP hf2 (by omega) (by decide) (by omega)).trans (fw_keep hP hf1 (by omega) (by decide) (by omega))
    -- At 361: `D`'s setup.
    obtain ⟨hmG2, -⟩ := mapG hP hcf2.kept
    let E2 := Env.ofMachine st2.data [(G m, 41720)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hbp : st2.data.regs.get64 .rbp = G m + BitVec.ofNat 64 21216 := (hcs2 .rbp rfl).trans hC.tk.rbp
    have hbx : st2.data.regs.get64 .rbx = 0 := (hcs2 .rbx rfl).trans hC.tk.rbx
    have hr15 : st2.data.regs.get64 .r15 = BitVec.ofNat 64 NC7Walks.mag5 := (hcs2 .r15 rfl).trans hC.tk.r15
    have hm2 : Match E2 SD0 st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2.trans (eval_ptr rfl 8).symm, hbp.trans (eval_ptr rfl 21216).symm, hbx,
        hr15, trivial⟩ trivial trivial trivial
    walk_leavesWX hp yD0 hwf2
      (allWithin_box yD0 yD0_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hpc2 hm2 [] as
          st3 hm3 hc3 hpc3
    ok_split yD0_0 with ax3 bx3 cx3 dx3 si3 bp3 sp3 r153 k31 k32 mm3 rg3
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 mm3
    have hrg3 : ∀ q, calleeSaved q = true → st3.data.regs.get64 q = st2.data.regs.get64 q := fun q hq => by
      cases q <;> first | (refine reg_all hm3 k31 ?_; simp; done) | (refine reg_all hm3 k32 ?_; simp; done) |
        (rw [show st3.data.regs.get64 .rbx = _ from reg_of hm3 bx3]; exact hbx.symm) |
        (rw [show st3.data.regs.get64 .rbp = _ from reg_of hm3 bp3]; exact (eval_ptr rfl 21216).trans hbp.symm) |
        (rw [show st3.data.regs.get64 .r15 = _ from reg_of hm3 r153]; exact hr15.symm) |
        (exfalso; revert hq; decide)
    have hrg23 : ∀ q, calleeSaved q = true → st3.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hrg3 q hq).trans (hcs2 q hq)
    have hXF : ∀ q, (InRange (G m + BitVec.ofNat 64 0) (8 - 0) q ∨
        (InRange (G m + BitVec.ofNat 64 21184) 20480 q ∨ InRange (G m - BitVec.ofNat 64 40) 40 q)) →
        InRange (WB m) (WIN + 41712) q := hX
    refine .done _ (.inr ⟨hpc3, RB.next hC.rb (RF.of_eq hrf2 hd3 hm3.df (by reg_auto [hsp2]))
      (by rw [hd3, hfw 80 (by decide) (by decide)]) (by rw [hd3, hfw 96 (by decide) (by decide)])
      (hrg23 .r14 rfl) (hd3 ▸ OutAt.keepF hP hC.rb.rf.oB hC.rb.out hf12 hXF), TK.next hC.tk hrg23, by decide, ?_, ?_,
      ?_, ?_, hd3 ▸ SAt.keepF hP htf.sB hC.sat hf12 hXF, ?_, ?_⟩)
    · rw [show reg st3.data .rsi = _ from reg_of hm3 si3]
      rfl
    · rw [show reg st3.data .rdx = _ from reg_of hm3 dx3]
      rfl
    · rw [show 17088 + 4096 * 0 = 17088 from rfl]
      show st3.data.regs.get64 .rax = _
      reg_auto []
    · rw [show 21216 + 4096 * 0 = 21216 from rfl]
      show st3.data.regs.get64 .rcx = _
      reg_auto []
    · intro x' hx' z' hz' w hw
      rw [hd3, hfw _ (by omega) (by omega)]
      have h := hC.c x' hx' z' hz' w hw
      rw [hx4] at h
      exact h
    · intro x' hx' z' hz' w hw
      simp only [Nat.not_lt_zero, and_false, or_false, ↓reduceIte]
      rw [hd3, show 21184 + 4096 * x' + 64 * z' + 8 * w = 21184 + (4096 * x' + 64 * z' + 8 * w) by omega]
      exact hz _ (by omega)

/-- **θ's `C`** (327 to 366). -/
theorem cxW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post) {g : Nat} {sP uP oP :
        BitVec 64} {r x : Nat}
    (st : MachineState) (hC : C327 k m g sP uP oP r x st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (D366 k m g sP uP oP r 0) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := D366 k m g sP uP oP r 0) (fun n st => ∃ x, C327 k m g sP uP oP r
      x st ∧ n = 5 - x)
    (fun _ st ⟨x, hC, hn⟩ => Eventually.bindWX (c327W hp hpre st hC) fun s1 h1 =>
      Eventually.bindWX (czW hp hpre s1 h1) fun s2 h2 =>
      Eventually.monoWX (c352W hp hpre hms s2 h2) fun _ h => h.elim
        (fun h' => .inr ⟨5 - (x + 1), by have := h'.x5; have := hC.x5; omega, x + 1, h', rfl⟩) .inl)
    ⟨x, hC, rfl⟩

end

end X86.Pilot.NC7Round3

end
