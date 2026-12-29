module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegE3
import ProverAsm.Heavy

/-!
# `layout_of`, directives 710 to 715: room for the copies

The verifier's `do_reserve_and_handle` gives the sizes a new block when the copies have no room.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks Al8 vblk leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Runtime.X64.ReserveVerifier (ReserveAllocSpec ReservePre GrowFits reserveSym)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The blocks but for that of the sizes. -/
def reB (hT : List Blk) (q : BitVec 64) (cT : Nat) (pv : BitVec 64) (j : Nat) (bl : List Blk) : List Blk :=
  [(pv, 8 * wdT j)] ++ (hT ++ [(q, 104 * cT)]) ++ bl

end

public section

variable {rows : Vector Nat 6} {lb lm j c cT : Nat} {q p pv : BitVec 64} {bl hT : List Blk}
  {P : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

/-- The test for room. -/
theorem roomE_test {env : Env} {b : Bool} (h : (cRmE j).eval env = b) (hj : j < 6)
    (hle : lnT j ≤ (env.vars 124).toNat) : (env.vars 124).toNat - lnT j < wdT j ↔ b = true := by
  obtain ⟨h1, h2, h3, h4⟩ := ln_succ j hj
  have e0 : (BitVec.ofNat 64 (lnT j)).toNat = lnT j := ofNat_toNat' (by omega)
  have e1 : (env.vars 124 - BitVec.ofNat 64 (lnT j)).toNat = (env.vars 124).toNat - lnT j := by
    rw [BitVec.toNat_sub_of_le (by show (BitVec.ofNat 64 (lnT j)).toNat ≤ _; rw [e0]; exact hle), e0]
  have e2 : (BitVec.ofNat 64 (wdT j)).toNat = wdT j := ofNat_toNat' (by omega)
  rw [← h]
  simp only [cRmE, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.and_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, BitVec.ult_eq_decide, decide_eq_false_iff_not, e1, e2]
  constructor
  · intro h
    exact ⟨by omega, fun h' ↦ by
      have := congrArg BitVec.toNat h'
      rw [e1, e2] at this
      omega⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 (BitVec.eq_of_toNat_eq (by rw [e1, e2]; omega))

/-- **The state at a call**, before it. -/
theorem leaf_held (e : TailEnv Stp rt S Sc σ0 m0 k) {A B : Cut2} {bl : List Blk} {σs : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM clim : List (Nat × Nat × Nat)} {Sy : SState}
    (hA : AtO (lz rt S σ0 m0) k 8 [1] A (fun _ ↦ bl) P g st) (hr : rsOk 912 8 A = true)
    (hl : limF.all (limOk 912 8 [1] A) = true) (hk : kN 8 σs res resM A B Sy limF clim = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) :
    ∃ σ, HeldO (lz rt S σ0 m0) bl (blks 8 A g) (P g) σ st'.data := by
  obtain ⟨-, σ, H⟩ := hA.p
  exact ⟨σ, hA.leaf e.ok hr hl (by
    have := (bAnd hk).1
    simp only [callOk2, Bool.and_eq_true] at this
    exact this.1.1.1.1.2) hm H⟩

theorem rs710 : ∀ j < 6, rsOk 912 8 (e710 j) = true ∧ limF.all (limOk 912 8 [1] (e710 j)) = true := by decide +kernel

theorem lnT_pos : ∀ j < 6, 0 < lnT j := by decide

/-- **The growth of the sizes.** -/
theorem grow710 (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ReserveAllocSpec rt Sc 8) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e710 j) (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
      (RdE rows lb lm P hT q cT p c j pv) g st)
    (hm : Match ((e710 j).envAt k g st.data) (leafS (tI j) 0) st'.data)
    (hpc : Stop.Ok ((e710 j).envAt k g st.data) k st' (.call reserveSym (e737 j).i)) (hlt : c - lnT j < wdT j) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e737 j)
      (fun g' ↦ (g' 125, 8 * (g' 124).toNat) :: reB hT q cT pv j bl) (fun g' d ↦ lnT (j + 1) ≤ (g' 124).toNat ∧
        RdE rows lb lm P hT q cT (g' 125) (g' 124).toNat j pv g' d) g' st1) ∨ Stp st1) st' := by
  obtain ⟨r1, r2⟩ := rs710 j hj
  obtain ⟨σh, Hh⟩ := leaf_held e hA r1 r2 (vI0 j hj) hm
  obtain ⟨hF, h123, h127, hv⟩ := Hh.box _ fun _ _ _ ↦ rfl
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  have n0 := lnT_pos j hj
  have hroom := hF.room
  have hb0 := hA.b0 r1
  have hR0 : ((e710 j).regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 r1
  have hk := bAnd (vI0 j hj)
  have r : ∀ {x : Reg64 × Sym}, x ∈ [(Reg64.rdi, Sym.ptr 0 24), (.rsi, .lit (lnT j)), (.rdx, .lit (wdT j)),
      (.rcx, .lit 8)] → reg st'.data x.1 = x.2.eval ((e710 j).envAt k g st.data) := fun h ↦
    hm.regs _ _ (regs_get (yI j hj) h)
  have hrdi : reg st'.data .rdi = off (lz rt S σ0 m0).base 24 :=
    reg_ptr hm 24 (regs_get (yI j hj) (q := (.rdi, .ptr 0 24)) (by simp)) hb0
  have hrsi : (reg st'.data .rsi).toNat = lnT j := by
    rw [r (x := (.rsi, .lit (lnT j))) (by simp)]
    exact ofNat_toNat' (by omega)
  have hrdx : (reg st'.data .rdx).toNat = wdT j := by
    rw [r (x := (.rdx, .lit (wdT j))) (by simp)]
    exact ofNat_toNat' (by omega)
  have hrcx : (reg st'.data .rcx).toNat = 8 := by rw [r (x := (.rcx, .lit 8)) (by simp)]; rfl
  have hw1 : UsizeAt st'.data.dmem (off (lz rt S σ0 m0).base 24) c := by
    have := leafWord (st := st) (r := 0) (o := 24) (v := .var 124) hm
      (List.all_eq_true.mp (wdI j hj) _ (by simp [hdI])) hR0
    rwa [show ((Sym.var 124).eval ((e710 j).envAt k g st.data)).toNat = c from hF.g124] at this
  have hw2 : UsizeAt st'.data.dmem (off (off (lz rt S σ0 m0).base 24) 8) p.toNat := by
    rw [off_off]
    have := leafWord (st := st) (r := 0) (o := 32) (v := .var 125) hm
      (List.all_eq_true.mp (wdI j hj) _ (by simp [hdI])) hR0
    rwa [show (Sym.var 125).eval ((e710 j).envAt k g st.data) = p from hF.g125] at this
  have hnum := slot_num e.ok (o := 24) (n := 16) (by show 24 + 16 ≤ 912; decide) (Nat.succ_pos 15)
  have hmine : ∀ x, InRange (off (lz rt S σ0 m0).base 24) 16 x → (lz rt S σ0 m0).Mine x := fun x hx ↦
    e.mine (o := 24) (n := 16) (by decide) (by decide) hx
  have hc64 : c < 2 ^ 64 := by omega
  have hcap : (BitVec.ofNat 64 c).toNat = c := ofNat_toNat' hc64
  have hvb : vblk p 8 c = [(p, 8 * c)] := ite_eq_right (by omega)
  have hbl : ([(pv, 8 * wdT j)] ++ hdB hT q cT p c bl).Perm (vblk p 8 c ++ reB hT q cT pv j bl) := by
    rw [hvb]
    exact List.perm_iff_count.mpr fun y ↦ by simp only [hdB, reB, List.count_append]; omega
  refine AtO.grown (B := e737 j) (n := 8) (keep := lnT j) (c := c) (r := 0) (o := 24) (jc := 124) (jp := 125) (q := p)
    (a := off (lz rt S σ0 m0).base 24) (rest := reB hT q cT pv j bl) (Pc := fun c ↦ lnT j + wdT j ≤ c)
    (bl' := fun g' ↦ (g' 125, 8 * (g' 124).toNat) :: reB hT q cT pv j bl)
    (Pre := fun σ' m' ↦ (ReservePre rt Sc 8 σ' ⟨BitVec.ofNat 64 c, p⟩ m' ∧ GrowFits 8 ⟨BitVec.ofNat 64 c, p⟩ m') ∧
      (reg m' .rsi).toNat = lnT j ∧ (reg m' .rdx).toNat = wdT j)
    e.ok hA hm hpc (fun σ' m' hpre ↦ ?_) hk.1 hk.2 e.hS (by decide) hrdi (congrArg (· + BitVec.ofNat 64 24) hb0)
    (fun x ↦ e.lim (o := 24) (n := 16) hA r1 (by decide) (by decide)) hc64 (fun c h ↦ by omega) hmine hbl
    (fun x hx ↦ (inRegions_nil hx).elim) (fun σ' H hrt hsp ↦ ?_) (fun d2 ↦ rfl) fun d2 d hcp hsz hal hby hrs ↦ ?_
  · refine (hres σ' _ m' hpre.1).mono fun st2 hs ↦ hs.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, ?_⟩) fun h ↦
      e.stop _ (h.2 trivial)
    unfold ReservePostFor at a3
    simp only [hpre.2.1, hpre.2.2] at a3
    exact a3
  · obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre e.ok hsp e.hS (by show 8 ≤ 912; decide) (c := c) (n := 8)
      (a := off (lz rt S σ0 m0).base 24) hnum.1 (fun x hx ↦ ⟨hmine x hx, (e.ok.slot_off hsp e.hS (o := 24) (n := 16)
        (by decide) (by show 24 + 16 ≤ 912; decide) (by decide)).2 x hx |>.2⟩) hw1 hw2 fun b hb ↦
        hbl.mem_iff.mpr (List.mem_append_left _ hb)
    refine ⟨⟨⟨⟨H.df, hrt, by rw [hrdi]; exact p1, by rw [hrsi, hcap]; exact hroom, p2, (fun h ↦ nomatch h), ?_, ?_, ?_⟩,
      hrcx⟩, ?_⟩, hrsi, hrdx⟩
    · rw [hrdi]
      exact p3
    · rw [hrdi]
      exact p4
    · rw [hrdi]
      exact p5
    · unfold GrowFits
      rw [hrsi, hrdx, hcap]
      omega
  · have hg : ∀ i, i ≠ 124 → i ≠ 125 → gC [] [] [(0, 24, 124), (0, 24 + 8, 125)] ((e710 j).envAt k g st.data) d2 i =
        g i := fun i h1 h2 ↦ by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp; omega), List.find?_cons_of_neg (by simp; omega),
        List.find?_nil]
      rfl
    have hag : Agr (reB hT q cT pv j bl) st'.data.dmem d := fun a ha ↦ hrs a ha fun h ↦ (inRegions_nil h).elim
    have hsub : ∀ {l : List Blk}, (∀ b ∈ l, b ∈ reB hT q cT pv j bl) → Agr l st'.data.dmem d := fun h ↦ hag.sub h
    refine ⟨n1.trans_le hcp, ⟨hP g _ _ d (fun i _ hi ↦ hg i (by omega) (by omega)) (hsub fun b hb ↦ ?_) hF.keep,
      (congrArg BitVec.toNat (hg 90 (by decide) (by decide))).trans hF.g90, (hg 91 (by decide)
          (by decide)).trans hF.g91,
      rfl, rfl, (hg 126 (by decide) (by decide)).trans hF.g126, arr_agr tableE_movable hF.tab (c := cT) hF.hok.1
        (hsub fun b hb ↦ ?_), hF.hok, fun i hi ↦ ?_, by omega, hal⟩, (hg 123 (by decide) (by decide)).trans h123,
      (hg 127 (by decide) (by decide)).trans h127, fun i hi ↦ ?_⟩
    · exact List.mem_append_right _ hb
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
    · have hi' := hi
      rw [kpE_len (Nat.le_of_lt hj)] at hi'
      have h1 := hF.arr i hi
      have key := ProverAsm.Bus.X64.bytes_of_usizeAt h1
      have h2 := ProverAsm.Bus.X64.usizeAt_of_bytes (d := d) (a := off (gC [] [] [(0, 24, 124), (0, 24 + 8, 125)]
        ((e710 j).envAt k g st.data) d2 125) (8 * i)) (x := BitVec.ofNat 64 (kpE rows lb lm j)[i]) fun x hx ↦ by
          have hbb := hby (8 * i + x) (by omega) (fun _ hx ↦ nomatch hx) (by omega)
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc] at hbb
          refine hbb.trans ?_
          rw [show st'.data.dmem.get? (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 x) = _ from key x hx]
          rfl
      rwa [ofNat_toNat' h1.1] at h2
    · refine ProverAsm.Bus.X64.UsizeAt.of_eq (hv i hi) fun x hx ↦ hag _ ⟨(pv, 8 * wdT j), by simp [reB], ?_⟩
      show InRange pv (8 * wdT j) (off (off pv (8 * i)) x)
      rw [off_off]
      exact inRange_base (by omega)

/-- **710 to 715**: room for the copies. -/
theorem step710 (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ReserveAllocSpec rt Sc 8) (hP : Keeps 42 bl P) (hj : j < 6)
    (hA : AtO (lz rt S σ0 m0) k (nbT []) [1] (e710 j) (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p c bl)
      (RdE rows lb lm P hT q cT p c j pv) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ p' c' g', AtO (lz rt S σ0 m0) k (nbT []) [1] (e715 j)
      (fun _ ↦ [(pv, 8 * wdT j)] ++ hdB hT q cT p' c' bl) (fun g d ↦ lnT (j + 1) ≤ c' ∧
        RdE rows lb lm P hT q cT p' c' j pv g d) g' st1) ∨ Stp st1) st := by
  have hF := hA.facts
  obtain ⟨n1, n2, n3, n4⟩ := ln_succ j hj
  have h124 : (((e710 j).envAt k g st.data).vars 124).toNat = c := hF.1.g124
  have hle : lnT j ≤ (((e710 j).envAt k g st.data).vars 124).toNat := by rw [h124]; exact hF.1.room
  refine At2.walk e.hp hA (cuts := [715]) (jt := J) (shape2 (uI j hj)) ⟨rfl, trivial, trivial⟩ ⟨fun st1 hh ↦ ?_,
    fun st1 hh ↦ ?_, trivial⟩
  · have hlt := (roomE_test hh.2.1.1 hj hle).mpr rfl
    rw [h124] at hlt
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine Eventually.bind (grow710 e hres hP hj hA hm hpc hlt) fun st2 h ↦ ?_
    rcases h with ⟨g1, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hB := hB.cst
    refine At2.walk e.hp hB (cuts := [715]) (jt := J) (shape1 (uJ j hj)) ⟨trivial, trivial⟩ ⟨fun st3 hh ↦ ?_, trivial⟩
    obtain ⟨hm3, hpc3⟩ := holds_get hh
    refine .done _ (.inl ⟨g1 125, (g1 124).toNat, _, edgeN (B := e715 j) (op' := []) e.ok rfl hB hm3 hpc3 (vJ j hj)
      (List.perm_iff_count.mpr fun y ↦ by
        simp only [hdB, reB, List.count_append, List.count_cons, List.count_nil]; omega) rfl fun σ H ↦
          ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    rw [gOf_nil]
    exact H.box d fun y hy _ ↦ hd y ((inRegions_perm (List.perm_iff_count.mpr fun y ↦ by
      simp only [hdB, reB, List.count_append, List.count_cons, List.count_nil]; omega)).mpr hy) fun h ↦
        (inRegions_nil h).elim
  · have hge : ¬ (((e710 j).envAt k g st.data).vars 124).toNat - lnT j < wdT j := fun h ↦
      Bool.noConfusion ((roomE_test hh.2.1.1 hj hle).mp h)
    rw [h124] at hge
    have hrm := hF.1.room
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inl ⟨p, c, _, edgeN (B := e715 j) (op' := []) e.ok rfl hA hm hpc (vI1 j hj) .rfl rfl fun σ H ↦
      ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    rw [gOf_nil]
    exact ⟨by omega, H.box d fun y hy _ ↦ hd y hy fun h ↦ (inRegions_nil h).elim⟩

end

#guard_axioms step710

end ProverAsm.Bus.X64.LayoutOf.Tail
