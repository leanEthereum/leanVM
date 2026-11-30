module

public import X86.Pilot.NC7Round2
public import X86.Pilot.NC7RoundV

/-!
# `New_call_7`: ρ and π (406 to 446)

`p406` (lane `l`'s setup, one walk per lane, reading π's and ρ's tables), `p424` (the turn at `z`: `u`'s word of
lane `π l` at `ρ l + z` is `linear`'s), `p438` (the lane's end: the next lane, or χ's head), joined by `pz` and `px`.
-/

namespace X86.Pilot.NC7Round5

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak X86.Code.F.New_call_7 X86.Pilot.NC7Walks
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps12 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps23 X86.Pilot.NC7Turns
  X86.Pilot.NC7Round1 X86.Pilot.NC7Round2 X86.Pilot.NC7RoundV

@[expose] public section

variable [Host] [AllocModel]

/-- **ρ and π, the lane's end** (438): lanes through `l` written. -/
structure P438 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (r l : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 438)
  rb : RB m g sP uP oP r st.data
  r12 : reg st.data .r12 = sP
  r15 : reg st.data .r15 = BitVec.ofNat 64 NC7Inv2.mag5
  l25 : l < 25
  rdx : reg st.data .rdx = BitVec.ofNat 64 (l + 1)
  rax : reg st.data .rax = G m + BitVec.ofNat 64 (21216 + 4096 * l)
  rcx : reg st.data .rcx = sP + BitVec.ofNat 64 (32 + 4096 * l)
  sat : SAt m g sP (r - 1) st.data.dmem
  dd : DAt m (stateAt (inpOf m) g (r - 1)) 5 0 st.data.dmem
  u : UAt (stateAt (inpOf m) g (r - 1)) uP (l + 1) 0 st.data.dmem

omit [Host] [AllocModel] in
theorem piBytes_len : piBytes.length = 200 := by decide +kernel
omit [Host] [AllocModel] in
theorem rhoBytes_len : rhoBytes.length = 100 := by decide +kernel

/-- A range apart from the frame and windows, apart from the frame. -/
theorem tbl_frame {m : MachineData} (hP : Pre m) {a : BitVec 64} {n : Nat} (h : Apart (WB m) (WIN + 41720) a n) :
    (G m).toNat + 41720 ≤ a.toNat ∨ a.toNat + n ≤ (G m).toNat := by
  obtain ⟨e, -, -⟩ := nums hP
  unfold Apart at h
  simp only [← Nat.add_assoc] at h
  generalize (G m).toNat = x at *
  generalize (WB m).toNat = y at *
  omega

/-- A table's bytes outside what the task may change. -/
theorem tbl_keep {m : MachineData} (hpre : PreR m) {g : Nat} (hg : g ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m g)) {a : BitVec 64} {bs : List UInt8} (hb : BytesAt m.dmem a bs)
    (hnw : NoWrap a bs.length) (hF : Apart (WB m) (WIN + 41720) a bs.length)
    (hO : Apart (slot m (sOf m)) (24 * (eOf m - sOf m)) a bs.length) (hR : Apart base size a bs.length) :
    BytesAt d a bs := by
  have hP := hpre.toPre
  refine hb.of_sameOutside hf fun i hi h => ?_
  rcases h with h | h | h | h
  · exact not_inRange_of_apart hF.symm hnw hP.fNw hi (h.mono (by omega))
  · exact not_inRange_of_apart hO.symm hnw hP.oNw hi (h.mono (by
      have := Nat.sub_le_sub_right hg (sOf m)
      omega))
  · exact not_inRange_of_apart hR.symm hnw base_nw hi h
  · have := Mapped.of_bytesAt hb i hi
    rw [h] at this
    exact absurd this (by decide)

omit [Host] [AllocModel] in
theorem notIn_blk {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) {o len a : Nat} (h0 : 0 < len) (h1 : o + len ≤ n)
    (h2 : a < n) (h : a < o ∨ o + len ≤ a) : ¬InRange (p + BitVec.ofNat 64 o) len (p + BitVec.ofNat 64 a) := by
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

omit [Host] [AllocModel] in
theorem cnt_ne64 [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) x) (.lit c))).eval E = true)
    (hx : x.eval E = BitVec.ofNat 64 a) : 64 + a ≠ c := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.neq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [Host] [AllocModel] in
theorem cnt_eq64 [Labels] {E : Env} {x : Sym} {a c : Nat}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 64) x) (.lit c))).eval E = false)
    (hx : x.eval E = BitVec.ofNat 64 a) (ha : 64 + a < 2 ^ 64) (hc : c < 2 ^ 64) : 64 + a = c := by
  have h1 := congrArg BitVec.toNat (NC7Conds.neq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- **Lane `l`'s setup** (406 to 424). -/
theorem p406 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hQ : P406 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe) (P424 k m g sP uP oP r l 0) st := by
  have hP := hpre.toPre
  have hT := hpre.toTables
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := htf.sB
  have huB := htf.uB
  have hsG := s_frame hP hsB
  have huG := s_frame hP huB
  have hsnw := hsB.nw
  have hunw := huB.nw
  have hsu := htf.su
  unfold NoWrap at hsnw hunw
  unfold Apart at hsu
  have hpi : BytesAt st.data.dmem (tbl piL) piBytes := tbl_keep hpre (Nat.le_of_lt htf.hi) htf.frame hT.piAt
    (by rw [piBytes_len]; exact hT.piNw) (by rw [piBytes_len]; exact hT.piF) (by rw [piBytes_len]; exact hT.piO)
    (by rw [piBytes_len]; exact hT.piR)
  have hrho : BytesAt st.data.dmem (tbl rhoL) rhoBytes := tbl_keep hpre (Nat.le_of_lt htf.hi) htf.frame hT.rhoAt
    (by rw [rhoBytes_len]; exact hT.rhoNw) (by rw [rhoBytes_len]; exact hT.rhoF) (by rw [rhoBytes_len]; exact hT.rhoO)
    (by rw [rhoBytes_len]; exact hT.rhoR)
  have hmPi : Mapped st.data.dmem (tbl piL) 200 := piBytes_len ▸ Mapped.of_bytesAt hpi
  have hmRho : Mapped st.data.dmem (tbl rhoL) 100 := rhoBytes_len ▸ Mapped.of_bytesAt hrho
  have hpiN := hT.piNw
  have hrhoN := hT.rhoNw
  unfold NoWrap at hpiN hrhoN
  have hGpi := tbl_frame hP hT.piF
  have hGrho := tbl_frame hP hT.rhoF
  have hrp := hT.rhoPi
  unfold Apart at hrp
  have hmPi0 : Mapped m.dmem (tbl piL) 200 := piBytes_len ▸ Mapped.of_bytesAt hT.piAt
  have hmRho0 : Mapped m.dmem (tbl rhoL) 100 := rhoBytes_len ▸ Mapped.of_bytesAt hT.rhoAt
  have hspi := AllocZeroed.fresh_apart ⟨hsB.nw, hsB.fresh, hsB.map, hsB.rg⟩ (by decide) hmPi0 (by decide) hT.piNw
  have hsrho := AllocZeroed.fresh_apart ⟨hsB.nw, hsB.fresh, hsB.map, hsB.rg⟩ (by decide) hmRho0 (by decide)
    hT.rhoNw
  have hupi := AllocZeroed.fresh_apart ⟨huB.nw, huB.fresh, huB.map, huB.rg⟩ (by decide) hmPi0 (by decide) hT.piNw
  have hurho := AllocZeroed.fresh_apart ⟨huB.nw, huB.fresh, huB.map, huB.rg⟩ (by decide) hmRho0 (by decide)
    hT.rhoNw
  unfold Apart at hspi hsrho hupi hurho
  have hmS := hsB.map
  have hmU := huB.map
  let E := Env.ofMachine st.data [(G m, 41720), (sP, 102400), (uP, 102400), (tbl piL, 200), (tbl rhoL, 100)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have h0 : Match E (init [41720, 102400, 102400, 200, 100]
      [(.rsp, .ptr 0 8), (.rdx, .lit l), (.rax, .ptr 0 (21216 + 4096 * l)), (.rcx, .ptr 1 (32 + 4096 * l)),
        (.r12, .ptr 1 0), (.r15, .lit NC7Walks.mag5)] [(piL, 3), (rhoL, 4)]) st.data := by
    have hr15 : reg st.data .r15 = BitVec.ofNat 64 NC7Walks.mag5 := hQ.r15
    exact match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨htf.rsp.trans (eval_ptr rfl 8).symm, hQ.rdx,
      hQ.rax.trans (ptr_eval' rfl (by omega)).symm, hQ.rcx.trans (ptr_eval' rfl (by omega)).symm,
      hQ.r12.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hr15, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      trivial
  have hm : Match E (SP l) st.data := by
    refine ((h0.withKnownWords fun w hw => ?_).withKnownTable (r := 3) hpi NC7Walks.pi_ok).withKnownTable (r := 4)
      hrho NC7Walks.rho_ok
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact ⟨rfl, G m, 41720, rfl, hmG.shift (by decide),
      (hcf.word_at (by simp [wsR, wsB])).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm⟩
  have hok : psOk l = true := List.all_eq_true.mp ps_ok l (List.mem_range.mpr hl)
  unfold psOk at hok
  split at hok
  · next lf hw =>
    ok_split hok with hstop hcond hcx hdi hsi hr8 hr9 hdx hax hsp hr12 hr15 hkp hmm hrg
    refine walk_cases hp hw hwf (fun l' hl' => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      subst hl'
      rw [hstop]
      exact trivial) hQ.pc hm fun l' hl' st1 ⟨hm1, hc1, hpc1⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
    subst hl'
    rw [hstop] at hpc1
    simp only [Stop.Ok] at hpc1
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hQ.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    refine .done _ ⟨hpc1, RB.next hQ.rb hrf1 (by rw [hd]) (by rw [hd]) h14 (hd ▸ hQ.rb.out), ?_, ?_, hl,
      by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd ▸ hQ.sat, hd ▸ hQ.dd, hd ▸ hQ.u⟩
    · show st1.data.regs.get64 .r12 = _
      reg_auto []
    · rw [show reg st1.data .r15 = _ from reg_of hm1 hr15]
      rfl
    · rw [show reg st1.data .rdx = _ from reg_of hm1 hdx]
      rfl
    · rw [show reg st1.data .rax = _ from reg_of hm1 hax]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .rcx = _ from reg_of hm1 hcx]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .rdi = _ from reg_of hm1 hdi]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .rsi = _ from reg_of hm1 hsi]
      exact ptr_eval' rfl (by omega)
    · rw [show reg st1.data .r8 = _ from reg_of hm1 hr8, Nat.add_zero]
      rfl
    · rw [show reg st1.data .r9 = _ from reg_of hm1 hr9]
      rfl
  · exact absurd hok (by simp)

/-- **The turn at `z`** (424): `u`'s word of lane `π l` at `ρ l + z`, to the next `z` or the lane's end. -/
theorem p424 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l z : Nat} (st : MachineState) (hQ : P424 k m g sP uP oP r l z st) :
    Eventually (step1 Host.exe)
      (fun st' => P424 k m g sP uP oP r l (z + 1) st' ∨ P438 k m g sP uP oP r l st') st := by
  have hP := hpre.toPre
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  have hz := hQ.z64
  have hpl := pi_lt hl
  have hl5 : l % 5 < 5 := Nat.mod_lt _ (by decide)
  have hrz : (keccakRho.getD l 0 + z) % 64 < 64 := Nat.mod_lt _ (by decide)
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := htf.sB
  have huB := htf.uB
  have hsG := s_frame hP hsB
  have huG := s_frame hP huB
  have hsnw := hsB.nw
  have hunw := huB.nw
  have hsu := htf.su
  unfold NoWrap at hsnw hunw
  unfold Apart at hsu
  have hcA : (sP + BitVec.ofNat 64 (4096 * l + 64 * z)).toNat = sP.toNat + (4096 * l + 64 * z) :=
    toNat_add_ofNat _ _ (by omega)
  have hcB : (G m + BitVec.ofNat 64 (21184 + 4096 * (l % 5) + 64 * z)).toNat =
      (G m).toNat + (21184 + 4096 * (l % 5) + 64 * z) := toNat_add_ofNat _ _ (by omega)
  have hcC : (uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64))).toNat =
      uP.toNat + (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64)) := toNat_add_ofNat _ _ (by omega)
  have hmA : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 64 * z)) 64 := hsB.map.shift (by omega)
  have hmB : Mapped st.data.dmem (G m + BitVec.ofNat 64 (21184 + 4096 * (l % 5) + 64 * z)) 64 :=
    hmG.shift (by omega)
  have hmC : Mapped st.data.dmem (uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64)))
    64 := huB.map.shift (by omega)
  let E := Env.ofMachine st.data [(sP + BitVec.ofNat 64 (4096 * l + 64 * z), 64),
    (G m + BitVec.ofNat 64 (21184 + 4096 * (l % 5) + 64 * z), 64),
    (uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64)), 64)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hrl := rho_lt hl
  have hm : Match E SPt st.data := by
    have h0 : Match E (init [64, 64, 64] []) st.data := by match_auto []
    have hzs := zS_eval (E := E) hQ.r8 (by omega)
    have h9 : E.regs .r9 = BitVec.ofNat 64 (64 * z) := hQ.r9
    unfold SPt
    refine ((h0.withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rcx = _ from hQ.rcx, h9, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide]
      exact add_off3 _ (by omega)
    · rw [Env.base_eq rfl]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rdi = _ from hQ.rdi, h9, show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 by decide]
      exact add_off3 _ (by omega)
    · rw [Env.base_eq rfl]
      simp only [Sym.eval]
      rw [hzs]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rsi = _ from hQ.rsi, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.add_assoc,
        ← BitVec.ofNat_add]
  let s := stateAt (inpOf m) g (r - 1)
  walk_leaves hp wPt hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  all_goals
    ok_split wPt_0 with hus r8 r9 k1 ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem
        (InRange (uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64))) 64) := by
      have h := hm1.sameOutside_range hwf ww (r := 2) (sz := 64) (lo := 0) (hi := 64) rfl
        (by unfold NoWrap; omega) (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hXu : ∀ q, InRange (uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64))) 64 q →
        InRange uP 102400 q := fun q h => h.widen (by omega) huB.nw (by decide)
    have hk1 := hm1.kept hwf
    have hnF : ∀ o, o < 41720 → ¬InRange (uP + BitVec.ofNat 64
        (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64))) 64 (G m + BitVec.ofNat 64 o) :=
      fun o ho h => frame_notS hP huB ho (hXu _ h)
    have hcf1 : CallFrame m (G m) (wsR m g sP uP oP) st1.data :=
      hcf.keep hf1 (fun p hp j hj h => hnF (p.1 + j)
        (by have := inFrame_of (ws := wsR m g sP uP oP) (by simp [wsR, wsB, wsG, wsE, wsX]) p hp; omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)) hm1.df hk1
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf1 : RF m g sP uP oP st1.data := RF.step hP hQ.rb.rf hcf1 hsp1 hf1
      (fun q h => .inr (.inr (.inl (hXu q h)))) hk1 (hnF 23 (by decide))
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    have hrb : RB m g sP uP oP r st1.data := RB.next hQ.rb hrf1
      (hf1.word fun j hj h => hnF (80 + j) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      (hf1.word fun j hj h => hnF (96 + j) (by omega) (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))
      h14 (fun j hj => by
        rw [hf1.word fun i hi h => not_inRange_of_apart hQ.rb.rf.ou hQ.rb.rf.oB.nw huB.nw (i := 8 * j + i)
          (by omega) (hXu _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
        exact hQ.rb.out j hj)
    have hsat : SAt m g sP (r - 1) st1.data.dmem := fun k hk => by
      rw [hf1.word fun i hi h => not_inRange_of_apart htf.su hsB.nw huB.nw (i := 8 * k + i) (by omega)
        (hXu _ (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h))]
      exact hQ.sat k hk
    have hdd : DAt m s 5 0 st1.data.dmem := fun x' hx' z' hz' w hw => by
      rw [hf1.word fun j hj h => hnF (21184 + 4096 * x' + 64 * z' + 8 * w + j) (by omega)
        (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
      exact hQ.dd x' hx' z' hz' w hw
    have hu : UAt s uP l (z + 1) st1.data.dmem := by
      refine UAt.turn hQ.u (fun j hj => ?_) (fun k hk hne => ?_)
      · have he : uP + BitVec.ofNat 64 (8 * uIdx l z j) =
            uP + BitVec.ofNat 64 (4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64)) +
              BitVec.ofNat 64 (8 * j) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          unfold uIdx
          congr 2
          omega
        rw [he, hm1.word hwf (r := 2) (sz := 64) (o := 8 * j) (by rw [rg]; rfl) rfl (by omega)]
        have hci := List.all_eq_true.mp hus j (List.mem_range.mpr hj)
        simp only [beq_iff_eq] at hci
        rw [hci, linear_at s hl hz hj]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [load_eq (r := 0) rfl hmA (by omega), load_eq (r := 1) rfl hmB (by omega), BitVec.add_assoc,
          ← BitVec.ofNat_add, show 4096 * l + 64 * z + 8 * j = 8 * (8 * (64 * l + z) + j) by omega,
          hQ.sat _ (by omega), ← add_ofNat_add, hQ.dd _ hl5 _ hz _ hj]
        split
        · rfl
        · next h => exact absurd (.inl hl5) h
      · rw [hf1.word fun i hi h => notIn_blk huB.nw (o := 4096 * keccakPi l + 64 * ((keccakRho.getD l 0 + z) % 64))
          (len := 64) (a := 8 * k + i) (by decide) (by omega) (by omega) (by omega)
          (by rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h)]
    have hr9 : (Sym.reg .r9).eval E = BitVec.ofNat 64 (64 * z) := hQ.r9
  · -- the next `z`
    have hz1 : 64 + 64 * z ≠ 4096 := cnt_ne64 hc1.1 hr9
    refine .done _ (.inl ⟨hpc1, hrb, ?_, ?_, hl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsat, hdd, hu⟩)
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hQ.r12]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hQ.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hQ.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hQ.rcx]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [hQ.rdi]
    · show st1.data.regs.get64 .rsi = _
      reg_auto [hQ.rsi]
    · show st1.data.regs.get64 .r8 = _
      reg_auto [hQ.r8]
    · show st1.data.regs.get64 .r9 = _
      reg_auto [hQ.r9]
  · -- the lane's end
    have hz1 : 64 + 64 * z = 4096 := cnt_eq64 hc1.1 hr9 (by omega) (by decide)
    refine .done _ (.inr ⟨hpc1, hrb, ?_, ?_, hl, ?_, ?_, ?_, hsat, hdd, UAt.lane (by
      rw [show 64 = z + 1 by omega]
      exact hu)⟩)
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hQ.r12]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hQ.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hQ.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hQ.rcx]

/-- **The turns of lane `l`** (424 to 438). -/
theorem pz {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l z : Nat} (st : MachineState) (hQ : P424 k m g sP uP oP r l z st) :
    Eventually (step1 Host.exe) (P438 k m g sP uP oP r l) st :=
  Sym.loop (Q := P438 k m g sP uP oP r l) (fun n st => ∃ z, P424 k m g sP uP oP r l z st ∧ n = 64 - z)
    (fun _ st ⟨z, hQ, hn⟩ => Eventually.mono (p424 hp hpre st hQ) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (z + 1), by have := h'.z64; have := hQ.z64; omega, z + 1, h', rfl⟩) .inl)
    ⟨z, hQ, rfl⟩

/-- **The lane's end** (438): the next lane, or χ's head (446). -/
theorem p438 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hQ : P438 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe)
      (fun st' => P406 k m g sP uP oP r (l + 1) st' ∨ Q446 k m g sP uP oP r 0 st') st := by
  have hP := hpre.toPre
  have htf := hQ.rb.rf.tf
  have hcf := htf.cf
  have hl := hQ.l25
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have hdx : (Sym.reg .rdx).eval E = BitVec.ofNat 64 (l + 1) := hQ.rdx
  have l40 : E.load 0 40 8 = uP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  walk_leaves hp wPe hwf hQ.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next lane
    ok_split wPe_0 with ax cx sp k1 mm rg
    have hl1 : l + 1 ≠ 25 := val_ne hc1.1 hdx
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hQ.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    refine .done _ (.inl ⟨hpc1, RB.next hQ.rb hrf1 (by rw [hd]) (by rw [hd]) h14 (hd ▸ hQ.rb.out), ?_, ?_,
      by omega, ?_, ?_, ?_, hd ▸ hQ.sat, hd ▸ hQ.dd, hd ▸ hQ.u⟩)
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hQ.r12]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hQ.r15]
    · show st1.data.regs.get64 .rdx = _
      reg_auto [hQ.rdx]
    · show st1.data.regs.get64 .rax = _
      reg_auto [hQ.rax]
    · show st1.data.regs.get64 .rcx = _
      reg_auto [hQ.rcx]
  · -- χ's head
    ok_split wPe_1 with bx bp r15 sp k1 mm rg
    have hl1 : l + 1 = 25 := val_eq hc1.1 hdx (by omega) (by decide)
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hrf1 : RF m g sP uP oP st1.data := RF.of_eq hQ.rb.rf hd hm1.df (by reg_auto [htf.rsp])
    have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 := by reg_auto []
    refine .done _ (.inr ⟨hpc1, RB.next hQ.rb hrf1 (by rw [hd]) (by rw [hd]) h14 (hd ▸ hQ.rb.out), by decide, ?_,
      ?_, ?_, ?_, ?_⟩)
    · rw [show reg st1.data .r15 = _ from reg_of hm1 r15]
      rfl
    · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
      show st1.data.regs.get64 .rbx = _
      reg_auto [l40]
    · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
      show st1.data.regs.get64 .rbp = _
      reg_auto [hQ.r12]
    · have h := hQ.u
      rw [hl1] at h
      rw [hd]
      exact UAt.done h
    · intro k _ hc
      rcases hc with h | ⟨-, h⟩
      · exact absurd h (Nat.not_lt_zero _)
      · exact absurd h (Nat.not_lt_zero _)

/-- **ρ and π** (406 to 446). -/
theorem px {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r l : Nat} (st : MachineState) (hQ : P406 k m g sP uP oP r l st) :
    Eventually (step1 Host.exe) (Q446 k m g sP uP oP r 0) st :=
  Sym.loop (Q := Q446 k m g sP uP oP r 0) (fun n st => ∃ l, P406 k m g sP uP oP r l st ∧ n = 25 - l)
    (fun _ st ⟨l, hQ, hn⟩ => Eventually.bind (p406 hp hpre st hQ) fun s1 h1 =>
      Eventually.bind (pz hp hpre s1 h1) fun s2 h2 =>
      Eventually.mono (p438 hp hpre s2 h2) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; have := hQ.l25; omega, l + 1, h', rfl⟩) .inl)
    ⟨l, hQ, rfl⟩

end

end X86.Pilot.NC7Round5
