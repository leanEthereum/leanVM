module

public import ProverAsm.Whir.X64.RecDrain.Entry
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Whir.X64.FoldRows.Body
public import Elf.X64.Sym.WalkCmd
import Elf.X64.Sym.Cfg.RtPost
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.X64.RecDrain.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

/-!
# The trampoline: `__tls_get_addr`

`__tls_get_addr` (through its PLT entry) for `WORKER_ID`'s module (`pre_step`, by `At2.call` and
`TlsGetAddrSpec`): its result plus `WORKER_ID`'s `@DTPOFF` is `cell`, `WORKER_ID` of the running
thread. The runtime's state after it (`σ1`) keeps the live blocks.
-/

namespace ProverAsm.Whir.X64.RecDrain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1

set_option Elab.async false

@[expose] public section

sym_walk wPre := run code (jumpTable code) cuts pre.i pre.S

/-- After `__tls_get_addr`: the runtime at some `σ1` with the entry's live blocks. -/
def PC [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : Prm) (c : Claim) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ (∃ σ1, RtH rt σ0 m0 σ1 d ∧ σ1.live = σ0.live) ∧ Bases P c g

/-- `WORKER_ID`'s `@DTPOFF`. -/
abbrev dtpA [Kraken.Labels] : BitVec 64 := (Kraken.label! dtpoffLabel).toBitVec

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {P : Prm} {c : Claim} {σ0 : RtState}
  {m0 : MachineData}

/-! ## A callee's stack -/

/-- A callee's stack, entered 112 bytes below the entry's RSP with `Sr` bytes, is the function's
and below the frame. -/
theorem callee_stack (hpre : Pre rt S P c σ0 m0) (hSr : Sr + 112 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 112) {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 104 := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 112) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 112 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 112 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h112]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out (hpre : Pre rt S P c σ0 m0) (hSr : Sr + 112 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 112) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ a.toNat < (rspOf m0).toNat - 112 ∧ scratchRet m0 S a ∧ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 112) (by omega)
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (rspOf m0 - BitVec.ofNat 64 112 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 112 - Sr :=
    by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h112]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr ?_, by omega, ?_, ?_⟩
  · rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega
  · unfold scratch
    rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
    omega

/-- **A callee's runtime precondition**, entered 112 bytes below the entry's RSP. -/
theorem callee_rtPre (hpre : Pre rt S P c σ0 m0) (hSr : Sr + 112 ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 112) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 112) (by omega)
  refine ⟨⟨by rw [hd, h112]; omega, by rw [hd, h112]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun a ha ho => ?_, hrt.got, fun l hl i hi ha =>
      got_apart hpre (.inr (callee_stack hpre hSr hd ha).1) hl hi rfl⟩
  · have hsr : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 - Sr + i)) := by
      unfold scratchRet
      rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
        toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
      omega
    have := hk.getRt (stack_ok hpre hsr).2 (hpre.2.2.2.1.2.2 (S - 112 - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 112 - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h112]; omega), ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), h112]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack hpre hSr hd ha
    obtain ⟨hm, hn⟩ := stack_ok hpre hs
    rcases hrt.2.2 a ho with h | h
    · exact hn h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-! ## The call -/

/-- `__tls_get_addr`'s contract at its procedure linkage table entry (`b-skipct`'s
`TlsGetAddrSpec.plt`), its GOT slot holding it. -/
theorem TlsGetAddrSpec.plt {Sr : Nat} {tb : BitVec 64} (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (σ : RtState) :
    Spec (Kraken.label! "__tls_get_addr@PLT")
      (fun m ↦ (RtPre rt Sr σ m ∧ Mapped m.dmem (reg m .rdi) 16 ∧ NoWrap (reg m .rdi) 16 ∧
        m.df = false) ∧
        WordAt m.dmem (gotAddr "__tls_get_addr") 8 (Kraken.label! "__tls_get_addr").toBitVec.toNat)
      (fun m m' ↦ (∃ σ', RtPost rt Sr σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live ∧
        reg m' .rax = tb + BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + 8#64) 8) ∧ HoleKept m m') ∧
        m'.df = false) := fun m hm ↦
  (hplt m hm.2).bind fun _ e ↦ e ▸ htls σ m hm.1

open ProverAsm.Whir.X64.FoldRows (shl64 mul64 add64 and15_toNat) in
/-- **`__tls_get_addr`**: `WORKER_ID` at its result plus `@DTPOFF`, the worker's slot. -/
theorem pre_step (hp : Placed code k)
    (hplt : PltJmp "__tls_get_addr") {tb : BitVec 64}
    (htls : TlsGetAddrSpec rt Sr tb) (hcell : P.cell = tb + dtpA) (hSr : Sr + 112 ≤ S)
    (hpre : Pre rt S P c σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S m0) noH pre (PP rt σ0 m0 P c) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 112 (Out σ0 S m0) noH post (PC rt σ0 m0 P c) g' st' (rtRel σ0.own)) st := by
  have hS : 112 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hdf, hrt, hb⟩ := hA.p
  have hc : Std0 pre = true := by decide +kernel
  have h17 := base17 hA
  have h5 : g 5 = P.data := (hA.fixed.regs .rdi).trans hpre.1
  have h18 := base18 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPre ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E0 := pre.envAt k g st.data with hE0
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have h112 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := 112) (by omega)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 112 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region_get hpre hA hc hb (d := st.data) (i := 0) (by decide))]
    simp
  have hrdi : reg st1.data .rdi = tlsA := hm.regs .rdi (.label tlsIdxLabel) rfl
  have hrt1 : RtH rt σ0 m0 σ0 st1.data :=
    rtAt_lim hpre hS hA hc hb hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide) hrt
  have hPc := callee_rtPre hpre hSr hrsp hk0 hrt1.1
  obtain ⟨htM, htNW, htW⟩ := inv_tls hpre.2.2.2.2.2.2.1
  -- the bytes the function reads, as at the entry before the call
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hkm1 : ∀ a, Mine σ0 S m0 a → st1.data.dmem.get? a = m0.dmem.get? a := fun a ha => by
    rw [hso1 a fun h => ?_]
    · exact mine_kept_f hpre hS hA hc hb (by decide +kernel) ha
    · rcases onFS_cases hpre hS hA hc hb (lim := [(0, 0, 8)]) (by decide +kernel) h with ⟨h1, h2⟩ | ⟨j, hj, he⟩
      · exact ha.2.2 (frame_stack hpre hS h1 h2)
      · obtain ⟨q, hq, b, sz, hbq, hq1, hq2⟩ := h
        simp only [List.mem_singleton] at hq
        subst hq
        rw [region_get hpre hA hc hb (by decide)] at hbq
        simp only [regs0, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        dsimp only at hq1 hq2
        rw [h112] at hq1 hq2
        exact ha.2.2 (frame_stack hpre hS (by omega) (by omega))
  have htls0 : wordOf st1.data.dmem (tlsA + 8#64) 8 = 0 := by
    refine (WordAt.of_agree htW fun j hj => hkm1 _ ?_).2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine mine_of hpre (.inr (.inl (inRange_self (by decide) (by omega)))) (htM _ (by omega))
  have htM1 : Mapped st1.data.dmem tlsA 16 := fun i hi => by
    have hmn := mine_of hpre (a := tlsA + BitVec.ofNat 64 i)
      (.inr (.inl (inRange_self (by decide) hi))) (htM i hi)
    rw [hkm1 _ hmn]; exact htM i hi
  -- `__tls_get_addr`'s GOT slot, as at the entry
  have hgot := tls_got hpre
  have hgw : WordAt st1.data.dmem (gotAddr "__tls_get_addr") 8
      (Kraken.label! "__tls_get_addr").toBitVec.toNat :=
    WordAt.of_agree hgot.1 fun j hj => hkm1 _
      ⟨hgot.1.1 j hj, (hgot.2 j hj).1, (hgot.2 j hj).2⟩
  refine Eventually.mono (At2.call hA hm hpc (TlsGetAddrSpec.plt htls hplt σ0)
      ⟨⟨hPc, by rw [hrdi]; exact htM1, by rw [hrdi]; exact htNW, (df_leaf hm).trans hdf⟩,
        hgw⟩ rfl
      (σ := []) (res := [(.rax, 27)]) (resM := []) (p := 10) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hpost, hlive, hrax, hh⟩, hdf2⟩
  set g' := gC [] [(.rax, 27)] [] E0 st2.data with hg'
  have hg : ∀ j, j ≠ 27 → g' j = g j := fun j hj => by
    show gC [] [(.rax, 27)] [] E0 st2.data j = _
    unfold gC
    simp only [List.find?, show ((27 : Nat) == j) = false from by simpa using Ne.symm hj]
    rfl
  have hb' : Bases P c g' := by
    obtain ⟨b20, b21, b22, b23, b24, b25, b26⟩ := hb
    exact ⟨(hg 20 (by decide)).trans b20, (hg 21 (by decide)).trans b21, (hg 22 (by decide)).trans b22,
      (hg 23 (by decide)).trans b23, (hg 24 (by decide)).trans b24, (hg 25 (by decide)).trans b25,
      (hg 26 (by decide)).trans b26⟩
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 112 := (hg 17 (by decide)).trans h17
  have e5 : g' 5 = P.data := (hg 5 (by decide)).trans h5
  have e18 : g' 18 = tabA := (hg 18 (by decide)).trans h18
  have e27 : g' 27 = tb := by
    show reg st2.data .rax = tb
    rw [hrax, hrdi, htls0]; simp
  have hkr2 : KeptR σ0 S m0 P c st2.data.dmem := fun a ha _ => by
    rw [hpost.frame a fun h => ?_, hkm1 a ha]
    rcases h with h | h | h | h
    · exact ha.2.1 h
    · exact ha.2.2 (callee_out hpre hSr hrsp h).2.2.1
    · exact h
    · have := hk0.getRt ha.2.1 ha.1; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
  have hbase : ∀ {i : Nat} {b : BitVec 64} {n : Nat}, i < 10 → (regs0 m0 P c)[i]? = some (b, n) →
      (post.envAt k g' st2.data).base i = b := fun {i b n} hi h =>
    Env.base_eq (n := n) (show (post.regions g')[i]? = _ by
      rw [regions_eq (by decide +kernel) e17 e5 e18 hb' hi, h])
  obtain ⟨-, -, hv0, hv8, -⟩ := hpre.2.2.2.2.2.2.1
  obtain ⟨hnwB, -⟩ := inv_slots hpre.2.2.2.2.2.2.1
  have hwk := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨CallEff.of_rt hpost hk0 (fun a h => .inl h) (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hpre hSr hrsp h).1) (fun a h => h.elim)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => ?_), (fun q hq => ?_),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 27)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => h.elim), ?_⟩
  · -- the callee's footprint misses the regions
    have hr10 : r < 10 := by
      have := regions_lt (B := pre.toCut) hr; simpa [pre, rs0] using this
    rw [region_get hpre hA hc hb hr10] at hr
    rcases regs0_cases hpre hr10 hr with ⟨-, rfl, rfl⟩ | ⟨-, -, hmine⟩
    · have hfr : (rspOf m0 - BitVec.ofNat 64 112 + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 112 + i := by rw [toNat_add_ofNat _ _ (by omega), h112]
      rcases h with h | h | h
      · exact (frame_ok hpre hS (by rw [hfr]; omega) (by rw [hfr]; omega)).2.1 h
      · have := (callee_out hpre hSr hrsp h).2.1; rw [hfr] at this; omega
      · exact h
    · rcases h with h | h | h
      · exact (hmine i hi).2.1 h
      · exact (hmine i hi).2.2 (callee_out hpre hSr hrsp h).2.2.1
      · exact h
  · -- the aliases
    simp only [post, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | rfl | rfl
    · exact alEnv_ok hpre hS (by decide +kernel) e17 e5 e18 hb' hkr2 q hq
    · show BinOp.apply .add .W64 (g' 27) dtpA = _ + BitVec.ofInt 64 0
      rw [add64, e27, hbase (i := 8) (by decide) rfl, ← hcell]; simp
    · show BinOp.apply .add .W64 ((post.envAt k g' st2.data).load 3 0 8)
          (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 ((post.envAt k g' st2.data).load 8 0 8)
            ((post.envAt k g' st2.data).load 3 8 8)) (BitVec.ofNat 64 7)) = _ + BitVec.ofInt 64 0
      rw [region_word hpre hS (by decide +kernel) e17 e5 e18 hb' hkr2 (i := 3) (off := 0) (by decide)
          (by decide) rfl (by decide) (by simpa using hv0),
        region_word hpre hS (by decide +kernel) e17 e5 e18 hb' hkr2 (i := 8) (off := 0) (by decide)
          (by decide) rfl (by decide) (by simpa using hpre.2.2.2.2.2.1),
        region_word hpre hS (by decide +kernel) e17 e5 e18 hb' hkr2 (i := 3) (off := 8) (by decide)
          (by decide) rfl (by decide) hv8,
        hbase (i := 9) (by decide) rfl, add64, mul64, shl64 _ (by decide)]
      unfold NoWrap slotBytes at hnwB
      unfold Prm.slot slotAddr slotBytes
      apply BitVec.eq_of_toNat_eq
      have hw : c.worker < 2 ^ 57 := by omega
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      omega
  · -- the table's alignment
    simp only [post, List.mem_singleton] at hq
    subst hq
    show (BinOp.apply .and .W64 ((post.envAt k g' st2.data).base 2 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, hbase (i := 2) (by decide) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero, (inv_tab hpre.2.2.2.2.2.2.1).2.1]
    decide
  · refine ⟨hdf2, ⟨σ1, ⟨⟨hpost.inv, ⟨hpost.apart, hrt1.1.call hpost⟩, fun a h => ?_⟩,
      hrt1.2.trans hh⟩, hlive⟩, hb'⟩
    rcases hpost.owns a h with h | h | h
    · exact .inl h
    · exact hk0.isNoneRt h
    · exact h.elim

end

end

end ProverAsm.Whir.X64.RecDrain
