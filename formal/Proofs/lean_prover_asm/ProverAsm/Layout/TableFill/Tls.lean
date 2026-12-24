module

public import ProverAsm.Layout.TableFill.Win
public import Elf.X64.Sym.Cfg.Rt
public import ProverX64V3Clmul.Runtime.Common

/-!
# `__tls_get_addr`'s call

After the windows' checks, each fill writes `filled`, copies the padding row and writes the job's environment in its
frame, then calls `__tls_get_addr` (through its procedure linkage table entry) with `IN_TASK`'s `tls_index`, whose
module offset is `0`: it returns the thread's block of thread-local storage (`Call.tb`). `tls_call`: from a cut with
the head's regions (`rsH`), a walk's leaf at the call reaches the cut after it, under `__tls_get_addr`'s contract. The
cut's regions but the frame are bytes off the stack (`rsH_off`), so the callee writes none of them.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64 (InRange.exists inRange_add)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

@[expose] public section

/-- **A fill's numbers agree with its table's**: the column count, the padding row's length, the rows' count's
offset in the trace. -/
structure OffsOk (O : Offs) (c : Call) : Prop where
  n : O.nCols = c.n
  pos : 0 < O.nCols
  pad : c.kind.padding.size = O.nCols
  rows : O.rowsLen = traceRowsOff c.kind + 24

/-- A cut with the head's regions, aliases and labels. -/
structure HeadShape (O : Offs) (A : Cut2) : Prop where
  rs : A.rs = rsH O
  al : A.aliases = aliasH O
  lab : A.labels = labsR
  dirty : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)

/-- **After `__tls_get_addr`'s return** (`Sr` bytes of stack for it): memory at the call `MemAt`, the runtime's
return from there, the live blocks the entry's, the direction flag clear, ghost `res` the thread's block. -/
def AfterTls [Kraken.Labels] (c : Call) (Sr res : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ d1 σ', MemAt c d1 ∧ RtPost c.rt Sr c.σ σ' (fun _ => False) d1 d ∧ σ'.live = c.σ.live ∧ d.df = false ∧
    g res = c.tb

section
variable [Host] {k : Nat} {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **A cut's regions but the frame are off the stack**, at a cut with the head's regions: the entry's, the trace's
rows' count's word, the padding row, `filled`. -/
theorem rsH_off (hO : OffsOk O c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hsh : HeadShape O A)
    (d : MachineData) {r : Nat} (hr : 1 ≤ r) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g d).regions[r]? = some (b, n)) : ∀ i < n, Off c (b + BitVec.ofNat 64 i) := by
  have hbase : (A.envAt k g d).base r = b := Env.base_eq hb
  have hb' : (A.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hsh.rs] at hb'
  have lab : ∀ j < 5, (A.envAt k g st.data).base (3 + j) = addrOf (labs[j]!).1 := fun j hj => by
    refine hA.m.labels _ _ ?_
    show A.labels.lookup _ = _
    rw [hsh.lab]
    interval_cases j <;> rfl
  have same : ∀ r, (A.envAt k g d).base r = (A.envAt k g st.data).base r := fun r => rfl
  have hst := static_off he hO.n hO.pos
  obtain ⟨ta, hta, -⟩ := he.ctxAt.2.1
  obtain ⟨pp, ⟨-, -, hpp, -⟩, -⟩ := he.ctxAt.1
  match r, hb' with
  | 1, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [show g 4 = reg c.m0 .rsi from hA.fixed.regs .rsi]
    exact (hst (reg c.m0 .rsi, 96) (by simp)).2
  | 2, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [show g 3 = reg c.m0 .rdx from hA.fixed.regs .rdx]
    exact (hst (reg c.m0 .rdx, 16 * O.nCols) (by simp)).2
  | 3, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, same, show 3 = 3 + 0 from rfl, lab 0 (by decide)]
    exact (hst (addrOf topologyLabel, 20) (by simp)).2
  | 4, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, same, show 4 = 3 + 1 from rfl, lab 1 (by decide)]
    exact (hst (addrOf poolLabel, 12) (by simp)).2
  | 5, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, same, show 5 = 3 + 2 from rfl, lab 2 (by decide)]
    exact (hst (addrOf globalPanicCountLabel, 8) (by simp)).2
  | 6, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, same, show 6 = 3 + 3 from rfl, lab 3 (by decide)]
    exact (hst (gotAddr "syscall", 8) (by simp)).2
  | 7, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, same, show 7 = 3 + 4 from rfl, lab 4 (by decide)]
    exact (hst (gotAddr "memcpy", 8) (by simp)).2
  | 8, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    have hal := hA.m.aliases (.load 1 24 8) 8 _ (by rw [show A.S.aliases = A.aliases from rfl, hsh.al]; rfl)
    change (A.envAt k g st.data).load 1 24 8 = _ at hal
    rw [ctx_word he hS hA hsh.rs hsh.al hsh.dirty (by decide) hta, ← same 8, hbase, BitVec.ofNat_toNat,
      BitVec.setWidth_eq] at hal
    have e : b = ta + BitVec.ofNat 64 O.rowsLen := by
      rw [hal, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.add_assoc, BitVec.add_left_neg, BitVec.add_zero]
    intro i hi
    have hro := he.rowsReads ta hta i hi
    rw [← hO.rows] at hro
    rw [e, addr_add]
    exact off_reads he hro
  | 9, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    have hal := hA.m.aliases (.load 1 8 8) 9 0 (by rw [show A.S.aliases = A.aliases from rfl, hsh.al]; rfl)
    change (A.envAt k g st.data).load 1 8 8 = _ at hal
    rw [ctx_word he hS hA hsh.rs hsh.al hsh.dirty (by decide) hpp, ← same 9, hbase, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    intro i hi
    rw [← hal]
    exact off_reads he (he.padReads pp hpp i (by rw [hO.pad]; exact hi))
  | 10, hb' =>
    simp only [rsH, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    rw [← hbase, base10 hA hsh.rs hsh.al]
    exact fun i hi => off_ws he (r := (off c.ctx 96, 8)) (by simp [Call.ws]) hi
  | r + 11, hb' => simp [rsH] at hb'

/-- **`__tls_get_addr`'s call**: from a cut `A` with the head's regions, memory since the entry `MemAt`, a walk's
leaf at the call of `__tls_get_addr@PLT` (RDI `IN_TASK`'s `tls_index`, RSP the frame's base) whose writes are in the
frame and `filled` reaches the cut `B` after it, under `__tls_get_addr`'s contract: RAX (ghost `res`) the thread's
block. The facts `P'` from the call's return. -/
theorem tls_call (hO : OffsOk O c) {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st)
    (hsh : HeadShape O A) (hBsh : HeadShape O B) (hBb : B.bounds = []) (hmem : MemAt c st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "__tls_get_addr@PLT" B.i))
    (hrdi : S.reg .rdi = some (.label inTaskTlsIndexLabel)) (hrsp : S.reg .rsp = some (.ptr 0 0))
    {σ : List (Nat × Sym)} {res : Nat} (hσ : ∀ q ∈ σ, 26 ≤ q.1) (hres : 26 ≤ res)
    {lim : List (Nat × Nat × Nat)} (hlim : ∀ q ∈ lim, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hok : callOk2 σ [(.rax, res)] [] A B 11 S lim [] [] = true)
    (hcov : (A.dirty ++ lim).all (covered σ [res] A B) = true)
    (hP : ∀ (st2 : MachineState) (σ' : RtState), RtPost c.rt Sr c.σ σ' (fun _ => False) st1.data st2.data →
      σ'.live = c.σ.live → st2.data.df = false → MemAt c st1.data →
      gC σ [(.rax, res)] [] (A.envAt k g st.data) st2.data res = c.tb →
      P' (gC σ [(.rax, res)] [] (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P'
      (gC σ [(.rax, res)] [] (A.envAt k g st.data) st2.data) st2) st1 := by
  let env := A.envAt k g st.data
  have hfb := fb_toNat he hS (O := O)
  have h0 := he.rtPre.1.1
  have hk1 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hww : writesWithin S lim = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hso := hm.sameOutside_within hA.wf hww
  have hmem1 : MemAt c st1.data := by
    refine ⟨hm.df.trans hmem.1, hk1, fun p h1 h2 => (hso p fun h => ?_).trans (hmem.2.2 p h1 h2)⟩
    rcases lim_ws he hS hA hsh.rs hsh.al hlim h with h | h
    · exact h1 h
    · exact h2 h
  have hb0 : env.base 0 = fb O c := by
    rw [rsH_base hsh.rs g st.data (r := 0) (j := 17) (n := O.fsz + 8) rfl]
    exact eq_sub_of_add_eq hA.fixed.base
  have hrsp1 : rspOf st1.data = fb O c := by
    rw [rspOf, show st1.data.regs.get64 .rsp = _ from hm.regs _ _ hrsp]
    show env.base 0 + BitVec.ofInt 64 (0 : Int) = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs _ _ hrdi
  have hpre := rtPre_callee he hS hSr hrsp1 hk1 hmem1.2.2
  have hmem : (addrOf inTaskTlsIndexLabel, 16) ∈ c.ws ++ vtR ++ tlR := by
    simp [tlR, ProverAsm.Statement.tlsIndexRegions]
  have h8 : wordOf st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 = 0 := by
    refine (he.tlsWord.of_agree fun i hi => ?_).2
    rw [show addrOf inTaskTlsIndexLabel + 8#64 + BitVec.ofNat 64 i =
      addrOf inTaskTlsIndexLabel + BitVec.ofNat 64 (8 + i) from addr_add _ 8 i]
    exact hmem1.2.2 _ (tls_off he (by omega)).1 (tls_off he (by omega)).2
  -- the callee's footprint
  have hscr : ∀ a, scratch st1.data Sr a → Out O c a := fun a h => by
    refine .inr ?_
    unfold scratch at h
    rw [hrsp1] at h
    have e1 : (fb O c - BitVec.ofNat 64 Sr).toNat = (rspOf c.m0).toNat - O.fsz - Sr := by
      rw [rsp_sub (by omega), hfb]
    exact ProverAsm.Commit.X64.inRange_sub h (by rw [e1, rsp_sub h0]; omega) (by rw [e1, rsp_sub h0]; omega)
  have happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      ∀ i < n, ¬(c.σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data Sr (b + BitVec.ofNat 64 i)) := by
    intro r b n hr i hi h
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · have hb : env.base 0 = b := Env.base_eq hr
      have hrr : (A.regions g)[0]? = some (b, n) := hr
      rw [Cut.regions_get, hsh.rs] at hrr
      simp only [rsH, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrr
      obtain ⟨-, rfl⟩ := hrr
      rw [hb0] at hb
      subst hb
      have hin : InRange (fb O c) (O.fsz + 8) (fb O c + BitVec.ofNat 64 i) := inRange_add _ hi
      rcases h with h | h
      · exact he.rtPre.2.2.2.1 _ (frame_ret he hS hin) h
      · unfold scratch at h
        rw [hrsp1, inRange_iff (by rw [rsp_sub (by omega), hfb]; omega), rsp_sub (by omega),
          toNat_add_ofNat _ _ (by have := frame_nw he hS (O := O); unfold NoWrap at this; omega)] at h
        omega
    · have hoff := rsH_off he hS hO hA hsh st.data hr1 hr i hi
      rcases h with h | h
      · exact hoff.1 h
      · exact hoff.2 (scratchRet_callee he hS hSr hrsp1 (by
          unfold scratch at h; unfold scratchRet; exact ProverAsm.Commit.X64.inRange_sub h (le_refl _) (by omega)))
  have hg : ∀ (d2 : MachineData) j, j < 26 → gC σ [(.rax, res)] [] env d2 j = g j := fun d2 j hj => by
    rw [gC_gok σ [(.rax, res)] [] env d2 j (by simp [exOf]; omega), sv, lookup_none fun q hq e => by
      have := hσ q hq; omega]
    rfl
  refine At2.call (B := B) (σ := σ) (res := [(.rax, res)]) (resM := []) (p := 11) (lim := lim) (clim := [])
    (cp := []) (Rc := fun q => c.σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := P') hA hm hpc
    (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt c.σ)
    ⟨hpre, by rw [hrdi1]; exact fun i hi => hk1 _ (he.tlsMapped i hi), by rw [hrdi1]; exact (he.reg hmem (Nat.succ_pos _)).1.1,
      hmem1.1⟩ rfl hok fun st2 hq => ?_
  obtain ⟨⟨σ', hpost, hlive, hrax⟩, hdf2⟩ := hq
  rw [hrdi1, h8] at hrax
  have hgres : gC σ [(.rax, res)] [] env st2.data res = c.tb := by
    have e : gC σ [(.rax, res)] [] env st2.data res = st2.data.regs.get64 .rax := by simp [gC]
    rw [e, show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax.1]
    exact BitVec.add_zero _
  have heff := CallEff.of_rtpost_in (E := env) (Out := Out O c) (B := B) (g' := gC σ [(.rax, res)] [] env st2.data) (p := 11) (clim := []) hpost hk1
    (fun a h => .inl (.inl h)) (fun a h => .inl (hscr a h)) (fun _ h => h.elim)
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)) happ
  let envB := B.envAt k (gC σ [(.rax, res)] [] env st2.data) st2.data
  have hbB : ∀ r j n, (rsH O)[r]? = some (j, n) → j < 26 → envB.base r = env.base r := fun r j n h hj =>
    (rsH_base hBsh.rs _ st2.data h).trans ((hg st2.data j hj).trans (rsH_base hsh.rs g st.data h).symm)
  have hb1 : env.base 1 = c.ctx := by
    rw [rsH_base hsh.rs g st.data (r := 1) (j := 4) (n := 96) rfl]
    exact hA.fixed.regs .rsi
  refine ⟨heff, ?_, fresh2_none (by rw [hBsh.rs]; rfl), ?_, ?_, ?_, hP st2 σ' hpost hlive hdf2 hmem1 hgres⟩
  · exact fun q hq => absurd hq List.not_mem_nil
  · rw [hBsh.al]
    refine alias_carry (hbB 1 4 96 rfl (by decide)) (hbB 8 23 8 rfl (by decide)) (hbB 9 24 _ rfl (by decide))
      (hbB 10 25 8 rfl (by decide)) (fun o ho => load_congr (hbB 1 4 96 rfl (by decide)) fun i hi => ?_)
      (aliasH_of_match hA.m (by rw [show A.S.aliases = A.aliases from rfl, hsh.al]))
    show st2.data.dmem.get? _ = st.data.dmem.get? _
    rw [hb1]
    have hrd := he.ctxReads (o + i) (by omega)
    have hmp : (c.m0.dmem.get? (off c.ctx (o + i))).isSome := ctx_mapped he.ctxAt _ (by omega)
    have hoff := off_reads he hrd
    refine (heff.frame _ fun h => ?_).trans (hso _ fun h => ?_)
    · rcases h with h | h | h
      · obtain ⟨q, hq, -⟩ := h; cases hq
      · rcases h with h | h | h
        · exact hoff.1 h
        · exact hoff.2 (scratchRet_callee he hS hSr hrsp1 (by
            unfold scratch at h; unfold scratchRet; exact ProverAsm.Commit.X64.inRange_sub h (le_refl _) (by omega)))
        · have := hk1 _ hmp
          rw [Option.isNone_iff_eq_none.mp h] at this
          cases this
      · obtain ⟨r, b, n, hr, hb, h1, h2⟩ := h
        rw [Cut.regions_get, hBsh.rs, List.getElem?_eq_none (by simp [rsH]; omega)] at hb
        cases hb
    · rcases lim_ws he hS hA hsh.rs hsh.al hlim h with h | h
      · exact hoff.2 h
      · exact (he.readsOff _ hrd).2.2.1 h
  · exact fun q hq => by rw [hBb] at hq; cases hq
  · intro a ha
    refine .inl ?_
    rcases ha with ha | ha
    · exact covered_all (gC_gok σ [(.rax, res)] [] env st2.data) hcov (by rwa [List.append_nil] at ha)
    · exact ha.elim

end

end

end ProverAsm.Layout.TableFill
