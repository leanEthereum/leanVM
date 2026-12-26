module

public import ProverX64V3Clmul.Shim.OkPath
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the proof's bytes copied

`fits_final`: at `.LBB32_28`, `memcpy(buffer, proof, length)` (`MemcpySpec`), its footprint the
callees' stack and the buffer; then (`copied_final`) the proof's buffer given back and the first
drop loop, the status `0` and the buffer the proof's bytes.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- A stack of `S` bytes below RSP is one of none. -/
theorem StackOk.zero {m : MachineData} {S : Nat} (h : StackOk m S) : StackOk m 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.zero_le _, h2, fun i hi ↦ ?_⟩
  have := h3 (S + i) (by omega)
  rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S + i) =
    rspOf m - BitVec.ofNat 64 0 + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
      rw [toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega),
        BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)] at this

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The first six regions of a cut miss the buffer**: the frame, the input, the output, the GOT
slots, the jump table. -/
theorem base_not_buf (he : EntryHyp c x R) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g st (rtRel c.σ₀.own)) {r : Nat} (hr : r < 6) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt c.k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ InRange c.buf c.cap (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, -, -, -, -, -, hib, -, hob, hjb⟩, -, hnwi, hnwo, hnwj, hnwb⟩ := objs_apart he
  have hrr : A.rs[r]? = baseRs[r]? := by rw [← hrs, List.getElem?_take_of_lt hr]
  have hreg : (A.envAt c.k g st.data).regions[r]? = (baseRs[r]?).map fun p ↦ (g p.1, p.2) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hrr]
  have hlb : ∀ l j, labsIdx.lookup l = some j →
      (A.envAt c.k g st.data).base j = (Kraken.label! l).toBitVec := fun l j h ↦
    hA.m.labels l j (by show A.labels.lookup l = some j; rw [hlab]; exact h)
  rw [hreg] at hb
  have hbase : (A.envAt c.k g st.data).base r = b := by
    show (((A.envAt c.k g st.data).regions[r]?).map (·.1)).getD 0 = b
    rw [hreg, hb]
    rfl
  match r, hr, hb, hbase with
  | 0, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.base_eq]
    intro h
    have := he.rsp
    have hbt := Ctx.base_toNat he
    have hfs : frameSize = 912 := rfl
    exact (buf_apart he h).1 (inRange_of (by unfold NoWrap; omega) hi)
  | 1, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rdi]
    exact not_inRange_of_apart hib hnwi hnwb hi
  | 2, _, hb, _ =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [hA.fixed.regs .rsi]
    exact not_inRange_of_apart hob hnwo hnwb hi
  | 3, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb "free@GOTPCREL" 3 rfl]
    exact he.gotApart (c.buf, c.cap) (by simp [Ctx.objs]) "free" (by decide) i hi
  | 4, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb "memcpy@GOTPCREL" 4 rfl]
    exact he.gotApart (c.buf, c.cap) (by simp [Ctx.objs]) "memcpy" (by decide) i hi
  | 5, _, hb, hbase =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨-, rfl⟩ := hb
    rw [← hbase, hlb ".LJTI32_0" 5 rfl]
    exact not_inRange_of_apart hjb hnwj hnwb hi

/-- A byte of the callees' stack is calm. -/
theorem below_calm (he : EntryHyp c x R) {a : BitVec 64} (h : c.Below a) : c.Calm a :=
  ⟨below_not_fresh he h, fun _ hl _ hi he' ↦ (held_got he hl hi).2.2 (he' ▸ h)⟩

/-- A byte of the buffer is calm. -/
theorem buf_calm (he : EntryHyp c x R) {a : BitVec 64} (h : InRange c.buf c.cap a) : c.Calm a := by
  obtain ⟨j, hj, rfl⟩ := inRange_exists (he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])) h
  exact (steady_buf' he hj).calm

/-- **The proof's bytes copied**: at `fits`, `memcpy(buffer, proof, length)` to `afterMemcpy`, the
buffer then holding the proof's bytes. -/
theorem fits_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    (KC : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH afterMemcpy (QCopied C c x r dp rb) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH fits (QFits C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have he := H.he
  obtain ⟨bs, hres, hle, hp⟩ := hA.p
  obtain ⟨h3, hle1, -, hbytes, hrb⟩ := ok_res hp hres
  refine At2.walk H.hp hA wFits ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hA0 : fits.rs[0]? = some (17, frameSize + 8) := rfl
  obtain ⟨hrt1, hk1, hsame⟩ := leaf_rt he rfl hA hm (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl)
    hp.rt
  have hrt1' := hrt1
  obtain ⟨σ, hn1, ht1⟩ := hrt1
  have hrsp1 : rspOf s1.data = c.base := by
    rw [show c.base = c.base + BitVec.ofNat 64 0 by simp]
    exact leaf_ptr0 hA0 hA.fixed hm (by heavy_decide)
  have hrdi : reg s1.data .rdi = c.buf :=
    (hm.regs .rdi (.load 2 0 8) (by heavy_decide)).trans (out_buf he rfl rfl rfl hA)
  have hrsi : reg s1.data .rsi = BitVec.ofNat 64 (resF g 2) :=
    (hm.regs .rsi (.var 72) (by heavy_decide)).trans (by simp [resF, eval_var])
  have hrdx : (reg s1.data .rdx).toNat = bs.length := by
    rw [show reg s1.data .rdx = g 73 from hm.regs .rdx (.var 73) (by heavy_decide)]
    exact h3 ▸ rfl
  have hdf1 : s1.data.df = false := hm.df.trans hp.df
  have hcapLt := he_cap_lt he
  have hnwB : NoWrap c.buf c.cap := he.noWrap (c.buf, c.cap) (by simp [Ctx.objs])
  -- The proof's buffer: a live block when the proof is not empty.
  have hsrc : 0 < bs.length → (BitVec.ofNat 64 (resF g 2), 1 * resF g 1) ∈
      rb ++ (r.elems 0 ++ r.wb ++ r.bl) := fun hpos ↦ by
    rw [hrb]
    simp [vecBlock, show resF g 1 ≠ 0 by omega]
  have hbufMap : Mapped s1.data.dmem c.buf bs.length := fun i hi ↦ by
    have hc0 : c.cap ≠ 0 := by omega
    obtain ⟨-, -, -, -, hb⟩ := he.output
    exact hk1.getRt (he.notOwn (c.buf, c.cap) (by simp [Ctx.objs]) i (by omega)) ((hb hc0).2.2.1 i (by omega))
  have hpre : MemcpyPre s1.data ∧ StackOk s1.data c.S ∧ s1.data.df = false := by
    have hstk := (rtpre_of he hn1 hk1 hrsp1).1
    refine ⟨?_, hstk, hdf1⟩
    rw [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨StackOk.zero hstk, hbufMap, fun i hi ↦ ?_, by unfold NoWrap at hnwB ⊢; omega, ?_, ?_, ?_⟩
    · have hpos : 0 < bs.length := by omega
      obtain ⟨hl, -, -⟩ := ht1.2 _ (hsrc hpos)
      exact (hn1.2.1.2.2 _ hl).1 i (by simp; omega)
    · by_cases hpos : 0 < bs.length
      · obtain ⟨hl, -, -⟩ := ht1.2 _ (hsrc hpos)
        have := (hn1.2.1.2.2 _ hl).2.1
        unfold NoWrap at this ⊢
        simp only [Nat.one_mul] at this
        omega
      · unfold NoWrap
        have := (BitVec.ofNat 64 (resF g 2)).isLt
        omega
    · by_cases hpos : 0 < bs.length
      · obtain ⟨hl, hf, -⟩ := ht1.2 _ (hsrc hpos)
        have hnw := (hn1.2.1.2.2 _ hl).2.1
        refine LibcWitness.apart_of_disjoint (by unfold NoWrap at hnwB ⊢; omega)
          (hnw.shift (o := 0) (n' := bs.length) (by simp; omega) hpos |> fun h ↦ by simpa using h)
          hpos fun i hi j hj he' ↦ ?_
        have hi' : i < c.cap := by omega
        have hst := steady_buf' he hi'
        have hfr := hf j (by simp; omega)
        rw [← he'] at hfr
        exact hst.calm.1 hfr
      · unfold Apart
        omega
    · obtain ⟨⟨-, -, -, hsb, -⟩, hnwS, -⟩ := objs_apart he
      have := he.rsp
      have hs := stack_toNat he
      have hbt := Ctx.base_toNat he
      have hfs : frameSize = 912 := rfl
      unfold Apart at hsb ⊢
      unfold NoWrap at hnwS
      rw [hrsp1]
      omega
  have hgC : ∀ d, gC [] [] [] (fits.envAt c.k g s.data) d = g := fun _ ↦ rfl
  refine Eventually.bind (At2.call hA hm hpc H.hmemcpy hpre rfl (σ := []) (res := [])
    (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a ↦ c.Below a ∨ InRange c.buf c.cap a) (B := afterMemcpy) (P' := QCopied C c x r dp rb)
    (by heavy_decide) ?_) fun s2 h ↦ KC _ _ (by rwa [hgC] at h)
  intro s2 ⟨⟨⟨d, hpost, hso⟩, hkept⟩, hdf2⟩
  obtain ⟨-, hcopy, hsame2, hsaved⟩ := hpost
  rw [hrdi, hrsi, hrdx] at hcopy
  rw [hrdi, hrdx] at hsame2
  have hscr : ∀ a, scratch s1.data c.S a → c.Below a := fun a h ↦ by
    unfold scratch at h
    rwa [hrsp1] at h
  -- Memory changed only on the callees' stack and in the buffer.
  have hframe : ∀ a, ¬ (c.Below a ∨ InRange c.buf c.cap a) →
      s2.data.dmem.get? a = s1.data.dmem.get? a := fun a ha ↦ by
    rw [hso a fun h ↦ ha (.inl (hscr a h))]
    refine hsame2 a fun h ↦ ha (.inr ?_)
    rw [inRange_iff (by unfold NoWrap at hnwB; omega)] at h ⊢
    omega
  refine ⟨⟨fun a h ↦ hframe a fun h' ↦ h (.inr (.inl h')), fun a h ↦ ?_, fun r' b n hr' i hi h ↦ ?_,
      hkept.toRel, hsaved.1⟩, fun _ hc ↦ (List.not_mem_nil hc).elim, fresh2_none (by rfl),
    fun _ hq ↦ (List.not_mem_nil hq).elim, fun _ hq ↦ (List.not_mem_nil hq).elim,
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by heavy_decide)
      (h.elim id False.elim)), ?_⟩
  · rcases h with h | h
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
  · have hr6 : r' < 6 := regions_lt hr'
    rcases h with h | h
    · exact (held_base he rfl rfl hA hr6 hr' hi).2.2 h
    · exact base_not_buf he rfl rfl hA hr6 hr' hi h
  · rw [hgC]
    have hrt2 : Rt c (rb ++ (r.elems 0 ++ r.wb ++ r.bl)) dp s2.data.dmem :=
      hrt1'.frame hkept fun a hne ↦ by
        by_cases h : c.Below a ∨ InRange c.buf c.cap a
        · rcases h with h | h
          · exact below_calm he h
          · exact buf_calm he h
        · exact absurd (hframe a h) hne
    refine ⟨bs, hres, hle, hp.mono hrt2 hdf2 (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc
      hp.gw.lt, fun i hi ↦ ?_⟩
    have hi' : i < c.cap := by omega
    rw [hso _ fun h ↦ (steady_buf' he hi').2.2.1 (hscr _ h), hcopy i (by simpa [NativeRustcX64.bytesOf] using hi)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have hpos : 0 < bs.length := by omega
    obtain ⟨-, -, hd, -⟩ := ht1.2 _ (hsrc hpos)
    rw [hd i (by simp; omega), hbytes i hi]
    rfl

/-- **Past `memcpy`**: the proof's buffer given back (or none), the first drop loop, the status
`0`. -/
theorem copied_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterMemcpy (QCopied C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨bs, hres, hle, hp, hbuf⟩ := hA.p
  obtain ⟨h3, hle1, -, -, hrb⟩ := ok_res hp hres
  have hW := hp.W_ok hres
  simp only [show ¬ c.cap < bs.length by omega, ↓reduceIte] at hW
  have hgw : GW r (r.W C c x).length (r.W C c x).faultPc g := by rw [hW]; exact hp.gw
  have hst : (r.W C c x).status = 0 := by rw [hW]; rfl
  refine At2.walk H.hp hA wAfterMemcpy ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No buffer to give back.
    have h1 : resF g 1 = 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 1) rfl] at this
      simpa using this
    have hrt := hp.rt
    rw [hrb, h1] at hrt
    have h := to_entry H.he (L := L1) (st := false) rfl hA (by simpa [vecBlock] using hrt) hp.agree
      hp.df hm hpc (σ := []) (lim := []) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) (by rw [gOf_nil]; exact hgw) (by simpa using hst)
      (fun bs' h ↦ by rw [hW] at h; cases h; exact ⟨hle, hbuf⟩)
    rw [gOf_nil] at h
    exact entry1 H.he H.hr H.hp H.hfree H.hdrop h
  · -- The proof's buffer's `free`.
    have h1 : resF g 1 ≠ 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 1) rfl] at this
      simpa using this
    have hrt := hp.rt
    have hrb' : rb = [(BitVec.ofNat 64 (resF g 2), 1 * resF g 1)] := by
      rw [hrb]; simp [vecBlock, h1]
    rw [hrb'] at hrt
    refine (free_call H.he H.hfree (B := lEntry L1 false) (P' := PEntry C c x r false) rfl rfl hA hrt
      hp.df hm hpc rfl (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl) (by heavy_decide)
      List.mem_cons_self ?_ (sg := []) (by heavy_decide) (by heavy_decide)
      (fun r' bb n h6 hr' ↦ absurd (regions_lt hr') (by simp [afterMemcpy, mk, baseRs]; omega))
      (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
      fun s2 hrt2 hdf hb ↦ ?_).bind fun _ h ↦ entry1 H.he H.hr H.hp H.hfree H.hdrop
        (by rwa [gOf_nil] at h)
    · refine (hm.regs .rdi (.var 72) (by heavy_decide)).trans ?_
      simp [resF, eval_var]
    · rw [gOf_nil]
      rw [List.singleton_append, List.erase_cons_head] at hrt2
      exact ⟨Rt.dh hrt2 hp.agree, hdf, hgw.wptr, hgw.wlen, hgw.wcap, hgw.prog, hgw.len, hgw.fpc,
        hgw.lt, hst, fun bs' h ↦ by
          rw [hW] at h
          cases h
          exact ⟨hle, hb bs hle hbuf⟩⟩

/-- **Past `cpu::prove`, to the entry's end.** -/
theorem post_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterProve (PF C c x r dp rb rb 0 0) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s :=
  afterProve_final H (fun _ _ h ↦ okPath_final H (fun _ _ h ↦ fits_final H
    (fun _ _ h ↦ copied_final H h) h) h) hA

end

end

end ProverX64V3Clmul.Shim
