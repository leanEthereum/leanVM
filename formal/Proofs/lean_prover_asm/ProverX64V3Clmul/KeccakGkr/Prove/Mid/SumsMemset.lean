module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsSteps
public import ProverX64V3Clmul.Runtime.Common

/-!
# `step_sums`' sums buffer: `memset` (x86-64)

`c910_step`: from `c910` (`memset`'s GOT slot a region), `memset(buf, 0, 48 n - 48)` zeroes all
but the buffer's last entry, at `c919` (`PZ k919`).

- `regions_got`: a cut over the entry's regions and one runtime function's GOT slot (region `8`);
- `memset_post'`: `memset`'s effect with its scratch stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

/-- **`memset`'s effect**, with its scratch stack: memory changed only in the destination and the
stack, a destination byte off the stack the value, the callee-saved registers kept. -/
theorem memset_post' {S : Nat} {m m' : MachineData} (h : UpToScratch S MemsetPost m m') :
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) (reg m .rdx).toNat p ∨ scratch m S p) ∧
      (∀ i < (reg m .rdx).toNat, ¬scratch m S (reg m .rdi + BitVec.ofNat 64 i) →
        m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = some (UInt8.ofNat (reg m .rsi).toNat)) ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem := by
  obtain ⟨⟨dd, ⟨-, hb, hs, hsv⟩, hs2⟩, hk⟩ := h
  refine ⟨fun p hp ↦ (hs2 p fun h ↦ hp (.inr h)).trans (hs p fun h ↦ hp (.inl h)),
    fun i hi hns ↦ ?_, hsv.1, hk⟩
  rw [hs2 _ hns, hb i (by simp; exact hi)]
  simp

theorem sub48_eval {a : Nat} (h48 : 48 ≤ a) (ha : a < 2 ^ 64) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 18446744073709551568)).toNat =
      a - 48 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 48) + BitVec.ofNat 64 48 by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel h48],
    BitVec.add_assoc,
    show BitVec.ofNat 64 48 + BitVec.ofNat 64 18446744073709551568 = 0#64 from by decide,
    BitVec.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le a 48) ha)]

theorem inRange_mono {a p : BitVec 64} {n n' : Nat} (h : InRange a n p) (hle : n ≤ n') :
    InRange a n' p := by
  unfold InRange at h ⊢
  omega

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **A cut over the entry's regions and a runtime function's GOT slot** (region `8`, at its
label) has the entry's regions and the slot. -/
theorem regions_got {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) H A P g st (rtRel (RelC c))) {j : Nat} {l : Label}
    (hrs : A.rs = rs0 ++ [(j, 8)]) (hlab : A.labels = entryC.labels ++ [(gotLabel l, 8)])
    (hl : gotLabel l ∉ entryC.labels.map Prod.fst) :
    (A.envAt k g st.data).regions = entryC.regions (gE c) ++ [(gotAddr l, 8)] := by
  have hlab' : ∀ l' r, (entryC.labels ++ [(gotLabel l, 8)]).lookup l' = some r →
      (A.envAt k g st.data).base r = (Kraken.Labels.label! l').toBitVec := fun l' r h ↦
    hA.m.labels l' r (by show A.labels.lookup l' = _; rw [hlab]; exact h)
  have hreg : (A.envAt k g st.data).regions = A.regions g := rfl
  have hb : ∀ r j' n, (rs0 ++ [(j, 8)])[r]? = some (j', n) → (A.envAt k g st.data).base r = g j' :=
    fun r j' n h ↦ by
      rw [Env.base_eq (b := g j') (n := n)]
      rw [hreg, Cut.regions_get, hrs, h]
      rfl
  have h18 := (hb 5 18 8 rfl).symm.trans (hlab' (gotLabel "malloc") 5 (by rw [entryLabels_eq]; rfl))
  have h19 := (hb 6 19 8 rfl).symm.trans (hlab' (gotLabel "memcpy") 6 (by rw [entryLabels_eq]; rfl))
  have h20 := (hb 7 20 8 rfl).symm.trans (hlab' (gotLabel "free") 7 (by rw [entryLabels_eq]; rfl))
  have hj := (hb 8 j 8 (by rw [rs0_eq]; rfl)).symm.trans (hlab' (gotLabel l) 8 (by
    rw [List.lookup_append]
    have : entryC.labels.lookup (gotLabel l) = none := by
      rw [entryLabels_eq] at hl ⊢
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hl
      simp [List.lookup, beq_false_of_ne hl.1, beq_false_of_ne hl.2.1, beq_false_of_ne hl.2.2]
    rw [this]
    simp))
  rw [hreg]
  show (A.rs.map fun p ↦ (g p.1, p.2)) = entryC.rs.map (fun p ↦ (gE c p.1, p.2)) ++ _
  rw [hrs, show entryC.rs = rs0 from rfl, rs0_eq]
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.cons.injEq,
    Prod.mk.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA.fixed.base_eq]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [hA.fixed.regs]; rfl
  · rw [h18]; rfl
  · rw [h19]; rfl
  · rw [h20]; rfl
  · rw [hj]; rfl

/-- **`memset(buf, 0, 48 n - 48)`** (`c910` to `c919`): all but the last entry zero. -/
theorem c910_step (hp : Placed WitnessProve.code k) (he : Entry c) (hset : MemsetSpec c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c910 (PSum c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ At2 k c.m0 2008 (Out c) NoH c919 (PZ k919 c) g st' (rtRel (RelC c)))
      st := by
  obtain ⟨r1, rdi1, rsi1, rdx1, wl1, wm1⟩ := w910_call
  refine At2.walk hp hA w910 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c910.envAt k g st.data
  have hb0 := region0 hA (A := c910) rfl
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨hp883, hnle, hne, hal, tns, hf, hrun⟩ := hA.p
  have hlt := nM_lt he
  have hge := nM_ge he
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf wl1
  have hW : ∀ p, InLim env lim0 p → scratchRet c.m0 c.n p := fun p hp ↦ lim0_stack he hb0 hp
  have hag1 := hrun.agree_stack he hs1 hW
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hrun.write he hk1 hs1 hW
  have hrsp : rspOf st1.data = c.base + BitVec.ofNat 64 8 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    rfl
  have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ r1]
    show env.base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hb0]
    exact sub_add_8 _
  set n' := 48 * nM c - 48 with hn'
  have hrdi : reg st1.data .rdi = g 82 := hm.regs .rdi _ rdi1
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 0 := hm.regs .rsi _ rsi1
  have hrdx : (reg st1.data .rdx).toNat = n' := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rdx1]
    show (BinOp.apply .add .W64 (n48S.eval env) (BitVec.ofNat 64 18446744073709551568)).toNat = _
    rw [n48S_eval he hA.p.p.k.g31, sub48_eval (by have := nM_pos' (c := c); omega)
      (calc 48 * nM c ≤ 48 * nMax := Nat.mul_le_mul_left _ hnle
        _ < 2 ^ 64 := by decide)]
  have hbuf : sumsBl c g ∈ sumsBl c g :: blkF c g tns := List.mem_cons_self
  -- The destination: bytes of the buffer's block, none of the call's stack.
  have hdst : ∀ p, InRange (g 82) n' p → InRange (sumsBl c g).1 (sumsBl c g).2 p := fun p hp ↦
    inRange_mono hp (by show n' ≤ 48 * nM c; omega)
  have hdstS : ∀ p, InRange (g 82) n' p → ¬scratchRet c.m0 c.n p := fun p hp ↦
    he.block_not_stack hr hbuf (hdst p hp)
  have hdstC : ∀ p, InRange (g 82) n' p → ¬scratch st1.data c.S p := fun p hp hs ↦
    hdstS p hp (he.scratch_call hr1 hs)
  have hst := (hr.rtPre he hr1).1
  have hpre : MemsetPre st1.data := by
    refine ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst (Nat.zero_le _), ?_, ?_, ?_⟩ <;>
      simp only [hrdi, hrdx]
    · exact fun i hi ↦ (hr.block_off hbuf (hdst _ (inRange_of_lt _ hi))).2
    · have := hr.blockNw hbuf
      unfold NoWrap at this ⊢
      show (g 82).toNat + n' ≤ _
      have : (g 82).toNat + 48 * nM c ≤ 2 ^ 64 := this
      exact le_trans (Nat.add_le_add_left (Nat.sub_le _ _) _) this
    · refine apart_of_bytes (by have := nM_pos' (c := c); omega) (by decide) fun i hi hin ↦ ?_
      rw [hrsp, add_add_ofNat] at hin
      exact hdstS _ hin (he.frame_stack (by omega))
  have hdf1 : st1.data.df = false := hm.df.trans hp883.k.df
  have hg : ∀ d, gC [] [] [] env d = g := fun _ ↦ funext fun _ ↦ rfl
  refine (At2.call hA hm hpc hset ⟨hpre, hst, hdf1⟩ rfl (σ := []) (res := []) (resM := [])
    (p := 8) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOf c env) e919
    fun st2 hq ↦ ?_).mono fun st2 h ↦ by rwa [hg] at h
  obtain ⟨hpost, hdf2⟩ := hq
  obtain ⟨hsame, hset0, hsv, hk⟩ := memset_post' hpost
  rw [hrdi, hrdx] at hsame hset0
  have hms : "memset" ∈ runtimeSyms := by simp [runtimeSyms]
  have hregs := regions_got hA (l := "memset") (j := 127) rfl rfl (by decide)
  -- The callee's writes: its stack and the destination.
  have hagS : ∀ p, scratchRet c.m0 c.n p → ¬scratch st1.data c.S p →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p hp hns ↦
    hsame p fun hx ↦ hx.elim (fun h ↦ hdstS p h hp) hns
  have hagB : AgreeBl (blkF c g tns) st1.data.dmem st2.data.dmem := fun b hb i hi ↦ by
    have hin := inRange_of_lt b.1 hi
    refine hsame _ fun hx ↦ ?_
    rcases hx with hx | hx
    · have hap := (List.pairwise_cons.mp hdj).1 b hb
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hr.blockNw hbuf)
        (hr.blockNw (List.mem_cons_of_mem _ hb)) hin (hdst _ hx)
    · exact he.block_not_stack hr (List.mem_cons_of_mem _ hb) hin (he.scratch_call hr1 hx)
  have hW2 : ∀ p, (InRange (g 82) n' p ∨ scratch st1.data c.S p) →
      scratchRet c.m0 c.n p ∨ ∃ b ∈ sumsBl c g :: blkF c g tns, InRange b.1 b.2 p := fun p hp ↦
    hp.elim (fun h ↦ .inr ⟨_, hbuf, hdst p h⟩) fun h ↦ .inl (he.scratch_call hr1 h)
  have hr2 := hr.write he hk hsame hW2
  have hmu := (agree_muWalk he hb0 (hm.sameOutside_within hA.wf wm1)).trans (mu_call he hr1 hagS)
  refine ⟨callEff_rt he hA rfl hr hr1 (List.mem_singleton_self _)
      (Wx := InRange (g 82) n') (fun p hp ↦ .inr (.inl ⟨_, hbuf, hdst p hp⟩)) (fun p hp ↦ ?_)
      (Gr := fun _ ↦ False) (fun p _ h ↦ hk p h) (hsame.mono fun p hp ↦ hp.elim (fun h ↦ .inr (.inr (.inl h))) fun h ↦ .inr (.inl h)) hsv _ _,
    fun q hq ↦ (by cases hq), fresh2_none (by decide), fun q hq ↦ (by cases hq),
    fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) e919_cov
      (H' := NoH (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
    ?_⟩
  · -- the cut's regions: the entry's and `memset`'s slot
    obtain ⟨r, b, n, hrb, hin⟩ := hp
    rw [hregs] at hrb
    refine .inl ?_
    have hl8 : (entryC.regions (gE c)).length = 8 := rfl
    rcases Nat.lt_or_ge r 8 with h8 | h8
    · rw [List.getElem?_append_left (by rw [hl8]; exact h8)] at hrb
      obtain ⟨-, hmap, hno⟩ := he.regions_clean hrb
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
      exact ⟨hno i hi, hmap i hi⟩
    · rw [List.getElem?_append_right (by rw [hl8]; exact h8), hl8] at hrb
      have hcl := he.got_clean hms
      rcases Nat.lt_or_ge (r - 8) 1 with h1 | h1
      · rw [show r - 8 = 0 by omega] at hrb
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hrb
        obtain ⟨rfl, rfl⟩ := hrb
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
        exact ⟨hcl.2.2 i hi, hcl.2.1 i hi⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hrb
        cases hrb
  · rw [show c919.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c919.regions (gC [] [] [] env st2.data))[0]? = _
    rw [Cut.regions_get]
    show some (g 17, 2016) = _
    rw [hA.fixed.base_eq]
  · show PZ k919 c g st2.data
    refine ⟨PSum.keepF hp883 hnle hne hal hf (hag1.of_sub (fun b hb ↦ List.mem_cons_of_mem _ hb)
      |>.trans hagB) ⟨⟨lines, σc, hr2⟩, hpos, hdj⟩ hmu hdf2, fun i hi ↦ ?_⟩
    have := hset0 i hi (hdstC _ (inRange_of_lt _ hi))
    rw [this, hrsi]
    rfl

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.c910_step

end ProverX64V3Clmul.KeccakGkr.Prove
