module

public import ProverAsm.Transcript.X64Tier.Grind.ClaimRun
public import ProverAsm.Runtime.Hole
public meta import ProverAsm.Transcript.X64Tier.Grind.ClaimRun
public meta import Elf.X64.Sym.WalkCmd

/-!
# The grind closure on the pool's machine: from point to point

`seg_run`: the run of each segment (`ClaimRun.lean`), by the walks from its point. `call_run` is the call of `first_nonce` in it,
by the callee's run under the claim's step relation (`FirstNonce.firstNonce_run`).
-/

namespace ProverAsm.Transcript.X64Tier.GrindClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Keccak LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Transcript

set_option Elab.async false

@[expose] public section

sym_walk wEnt := run FiatShamirProverFiatShamirStateClosure0.code (jumpTable FiatShamirProverFiatShamirStateClosure0.code) [20] 0 entS
sym_walk wScan := run FiatShamirProverFiatShamirStateClosure0.code (jumpTable FiatShamirProverFiatShamirStateClosure0.code) [20] 21 loopS
sym_walk wTag := run FiatShamirProverFiatShamirStateClosure0.code (jumpTable FiatShamirProverFiatShamirStateClosure0.code) [20, 40] 38 loopS
sym_walk wTry := run FiatShamirProverFiatShamirStateClosure0.code (jumpTable FiatShamirProverFiatShamirStateClosure0.code) [46] 41 loopS
sym_walk wBack := run FiatShamirProverFiatShamirStateClosure0.code (jumpTable FiatShamirProverFiatShamirStateClosure0.code) [46] 47 loopS

theorem outOk_ok : outOk wScan.S0 = true ∧ outOk wTag.S0 = true ∧ outOk wBack.S1 = true := by decide +kernel

/-- The two ways to the exchange. -/
theorem wBack_same : wBack.S0 = wTry.S0 := by decide +kernel

end

public section

variable [Host] {k kf : Nat} (c : Call) {tr : MachineState → (MachineState → Prop) → Prop} {ra : BitVec 64} {left : Nat}
  {st : MachineState}

/-- Writes in the frame's first 64 bytes keep memory as at the segment's start but on the claim's stack. -/
theorem mem_frame {d d' : MachineData} (hM : c.Mem d) {lo hi : Nat} (hh : hi ≤ 64)
    (h : SameOutside d.dmem d'.dmem fun a => ∃ p ∈ [(0, lo, hi)], ∃ b sz,
      ((fr c.m0.regs, 72) :: loopRo c)[p.1]? = some (b, sz) ∧ b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    c.Mem d' := by
  obtain ⟨h1, h2⟩ := fr_toNat c
  refine (SameOutside.trans hM h).mono fun a h => h.elim id fun ⟨p, hp, b, sz, hb, h3, h4⟩ => ?_
  rw [List.mem_singleton] at hp
  subst hp
  cases hb
  have hn : firstNonceStack = 2680 := rfl
  have hg : grindClaimStack = 2744 := rfl
  unfold scratch InRange
  rw [BitVec.toNat_sub]
  simp only at h3 h4
  show (2 ^ 64 - c.stk.toNat + a.toNat) % 2 ^ 64 < _
  omega

/-- **The call of `first_nonce`** for task `i`, by the callee's run: back at directive 38, its tag 1 exactly when the task hits. -/
theorem call_run (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf)
    (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P) {d : MachineData} (hM : c.Mem d)
    (hk : Kept c.m0.dmem d.dmem) (hdf : d.df = false) {i : Nat} (hi : i < 512) (h12 : d.regs.get64 .r12 = BitVec.ofNat 64 i)
    (hon : d.regs.get64 .rbp = BitVec.ofNat 64 18446744073709551615) {ret : BitVec 64} {st1 : MachineState} (hm : Match (envL c d ret) wScan.S1 st1.data)
    (hpc : Stop.Ok (envL c d ret) k st1 (.call "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce" 38)) :
    Eventually tr (fun st2 => st2.pc = Host.addrOf (k + 38) ∧ st2.data.df = false ∧ c.Mem st2.data ∧
      Kept c.m0.dmem st2.data.dmem ∧ st2.data.regs.get64 .rsp = fr c.m0.regs + 8#64 ∧
      (∀ g, calleeSaved g = true → st2.data.regs.get64 g = st1.data.regs.get64 g) ∧
      (∀ j, 16 ≤ j → j < 72 → st2.data.dmem.get? (fr c.m0.regs + BitVec.ofNat 64 j) = d.dmem.get? (fr c.m0.regs + BitVec.ofNat 64 j)) ∧
      (st2.data.regs.get64 .rax = 1#64 ↔ c.pred i = true)) st1 := by
  obtain ⟨-, -, l3, -, -, l6, l7, l8⟩ := loadsL c hM ret
  have hwf := (envL_ok c hk ret).1
  have hw := hm.sameOutside_within hwf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hM1 : c.Mem st1.data := mem_frame c hM (by decide) hw
  have hk1 : Kept c.m0.dmem st1.data.dmem := hk.trans (hm.kept_ro hwf)
  obtain ⟨hF1, hF2⟩ := fr_toNat c
  have hg : grindClaimStack = 2744 := rfl
  have hn : firstNonceStack = 2680 := rfl
  have hrsp : rspOf st1.data = fr c.m0.regs := (hm.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt0 _)
  have hso : rspOf st1.data - BitVec.ofNat 64 firstNonceStack = c.stk := by
    rw [hrsp]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsf : stackOf st1.data firstNonceStack = c.stk := hso
  have hrdi : reg st1.data .rdi = c.e.template := (hm.regs .rdi (.load 2 0 8) rfl).trans l3
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 c.pos := (hm.regs .rsi (.load 4 0 8) rfl).trans l7
  have hit : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 ((c.w + i) * 64) := by
    have := rdx_val (BitVec.ofNat 64 i) c.w
    rw [hit] at this
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx _ rfl, ← this, ← l6, ← h12]
    rfl
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 ((c.w + i) * 64 + 64) := by
    have := rcx_val (BitVec.ofNat 64 i) c.w
    rw [hit] at this
    show st1.data.regs.get64 .rcx = _
    rw [hm.regs .rcx _ rfl, ← this, ← l6, ← h12]
    rfl
  have hE := c.envAt hM1
  have rt := c.reads_ok (r := (c.e.template, 200)) (by simp [GrindEnv.reads])
  have hpre : FirstNoncePre st1.data := by
    refine ⟨hm.df.trans hdf, ⟨by rw [hrsp]; omega, by rw [hrsp]; omega, ?_⟩, fun t ht => ?_, ?_, ?_⟩
    · rw [hso]
      exact fun i hi => hk1 _ (c.stack.2.2 i (by omega))
    · obtain ⟨hb, hmap, hnwt, hap, hal⟩ := c.table ht
      exact ⟨⟨c.keepBytes hap hnwt hM1 hb, hal⟩, fun i hi => hk1 _ (hmap i hi), hnwt, hsf ▸ apart_fn c hap⟩
    · rw [hrdi]
      have hl : (lanesBytes c.tmpl).length = 200 := by simp [lanesBytes, wordBytes]
      refine ⟨fun i hi => ?_, rt.2.1, hsf ▸ apart_fn c rt.1⟩
      rw [hE.2.2.2.2.2.2.2.2.1 i (by omega)]
      rfl
    · rw [hrsi, BitVec.toNat_ofNat]
      have := c.pos_lt
      omega
  -- The callee's bytes are the claim's.
  have hWr : ∀ q, ProverAsm.Keccak.X64.FirstNonce.Wr st1.data q → CW c q := fun q h => by
    unfold ProverAsm.Keccak.X64.FirstNonce.Wr at h
    rw [hso] at h
    unfold CW
    unfold InRange at h ⊢
    omega
  have hRd : ∀ q, ProverAsm.Keccak.X64.FirstNonce.Rd st1.data q → CR c q := fun q h => by
    rcases h with h | h | ⟨t, ht, h⟩
    · exact .inl (hWr q h)
    · rw [hrdi] at h
      exact .inr ⟨(c.e.template, 200), List.mem_append_left _ (by simp [GrindEnv.reads]), h⟩
    · exact .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), h⟩
  obtain ⟨m1, pc1⟩ := st1
  have hp1 : pc1 = Kraken.label! firstNonceSym := hpc.1
  subst hp1
  refine (ProverAsm.Keccak.X64.FirstNonce.firstNonce_run (fun s P h => hl s P (h.mono hRd hWr)) hf hpre).monoR fun st2 h => ?_
  obtain ⟨hpc2, hrsp2, htag, ⟨hso2, hsv⟩, hdf2⟩ := h
  have hout : ∀ a, (False ∨ InRange (rspOf m1 - BitVec.ofNat 64 firstNonceStack) firstNonceStack a) →
      InRange c.stk firstNonceStack a := fun a h => hso ▸ h.resolve_left id
  refine ⟨hpc2.trans hpc.2, hdf2, ?_, hk1.trans hsv.2, hrsp2.trans (by rw [hrsp]), hsv.1, fun j h16 h72 => ?_, ?_⟩
  · refine (SameOutside.trans hM1 hso2).mono fun a h => h.elim id fun h => ?_
    have := hout a h
    unfold InRange at this
    unfold scratch InRange
    show (a - c.stk).toNat < grindClaimStack
    omega
  · have hb := toNat_add_ofNat (fr c.m0.regs) j (by omega)
    have e1 := hso2 (fr c.m0.regs + BitVec.ofNat 64 j) fun h => by
      have := hout _ h
      unfold InRange at this
      rw [BitVec.toNat_sub, hb] at this
      omega
    have e2 := hw (fr c.m0.regs + BitVec.ofNat 64 j) fun ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [List.mem_singleton] at hp
      subst hp
      cases hb'
      simp only at h1 h2
      omega
    exact e1.trans e2
  · have hr8 : UInt64.ofBitVec (reg m1 .r8) = grindMask c.bits := by
      show UInt64.ofBitVec (m1.regs.get64 .r8) = _
      rw [hm.regs .r8 _ rfl, ← r8_val c.bits_lt, ← l8, ← hon]
      rfl
    rw [hrdi, hrsi, hrdx, hrcx, show (⟨reg m1 .r8⟩ : UInt64) = grindMask c.bits from hr8, firstPassing_eq c hM1] at htag
    show _ ↔ (firstPassing c.tmpl c.pos ((c.w + i) * 64).toUInt64 ((c.w + i) * 64 + 64).toUInt64 (grindMask c.bits)).isSome = true
    revert htag
    cases firstPassing c.tmpl c.pos ((c.w + i) * 64).toUInt64 ((c.w + i) * 64 + 64).toUInt64 (grindMask c.bits) with
    | none => intro h; simp [show st2.data.regs.get64 .rax = 0 from h]
    | some x => intro h; simp [show st2.data.regs.get64 .rax = 1 from h.1]

/-! ## The segments -/

/-- A leaf that writes nothing leaves memory as it is. -/
theorem leaf_same {d d' : MachineData} {ret : BitVec 64} {S : SState} (hk : Kept c.m0.dmem d.dmem)
    (hm : Match (envL c d ret) S d') (hS : S.mem = []) : d'.dmem = d.dmem :=
  hm.dmem_eq_ro (envL_ok c hk ret).1 hS

/-- The registers that the loop keeps, at a leaf that names them. -/
theorem leaf_regs {d d' : MachineData} {ret : BitVec 64} {S : SState} (hR : Rg c.e c.m0.regs d) (hm : Match (envL c d ret) S d')
    (h1 : S.reg .rsp = some (.ptr 0 8)) (h2 : S.reg .r15 = some (.reg .r15)) (h3 : S.reg .r13 = some (.ptr 1 0))
    (h4 : S.reg .rbx = some (.reg .rbx)) (h5 : S.reg .rbp = some (.reg .rbp)) : Rg c.e c.m0.regs d' :=
  ⟨hm.df.trans hR.df, hm.regs _ _ h1, (hm.regs _ _ h2).trans hR.best, (hm.regs _ _ h3).trans (add_ofInt0 _),
    (hm.regs _ _ h4).trans hR.hi, (hm.regs _ _ h5).trans hR.ones⟩

omit [Host] in
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

omit [Host] in
/-- The minimum that the closure computes for the exchange. -/
theorem min_val {u i : Nat} (hu : u < 2 ^ 64) (hi : i < 2 ^ 64) :
    ((if (BitVec.ult (BitVec.ofNat 64 u) (BitVec.ofNat 64 i) || (BitVec.ofNat 64 u == BitVec.ofNat 64 i)) = true
      then BitVec.ofNat 64 u else BitVec.ofNat 64 i : BitVec 64)).toNat = min u i := by
  split
  · rename_i h
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rw [toNat_ofNat_lt hu]
    rcases h with h | h
    · simp only [BitVec.ult, toNat_ofNat_lt hu, toNat_ofNat_lt hi, decide_eq_true_eq] at h
      omega
    · have := congrArg BitVec.toNat h
      rw [toNat_ofNat_lt hu, toNat_ofNat_lt hi] at this
      omega
  · rename_i h
    rw [Bool.or_eq_true, not_or] at h
    have h := h.1
    simp only [BitVec.ult, toNat_ofNat_lt hu, toNat_ofNat_lt hi, decide_eq_true_eq] at h
    rw [toNat_ofNat_lt hi]
    omega

/-- **The exchange ends a segment.** -/
theorem try_cut (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) {i u : Nat} (hb : BestOk c.b) (hF : PtFact c.pred c.start c.stop (.hit i u) c.b (left + 1))
    (hpc : st.pc = Host.addrOf (k + 46)) (hM : c.Mem st.data) (hk : Kept c.m0.dmem st.data.dmem) (hR : Rg c.e c.m0.regs st.data)
    (hFr : Fr c.m0.regs ra st.data.dmem) (h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 i)
    (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 u) (hcx : (st.data.regs.get64 .rcx).toNat = min u i) :
    Cut c k ra (.hit i u) left st := by
  have hu : u < 2 ^ 64 := hF.2.2.2.2.1
  obtain ⟨hF1, hF2⟩ := fr_toNat c
  obtain ⟨ha, hs⟩ := cas_step hp hpc hR.best hu hax (c.bestAt hM) c.best_ok.2
  refine .inr ⟨ha, step1_mono hs fun st' ⟨h1, h2, h⟩ => ?_⟩
  have rg (h : ∀ r, r ≠ .rax → st'.data.regs.get64 r = st.data.regs.get64 r) : Rg c.e c.m0.regs st'.data :=
    ⟨h2.trans hR.df, (h _ (by decide)).trans hR.rsp, (h _ (by decide)).trans hR.best, (h _ (by decide)).trans hR.ctx,
      (h _ (by decide)).trans hR.hi, (h _ (by decide)).trans hR.ones⟩
  rcases h with ⟨he, hz, hw, hso, hr⟩ | ⟨he, hz, hd, hrx, hr⟩
  · rw [hcx] at hw
    refine ⟨.won i, _, ⟨⟨h1, hz⟩, rg fun r _ => hr r, Fr.of_same hFr fun j h16 h72 => hso _ fun h => ?_⟩, hw,
      (SameOutside.trans hM hso).mono fun _ h => h.symm, fun q hq => ?_, nx_won hF he⟩
    · -- The frame is off `best`.
      have hap := c.best_ok.1
      have hnw := c.best_ok.2
      have hg : grindClaimStack = 2744 := rfl
      have hn : firstNonceStack = 2680 := rfl
      have hb := toNat_add_ofNat (fr c.m0.regs) j (by omega)
      unfold InRange at h
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [BitVec.toNat_sub, hb] at h
      omega
    · by_cases h : InRange c.e.best 8 q
      · exact Mapped.isSome_of_inRange hw.1 h
      · rw [hso q h]
        exact hk q hq
  · refine ⟨.hit i c.b, c.b, ⟨.inr ⟨h1, hz⟩, rg hr, by rw [hd]; exact hFr, (hr _ (by decide)).trans h12, hrx⟩, ?_, ?_, ?_,
      nx_lost hF he hb⟩
    · rw [hd]; exact c.bestAt hM
    · rw [hd]; exact SameOutside.mono hM fun _ h => .inr h
    · rw [hd]; exact hk

/-- From a hit: the minimum into RCX, then the exchange. -/
theorem hit_run (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P) {i u : Nat} (hb : BestOk c.b)
    (hF : PtFact c.pred c.start c.stop (.hit i u) c.b (left + 1)) (h5 : c.stop ≤ 512) (hd : st.data.dmem = c.m0.dmem)
    (hA : AtPt k c.e c.m0.regs ra (.hit i u) st) : Eventually tr (Cut c k ra (.hit i u) left) st := by
  obtain ⟨hpc, hR, hFr, h12, hax⟩ := hA
  have hM : c.Mem st.data := by unfold Call.Mem; rw [hd]; exact SameOutside.refl _ _
  have hk : Kept c.m0.dmem st.data.dmem := by rw [hd]; exact fun _ h => h
  have hu : u < 2 ^ 64 := hF.2.2.2.2.1
  have hi : i < 2 ^ 64 := by have := hF.2.1; omega
  obtain ⟨hwf, hRd, hWr⟩ := envL_ok c hk 0
  have hm := matchL c hM hR 0
  have go : ∀ st', Match (envL c st.data 0) wTry.S0 st'.data → st'.pc = Host.addrOf (k + 46) →
      Eventually tr (Cut c k ra (.hit i u) left) st' := fun st' hm' hpc' => by
    have hs := leaf_same c hk hm' (by decide +kernel)
    refine .done _ (try_cut c hp hb hF hpc' (by unfold Call.Mem; rw [hs]; exact hM) (by rw [hs]; exact hk)
      (leaf_regs c hR hm' rfl rfl rfl rfl rfl) (by rw [hs]; exact hFr) ((hm'.regs .r12 _ rfl).trans h12)
      ((hm'.regs .rax _ rfl).trans hax) ?_)
    rw [hm'.regs .rcx _ rfl, ← min_val hu hi, ← h12, ← hax]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    rfl
  rcases hpc with hpc | ⟨hpc, hz⟩
  · exact walk_thenR hl hp wTry hwf ⟨trivial, trivial⟩ hRd hWr hpc hm ⟨fun st' ⟨hm', _, h⟩ => go st' hm' h, trivial⟩
  · refine walk_thenR hl hp wBack hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc hm
      ⟨fun st' ⟨hm', _, h⟩ => go st' (wBack_same ▸ hm') h, fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
    have := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at this
    rw [show (envL c st.data 0).flags.zf = st.data.status.zf from rfl, hz] at this
    cases this

/-- From an exchange that succeeded: the return. -/
theorem won_run (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P) {i : Nat}
    (hd : st.data.dmem = c.m0.dmem) (hA : AtPt k c.e c.m0.regs ra (.won i) st) : Eventually tr (Cut c k ra (.won i) left) st := by
  obtain ⟨⟨hpc, hz⟩, hR, hFr⟩ := hA
  have hM : c.Mem st.data := by unfold Call.Mem; rw [hd]; exact SameOutside.refl _ _
  have hk : Kept c.m0.dmem st.data.dmem := by rw [hd]; exact fun _ h => h
  obtain ⟨hwf, hRd, hWr⟩ := envL_ok c hk 0
  refine walk_thenR hl hp wBack hwf ⟨trivial, trivial, trivial⟩ hRd hWr hpc (matchL c hM hR 0)
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, h⟩ => ?_, trivial⟩
  · have := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at this
    rw [show (envL c st.data 0).flags.zf = st.data.status.zf from rfl, hz] at this
    cases this
  · have hs := leaf_same c hk hm' (by decide +kernel)
    exact .done _ (.inl ⟨.out, leaf_out c hFr hR.df hm' h outOk_ok.2.2, by unfold Call.Mem; rw [hs]; exact hM,
      by rw [hs]; exact hk, nx_ret⟩)

/-- From a look at `best` for task `i`: the return, or `first_nonce`, and then the return or `best` again. -/
theorem scan_run (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf)
    (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P) {i u : Nat}
    (hF : PtFact c.pred c.start c.stop (.scan i u) c.b (left + 1)) (h5 : c.stop ≤ 512) (hd : st.data.dmem = c.m0.dmem)
    (hA : AtPt k c.e c.m0.regs ra (.scan i u) st) : Eventually tr (Cut c k ra (.scan i u) left) st := by
  obtain ⟨hpc, hR, hFr, h12, h14, hax⟩ := hA
  have hM : c.Mem st.data := by unfold Call.Mem; rw [hd]; exact SameOutside.refl _ _
  have hk : Kept c.m0.dmem st.data.dmem := by rw [hd]; exact fun _ h => h
  have hu : u < 2 ^ 64 := hF.2.2.2.1
  have hi : i < c.stop := hF.2.1
  have hv := wordAt_lt (c.bestAt hM)
  have hit : (BitVec.ofNat 64 i).toNat = i := toNat_ofNat_lt (by omega)
  obtain ⟨hwf, hRd, hWr⟩ := envL_ok c hk (Host.addrOf (k + 38)).toBitVec
  refine walk_thenR hl hp wScan hwf ⟨trivial, rfl, trivial⟩ hRd hWr hpc (matchL c hM hR _)
    ⟨fun st' ⟨hm', hc, h⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · -- `best` is at or below the task.
    have hs := leaf_same c hk hm' (by decide +kernel)
    have hle : u ≤ i := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rw [show (envL c st.data (Host.addrOf (k + 38)).toBitVec).regs .r14 = _ from h14,
        show (envL c st.data (Host.addrOf (k + 38)).toBitVec).regs .rax = _ from hax, hit, toNat_ofNat_lt hu] at this
      omega
    exact .done _ (.inl ⟨.out, leaf_out c hFr hR.df hm' h outOk_ok.1, by unfold Call.Mem; rw [hs]; exact hM,
      by rw [hs]; exact hk, nx_below hF hle⟩)
  refine (call_run c hf hl hM hk hR.df (by omega) h12 hR.ones hm1 hpc1).bindR
    fun st2 ⟨hpc2, hdf2, hM2, hk2, hsp2, hsv, hfr2, htag⟩ => ?_
  -- Back from the call: the saved registers are the walk's.
  have hR2 : Rg c.e c.m0.regs st2.data := ⟨hdf2, hsp2, ((hsv _ (by decide)).trans (hm1.regs .r15 (.reg .r15) rfl)).trans hR.best,
    ((hsv _ (by decide)).trans (hm1.regs .r13 (.ptr 1 0) rfl)).trans (add_ofInt0 _),
    ((hsv _ (by decide)).trans (hm1.regs .rbx (.reg .rbx) rfl)).trans hR.hi,
    ((hsv _ (by decide)).trans (hm1.regs .rbp (.reg .rbp) rfl)).trans hR.ones⟩
  have hFr2 := Fr.of_same hFr hfr2
  have h12' : st2.data.regs.get64 .r12 = BitVec.ofNat 64 i := ((hsv _ (by decide)).trans (hm1.regs .r12 (.reg .r12) rfl)).trans h12
  have h14' : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (i + 1) := by
    refine ((hsv _ (by decide)).trans (hm1.regs .r14 (.bin .add .W64 (.reg .r12) (.lit 1)) rfl)).trans ?_
    simp only [Sym.eval, BinOp.apply, ext, low_W64]
    rw [show (envL c st.data (Host.addrOf (k + 38)).toBitVec).regs .r12 = _ from h12]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  obtain ⟨hwf2, hRd2, hWr2⟩ := envL_ok c hk2 0
  have hstop : (c.m0.regs.get64 .rdx).toNat = c.stop := c.pre.2.2.1
  have hi1 : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := toNat_ofNat_lt (by omega)
  have tag : ∀ {b : Bool}, (SBool.not (.cmp .eq .W64 (.reg .rax) (.lit 1))).eval (envL c st2.data 0) = b → c.pred i = !b := by
    intro b h
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64] at h
    subst h
    rw [Bool.not_not, Bool.eq_iff_iff, ← htag, beq_iff_eq]
    rfl
  refine walk_thenR hl hp wTag hwf2 ⟨trivial, trivial, trivial, trivial⟩ hRd2 hWr2 hpc2 (matchL c hM2 hR2 0)
    ⟨fun st' ⟨hm', hc, h⟩ => ?_, fun st' ⟨hm', hc, h⟩ => ?_, fun st' ⟨hm', hc, h⟩ => ?_, trivial⟩
  · -- A miss at the last task.
    have hs := leaf_same c hk2 hm' (by decide +kernel)
    have hlast : i + 1 = c.stop := by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
      rw [show (envL c st2.data 0).regs .rbx = _ from hR2.hi, show (envL c st2.data 0).regs .r14 = _ from h14'] at this
      rw [← hstop, this, hi1]
    exact .done _ (.inl ⟨.out, leaf_out c hFr2 hdf2 hm' h outOk_ok.2.1, by unfold Call.Mem; rw [hs]; exact hM2,
      by rw [hs]; exact hk2, nx_last (tag hc.2.1) hlast⟩)
  · -- A miss: the next task.
    have hs := leaf_same c hk2 hm' (by decide +kernel)
    have hnl : i + 1 ≠ c.stop := fun he => by
      have := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at this
      refine this ?_
      rw [show (envL c st2.data 0).regs .rbx = _ from hR2.hi, show (envL c st2.data 0).regs .r14 = _ from h14']
      apply BitVec.eq_of_toNat_eq
      rw [hstop, hi1, he]
    refine .done _ (load_cut c hp (i := 20) (pt' := .scan (i + 1) c.b) (.inl rfl) h (by unfold Call.Mem; rw [hs]; exact hM2) (by rw [hs]; exact hk2)
      (leaf_regs c hR2 hm' rfl rfl rfl rfl rfl) (fun st3 h1 h2 h3 h4 h5 => ⟨h1, h2, by rw [h3, hs]; exact hFr2, ?_, ?_, h4⟩)
      (nx_miss hF (tag hc.2.1) hnl hv))
    · exact ((h5 _ (by decide)).trans (hm'.regs .r12 (.reg .r14) rfl)).trans h14'
    · exact ((h5 _ (by decide)).trans (hm'.regs .r14 (.reg .r14) rfl)).trans h14'
  · -- A hit.
    have hs := leaf_same c hk2 hm' (by decide +kernel)
    refine .done _ (load_cut c hp (i := 40) (pt' := .hit i c.b) (.inr rfl) h (by unfold Call.Mem; rw [hs]; exact hM2) (by rw [hs]; exact hk2)
      (leaf_regs c hR2 hm' rfl rfl rfl rfl rfl) (fun st3 h1 h2 h3 h4 h5 => ⟨.inl h1, h2, by rw [h3, hs]; exact hFr2, ?_, h4⟩)
      (nx_hit hF (tag hc.1) hv))
    exact ((h5 _ (by decide)).trans (hm'.regs .r12 (.reg .r12) rfl)).trans h12'

omit [Host] in
/-- The entry's words of the frame after the pushes. -/
theorem wEnt_words : ∀ p ∈ [(16, Reg64.rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)], ∀ i < 8,
    findWrite 0 (p.1 + i) wEnt.S1.mem = some (.reg p.2, i) := by decide +kernel

/-- From the entry: the first look at `best`. -/
theorem ent_run (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P)
    (hF : PtFact c.pred c.start c.stop .ent c.b (left + 1)) (hs : c.start < c.stop) (hd : st.data.dmem = c.m0.dmem)
    (hA : AtPt k c.e c.m0.regs ra .ent st) : Eventually tr (Cut c k ra .ent left) st := by
  obtain ⟨hpc, hrg, hdf, hra⟩ := hA
  have hM : c.Mem st.data := by unfold Call.Mem; rw [hd]; exact SameOutside.refl _ _
  have hk : Kept c.m0.dmem st.data.dmem := by rw [hd]; exact fun _ h => h
  have h5 : c.stop ≤ 512 := c.pre.2.2.2.1
  have hsi : (st.data.regs.get64 .rsi).toNat = c.start := by rw [hrg]; exact c.pre.2.1
  have hdx : (st.data.regs.get64 .rdx).toNat = c.stop := by rw [hrg]; exact c.pre.2.2.1
  obtain ⟨hF1, hF2⟩ := fr_toNat c
  obtain ⟨hwf, hRd, hWr⟩ := envE_ok c hk
  obtain ⟨e1, e2, -⟩ := c.envAt hM
  have l0 : (envE c st.data).load 1 0 8 = c.e.best := (load8 (w0 e1)).trans (ofNat_toNat' _)
  have l8 : (envE c st.data).load 1 8 8 = c.e.ctx := (load8 e2).trans (ofNat_toNat' _)
  have hsp : st.data.regs.get64 .rsp = fr c.m0.regs + BitVec.ofInt 64 64 := by
    rw [hrg]
    exact (BitVec.sub_add_cancel _ _).symm
  have hdi : st.data.regs.get64 .rdi = c.data := by rw [hrg]
  have hm0 : Match (envE c st.data) entS st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, hdi.trans (add_ofInt0 _).symm, trivial⟩ trivial trivial trivial
  -- The end of the range: the claim has a task.
  have hhi : (Sym.ite (.or (.cmp .ult .W64 (.reg .rdx) (.reg .rsi)) (.cmp .eq .W64 (.reg .rdx) (.reg .rsi))) (.reg .rsi)
      (.reg .rdx)).eval (envE c st.data) = st.data.regs.get64 .rdx := by
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64]
    show (if (BitVec.ult (st.data.regs.get64 .rdx) (st.data.regs.get64 .rsi) ||
      (st.data.regs.get64 .rdx == st.data.regs.get64 .rsi)) = true then _ else st.data.regs.get64 .rdx) = _
    refine ite_eq_right fun h => ?_
    rw [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · simp only [BitVec.ult, hdx, hsi, decide_eq_true_eq] at h
      omega
    · rw [h] at hdx
      omega
  refine walk_thenR hl hp wEnt hwf ⟨trivial, trivial, trivial⟩ hRd hWr (by rw [hpc, Nat.add_zero]) hm0
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm', _, h⟩ => ?_, trivial⟩
  · -- The claim has a task.
    have := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at this
    rw [hhi] at this
    have h : st.data.regs.get64 .rdx = st.data.regs.get64 .rsi := this
    rw [h] at hdx
    omega
  have hw := hm'.sameOutside_within hwf (lim := [(0, 8, 64)]) (by decide +kernel)
  have hM' : c.Mem st'.data := mem_frame c hM (lo := 8) (hi := 64) (by decide) (hw.mono fun a ⟨p, hp, b, sz, hb, h⟩ => by
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨_, List.mem_singleton_self _, b, sz, hb, h⟩)
  have hk' : Kept c.m0.dmem st'.data.dmem := hk.trans (hm'.kept_ro hwf)
  have hFr : Fr c.m0.regs ra st'.data.dmem := by
    have W : ∀ p ∈ [(16, Reg64.rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)],
        WordAt st'.data.dmem (fr c.m0.regs + BitVec.ofNat 64 p.1) 8 (c.m0.regs.get64 p.2).toNat := fun p hp => by
      have hle : p.1 + 8 ≤ 72 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hb := hm'.bytesAt_write (r := 0) rfl hle (wEnt_words p hp)
      refine wordAt_of_bytes fun i hi => ?_
      have := hb i (by simpa using hi)
      rw [this, List.getElem_map, List.getElem_range, ← hrg]
      rfl
    intro p hp
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact W (16, .rbx) (by simp)
    · exact W (24, .r12) (by simp)
    · exact W (32, .r13) (by simp)
    · exact W (40, .r14) (by simp)
    · exact W (48, .r15) (by simp)
    · exact W (56, .rbp) (by simp)
    · -- The return address is not written.
      have hrs : fr c.m0.regs + BitVec.ofNat 64 64 = c.m0.regs.get64 .rsp := by
        unfold fr
        exact BitVec.sub_add_cancel _ _
      have hmap : Mapped st.data.dmem (fr c.m0.regs + BitVec.ofNat 64 64) 8 := fun i hi => by
        rw [addr_add]
        exact hk _ (fr_mapped c (64 + i) (by omega))
      rw [hrs] at hmap ⊢
      refine (wordAt_of_bytes (d := st.data.dmem) (w := ra) fun i hi => hra ▸ get?_of_word hmap hi).of_agree fun i hi => ?_
      rw [← hrs, addr_add]
      refine hw _ fun ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
      rw [List.mem_singleton] at hp
      subst hp
      cases hb
      have hn : firstNonceStack = 2680 := rfl
      have := toNat_add_ofNat (fr c.m0.regs) (64 + i) (by omega)
      simp only at h2
      omega
  have hst : BitVec.ofNat 64 c.start = st.data.regs.get64 .rsi := by rw [← hsi]; exact ofNat_toNat' _
  refine .done _ (load_cut c hp (i := 20) (pt' := .scan c.start c.b) (.inl rfl) h hM' hk' ?_
    (fun st3 h1 h2 h3 h4 h5 => ⟨h1, h2, by rw [h3]; exact hFr, ?_, ?_, h4⟩)
    (nx_ent hF hs h5 (wordAt_lt (c.bestAt hM))))
  · exact ⟨hm'.df.trans hdf, hm'.regs .rsp (.ptr 0 8) rfl, (hm'.regs .r15 (.load 1 0 8) rfl).trans l0,
      (hm'.regs .r13 (.load 1 8 8) rfl).trans l8, ((hm'.regs .rbx _ rfl).trans hhi).trans (by rw [hrg]), hm'.regs .rbp (.lit _) rfl⟩
  · exact ((h5 _ (by decide)).trans (hm'.regs .r12 (.reg .rsi) rfl)).trans hst.symm
  · exact ((h5 _ (by decide)).trans (hm'.regs .r14 (.reg .rsi) rfl)).trans hst.symm

/-- **A segment**: from each point but the return, `best` at the call's `b`, the closure runs to the end of a segment. -/
theorem seg_run (hp : Placed FiatShamirProverFiatShamirStateClosure0.code k) (hf : Placed ProverX64V3Clmul.Keccak.LanesFirstNonce.code kf)
    (hl : ∀ s P, step1Acc (CR c) (CW c) Host.exe s P → tr s P) {pt : Pt} (hpt : pt ≠ .out) (hs : c.start < c.stop)
    (hb : BestOk c.b) (hF : PtFact c.pred c.start c.stop pt c.b (left + 1)) (hd : st.data.dmem = c.m0.dmem)
    (hA : AtPt k c.e c.m0.regs ra pt st) : Eventually tr (Cut c k ra pt left) st := by
  have h5 : c.stop ≤ 512 := c.pre.2.2.2.1
  cases pt with
  | ent => exact ent_run c hp hl hF hs hd hA
  | scan i u => exact scan_run c hp hf hl hF h5 hd hA
  | hit i u => exact hit_run c hp hl hb hF h5 hd hA
  | won i => exact won_run c hp hl hd hA
  | out => exact absurd rfl hpt

end

end ProverAsm.Transcript.X64Tier.GrindClaim
