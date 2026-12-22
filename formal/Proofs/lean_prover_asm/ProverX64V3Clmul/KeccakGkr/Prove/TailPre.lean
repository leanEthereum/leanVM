module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailTCall

/-!
# `Witness::prove`'s transcript calls: their precondition (x86-64)

`RunT.tcallPre`: at a call of `prove_layer` or `open` from the run (the callee's RSP `j` below the
entry's), `TCallPre` on regions each the opening, a piece of the frame's region (`FramePiece`) or a
block of the run, pairwise apart.

- `RunT.shared`: a byte shared with the dispatch now was shared at the entry, or the run may have
  handed it out;
- `RunT.get_eq`: a byte the run neither wrote nor may have handed out keeps its value;
- `ProvePre.rc_not_prov`: the round constants are none the run may hand out.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (not_inRange_of_apart)

@[expose] public section

variable [Kraken.Labels]

/-- A piece of the frame's region, `16` bytes or more above its base (above any callee's return
address). -/
def FramePiece (c : Call) (r : Region) : Prop :=
  ∃ o, 16 ≤ o ∧ o + r.2 ≤ 2008 ∧ r.1 = c.base + BitVec.ofNat 64 o

/-- A region a transcript call may touch: the opening, a piece of the frame's region, a block of
the run. -/
def CallRegion (c : Call) (bl : List Region) (r : Region) : Prop :=
  r = (reg c.m0 .rdi, 48) ∨ FramePiece c r ∨ r ∈ bl

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem eq_of_inRange_one {p q : BitVec 64} (h : InRange p 1 q) : q = p := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
  obtain rfl : i = 0 := by omega
  exact BitVec.add_zero p

omit [Kraken.Labels] in
theorem rcBytes_len : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by
  have hw : ∀ w : UInt64, (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := fun w ↦ by
    simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have : ∀ ws : List UInt64, (ws.flatMap LeanVM.Protocol.KeccakHash.wordBytes).length =
      8 * ws.length := fun ws ↦ by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      rw [List.flatMap_cons, List.length_append, hw, ih, List.length_cons]; omega
  rw [ProverAsm.Statement.Keccak.rcBytes, this]
  rfl

theorem gotApart_one {a p : BitVec 64} {n : Nat} (h : GotApart a n) (hp : InRange a n p) :
    GotApart p 1 := fun l hl i hi hq ↦ h l hl i hi (eq_of_inRange_one hq ▸ hp)

namespace ProvePre

variable (he : Entry c)
include he

/-- The round constants are none the run may hand out. -/
theorem rc_not_prov {p : BitVec 64} (hp : InRange rcAddr rcSize p) : ¬Prov c p := by
  have hown := he.outOwn p (.inr (.inl hp))
  obtain ⟨hnw, -, -, hpw⟩ := he.apartRest
  rintro (h | h | h | ⟨b, hb, hin⟩)
  · exact hown h
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact not_unm_of_isSome (by have := he.rc i (by rw [rcBytes_len]; exact hi); rw [this]; rfl) h
  · exact he.objX p (.inr (.inl hp)) (.inl (.inr (.inr h)))
  · have hbb : b ∈ c.h.blocks := by
      simp only [PsHeap.blocks, List.mem_append]; exact .inl (.inl hb)
    exact not_inRange_of_apart ((List.pairwise_cons.mp hpw).1 b (.tail _ hbb))
      (hnw _ (.head _)) (hnw b (.tail _ (.tail _ hbb))) hin hp

/-- A frame piece's bytes are on the entry's stack, at least `16` above the frame's region's base. -/
theorem framePiece_bytes {r : Region} (hr : FramePiece c r) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : scratchRet c.m0 c.n p ∧ c.base.toNat + 16 ≤ p.toNat ∧
      p.toNat < c.base.toNat + 2016 := by
  obtain ⟨o, ho, hon, he'⟩ := hr
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  rw [he', inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at hp
  refine ⟨?_, by omega, by omega⟩
  rw [he.stack_iff]
  omega

theorem framePiece_noWrap {r : Region} (hr : FramePiece c r) : NoWrap r.1 r.2 := by
  obtain ⟨o, ho, hon, he'⟩ := hr
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  unfold NoWrap
  rw [he', toNat_add_ofNat _ _ (by omega)]
  omega

end ProvePre

variable {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8}
  {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- **A byte shared with the dispatch now** was shared at the entry, or the run may have handed
it out. -/
theorem RunT.shared (h : RunT c lines bl sp pf pv σc d) {q : BitVec 64}
    (hq : c.X.Shared lines d.dmem q) : c.X.Shared c.lines c.m0.dmem q ∨ Prov c q := by
  rcases Disp.shared_iff.mp hq with hq | ⟨i, hi, hin⟩
  · exact .inl (Disp.shared_iff.mpr (.inl ((Disp.fixed_congr h.arr q).mp hq)))
  · exact .inr (h.linesFrom i hi q hin)

/-- **A byte the run neither wrote nor may have handed out**, data memory at the entry, keeps its
value. -/
theorem RunT.get_eq (h : RunT c lines bl sp pf pv σc d) {p : BitVec 64} (hp : ¬Prov c p)
    (hw : ¬Wr c p) (ho : ¬InRange (reg c.m0 .rdi) 48 p) (hm : (c.m0.dmem.get? p).isSome) :
    d.dmem.get? p = c.m0.dmem.get? p :=
  h.frame.2.2.2.1 p fun hx ↦ by
    rcases hx with hx | (hx | hx | hx) | (hx | hx) | hx
    · exact hp (.inl hx)
    · exact hw hx
    · exact hp (.inr (.inr (.inr hx)))
    · exact ho hx
    · exact hp (.inr (.inr (.inl hx)))
    · exact hp (.inr (.inr (.inr hx)))
    · exact not_isNone_of_isSome hm hx

/-- **The transcript call's precondition** at a call from `d`, the callee's RSP `j` below the
entry's, its stack `N` bytes down to the call's lowest byte, on regions `rs` each the opening, a
piece of the frame's region or a block of the run, pairwise apart; the pool between two
dispatches. -/
theorem RunT.tcallPre (he : Entry c) (h : RunT c lines bl sp pf pv σc d) {j N : Nat}
    (hj : 2000 ≤ j) (hj16 : j % 16 = 0) (hN : N + j = c.n)
    (hr : rspOf d = rspOf c.m0 - BitVec.ofNat 64 j) (hdf : d.df = false)
    (hpool : ∃ pp wp, PoolAt pp wp c.X.T d.dmem) {rs : List Region}
    (hrs : ∀ r ∈ rs, CallRegion c bl r) (hpw : rs.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) :
    TCallPre c.rt N σc c.X lines (reg c.m0 .rdx) sp pf c.os (hT c pv) rs d := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hla := h.frame.2.2.1
  have hk := h.frame.1
  obtain ⟨hnwL, hstkL, hopL, hpwL⟩ := he.apartRest
  obtain ⟨nw1, nw3, a1, a3, a13⟩ := he.apart3
  have hrc_nw : NoWrap rcAddr rcSize := hnwL _ (.head _)
  -- The callee's stack is the entry's, below the callee's RSP.
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - j := by
    rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcs : ∀ p, scratchRet d N p → scratchRet c.m0 c.n p ∧ p.toNat < (rspOf c.m0).toNat - j + 8 :=
    fun p hp ↦ by
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)] at hp
      rw [he.stack_iff]
      omega
  -- The classes of bytes.
  have hps_off : ∀ p, InRange (reg c.m0 .rdx) psSize p ∨ InRegions (hT c pv).blocks p →
      ¬scratchRet c.m0 c.n p := fun p hp ↦ by
    rcases hp with hp | hp
    · exact (he.psBytes_off (.inl hp)).1
    · rcases hT_blocks hp with hp | hp
      · exact he.prov_off (h.pvFrom p hp)
      · exact (he.psBytes_off (.inr hp)).1
  have hrc_stack : ∀ p, InRange rcAddr rcSize p → ¬scratchRet c.m0 c.n p := fun p hp hs ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    exact he.notStack_of_apart hrc_nw (hstkL _ (.head _)) hi hs
  have hrc_ps : ∀ p, InRange rcAddr rcSize p → ¬InRange (reg c.m0 .rdx) psSize p :=
    fun p hp hq ↦ not_inRange_of_apart ((List.pairwise_cons.mp hpwL).1 _ (.head _)) hrc_nw nw3 hq hp
  have hrc_blk : ∀ p, InRange rcAddr rcSize p → ¬InRegions (hT c pv).blocks p := fun p hp hq ↦ by
    rcases hT_blocks hq with hq | ⟨b, hb, hin⟩
    · exact he.rc_not_prov hp (h.pvFrom p hq)
    · exact not_inRange_of_apart ((List.pairwise_cons.mp hpwL).1 b (.tail _ hb)) hrc_nw
        (hnwL b (.tail _ (.tail _ hb))) hin hp
  -- A byte of a region of `rs`.
  have hreg : ∀ r ∈ rs, ∀ p, InRange r.1 r.2 p →
      ¬scratchRet c.m0 c.n p ∨ (c.base.toNat + 16 ≤ p.toNat ∧ scratchRet c.m0 c.n p) := by
    intro r hr p hp
    rcases hrs r hr with rfl | hf | hb
    · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
      exact .inl (he.notStack_of_apart nw1 a1 hi)
    · obtain ⟨hs, hb16, -⟩ := he.framePiece_bytes hf hp
      exact .inr ⟨hb16, hs⟩
    · exact .inl (he.prov_off ((h.blocks r hb).2 p hp))
  have hrt : RtPre c.rt N σc d := by
    have h0 : RtPre c.rt (N + j) c.σ c.m0 := hN ▸ he.rt
    refine RtPre.at_frame h0 h.frame (fun p hp ↦ ?_) hr
    rw [hN]
    exact hp.elim (fun h' ↦ (he.oldLine_off h').1) fun h' ↦ (he.psBytes_off (proofB_ps h')).1
  refine ⟨hrt, hdf, by have := he.rsp16; omega,
    h.ps, fun i hi ↦ ?_, fun r hr ↦ ?_, hpw, fun p hp ↦ ?_, fun p hp ↦ ?_, hrc_nw, nw3,
    fun p hp ↦ ?_, he.gotApart.2, hpool, h.disp, fun q hq hs ↦ ?_⟩
  · -- The round constants keep their values.
    have hmap : (c.m0.dmem.get? (rcAddr + BitVec.ofNat 64 i)).isSome := by
      rw [he.rc i hi]; rfl
    have hp := inRange_of_lt rcAddr (n := rcSize) (by rw [rcBytes_len] at hi; exact hi)
    rw [h.get_eq (he.rc_not_prov hp) (fun hw ↦ ?_) (fun ho ↦ not_inRange_of_apart
        (hopL _ (.head _)) nw1 hrc_nw hp ho) hmap]
    · exact he.rc i hi
    · rcases hw with hw | hw | hw
      · exact hrc_stack _ hp hw
      · exact hrc_ps _ hp hw
      · exact he.objX _ (.inr (.inl hp)) (.inl hw)
  · -- A region of `rs`: not wrapping, data memory.
    rcases hrs r hr with rfl | hf | hb
    · exact ⟨nw1, fun i hi ↦ hk _ (he.outMap i hi)⟩
    · exact ⟨he.framePiece_noWrap hf, fun i hi ↦ by
        have hp := inRange_of_lt r.1 hi
        exact hk _ (he.stack_mapped (he.framePiece_bytes hf hp).1)⟩
    · obtain ⟨hm, hnw, -, -⟩ := hla.2.2 r (h.blocks r hb).1
      exact ⟨hnw, hm⟩
  · -- A byte of a region of `rs`.
    obtain ⟨r, hr, hp⟩ := hp
    have hcl := hrs r hr
    refine ⟨fun hs ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_, fun hq ↦ ?_, fun ho ↦ ?_, ?_⟩
    · obtain ⟨hs0, hlt⟩ := hcs p hs
      rcases hreg r hr p hp with h' | ⟨h', -⟩
      · exact h' hs0
      · omega
    · rcases hcl with rfl | hf | hb
      · exact not_inRange_of_apart (hopL _ (.head _)) nw1 hrc_nw hq hp
      · exact hrc_stack p hq (he.framePiece_bytes hf hp).1
      · exact he.rc_not_prov hq ((h.blocks r hb).2 p hp)
    · rcases hcl with rfl | hf | hb
      · exact not_inRange_of_apart a13 nw1 nw3 hq hp
      · exact (he.psBytes_off (.inl hq)).1 (he.framePiece_bytes hf hp).1
      · exact (h.blOff r hb p hp).2.1 hq
    · rcases hcl with rfl | hf | hb
      · rcases hT_blocks hq with hq | ⟨b, hb, hin⟩
        · exact he.opening_not_prov hp (h.pvFrom p hq)
        · exact not_inRange_of_apart (hopL b (.tail _ (.tail _ hb))) nw1
            (hnwL b (.tail _ (.tail _ hb))) hin hp
      · exact hps_off p (.inr hq) (he.framePiece_bytes hf hp).1
      · exact (h.blOff r hb p hp).2.2 hq
    · rcases hcl with rfl | hf | hb
      · exact he.opening_not_prov hp (h.born (.inl ho))
      · exact he.prov_off (h.born (.inl ho)) (he.framePiece_bytes hf hp).1
      · exact live_not_own hla (h.blocks r hb).1 hp ho
    · rcases hcl with rfl | hf | hb
      · exact gotApart_one he.gotApart.1 hp
      · intro l hl i hi hq
        exact he.rt.2.2.2.2.2 l hl i hi (eq_of_inRange_one hq ▸ (he.framePiece_bytes hf hp).1)
      · intro l hl i hi hq
        exact (Frame.live_off h.frame (h.blocks r hb).1 hp).2 l hl i hi (eq_of_inRange_one hq).symm
  · -- The transcript and its blocks: off the callee's stack and the round constants.
    exact ⟨fun hs ↦ hps_off p hp (hcs p hs).1, fun hq ↦ hp.elim (hrc_ps p hq) (hrc_blk p hq)⟩
  · -- The round constants and the transcript: off the callee's stack, none of the runtime's.
    rcases hp with hp | hp
    · exact ⟨fun hs ↦ hrc_stack p hp (hcs p hs).1, fun ho ↦ he.rc_not_prov hp (h.born (.inl ho))⟩
    · exact ⟨fun hs ↦ hps_off p (.inl hp) (hcs p hs).1,
        fun ho ↦ he.ps_not_prov hp (h.born (.inl ho))⟩
  · -- Nothing shared with the dispatch.
    rcases hq with hq | hq | hq | ⟨r, hr, hp⟩ | hq
    · exact h.stackX q (.inl (hcs q hq).1) hs
    · rcases h.shared hs with hs | hs
      · exact he.objX q (.inr (.inl hq)) hs
      · exact he.rc_not_prov hq hs
    · exact h.stackX q (.inr (.inl hq)) hs
    · rcases hrs r hr with rfl | hf | hb
      · rcases h.shared hs with hs | hs
        · exact he.objX q (.inl hp) hs
        · exact he.opening_not_prov hp hs
      · exact h.stackX q (.inl (he.framePiece_bytes hf hp).1) hs
      · exact (h.blOff r hb q hp).1 hs
    · exact h.stackX q (.inr (.inr hq)) hs

end

end ProverX64V3Clmul.KeccakGkr.Prove
