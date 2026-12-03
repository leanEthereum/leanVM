/-
  Rv64mcFaithful.ProofF.Keccak.Open.POk

  **`OkGoal`: `keccak::open`'s `Ok` exit** (labels 1811 to 1850, then the epilogue): the row copied into the result
  (`memcpy`), the slot's `Vec` and the value written after it, the two kernels freed (each an inlined
  `__rust_dealloc`: `deallocate` and `used -=`), the return with `Model.openRust`'s value (`openRust_some`).

  `ok_tail` runs from the second free (label 1839), `ok_mid` from the first (label 1829), `ok_proof` from the exit.

  ## Main definitions

  * `OkRes`

  ## Main results

  * `evec_blk`, `OkRes.keep`, `tr_stepO`, `ok_tail`, `ok_mid`, `ok_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Keccak.Open.ModelC
import Rv64mcFaithful.ProofF.Keccak.Open.PRet
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-- **A nonempty `Vec<E>`'s one block**: its capacity word, its pointer word, the block at the pointer of
`16 cap` bytes. -/
theorem evec_blk {M : MachineState} {a : Word} {xs : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a xs bs) (hne : xs ≠ []) :
    ∃ cap b, bs = [b] ∧ M.getMem a = BitVec.ofNat 64 cap ∧ (M.getMem (a + 8#64)).toNat = b.addr ∧
      b.size = alignSize (16 * cap) ∧ 0 < cap ∧ cap < 2 ^ 60 := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, -, hle, -, hpn, hbuf, hebs, hel, rfl⟩ := h
  have hlen : 0 < xs.length := List.length_pos_iff.2 hne
  have hfl : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  simp only [GenF.Layouts.E.byteSize] at hpn hbuf
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  refine ⟨cap, b, by simp [hfl], ?_, ?_, hbs, by omega, by omega⟩
  · simpa [GenF.Layouts.Vec.cap] using hc
  · rw [hba, ← hp]

/-- **The `Ok` result's fields** at `a0`, as `OpenPost` reads them: the first word not the niche, the slot's `Vec`
owning `bS`, the row after it, the value at `+ 0x418`. -/
def OkRes (X : Ctx) (slot row : List E) (v' : E) (M : MachineState) (bS : List Hole) : Prop :=
  M.getMem (X.regs .x10) ≠ BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag ∧
    EVecAtH M (X.regs .x10) (slot.map Model.limbs) bS ∧ EListAtH M (X.regs .x10 + 0x18#64) (row.map Model.limbs) ∧
    EAtH M (X.regs .x10 + 0x418#64) (Model.limbs v')

/-- **The result kept** by a change below the stack top that misses the slot's blocks. -/
theorem OkRes.keep {X : Ctx} (G : Geo X) {slot row : List E} {v' : E} {M M' : MachineState} {bS : List Hole}
    {W : Word → Prop} (h : OkRes X slot row v' M bS) (hk : FrameW W M M') (hW : ∀ a, W a → a.toNat < X.top.toNat)
    (hb : ∀ b ∈ bS, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) (hrl : row.length = 64) :
    OkRes X slot row v' M' bS := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨-, ⟨-, -, -, -, -, hx10a, -⟩, hx10, hx10', -⟩ := G.pre
  rw [G.x2] at hx10
  simp only [GenF.Layouts.ResultLayerOut.byteSize] at hx10'
  have e : ∀ k, k < 1064 → (X.regs .x10 + BitVec.ofNat 64 k).toNat = (X.regs .x10).toNat + k := fun k hk =>
    Rv64mc.toNat_add_ofNat (by omega)
  have nw : ∀ k, k < 1064 → ¬ W (X.regs .x10 + BitVec.ofNat 64 k) := fun k hk hw => by
    have := hW _ hw; rw [e k hk] at this; omega
  have kp : ∀ y : Word, (X.regs .x10).toNat ≤ y.toNat → y.toNat < (X.regs .x10).toNat + 1064 →
      M'.getMem y = M.getMem y := fun y h1 h2 => hk y fun hw => by have := hW y hw; omega
  refine ⟨?_, EVecAtH.keep h1 hk ⟨nw 0 (by decide), nw 8 (by decide), nw 16 (by decide)⟩ hb, ?_, ?_⟩
  · rw [kp _ le_rfl (by omega)]; exact h0
  · refine ⟨h2.1, fun k hk' => EAtH.keep (fun y h1 h2 => kp y ?_ ?_) (h2.2 k hk') ?_⟩
    · have := e (0x18 + 16 * k) (by simp at hk'; omega)
      rw [show X.regs .x10 + 0x18#64 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) =
        X.regs .x10 + BitVec.ofNat 64 (0x18 + 16 * k) by
          rw [BitVec.add_assoc, ofNat_add_ofNat]] at h1
      omega
    · have := e (0x18 + 16 * k) (by simp at hk'; omega)
      rw [show X.regs .x10 + 0x18#64 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) =
        X.regs .x10 + BitVec.ofNat 64 (0x18 + 16 * k) by
          rw [BitVec.add_assoc, ofNat_add_ofNat]] at h2
      simp at hk'; omega
    · have := e (0x18 + 16 * k) (by simp at hk'; omega)
      rw [show X.regs .x10 + 0x18#64 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) =
        X.regs .x10 + BitVec.ofNat 64 (0x18 + 16 * k) by
          rw [BitVec.add_assoc, ofNat_add_ofNat]]
      simp at hk'; omega
  · have := e 0x418 (by decide)
    exact EAtH.keep (fun y h1 h2 => kp y (by omega) (by omega)) h3 (by omega)

/-- **The transcript kept by an allocator step** of `open`'s frame that keeps the entry's blocks in use. -/
theorem tr_stepO (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {M M' : MachineState}
    {t : Model.TState} {lv : List Hole} (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) (hk : FrameW (StepW X.env lv X.sp) M M')
    (hlv : ∀ c ∈ X.live, c ∈ lv) :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
  obtain ⟨-, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, -, -, h11, -⟩ := G.pre
  rw [G.x2] at h11 hrq
  have hlo := G.lo
  have hsp := G.sp
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have hsw : ∀ x : Word, StepW X.env lv X.sp x → x.toNat < X.sp.toNat ∧
      (X.env.alloc.bottom ≤ x.toNat → x.toNat < X.env.alloc.top → ∀ c ∈ lv, ¬ c.Mem x.toNat) := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨h2, fun _ h => by omega⟩
    · exact h.elim
    · exact ⟨by omega, fun h _ => by omega⟩
    · exact ⟨by omega, fun _ _ c hc hm => h3 ⟨c, hc, by simp, hm⟩⟩
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    have := (hsw _ hx).1
    have hnw := hT.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    simp only [GenF.Layouts.Transcript.proof] at this; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · have := (hsw _ hx).1; omega
  · rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2 hoff hrq
    rcases hx with ⟨hs1, hs2⟩ | h | ⟨hs1, hs2⟩ | ⟨hs1, hs2, hs3⟩
    · rcases hrq with h0 | ⟨-, h5 | h5⟩
      · simp at h0
      · omega
      · omega
    · exact h.elim
    · rcases hoff with h0 | ⟨-, h3 | h3⟩ | ⟨b, hb, h3, h4⟩
      · simp at h0
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb)
        omega
    · rcases hoff with h0 | ⟨h3 | h3, -⟩ | ⟨b, hb, h3, h4⟩
      · simp at h0
      · omega
      · rw [hae] at h3 hs1 hs2; simp only [AllocEnv.image] at h3 hs1 hs2; omega
      · have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb)
        exact hs3 ⟨b, hlv b hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩
  · have := hT.proof.heap b hb
    unfold InHeapB at this
    have h8 := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) (hbl b hb))
    exact (hsw _ hx).2 (by omega) (by omega) b (hlv b (hbl b hb)) ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- The top bound every cut after `sumcheck` keeps (`Mid`'s). -/
abbrev midD (X : Ctx) : Nat := X.a24 + scD X.sb + ekD (X.c.point.length - X.pb) + ekD X.sb

set_option rv_sym.heap true in
/-- **From the second free** (label 1839): the segments kernel freed, the return. -/
theorem ok_tail (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {slot : List E} {v' : E} {t' : Model.TState} {bS bg : List Hole} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest)
    (hFr : Fr X r M) (hAl : Al X M) (h8 : r .x8 = 0xa0002008#64) (hH : Hp X M (bg ++ bS ++ X.live) (midD X))
    (hvg : EVecAtH M (X.at_ 0x2d8) (X.S.map Model.limbs) bg)
    (hS : ∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb)
    (hrun : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t'))
    (hres : OkRes X slot (Model.openRow X.S (Model.eqKernelRust slot) X.W X.first X.count) v' M bS)
    (hTr : TranscriptAtH X.env M (X.regs .x11) t' X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) :
    AtO p i Q ret X.top rest 3678 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hp := F.hp
  have hL := F.hL
  obtain ⟨g, hat, hhi⟩ := hH
  have hFree := Drop.VecVecForm.free_contract hae F.hD g (bg ++ bS ++ X.live) 
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  have h40 : M.getMem (X.sp + 64#64) = 0xa0002010#64 := hAl.2
  have hSne : X.S ≠ [] := by
    have := eqKernelRust_length (pt := X.c.point.drop X.pb) (by
      have := hE.tail
      simp only [List.length_drop]; unfold tailOf at this; unfold Ctx.pb; omega)
    intro h
    unfold Ctx.S at h
    rw [h, List.length_nil] at this
    have h2 := Nat.two_pow_pos (List.drop X.pb X.c.point).length
    omega
  obtain ⟨cap, bgb, rfl, hc0, hp0, hsz, hcap0, hcap⟩ := evec_blk hvg (by simpa using hSne)
  have hR := And.intro hFr.1 h8
  have hsp := G.sp
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  have a736 : X.sp + 736#64 = X.at_ 728 + 8#64 := by simp only [Ctx.at_, BitVec.add_assoc]; rfl
  have hshl : alignSize (M.getMem (X.sp + 728#64) <<< 4).toNat = bgb.size := by
    rw [show X.sp + 728#64 = X.at_ 728 from rfl, hc0, shl4 (by rw [BitVec.toNat_ofNat]; omega), hsz,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk := block_heap ⟨g, hat, hhi⟩ (b := bgb) (by simp)
  obtain ⟨i1, -⟩ := imgFacts hae
  rv_symTH hp stop [3730] with [hL] using [hFree bgb]
  · -- the capacity is not zero
    exfalso
    rw [show X.sp + 728#64 = X.at_ 728 from rfl, hc0] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  · exact (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · refine Drop.VecVecForm.freePre_intro hat (by simp) ?_ ?_ ?_ ?_
    · rv_mem; exact h40
    · rv_mem; rw [a736]; exact hp0
    · rv_mem; rfl
    · rv_mem; exact hshl
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hat (b := bgb) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h40, i1]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [a736]; exact hp0)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hshl)
      hret1_14 hret1_16 (a := 0xa0002008#64) (by rw [i1]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, List.cons_append,
      List.erase_cons_head] at hA4 hF4
    have hlt : ∀ a, StepW X.env (bS ++ X.live) X.sp a → a.toNat < X.top.toNat := fun a h => by
      have := (stepW_fr (G trivial) (h.mono (fun b hb => by simp [hb]) le_rfl)).2.1
      have hl := X.env.layout
      rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    have hTr' := tr_stepO hTK (G trivial) hae hTr hq hF4 (fun c hc => by simp [hc])
    refine ret_of rfl F (hE' trivial) hk (Fr.keep_gen (G trivial) (hFr trivial) hF4
      (fun a h => stepW_fr (G trivial) (h.mono (fun b hb => by simp [hb]) le_rfl))
      (by rw [MachineState.code_setMem, hret1_17]) (by simp only [Tactic.rf]))
      ⟨_, bS ++ X.live, hA4, ⟨fun b hb _ => by simp [hb], fun b hb hbl => ?_⟩, ?_⟩
    · rcases List.mem_append.1 hb with hb | hb
      · have := (hS b hb).2; unfold openD; unfold Ctx.a24 Ctx.sb at this; omega
      · exact absurd hb hbl
    unfold OpenPost
    rw [openRust_some (s := shapeOf X.regs) (c := X.c) (first := (X.regs .x15).toNat)
      (count := (X.regs .x16).toNat) hrun]
    obtain ⟨r0, r1, r2, r3⟩ := OkRes.keep (G trivial) hres hF4 hlt (fun b hb x h1 h2 hx => by
      rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · have := block_heap ⟨g, hat, hhi⟩ (b := b) (by simp [hb]); have := X.env.layout; omega
      · exact h.elim
      · have := block_heap ⟨g, hat, hhi⟩ (b := b) (by simp [hb]); have := X.env.alloc_ok
        unfold AllocEnv.Ok at this; omega
      · exact h5 ⟨b, by simp [hb], List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩)
      (rowSeg_length _ _ _ _ _)
    exact ⟨r0, ⟨bS, List.Perm.refl _, fun b hb => (hS b hb).1, r1⟩, r2, r3, hTr'.1, hTr'.2⟩

/-- A frame word is outside an allocator step's write set. -/
theorem frame_nstep {X : Ctx} (G : Geo X) {lv : List Hole} {o k : Nat} (ho : o + k < 0x770)
    (hl : ∀ b ∈ X.live, b ∈ lv) : ¬ StepW X.env lv X.sp (X.at_ o + BitVec.ofNat 64 k) := fun h => by
  have := (stepW_fr G (h.mono hl le_rfl)).2.1
  have := G.at_off ho
  have := G.sp
  have := G.lo
  omega

set_option rv_sym.heap true in
/-- **From the first free** (label 1829): the slots kernel freed, to the second free. -/
theorem ok_mid (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {slot : List E} {v' : E} {t' : Model.TState} {bS bt bg : List Hole} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest)
    (hFr : Fr X r M) (hAl : Al X M) (h8 : r .x8 = 0xa0002008#64) (h13 : r .x13 = M.getMem (X.at_ 0x6f0))
    (hH : Hp X M (bt ++ bg ++ bS ++ X.live) (midD X))
    (hvt : EVecAtH M (X.at_ 0x6f0) ((Model.eqKernelRust slot).map Model.limbs) bt)
    (hvg : EVecAtH M (X.at_ 0x2d8) (X.S.map Model.limbs) bg)
    (hS : ∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb)
    (hrun : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t'))
    (hres : OkRes X slot (Model.openRow X.S (Model.eqKernelRust slot) X.W X.first X.count) v' M bS)
    (hTr : TranscriptAtH X.env M (X.regs .x11) t' X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) :
    AtO p i Q ret X.top rest 3658 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hp := F.hp
  have hL := F.hL
  obtain ⟨g, hat, hhi⟩ := hH
  have hFree := Drop.VecVecForm.free_contract hae F.hD g (bt ++ bg ++ bS ++ X.live)
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  have h40 : M.getMem (X.sp + 64#64) = 0xa0002010#64 := hAl.2
  have hTne : Model.eqKernelRust slot ≠ [] := by
    have hsl := sumcheck_length hrun
    have hsb := slotBits_le (shapeOf X.regs)
    simp only [List.length_replicate] at hsl
    unfold Ctx.sb at hsl
    have := eqKernelRust_length (pt := slot) (by omega)
    intro h
    rw [h, List.length_nil] at this
    have h2 := Nat.two_pow_pos slot.length
    omega
  obtain ⟨cap, btb, rfl, hc0, hp0, hsz, hcap0, hcap⟩ := evec_blk hvt (by simpa using hTne)
  have hR := And.intro hFr.1 (And.intro h8 h13)
  have hsp := G.sp
  have a1784 : X.sp + 1784#64 = X.at_ 1776 + 8#64 := by simp only [Ctx.at_, BitVec.add_assoc]; rfl
  have hshl : alignSize (M.getMem (X.at_ 1776) <<< 4).toNat = btb.size := by
    rw [hc0, shl4 (by rw [BitVec.toNat_ofNat]; omega), hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i1, -⟩ := imgFacts hae
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [3678] with [hL] using [hFree btb]
  · -- the capacity is not zero
    exfalso
    rw [hc0] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    simp at this; omega
  · exact (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · refine Drop.VecVecForm.freePre_intro hat (by simp) ?_ ?_ ?_ ?_
    · rv_mem; exact h40
    · rv_mem; rw [a1784]; exact hp0
    · rv_mem; rfl
    · rv_mem; exact hshl
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hae) hat (b := btb) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h40, i1]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [a1784]; exact hp0)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hshl)
      hret1_14 hret1_16 (a := 0xa0002008#64) (by rw [i1]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, List.cons_append,
      List.erase_cons_head] at hA4 hF4
    have hl : ∀ b ∈ X.live, b ∈ bg ++ bS ++ X.live := fun b hb => by simp [hb]
    have hlt : ∀ a, StepW X.env (bg ++ bS ++ X.live) X.sp a → a.toNat < X.top.toNat := fun a h => by
      have := (stepW_fr (G trivial) (h.mono hl le_rfl)).2.1
      have hl := X.env.layout
      rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    have hnb : ∀ b ∈ bg ++ bS, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
        ¬ StepW X.env (bg ++ bS ++ X.live) X.sp x := fun b hb x h1 h2 hx => by
      have hb' : b ∈ [btb] ++ bg ++ bS ++ X.live := by
        rcases List.mem_append.1 hb with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
        · exact List.mem_append_left _ (List.mem_append_right _ h)
      rcases hx with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · have := block_heap ⟨g, hat, hhi⟩ hb'; have := X.env.layout; omega
      · exact h.elim
      · have := block_heap ⟨g, hat, hhi⟩ hb'; have := X.env.alloc_ok
        unfold AllocEnv.Ok at this; omega
      · exact h5 ⟨b, List.mem_append_left _ hb, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
    have hTr' := tr_stepO hTK (G trivial) hae hTr hq hF4 hl
    have hsl : ∀ o, o < 0x770 → ¬ StepW X.env (bg ++ bS ++ X.live) X.sp (X.at_ o) := fun o ho => by
      simpa using frame_nstep (G trivial) (o := o) (k := 0) (by omega) hl
    refine ok_tail hTK rfl F (hE' trivial) hk (Fr.keep_gen (G trivial) (hFr trivial) hF4
      (fun a h => stepW_fr (G trivial) (h.mono hl le_rfl))
      (by rw [MachineState.code_setMem, hret1_17]) (by simp only [Tactic.rf]))
      ⟨(hF4 _ (hsl 0x38 (by norm_num))).trans hAl.1, (hF4 _ (hsl 0x40 (by norm_num))).trans hAl.2⟩
      (by simp only [Tactic.rf])
      ⟨_, hA4, le_trans (Canon.dealloc_hi hat.1.2.2.1 (b := btb) (by simp) hd) hhi⟩
      (EVecAtH.keep hvg hF4 ⟨frame_nstep (G trivial) (by norm_num) hl, frame_nstep (G trivial) (by norm_num) hl,
        frame_nstep (G trivial) (by norm_num) hl⟩ fun b hb => hnb b (List.mem_append_left _ hb))
      hS hrun (OkRes.keep (G trivial) hres hF4 hlt (fun b hb => hnb b (List.mem_append_right _ hb))
        (rowSeg_length _ _ _ _ _))
      hTr'.1 hTr'.2

/-- **A `Vec<E>`'s header moved**: the three header words at `a'` those at `a`, its blocks' words kept. -/
theorem evec_move {M M' : MachineState} {a a' : Word} {xs : List (Word × Word)} {bs : List Hole}
    (h : EVecAtH M a xs bs) (h0 : M'.getMem a' = M.getMem a) (h8 : M'.getMem (a' + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (a' + 16#64) = M.getMem (a + 16#64))
    (hb : ∀ b ∈ bs, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → M'.getMem y = M.getMem y) :
    EVecAtH M' a' xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hcap, hpn, hbuf, hebs, hel, rfl⟩ := h
  refine ⟨cap, ptr, buf, ebs, ?_, ?_, ?_, hle, hcap, hpn, hbuf, hebs, fun k hk hk' => ?_, rfl⟩
  · simp only [BitVec.add_zero] at hc ⊢; rw [h0]; exact hc
  · exact h8.trans hp
  · exact h16.trans hl
  · obtain ⟨he, heb⟩ := hel k hk hk'
    refine ⟨EAtH.keep (fun y h1 h2 => ?_) he ?_, heb⟩
    · simp only [GenF.Layouts.E.byteSize] at hpn hbuf h1 h2
      rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
      · omega
      · have := le_alignSize (16 * cap)
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
        exact hb b (by simp) y (by omega) (by omega)
    · simp only [GenF.Layouts.E.byteSize] at hpn ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- **The transcript kept** by a change in the callee's stack and the result slot (`memcpy` and the result's
stores): `TranscSlotPre` puts the slot apart from the transcript, its `Proof` and its blocks. -/
theorem tr_okW (hTK : TrKeepT) {X : Ctx} (G : Geo X) {M M' : MachineState} {t : Model.TState} {W : Word → Prop}
    (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) (hk : FrameW W M M')
    (hW : ∀ a, W a → (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 1064)) :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) := by
  obtain ⟨-, ⟨hbl, ⟨-, -, hrq, -⟩, -, -, -, h8, -, hapT, hapP, hapB⟩, hx10, -, h11, -⟩ := G.pre
  rw [G.x2] at h11 hrq hx10
  have hlo := G.lo
  have hsp := G.sp
  have hl := X.env.layout
  unfold Spec.Transcript.Apart at hapT hapP hapB
  simp only [GenF.Layouts.ResultLayerOut.byteSize, GenF.Layouts.Transcript.byteSize,
    GenF.Layouts.Proof.byteSize] at hapT hapP hapB hrq
  have hnw := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hnw
  have hpq : proofAddr M' (X.regs .x11) = proofAddr M (X.regs .x11) := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    have hx' := hW _ hx
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx'
    simp only [GenF.Layouts.Transcript.proof] at hx'
    rcases hx' with h | h <;> omega
  refine ⟨hTK _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize] at h2
    rcases hW _ hx with h | h <;> omega
  · rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    rcases hW _ hx with h | h
    · rcases hrq with h0 | ⟨-, h5 | h5⟩
      · simp at h0
      · omega
      · omega
    · omega
  · have hb' := hbl b hb
    have h8b := (block_heap (δ := 0) (by obtain ⟨g, hat, -, hhi⟩ := G.heap; exact ⟨g, hat, by omega⟩) hb')
    have ha := hapB b hb
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ha
    rcases hW _ hx with h | h <;> omega

set_option rv_sym.heap true in
/-- **`OkGoal`**: the row copied, the slot's `Vec` and the value written, the two kernels freed, the return. -/
theorem ok_proof (hTK : TrKeepT) : OkGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' r M he F hE hk hOk
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  obtain ⟨hFr, hAl, ⟨bS, bSeg, bT, hMid⟩, hrow⟩ := hOk
  subst he
  have hp := F.hp
  have hL := F.hL
  have hMc := F.hMc
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomC
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have htop : 0x770 ≤ X.top.toNat := by have := F.roomD; omega
  have hres : M.getMem (X.sp + 48#64) = X.regs .x10 := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, ⟨-, -, -, -, -, hx10a, -⟩, hx10, hx10', -⟩ := G.pre
  rw [G.x2] at hx10
  simp only [GenF.Layouts.ResultLayerOut.byteSize] at hx10'
  have hRA : (M.getMem (X.sp + 48#64)).toNat = (X.regs .x10).toNat := by rw [hres]
  have eR : ∀ k, k < 1064 → (M.getMem (X.sp + 48#64) + BitVec.ofNat 64 k).toNat = (X.regs .x10).toNat + k :=
    fun k hk => by rw [hres]; exact Rv64mc.toNat_add_ofNat (by omega)
  have ns0_32 : M.getMem (X.sp + 48#64) ≠ X.sp + 32#64 :=
    ne_toNat (by rw [hRA, fr_toNat htop (o := 32) (by norm_num)]; omega)
  have ns0_40 : M.getMem (X.sp + 48#64) ≠ X.sp + 40#64 :=
    ne_toNat (by rw [hRA, fr_toNat htop (o := 40) (by norm_num)]; omega)
  have ns0_16 : M.getMem (X.sp + 48#64) ≠ X.sp + 16#64 :=
    ne_toNat (by rw [hRA, fr_toNat htop (o := 16) (by norm_num)]; omega)
  have ns0_8 : M.getMem (X.sp + 48#64) ≠ X.sp + 8#64 :=
    ne_toNat (by rw [hRA, fr_toNat htop (o := 8) (by norm_num)]; omega)
  have ns0_56 : M.getMem (X.sp + 48#64) ≠ X.sp + 56#64 :=
    ne_toNat (by rw [hRA, fr_toNat htop (o := 56) (by norm_num)]; omega)
  have ns8_40 : M.getMem (X.sp + 48#64) + 8#64 ≠ X.sp + 40#64 :=
    ne_toNat (by rw [eR 8 (by norm_num), fr_toNat htop (o := 40) (by norm_num)]; omega)
  have ns8_16 : M.getMem (X.sp + 48#64) + 8#64 ≠ X.sp + 16#64 :=
    ne_toNat (by rw [eR 8 (by norm_num), fr_toNat htop (o := 16) (by norm_num)]; omega)
  have ns8_8 : M.getMem (X.sp + 48#64) + 8#64 ≠ X.sp + 8#64 :=
    ne_toNat (by rw [eR 8 (by norm_num), fr_toNat htop (o := 8) (by norm_num)]; omega)
  have ns8_56 : M.getMem (X.sp + 48#64) + 8#64 ≠ X.sp + 56#64 :=
    ne_toNat (by rw [eR 8 (by norm_num), fr_toNat htop (o := 56) (by norm_num)]; omega)
  have ns16_16 : M.getMem (X.sp + 48#64) + 16#64 ≠ X.sp + 16#64 :=
    ne_toNat (by rw [eR 16 (by norm_num), fr_toNat htop (o := 16) (by norm_num)]; omega)
  have ns16_8 : M.getMem (X.sp + 48#64) + 16#64 ≠ X.sp + 8#64 :=
    ne_toNat (by rw [eR 16 (by norm_num), fr_toNat htop (o := 8) (by norm_num)]; omega)
  have ns16_56 : M.getMem (X.sp + 48#64) + 16#64 ≠ X.sp + 56#64 :=
    ne_toNat (by rw [eR 16 (by norm_num), fr_toNat htop (o := 56) (by norm_num)]; omega)
  have ns1048_8 : M.getMem (X.sp + 48#64) + 1048#64 ≠ X.sp + 8#64 :=
    ne_toNat (by rw [eR 1048 (by norm_num), fr_toNat htop (o := 8) (by norm_num)]; omega)
  have ns1048_56 : M.getMem (X.sp + 48#64) + 1048#64 ≠ X.sp + 56#64 :=
    ne_toNat (by rw [eR 1048 (by norm_num), fr_toNat htop (o := 56) (by norm_num)]; omega)
  have ns1056_56 : M.getMem (X.sp + 48#64) + 1056#64 ≠ X.sp + 56#64 :=
    ne_toNat (by rw [eR 1056 (by norm_num), fr_toNat htop (o := 56) (by norm_num)]; omega)
  have hsp := G.sp
  have hR := hFr.1
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hMid : True → Mid X slot v' t' M bS bSeg bT := fun _ => hMid
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [3658] with [hL] using [hMc]
  · exact (hFr trivial).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · right
    rw [fr_toNat htop (o := 752) (by norm_num), show (1024#64 : Word).toNat = 1024 from rfl]
    refine ⟨?_, .inr (by omega)⟩
    rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · obtain ⟨hrun, hvS, hv1, hv2, hvSeg, hvT, hf1, hf2, ⟨g, hat, hhi⟩, hTr, hq, -, -⟩ := hMid trivial
    -- what the copy and the stores write
    have hlo := X.env.layout
    have hFm : FrameW (fun a => (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
        ((X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 1064)) M m1 := fun a ha =>
      hret1_14 a fun hs => ha (by
        rcases hs with h | h
        · exact .inl h
        · rw [eR 24 (by norm_num), show (1024#64 : Word).toNat = 1024 from rfl] at h
          exact .inr ⟨by omega, by omega⟩)
    have hFc := ((((hFm.setMem (a := M.getMem (X.sp + 48#64)) (v := M.getMem (X.sp + 24#64))
      (.inr ⟨by rw [hRA], by rw [hRA]; omega⟩)).setMem (a := M.getMem (X.sp + 48#64) + 8#64)
      (v := M.getMem (X.sp + 32#64))
      (.inr ⟨by rw [eR 8 (by norm_num)]; omega, by rw [eR 8 (by norm_num)]; omega⟩)).setMem
      (a := M.getMem (X.sp + 48#64) + 16#64) (v := M.getMem (X.sp + 40#64))
      (.inr ⟨by rw [eR 16 (by norm_num)]; omega, by rw [eR 16 (by norm_num)]; omega⟩)).setMem
      (a := M.getMem (X.sp + 48#64) + 1048#64) (v := M.getMem (X.sp + 16#64))
      (.inr ⟨by rw [eR 1048 (by norm_num)]; omega, by rw [eR 1048 (by norm_num)]; omega⟩)).setMem
      (a := M.getMem (X.sp + 48#64) + 1056#64) (v := M.getMem (X.sp + 8#64))
      (.inr ⟨by rw [eR 1056 (by norm_num)]; omega, by rw [eR 1056 (by norm_num)]; omega⟩)
    have nWf : ∀ o, o < 0x770 → ¬ ((X.env.stackLimit.toNat ≤ (X.at_ o).toNat ∧ (X.at_ o).toNat < X.sp.toNat) ∨
        ((X.regs .x10).toNat ≤ (X.at_ o).toNat ∧ (X.at_ o).toNat < (X.regs .x10).toNat + 1064)) := fun o ho h => by
      rw [at_toNat htop ho] at h; omega
    have nWb : ∀ b ∈ bT ++ bSeg ++ bS ++ X.live, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
        ¬ ((X.env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < X.sp.toNat) ∨
          ((X.regs .x10).toNat ≤ x.toNat ∧ x.toNat < (X.regs .x10).toNat + 1064)) := fun b hb x h1 h2 h => by
      have := block_heap ⟨g, hat, hhi⟩ hb; omega
    have nWh : ∀ (o k : Nat), o + k < 0x770 → ¬ ((X.env.stackLimit.toNat ≤ (X.at_ o + BitVec.ofNat 64 k).toNat ∧
        (X.at_ o + BitVec.ofNat 64 k).toNat < X.sp.toNat) ∨ ((X.regs .x10).toNat ≤ (X.at_ o + BitVec.ofNat 64 k).toNat ∧
        (X.at_ o + BitVec.ofNat 64 k).toNat < (X.regs .x10).toNat + 1064)) := fun o k ho h => by
      rw [(G trivial).at_off ho] at h; omega
    have hlt : ∀ k, k < 1064 → (M.getMem (X.sp + 48#64) + BitVec.ofNat 64 k).toNat < 2 ^ 64 := fun k _ =>
      BitVec.isLt _
    -- the chain's reads
    have ne1 : ∀ j k, j < 1064 → k < 1064 → j ≠ k →
        M.getMem (X.sp + 48#64) + BitVec.ofNat 64 j ≠ M.getMem (X.sp + 48#64) + BitVec.ofNat 64 k :=
      fun j k hj hk hjk => ne_toNat (by rw [eR j hj, eR k hk]; omega)
    have ne0 : ∀ k, k < 1064 → k ≠ 0 → M.getMem (X.sp + 48#64) + BitVec.ofNat 64 k ≠ M.getMem (X.sp + 48#64) :=
      fun k hk hk0 => ne_toNat (by rw [eR k hk, hRA]; omega)
    have neY : ∀ (y : Word) k, k < 1064 → (y.toNat < (X.regs .x10).toNat + k ∨ (X.regs .x10).toNat + k < y.toNat) →
        M.getMem (X.sp + 48#64) + BitVec.ofNat 64 k ≠ y := fun y k hk h => ne_toNat (by rw [eR k hk]; omega)
    have neY0 : ∀ (y : Word), (y.toNat < (X.regs .x10).toNat ∨ (X.regs .x10).toNat < y.toNat) →
        M.getMem (X.sp + 48#64) ≠ y := fun y h => ne_toNat (by rw [hRA]; omega)
    have rdRA : (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem (X.regs .x10) =
          M.getMem (X.sp + 24#64) := by
      rw [← hres, MachineState.getMem_setMem_ne (ne0 1056 (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne0 1048 (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne0 16 (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne0 8 (by norm_num) (by norm_num)).symm, MachineState.getMem_setMem_eq]
    have rd8 : (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem (X.regs .x10 + 8#64) =
          M.getMem (X.sp + 32#64) := by
      rw [← hres, MachineState.getMem_setMem_ne (ne1 1056 8 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne1 1048 8 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne1 16 8 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_eq]
    have rd16 : (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem (X.regs .x10 + 16#64) =
          M.getMem (X.sp + 40#64) := by
      rw [← hres, MachineState.getMem_setMem_ne (ne1 1056 16 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_ne (ne1 1048 16 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_eq]
    have rd1048 : (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem (X.regs .x10 + 1048#64) =
          M.getMem (X.sp + 16#64) := by
      rw [← hres, MachineState.getMem_setMem_ne (ne1 1056 1048 (by norm_num) (by norm_num) (by norm_num)).symm,
        MachineState.getMem_setMem_eq]
    have rd1056 : (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem (X.regs .x10 + 1056#64) =
          M.getMem (X.sp + 8#64) := by
      rw [← hres, MachineState.getMem_setMem_eq]
    have rdY : ∀ y : Word, (X.regs .x10).toNat + 24 ≤ y.toNat → y.toNat < (X.regs .x10).toNat + 1048 →
        (((((m1.setMem (M.getMem (X.sp + 48#64)) (M.getMem (X.sp + 24#64))).setMem
        (M.getMem (X.sp + 48#64) + 8#64) (M.getMem (X.sp + 32#64))).setMem (M.getMem (X.sp + 48#64) + 16#64)
        (M.getMem (X.sp + 40#64))).setMem (M.getMem (X.sp + 48#64) + 1048#64) (M.getMem (X.sp + 16#64))).setMem
        (M.getMem (X.sp + 48#64) + 1056#64) (M.getMem (X.sp + 8#64))).getMem y = m1.getMem y := fun y h1 h2 => by
      rw [MachineState.getMem_setMem_ne (neY y 1056 (by norm_num) (by omega)).symm,
        MachineState.getMem_setMem_ne (neY y 1048 (by norm_num) (by omega)).symm,
        MachineState.getMem_setMem_ne (neY y 16 (by norm_num) (by omega)).symm,
        MachineState.getMem_setMem_ne (neY y 8 (by norm_num) (by omega)).symm,
        MachineState.getMem_setMem_ne (neY0 y (by omega)).symm]
    -- the row, copied
    have hrl : (Model.openRow X.S (Model.eqKernelRust slot) X.W X.first X.count).length = 64 :=
      rowSeg_length X.S (Model.eqKernelRust slot) X.W X.first X.count
    have hcp := copy_elems (mS := M) (mD := m1) (d := M.getMem (X.sp + 48#64) + 24#64) (s := X.sp + 752#64)
      (pt := Model.openRow X.S (Model.eqKernelRust slot) X.W X.first X.count)
      (by rw [eR 24 (by norm_num)]; omega) (by rw [fr_toNat htop (o := 752) (by norm_num)]; omega)
      (by rw [eR 24 (by norm_num), hrl]; omega) (by rw [fr_toNat htop (o := 752) (by norm_num), hrl]; omega)
      (fun j hj => hret1_16 j (by rw [hrl] at hj; exact hj)) (fun k hk => by
        have := hrow.2 k (by simpa using hk)
        simp only [GenF.Layouts.E.byteSize, List.getElem_map] at this
        exact this)
    obtain ⟨cap, ptr, -, -, hc, -, -, -, -, hpn, -⟩ := id hvS
    simp only [BitVec.add_zero, GenF.Layouts.E.byteSize] at hc hpn
    refine ok_mid hTK rfl F (hE' trivial) hk (Fr.keep_gen (G trivial) (hFr trivial) hFc (fun a ha => ?_)
        (by simp only [MachineState.code_setMem]; exact hret1_18) (by simp only [Tactic.rf]))
      ⟨(hFc _ (nWf 0x38 (by norm_num))).trans hAl.1, (hFc _ (nWf 0x40 (by norm_num))).trans hAl.2⟩
      (by simp only [Tactic.rf]; exact hAl.1) (by simp only [Tactic.rf]; exact (hFc _ (nWf 0x6f0 (by norm_num))).symm)
      ⟨g, Drop.VecVecForm.allocAt_above hat fun a ha => hFc a fun h => by rcases h with h | h <;> omega, hhi⟩
      (EVecAtH.keep hvT hFc ⟨nWh _ _ (by norm_num), nWh _ _ (by norm_num), nWh _ _ (by norm_num)⟩
        fun b hb => nWb b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
      (EVecAtH.keep hvSeg hFc ⟨nWh _ _ (by norm_num), nWh _ _ (by norm_num), nWh _ _ (by norm_num)⟩
        fun b hb => nWb b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))))
      hf1 hrun ⟨?_, ?_, ?_, ?_⟩ (tr_okW hTK (G trivial) hTr hq hFc fun a ha => ha).1
      (tr_okW hTK (G trivial) hTr hq hFc fun a ha => ha).2
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨.inl ⟨h1, by rw [(G trivial).x2]; omega⟩, .inl h2, .inr (by omega)⟩
      · exact ⟨.inr (.inl (.inl ⟨h1, by simp only [GenF.Layouts.ResultLayerOut.byteSize]; omega⟩)), .inr (by omega),
          .inr (by omega)⟩
    · rw [rdRA, show X.sp + 24#64 = X.at_ 0x18 from rfl, hc]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (BitVec.ofNat 64 GenF.Layouts.ResultLayerOut.Err.tag).toNat = 18446744073709551615 from rfl] at this
      omega
    · refine evec_move hvS rdRA ?_ ?_ fun b hb y h1 h2 => hFc y (nWb b
        (List.mem_append_left _ (List.mem_append_right _ hb)) y h1 h2)
      · rw [rd8, show X.at_ 0x18 + 8#64 = X.sp + 32#64 by simp only [Ctx.at_, BitVec.add_assoc]; rfl]
      · rw [rd16, show X.at_ 0x18 + 16#64 = X.sp + 40#64 by simp only [Ctx.at_, BitVec.add_assoc]; rfl]
    · refine ⟨by
        rw [List.length_map, hrl, show X.regs .x10 + 0x18#64 = M.getMem (X.sp + 48#64) + BitVec.ofNat 64 24 by
          rw [hres], eR 24 (by norm_num)]
        simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
      simp only [List.length_map] at hk
      have hk' := hcp k (by omega)
      have ea : X.regs .x10 + 0x18#64 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) =
          M.getMem (X.sp + 48#64) + 24#64 + BitVec.ofNat 64 (16 * k) := by rw [hres]
      rw [ea, List.getElem_map]
      refine EAtH.keep (fun y h1 h2 => rdY y ?_ ?_) hk' ?_
      · rw [BitVec.toNat_add, eR 24 (by norm_num), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
        omega
      · rw [BitVec.toNat_add, eR 24 (by norm_num), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
        rw [Nat.mod_eq_of_lt (by omega)] at h2
        omega
      · rw [BitVec.toNat_add, eR 24 (by norm_num), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
    · refine ⟨?_, ?_⟩
      · simp only [GenF.Layouts.E.c0, BitVec.add_zero]
        rw [rd1048]; exact hv1
      · rw [show X.regs .x10 + 0x418#64 + BitVec.ofNat 64 GenF.Layouts.E.c1 = X.regs .x10 + 1056#64 by
          rw [BitVec.add_assoc]; rfl, rd1056]
        exact hv2

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.ok_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.ok_proof
