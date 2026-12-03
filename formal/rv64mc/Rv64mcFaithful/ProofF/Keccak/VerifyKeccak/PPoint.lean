/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PPoint

  **Part B of `verify_keccak`** (labels 149 to 252): the first point `[instance[4..], segment].concat()` (`b149`,
  `post149`), the lanes' 80-byte buffer allocated and the ground challenge taken if any (`b162`, `mid162`,
  `nog_mv`, `gr_mv`), then the samples' sites of `PSmp`, composed into `point_proof`.

  The stops without room (`concat`'s at label 161, the allocation's halt at 170) are the named lemmas `noRoom161`
  and `noRoom170`, the only places the budget `vkPR` is read.

  ## Main definitions

  * `P162`, `st149`, `W149`, `W161`

  ## Main results

  * `point_proof`: `PointGoal`
  * `b149`, `b162`: labels 149 to 162 and 162 to the first `duplex` site
  * `noRoom161`, `noRoom170`: the stops' missing room
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSmp

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript.Sample (ground_tag sample_none sample_some with_none challenge_at)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- **Label 162, the first point made**: at `0xa0` (`bP`), `log_steps` at `0x88`, `pack_bits` at `0x48`. -/
def P162 (X : Ctx) (V : Vals) (t2 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP, Fr X r M ∧ Heap X (bP ++ bS) (vkS 2 X.ls) M ∧ Run2 X V t2 ∧ Tr X t2 M ∧
    Cont X (kSeg X.shape X.inst X.output V.seg) (kSegFail X.shape X.inst X.output V.seg) t2 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4) ∧
    EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP ∧
    r .x18 = 1#64 ∧ r .x19 = 16#64 ∧ BufH (r .x20) 16 bS ∧ ES M (r .x20) V.seg ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x25 = X.res ∧ r .x26 = X.ip

theorem vkS252_eq (ls : Nat) : vkS252 ls = vkS 2 ls + 80 := by
  rw [vkS252, vkS_succ]; simp [charges, align80]

theorem holesA_eq : allocA + 8#64 = holesA := rfl

set_option maxHeartbeats 800000 in
/-- **Label 180, the lanes' buffer allocated**: the invariant with no sample yet, from the first point's state and
the allocation's frame and post (the `used` store at `ALLOCATOR`). -/
theorem mid162 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bP : List Hole} {g g' : LHeap} {q : Nat} {v : Word}
    (hFr : Fr X r M) (hH : Heap X (bP ++ bS) (vkS 2 X.ls) M) (hR2 : Run2 X V t2) (hTr : Tr X t2 M)
    (hK : Cont X (kSeg X.shape X.inst X.output V.seg) (kSegFail X.shape X.inst X.output V.seg) t2) (hSh : Sh X M)
    (s80 : M.getMem (X.at_ 0x80) = X.op) (s88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls)
    (s48 : M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4))
    (hEV : EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP)
    (hB20 : BufH (r .x20) 16 bS) (hES : ES M (r .x20) V.seg)
    (h14 : ∀ a, ¬(StepW X.env (bP ++ bS ++ X.live) X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (hN : AllocNew X.env g (bP ++ bS ++ X.live) (X.τ + vkS 2 X.ls) 80 8 q g' (m1.setMem allocA v))
    (h2 : r' .x2 = X.sp) (h8 : r' .x8 = 1#64) (h9 : (r' .x9).toNat = q) (h18 : r' .x18 = 1#64)
    (h19 : r' .x19 = 16#64) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = holesA) (h22 : r' .x22 = X.tr)
    (h23 : r' .x23 = allocA) (h24 : r' .x24 = 12#64) (h25 : r' .x25 = X.res) (h26 : r' .x26 = X.ip) :
    Smp X V t2 [] t2 r' (m1.setMem allocA v) := by
  obtain ⟨i1, -⟩ := imgFacts hae
  have eA : allocA.toNat = X.env.alloc.heap := by rw [i1]; rfl
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
  have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have h14' : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a := fun a ha => h14 a fun h => ha (by
    rcases h with h | h
    · exact .inl (h.mono (fun b hb => by simp [hb]) (le_refl _))
    · exact .inr h)
  have hk0 := alloc_frame G (v := v) eA h14'
  have hFr' : Fr X r' (m1.setMem allocA v) := Fr.keep_gen G hFr hk0 (fun a h => sw_fr G h)
    (by simp only [MachineState.code_setMem]; exact hc1) h2
  have hTr' : Tr X t2 (m1.setMem allocA v) := tr_gen G hae hTr hk0 (fun a h => sw_top G h)
    (sponge_alloc G eA hTr h14')
  have hsl : ∀ o, o < 0x5c0 → (m1.setMem allocA v).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk0 _ fun h => by
    have := G.at (o := o) (by omega)
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (stepW_fr G h).2.1
      rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
    · omega
  obtain ⟨⟨g0, hat, hhi⟩, hnd, hown, -⟩ := hH
  have hk1 : FrameW (fun a => StepW X.env (bP ++ bS ++ X.live) X.sp a ∨ a = X.sp + 1472#64 ∨
      a = X.sp + 1472#64 + 8 ∨ a = X.sp + 1472#64 + 16 ∨ a = allocA) M (m1.setMem allocA v) :=
    (FrameW.mono (fun a ha => h14 a ha) fun a h => by
      rcases h with h | h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl h)))]).setMem
      (.inr (.inr (.inr (.inr rfl))))
  have nB : ∀ c ∈ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ (StepW X.env (bP ++ bS ++ X.live) X.sp x ∨ x = X.sp + 1472#64 ∨ x = X.sp + 1472#64 + 8 ∨
        x = X.sp + 1472#64 + 16 ∨ x = allocA) := by
    intro c hc x h1 h2 hx
    have hcm : c ∈ bP ++ bS ++ X.live := List.mem_append_left _ hc
    have hb := block_heap hat hcm
    rcases hx with hs | hx
    · rcases hs with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · omega
      · exact h.elim
      · omega
      · exact h5 ⟨c, hcm, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
    rcases hx with h | h | h | h
    all_goals have := congrArg BitVec.toNat h
    · rw [t0] at this; omega
    · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl; omega
    · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl; omega
    · rw [eA] at this; omega
  have nF : ∀ x : Word, X.sp.toNat ≤ x.toNat → x.toNat < X.sp.toNat + 0x5c0 →
      ¬ (StepW X.env (bP ++ bS ++ X.live) X.sp x ∨ x = X.sp + 1472#64 ∨ x = X.sp + 1472#64 + 8 ∨
        x = X.sp + 1472#64 + 16 ∨ x = allocA) := by
    intro x h1 h2 hx
    rcases hx with hs | hx
    · rcases hs with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · omega
      · exact h.elim
      · omega
      · omega
    rcases hx with h | h | h | h
    all_goals have := congrArg BitVec.toNat h
    · rw [t0] at this; omega
    · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl; omega
    · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl; omega
    · rw [eA] at this; omega
  have hEV' : EVecAtH (m1.setMem allocA v) (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP := by
    refine hEV.keep hk1 ⟨nF _ ?_ ?_, nF _ ?_ ?_, nF _ ?_ ?_⟩ fun c hc => nB c (by simp [hc])
    all_goals first
      | (rw [at_add G (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; norm_num)];
         simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 hFr.1) hR2
  have hES' : ES (m1.setMem allocA v) (r' .x20) V.seg := by
    rw [h20]
    refine elist_frame hES hk1 fun x h1 h2 => ?_
    rcases hB20 with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [align16] at hcs
    simp only [List.length_map, hseg] at h2
    exact nB c (by simp) x (by omega) (by omega)
  have hmem := hN.mem
  rw [align80] at hmem
  have hfr := hN.fresh
  rw [align80] at hfr
  have hqs := hmem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
  have htop := hN.top
  rw [align80] at htop
  have e3 := vkS252_eq X.ls
  refine ⟨rfl, bS, bP, [⟨q, 80⟩], hFr', ⟨⟨g', by
    simpa only [List.singleton_append, List.append_assoc, List.cons_append, List.nil_append] using hmem,
    by omega⟩, ?_, fun b hb => ?_, live_keep G hFr'.2.2.2.1⟩, hR2, hTr', hK,
    ⟨(hsl _ (by norm_num)).trans hSh.1, (hsl _ (by norm_num)).trans hSh.2⟩, (hsl _ (by norm_num)).trans s80,
    (hsl _ (by norm_num)).trans s88, (hsl _ (by norm_num)).trans s48, hEV', .inr ⟨by decide, _, rfl, h9.symm,
    align80.symm⟩, ⟨by have := hN.hi; rw [align80] at this; simp; omega, fun k hk => absurd hk (by simp)⟩, h8,
    h18,
    h19, h20 ▸ hB20, hES', h21, h22, h23, h24, h25, h26⟩
  · rw [List.singleton_append, List.cons_append, List.nodup_cons]
    exact ⟨fun h => hfr (List.mem_append_left _ h), hnd⟩
  · rcases List.mem_cons.1 (by simpa only [List.singleton_append, List.cons_append] using hb) with rfl | hb
    · exact ⟨fun h => hfr (List.mem_append_right _ h), by simp only [Hole.stop] at hqs ⊢; omega, hN.al8⟩
    · obtain ⟨h1, h2, h3⟩ := hown b (by simpa [List.append_assoc] using hb)
      exact ⟨h1, by omega, h3⟩

/-- The ground's tag word, `0` or `1`, says whether a challenge waits. -/
theorem ground_tag1 {m : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt m a r) :
    (m.getMem a ≠ 1#64 ∧ r.ground = none) ∨
      ∃ e, m.getMem a = 1#64 ∧ r.ground = some e ∧ m.getMem (a + 8#64) = (Model.limbs e).1 ∧
        m.getMem (a + 16#64) = (Model.limbs e).2 := by
  have hg := h.ground
  cases hr : r.ground with
  | none =>
    rw [hr] at hg
    simp only [Rv64mc.Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.None.tag] at hg
    rw [show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = a by simp] at hg
    exact Or.inl ⟨by rw [hg]; decide, rfl⟩
  | some e =>
    rcases ground_tag h with ⟨-, h0⟩ | ⟨e', -, he, h1, h2⟩
    · rw [hr] at h0; cases h0
    rw [hr] at he
    cases he
    rw [hr] at hg
    simp only [Rv64mc.Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.Some.tag] at hg
    rw [show a + BitVec.ofNat 64 0 + BitVec.ofNat 64 0 = a by simp] at hg
    exact Or.inr ⟨e, hg.1, rfl, h1, h2⟩

/-- **No ground challenge**: its tag cleared keeps the invariant. -/
theorem nog_mv {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 : Model.TState}
    {r : Reg → Word} {M : MachineState} (hS : Smp X V t2 [] t2 r M) (hs : SpongeAt M X.tr t2.sponge)
    (hg : t2.sponge.ground = none) : Smp X V t2 [] t2 r (M.setMem X.tr 0#64) := by
  have htr := tr_ge G
  have hs' := hs.clearGround (by omega)
  rw [with_none hg] at hs'
  exact ⟨rfl, smq_mv (es := []) G hae hS.2 ((FrameW.refl _ M).setMem (.inr (.inl ⟨le_refl _, by omega⟩)))
    (by simp only [MachineState.code_setMem]) hs' (by simp) (fun k hk => absurd hk (by simp)) (smp_x2 hS)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

/-- **The ground challenge taken** (labels 181 to 185): its tag cleared, its lanes stored as the first sample. -/
theorem gr_mv {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 : Model.TState}
    {r : Reg → Word} {M : MachineState} {e : E} (hS : Smp X V t2 [] t2 r M) (hs : SpongeAt M X.tr t2.sponge)
    (hg : t2.sponge.ground = some e) {a0 a1 v0 v1 : Word} (ha0 : a0 = r .x9) (ha1 : a1 = r .x9 + 8#64)
    (e0 : v0 = (Model.limbs e).1) (e1 : v1 = (Model.limbs e).2) :
    Smp X V t2 [e] { t2 with sponge := { t2.sponge with ground := none } } r
      ((((M.setMem X.tr 0#64).setMem a0 v0).setMem a1 v1).setMem X.tr 0#64) := by
  have htr := tr_ge G
  have hb := smq_buf hS.2
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  subst ha0 ha1
  have e8 : (r .x9 + 8#64).toNat = (r .x9).toNat + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have n0 : r .x9 ≠ X.tr := ne_toNat (by omega)
  have n1 : r .x9 + 8#64 ≠ X.tr := ne_toNat (by omega)
  have n10 : r .x9 ≠ r .x9 + 8#64 := ne_toNat (by omega)
  have hk : FrameW (PW X (r .x9) (16 * ([] : List E).length)) M
      ((((M.setMem X.tr 0#64).setMem (r .x9) v0).setMem (r .x9 + 8#64) v1).setMem X.tr 0#64) := by
    have w0 : PW X (r .x9) (16 * ([] : List E).length) (r .x9) := .inr (.inr ⟨by simp, by omega⟩)
    have w1 : PW X (r .x9) (16 * ([] : List E).length) (r .x9 + 8#64) := .inr (.inr ⟨by simp; omega, by omega⟩)
    have w2 : PW X (r .x9) (16 * ([] : List E).length) X.tr := .inr (.inl ⟨le_refl _, by omega⟩)
    exact ((((FrameW.refl _ M).setMem w2).setMem w0).setMem w1).setMem w2
  have hs1 := hs.clearGround (by omega)
  have hs2 : SpongeAt (((M.setMem X.tr 0#64).setMem (r .x9) v0).setMem (r .x9 + 8#64) v1) X.tr
      { t2.sponge with ground := none } :=
    hs1.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
      have := hx.1
      rw [MachineState.getMem_setMem_ne (ne_toNat (by omega)), MachineState.getMem_setMem_ne (ne_toNat (by omega))]
  have hs3 := hs2.clearGround (by omega)
  refine ⟨?_, smq_mv (es := [e]) G hae hS.2 hk (by simp only [MachineState.code_setMem]) hs3 (by simp)
    (fun k hk => ?_) (smp_x2 hS) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · show (Model.TM.samples 1).run t2 = _
    rw [samples_one, sample_some hg]
  · simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    simp only [EAtH, List.getElem_singleton, List.length_nil, Nat.add_zero, Nat.mul_zero, GenF.Layouts.E.c0,
      GenF.Layouts.E.c1, BitVec.add_zero]
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne n0,
        MachineState.getMem_setMem_ne n10, MachineState.getMem_setMem_eq, e0]
    · rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq, e1]

/-- `vkPR` at the entry is `vkP log_steps`, past the shapes' `require`. -/
theorem vkPR_eq {X : Ctx} (G : Geo X) (h : ReqOk X) : vkPR X.regs X.m = vkP X.ls := by
  obtain ⟨h15, h4⟩ := regs_of_req G h
  unfold vkPR Ctx.ls
  split_ifs with h'
  · rfl
  · exact absurd ⟨h15.symm, h4⟩ h'

/-- **No room for the call** where the lanes' buffer cannot be allocated (the halt at label 170). -/
theorem noRoom170 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS 2 X.ls) (alignSize 80)) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 3 X.ls
  rw [← vkS252, vkS252_eq] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  rw [align80]
  omega

set_option rv_sym.heap true in
theorem b162 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : P162 X V t2 r M)
    (k374 : ∀ r' M', Smp X V t2 [] t2 r' M' → t2.sponge.ground = none → AtO p i Q ret X.top rest 374 r' M')
    (k404 : ∀ xs tj r' M', Smp X V t2 xs tj r' M' → xs.length = 1 → tj.sponge.ground = none →
      AtO p i Q ret X.top rest 404 r' M') :
    AtO p i Q ret X.top rest 324 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, bP, hFr, hH, hR2, hTr, hK, hSh, s80, s88, s48, hEV, h18, h19, h20, hES, h22, h23, h24, h25,
    h26⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hgo := hat.1
  have hp := F.hp
  have hL := F.hL
  have hAff := F.hA
  have hHl := F.hH
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hA1 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hDA
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : allocA.toNat = X.env.alloc.heap := by rw [i1]; rfl
  have hAS : AllocAtS X.env M g (bP ++ bS ++ X.live) := ⟨hat⟩
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have ha := hAff.site hae (lv := bP ++ bS ++ X.live) hhi eA
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hta : X.tr.toNat % 8 = 0 := hTr.1.aligned
  have hwt : ∀ k, k + 8 ≤ 360 → inWindow (X.tr + BitVec.ofNat 64 k) 8 = true ∧
      (X.tr + BitVec.ofNat 64 k).toNat = X.tr.toNat + k := fun k hk => by
    rw [inWindow_iff, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw0 : inWindow X.tr 8 = true := by simpa using (hwt 0 (by decide)).1
  have hw8 := (hwt 8 (by decide)).1
  have hw16 := (hwt 16 (by decide)).1
  have ha8 : (X.tr + 8#64).toNat % 8 = 0 := by rw [(hwt 8 (by decide)).2]; omega
  have ha16 : (X.tr + 16#64).toNat % 8 = 0 := by rw [(hwt 16 (by decide)).2]; omega
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h23 h22)
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t2 M := fun _ => hTr
  replace hH0 : True → Heap X (bP ++ bS) (vkS 2 X.ls) M := fun _ => hH0
  replace hEV : True → EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP := fun _ => hEV
  replace hES : True → ES M (r .x20) V.seg := fun _ => hES
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [364] with [hL] using [ha, hHl]
  · have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc
    have hq := hN.ptr (X.sp + 1472#64) rfl
    have hD := hN.done (X.sp + 1488#64) (by rw [(G trivial).fr (o := 1488) (by norm_num), t0])
    have hql := hD.lo
    have hqh := hD.hi
    have hqa := hD.al8
    rw [show (80#64).toNat = 80 from rfl, align80] at hqh
    have h14' : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
        a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a := fun a ha => hret1_14 a fun h => ha (by
      rcases h with h | h
      · exact .inl (h.mono (fun b hb => by simp [hb]) (le_refl _))
      · exact .inr h)
    have hsA := sponge_alloc (G trivial) eA (hTr trivial) h14'
      (v := m1.getMem allocA + m1.getMem (X.sp + 1488#64))
    have hl := X.env.layout
    have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
    have nA : allocA ≠ X.tr := ne_toNat (by rw [eA]; omega)
    have nA8 : allocA ≠ X.tr + 8#64 := ne_toNat (by rw [eA, (hwt 8 (by decide)).2]; omega)
    have nA16 : allocA ≠ X.tr + 16#64 := ne_toNat (by rw [eA, (hwt 16 (by decide)).2]; omega)
    have hm := fun (_ : True) (r' : Reg → Word) => mid162 (r' := r') (G trivial) hae (hFr trivial) (hH0 trivial) hR2
      (hTr trivial) hK hSh s80
      s88 s48 (hEV trivial) h20 (hES trivial) hret1_14 hret1_17 hD
    rv_symTH hp stop [374, 404] with [hL]
    · rcases ground_tag1 hsA with ⟨-, hg⟩ | ⟨e, h1, -⟩
      · refine k374 _ _ (nog_mv (G trivial) hae (hm trivial _ ?_ ?_ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hsA hg) hg
        all_goals dsimp only [Tactic.rf]
        all_goals first | exact holesA_eq | exact h18 | exact h19 | exact h24 | exact h25 | exact h26
      · rw [MachineState.getMem_setMem_ne nA.symm] at h1; exact absurd h1 hc
    · rcases ground_tag1 hsA with ⟨h0, -⟩ | ⟨e, -, hg, he0, he1⟩
      · rw [MachineState.getMem_setMem_ne nA.symm] at h0; exact absurd hc h0
      rw [MachineState.getMem_setMem_ne nA8.symm] at he0
      rw [MachineState.getMem_setMem_ne nA16.symm] at he1
      refine k404 _ _ _ _ (gr_mv (G trivial) hae (hm trivial _ ?_ ?_ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) hsA hg
        rfl rfl he0 he1) rfl rfl
      all_goals dsimp only [Tactic.rf]
      all_goals first | exact holesA_eq | exact h18 | exact h19 | exact h24 | exact h25 | exact h26
  · intro fr st r' m' h2' hacc
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc
    exact hst fr st r' m' ⟨h2', .inl (noRoom170 (G trivial) hR2.choose_spec.1.1
      (galloc_none_not_room hgo hhi ⟨1, rfl⟩ hn))⟩ hacc

/-- The stores of labels 149 to 158: `log_steps` at `0x88`, the two slices' table at `0x5c0`, `pack_bits` at
`0x48`. -/
abbrev st149 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (((((M.setMem (X.sp + 136#64) (X.regs .x15)).setMem (X.sp + 1472#64) (X.ip + 64#64)).setMem (X.sp + 72#64)
    (X.regs .x15 + 18446744073709551612#64)).setMem (X.sp + 1480#64) (X.regs .x15 + 18446744073709551612#64)).setMem
    (X.sp + 1488#64) a).setMem (X.sp + 1496#64) b

/-- The words the stores of labels 149 to 158 may change. -/
def W149 (X : Ctx) (a : Word) : Prop := X.sp.toNat + 72 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 1504

theorem fw149 {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) : FrameW (W149 X) M (st149 X M a b) := by
  have w : ∀ o, 72 ≤ o → o < 1504 → W149 X (X.sp + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have := G.fr (o := o) (by omega); exact ⟨by omega, by omega⟩
  exact ((((((FrameW.refl _ M).setMem (w 136 (by norm_num) (by norm_num))).setMem
    (w 1472 (by norm_num) (by norm_num))).setMem (w 72 (by norm_num) (by norm_num))).setMem
    (w 1480 (by norm_num) (by norm_num))).setMem (w 1488 (by norm_num) (by norm_num))).setMem
    (w 1496 (by norm_num) (by norm_num))

theorem st149_rd {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) :
    (st149 X M a b).getMem (X.sp + 1472#64) = X.ip + 64#64 ∧
    (st149 X M a b).getMem (X.sp + 1480#64) = X.regs .x15 + 18446744073709551612#64 ∧
    (st149 X M a b).getMem (X.sp + 1488#64) = a ∧ (st149 X M a b).getMem (X.sp + 1496#64) = b ∧
    (st149 X M a b).getMem (X.sp + 136#64) = X.regs .x15 ∧
    (st149 X M a b).getMem (X.sp + 72#64) = X.regs .x15 + 18446744073709551612#64 := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' →
      X.sp + BitVec.ofNat 64 o ≠ X.sp + BitVec.ofNat 64 o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.fr h1, G.fr h2]; omega)
  simp only [st149]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals repeat (first
    | rw [MachineState.getMem_setMem_eq]
    | rw [MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num))])

theorem sliceAt_of {env : EnvH} {sp a p l : Word} {M : MachineState} {xs : List E} (h0 : M.getMem a = p)
    (h1 : M.getMem (a + 8#64) = l) (h : ESliceH env sp p l xs M) : SliceEAt env sp M a xs := by
  unfold SliceEAt
  simp only [GenF.Layouts.SliceE.ptr, sliceLen, GenF.Layouts.SliceE.len, BitVec.add_zero]
  rw [h0, h1]; exact h

theorem of_get {P : Word → Prop} {M : MachineState} {a p : Word} (h0 : M.getMem a = p) (h : P p) :
    P (M.getMem a) := h0 ▸ h

/-- **The first point's two slices** for `concat`: `instance[4..]` and the segment's challenge, read through the
table the stores of labels 149 to 158 lay at `0x5c0`. -/
theorem sl149 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {M : MachineState}
    {bS : List Hole} {g : LHeap} {r20 : Word}
    (hat : AllocAt X.env.alloc M g (bS ++ X.live)) (hIn : InstH X M) (hq : ReqOk X) (hB : BufH r20 16 bS)
    (hES : ES M r20 V.seg) (hseg : V.seg.length = 1) (k : Nat) (hk : k < [X.inst.drop 4, V.seg].length) :
    SliceEAt X.env X.sp (st149 X M r20 1#64) (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k))
        [X.inst.drop 4, V.seg][k] ∧
      ([X.inst.drop 4, V.seg][k] = [] ∨
        Apart ((st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [X.inst.drop 4, V.seg][k].length) (X.sp + 160#64) vecB ∧
        OffFree X.env (bS ++ X.live) ((st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k)))
          (eB * [X.inst.drop 4, V.seg][k].length)) := by
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨-, -, -, -, -, ⟨⟨-, -, hw⟩, hoff, -⟩, -⟩ := G.pre
  rw [G.x2] at hw
  rw [show X.regs .x14 = X.ip from rfl] at hw hoff
  have hrd := st149_rd G M r20 1#64
  have hfw := fw149 G M r20 1#64
  obtain ⟨hlen, -, h4⟩ := hq
  have hbd : X.ip.toNat + 16 * X.inst.length ≤ 0xc0000000 := by
    rcases hIn.2.2 with h0 | ⟨-, h, -⟩
    · rw [h0] at hlen; simp at hlen; omega
    · rw [inWindow_iff] at h; simp only [GenF.Layouts.E.byteSize] at h; omega
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have t160 : (X.sp + 160#64).toNat = X.sp.toNat + 160 := G.fr (o := 160) (by norm_num)
  simp only [List.length_cons, List.length_nil] at hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have e0 : (st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0)) = X.ip + 64#64 := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) = X.sp + 1472#64 by simp]; exact hrd.1
    have e1 : (st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) + 8#64) =
        BitVec.ofNat 64 (X.inst.length - 4) := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0) + 8#64 = X.sp + 1480#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl, hrd.2.1, hIn.1]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    have hs := Contracts.ESliceH.sub hIn (k := 4) (by omega)
    have t64 : (X.ip + 64#64).toNat = X.ip.toNat + 64 := Rv64mc.toNat_add_ofNat (by omega)
    have hw' : X.ip.toNat + 16 * X.inst.length ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ X.ip.toNat := by
      rcases hw with h0 | ⟨-, -, h⟩
      · rw [h0] at hlen; simp at hlen; omega
      · simpa [GenF.Layouts.E.byteSize] using h
    refine ⟨sliceAt_of e0 e1 ⟨hs.1, elist_frame hs.2.1 hfw fun w h1 h2 hW => ?_, hs.2.2⟩, .inr ?_⟩
    · have := hW.1; have := hW.2
      simp only [List.getElem_cons_zero, List.length_map, List.length_drop] at h2
      change (X.ip + 64#64).toNat ≤ w.toNat at h1
      change w.toNat < (X.ip + 64#64).toNat + 16 * (X.inst.length - 4) at h2
      omega
    refine of_get (P := fun x => Apart x (eB * (X.inst.drop 4).length) (X.sp + 160#64) vecB ∧
      OffFree X.env (bS ++ X.live) x (eB * (X.inst.drop 4).length)) e0 ⟨?_, ?_⟩
    · unfold Apart; simp only [List.length_drop, eB, vecB, GenF.Layouts.E.byteSize, GenF.Layouts.Vec.byteSize]
      omega
    · simp only [List.length_drop, eB, GenF.Layouts.E.byteSize] at hoff ⊢
      rcases hoff with h0 | ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
      · omega
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · exact .inr (.inr ⟨b, List.mem_append_right _ hb, by omega, by omega⟩)
  · rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    rw [align16] at hbs
    have hbh := block_heap hat (b := b) (by simp)
    have e0 : (st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1)) = r20 := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1) = X.sp + 1488#64 by
        rw [BitVec.add_assoc]; rfl]; exact hrd.2.2.1
    have e1 : (st149 X M r20 1#64).getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1) + 8#64) = 1#64 := by
      rw [show X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1) + 8#64 = X.sp + 1496#64 by
        rw [BitVec.add_assoc, BitVec.add_assoc]; rfl]; exact hrd.2.2.2.1
    obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
    refine ⟨sliceAt_of e0 e1 ⟨by simp [hseg], elist_frame hES hfw fun w h1 h2 hW => ?_, .inr ⟨?_, ?_, ?_⟩⟩,
      .inr ?_⟩
    · have := hW.1
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_map, hseg] at h2
      omega
    · omega
    · rw [inWindow_iff]
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, hseg, GenF.Layouts.E.byteSize]; omega
    · left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, hseg, GenF.Layouts.E.byteSize]; omega
    refine of_get (P := fun x => Apart x (eB * V.seg.length) (X.sp + 160#64) vecB ∧
      OffFree X.env ([b] ++ X.live) x (eB * V.seg.length)) e0 ⟨?_, ?_⟩
    · unfold Apart; simp only [hseg, eB, vecB, GenF.Layouts.E.byteSize, GenF.Layouts.Vec.byteSize]; omega
    · exact .inr (.inr ⟨b, by simp, by omega, by simp only [hseg, eB, GenF.Layouts.E.byteSize]; omega⟩)

theorem range2_sum (f : Nat → Nat) : ((List.range 2).map f).sum = f 0 + f 1 := by
  simp [List.range_succ]

/-- The two slices' lengths read back from the table: `log_steps - 4` and `1`. -/
theorem sum149 {X : Ctx} (G : Geo X) {M m : MachineState} (hIn : InstH X M) (hq : ReqOk X)
    (h0 : m.getMem (X.sp + 1480#64) = X.regs .x15 + 18446744073709551612#64) (h1 : m.getMem (X.sp + 1496#64) = 1#64) :
    (List.map (fun k => (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * k + sliceLen))).toNat)
      (List.range 2)).sum = X.ls - 3 := by
  obtain ⟨hlen, -, h4⟩ := hq
  have hbd : X.ip.toNat + 16 * X.inst.length ≤ 0xc0000000 := by
    rcases hIn.2.2 with h0 | ⟨-, h, -⟩
    · rw [h0] at hlen; simp at hlen; omega
    · rw [inWindow_iff] at h; simp only [GenF.Layouts.E.byteSize] at h; omega
  have hsp := G.sp
  have hhi := G.hi
  have t1472 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have hsl : sliceB = 16 ∧ sliceLen = 8 := ⟨rfl, rfl⟩
  have t8 : X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen) = X.sp + 1480#64 := by
    apply BitVec.eq_of_toNat_eq
    have t2 : (X.sp + 1480#64).toNat = X.sp.toNat + 1480 := G.fr (o := 1480) (by norm_num)
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hsl.1, hsl.2]; omega), t1472, t2, hsl.1, hsl.2]
  have t24 : X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen) = X.sp + 1496#64 := by
    apply BitVec.eq_of_toNat_eq
    have t2 : (X.sp + 1496#64).toNat = X.sp.toNat + 1496 := G.fr (o := 1496) (by norm_num)
    rw [Rv64mc.toNat_add_ofNat (by rw [t1472, hsl.1, hsl.2]; omega), t1472, t2, hsl.1, hsl.2]
  rw [range2_sum]
  show (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 0 + sliceLen))).toNat +
    (m.getMem (X.sp + 1472#64 + BitVec.ofNat 64 (sliceB * 1 + sliceLen))).toNat = _
  rw [t8, t24, h0, h1, hIn.1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold Ctx.ls at hlen h4 ⊢
  omega

theorem st149_other {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) {o : Nat} (ho : o < 0xa50)
    (h1 : o ≠ 136) (h2 : o ≠ 1472) (h3 : o ≠ 72) (h4 : o ≠ 1480) (h5 : o ≠ 1488) (h6 : o ≠ 1496) :
    (st149 X M a b).getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have nf : ∀ o', o' < 0xa50 → o ≠ o' → X.at_ o ≠ X.sp + BitVec.ofNat 64 o' :=
    fun o' h h' => ne_toNat (by rw [G.at ho, G.fr h]; omega)
  simp only [st149]
  rw [MachineState.getMem_setMem_ne (nf 1496 (by norm_num) h6),
    MachineState.getMem_setMem_ne (nf 1488 (by norm_num) h5),
    MachineState.getMem_setMem_ne (nf 1480 (by norm_num) h4), MachineState.getMem_setMem_ne (nf 72 (by norm_num) h3),
    MachineState.getMem_setMem_ne (nf 1472 (by norm_num) h2), MachineState.getMem_setMem_ne (nf 136 (by norm_num) h1)]

/-- The write set of labels 149 to 161: the table's and the slots' stores, `concat`'s (a step's at `bS`) and its
result's header at `0xa0`. -/
def W161 (X : Ctx) (bS : List Hole) (a : Word) : Prop :=
  W149 X a ∨ StepW X.env (bS ++ X.live) X.sp a ∨ (X.sp.toNat + 160 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 184)

set_option maxHeartbeats 800000 in
/-- **Label 162, the first point made**, from `concat`'s frame and post. -/
theorem post149 {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 : Model.TState}
    {r r' : Reg → Word} {M m1 : MachineState} {bS : List Hole} {h' : LHeap} {live' bufs : List Hole}
    (hFr : Fr X r M) (hH : Heap X bS (vkS149 X.ls) M) (hR2 : Run2 X V t2) (hTr : Tr X t2 M)
    (hK : Cont X (kSeg X.shape X.inst X.output V.seg) (kSegFail X.shape X.inst X.output V.seg) t2) (hSh : Sh X M)
    (s80 : M.getMem (X.at_ 0x80) = X.op) (hq : ReqOk X) (hB20 : BufH (r .x20) 16 bS) (hES : ES M (r .x20) V.seg)
    (h14 : ∀ a, ¬(StepW X.env (bS ++ X.live) X.sp a ∨
      (X.sp.toNat + 160 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 184)) →
      m1.getMem a = (st149 X M (r .x20) 1#64).getMem a) (hc1 : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bS ++ X.live) [] (X.τ + vkS149 X.ls) (allocP (16 * (X.ls - 3))) live')
    (hp : live'.Perm (bufs ++ (bS ++ X.live))) (hfr : ∀ b ∈ bufs, b ∉ bS ++ X.live)
    (hEV : EVecAtH m1 (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bufs)
    (h2 : r' .x2 = X.sp) (h18 : r' .x18 = 1#64) (h19 : r' .x19 = 16#64) (h20 : r' .x20 = r .x20)
    (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA) (h24 : r' .x24 = 12#64) (h25 : r' .x25 = X.res)
    (h26 : r' .x26 = X.ip) : P162 X V t2 r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hhi := G.hi
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hk0 : FrameW (W161 X bS) M m1 := fun a ha =>
    (h14 a fun h => ha (.inr h)).trans (fw149 G M _ _ a fun h => ha (.inl h))
  have hW : ∀ a, W161 X bS a → X.Wr a ∧ (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := fun a h => by
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
    · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩
    · exact stepW_fr G (h.mono (fun b hb => List.mem_append_right _ hb) (le_refl _))
    · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega),
        .inr (by omega)⟩
  have hFr' : Fr X r' m1 := Fr.keep_gen G hFr hk0 hW hc1 h2
  have hs := hTr.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have hs' : SpongeAt m1 X.tr t2.sponge := hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
    have := hx.1
    refine hk0 x fun h => ?_
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
    · omega
    · rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
  have hTr' : Tr X t2 m1 := tr_gen G hae hTr hk0 (fun a h => by
    rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩
    · exact .inl (.inl ⟨by omega, by omega⟩)
    · exact .inl (h.mono (fun b hb => List.mem_append_right _ hb) (by omega))
    · exact .inl (.inl ⟨by omega, by omega⟩)) hs'
  obtain ⟨⟨g, hat, hhi'⟩, hnd, hown, hlv⟩ := hH
  have nB : ∀ c ∈ bS ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ W161 X bS x := by
    intro c hc x h1 h2 hx
    have hb := block_heap hat hc
    rcases hx with ⟨h3, h4⟩ | hs | ⟨h3, h4⟩
    · omega
    · rcases hs with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · omega
      · exact h.elim
      · omega
      · exact h5 ⟨c, hc, List.not_mem_nil, h1, by simp only [Hole.stop]; omega⟩
    · omega
  have nF : ∀ o, o < 0xa50 → (o + 8 ≤ 160 ∨ 184 ≤ o) → o ≠ 136 → o ≠ 1472 → o ≠ 72 → o ≠ 1480 →
      o ≠ 1488 →
      o ≠ 1496 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho ho' a1 a2 a3 a4 a5 a6 => by
    have t := G.at ho
    rw [h14 _ fun h => ?_, st149_other G M _ _ ho a1 a2 a3 a4 a5 a6]
    rcases h with hs | ⟨h3, h4⟩
    · rcases hs with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
  have nS : ∀ o, o < 0xa50 → (o + 8 ≤ 160 ∨ 184 ≤ o) →
      m1.getMem (X.at_ o) = (st149 X M (r .x20) 1#64).getMem (X.at_ o) := fun o ho ho' => by
    have t := G.at ho
    refine h14 _ fun h => ?_
    rcases h with hs | ⟨h3, h4⟩
    · rcases hs with ⟨h3, h4⟩ | h | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
  have hrd := st149_rd G M (r .x20) 1#64
  obtain ⟨e15, -⟩ := regs_of_req G hq
  obtain ⟨hlen, -, h4⟩ := hq
  have hx12 : (X.regs .x12).toNat = X.ls := rfl
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by omega
  have hhi2 : h'.list.hi ≤ X.τ + vkS149 X.ls + allocP (16 * (X.ls - 3)) := by
    by_cases hroom : X.τ + vkS149 X.ls + allocP (16 * (X.ls - 3)) ≤ X.env.alloc.top
    · exact PostRel.hi_le hat.1 hhi' hA'.1 hr hroom
        (le_trans (by have := GhostOk.bottom_le_hi hat.1 hbt; have := hat.1.1; omega) hhi')
    · have h1 := hA'.1.2.2.1.hi_le_top
      have h2 := hA'.1.2.1
      omega
  have e2 : vkS 2 X.ls = vkS149 X.ls + allocP (16 * (X.ls - 3)) := by
    rw [vkS_succ, ← vkS149]; simp [charges]
  have hp' : live'.Perm ((bufs ++ bS) ++ X.live) := by rw [List.append_assoc]; exact hp
  have hnd' := hp'.nodup_iff.1 (canon_nodup hA'.1.2.2.1)
  refine ⟨bS, bufs, hFr', ⟨⟨h', BytecodeNew.AllocAt.perm hA' hp', by omega⟩, (List.nodup_append.1 hnd').1,
    fun b hb => ?_, fun b hb a ha => ?_⟩, hR2, hTr', hK, ⟨?_, ?_⟩, ?_, ?_, ?_, hEV, h18, h19, h20 ▸ hB20, ?_,
    h22, h23, h24, h25, h26⟩
  · rcases List.mem_append.1 hb with hb | hb
    · have hb' : b ∈ live' := hp.mem_iff.2 (List.mem_append_left _ hb)
      have := hr.2 b hb' (hfr b hb)
      exact ⟨fun h => hfr b hb (List.mem_append_right _ h), by omega, (block_heap hA' hb').2.2⟩
    · obtain ⟨h1, h2, h3⟩ := hown b hb
      exact ⟨h1, by omega, h3⟩
  · rw [← hlv b hb a ha]
    exact hk0 a (nB b (List.mem_append_right _ hb) a ha.1 ha.2)
  · exact (nF 0x90 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hSh.1
  · exact (nF 0x98 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans hSh.2
  · exact (nF 0x80 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans s80
  · refine (nS 0x88 (by norm_num) (by norm_num)).trans (hrd.2.2.2.2.1.trans ?_)
    rw [e15]; exact BitVec.eq_of_toNat_eq (by simp [Ctx.ls])
  · refine (nS 0x48 (by norm_num) (by norm_num)).trans (hrd.2.2.2.2.2.trans ?_)
    rw [e15]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hx12]
    have := (X.regs .x12).isLt
    omega
  · rw [h20]
    refine elist_frame hES hk0 fun x h1 h2 => ?_
    rcases hB20 with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [align16] at hcs
    have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 hFr.1) hR2
    simp only [List.length_map, hseg] at h2
    exact nB c (by simp) x (by omega) (by omega)

/-- **No room for `concat`** (the stop at label 161). -/
theorem noRoom161 {X : Ctx} (G : Geo X) (h : ReqOk X)
    (hnr : ¬ Room X.env.alloc (X.τ + vkS149 X.ls) (allocP (16 * (X.ls - 3)))) :
    ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply hnr
  have hP := vkS_le 2 X.ls
  rw [vkS_succ, ← vkS149] at hP
  unfold Room at hr ⊢
  rw [vkPR_eq G h] at hr
  simp only [charges, List.getD_eq_getElem?_getD] at hP
  simp at hP
  omega

set_option rv_sym.heap true in
theorem b149 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C149 X V t2 r M) (k : ∀ r' M', P162 X V t2 r' M' → AtO p i Q ret X.top rest 324 r' M') :
    AtO p i Q ret X.top rest 298 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨bS, hFr, hH, hR2, hTr, hK, hSh, s80, hIn, hOut, h18, h19, h20, hES, h21, h22, h23, h24, h25, h26⟩ := hC
  have hH0 := hH
  obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hCc := F.hCc
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.concat ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h21 (And.intro h26 h18))
  have hq : ReqOk X := hR2.choose_spec.1.1
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 hFr.1) hR2
  have hl := X.env.layout
  have hstl := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hal := F.al
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t2 M := fun _ => hTr
  replace hH0 : True → Heap X bS (vkS149 X.ls) M := fun _ => hH0
  replace hES : True → ES M (r .x20) V.seg := fun _ => hES
  replace hIn : True → InstH X M := fun _ => hIn
  have hrd0 := fun (_ : True) => st149_rd (G trivial) M (r .x20) 1#64
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [324] with [hL] using [hCc [X.inst.drop 4, V.seg] (bS ++ X.live) [] (X.τ + vkS149 X.ls)]
  · simp
  · rfl
  · right
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [inWindow_iff, BitVec.toNat_ofNat, t0]
    omega
  · right; left
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    simp only [sliceB, GenF.Layouts.SliceE.byteSize, List.length_cons, List.length_nil]
    rw [t0]
    omega
  · exact sl149 (G trivial) hae hat (hIn trivial) hq h20 (hES trivial) hseg
  · right; left
    have t0 : (X.sp + 160#64).toNat = X.sp.toNat + 160 := (G trivial).fr (o := 160) (by norm_num)
    simp only [vecB, GenF.Layouts.Vec.byteSize]
    rw [t0]
    omega
  · have hbd : X.ip.toNat + 16 * X.inst.length ≤ 0xc0000000 := by
      rcases (hIn trivial).2.2 with h0 | ⟨-, h, -⟩
      · have := hq.2.2; rw [← hq.1, h0] at this; simp at this
      · rw [inWindow_iff] at h; simp only [GenF.Layouts.E.byteSize] at h; omega
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_drop, hseg,
      eB, GenF.Layouts.E.byteSize]
    omega
  · exact ⟨g, allocAt_frame hat (fw149 (G trivial) M _ _) fun a h => keepA_out hat.1 (by
      have := h.1; have := h.2; omega), by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, .inl (noRoom161 (G trivial) hq fun hr => hs.2 ?_)⟩ hacc
    convert hr using 3
    exact sum149 (G trivial) (hIn trivial) hq (hrd0 trivial).2.1 (hrd0 trivial).2.2.2.1
  · obtain ⟨h', live', hA', hr, bufs, hperm, hfr, hEV⟩ := hret1_16
    have t160 : (X.sp + 160#64).toNat = X.sp.toNat + 160 := (G trivial).fr (o := 160) (by norm_num)
    refine k _ _ (post149 (G trivial) hae (hFr trivial) (hH0 trivial) hR2 (hTr trivial) hK hSh s80 hq h20
      (hES trivial) (fun a ha => hret1_14 a fun hw => ha ?_) (by rw [hret1_17]; simp only [MachineState.code_setMem])
      hA' ?_ hperm hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rcases hw with h | ⟨h1, h2⟩ | h
      · exact .inl (.inl h)
      · change (X.sp + 160#64).toNat ≤ a.toNat at h1
        change a.toNat < (X.sp + 160#64).toNat + 24 at h2
        exact .inr ⟨by omega, by omega⟩
      · exact .inl (.inr (.inr h))
    · convert hr using 3
      exact (sum149 (G trivial) (hIn trivial) hq (hrd0 trivial).2.1 (hrd0 trivial).2.2.2.1).symm
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hEV
      exact hEV
    all_goals dsimp only [Tactic.rf]
    all_goals first | exact h19 | exact h22 | exact h23 | exact h24 | exact h25

/-- **B**: labels 149 to 252, the first point by `concat`, then the five lanes' samples. -/
theorem point_proof : PointGoal env p i L n need := by
  intro X Q ret rest V t2 r M he F hE hst hC k252
  have k494 : ∀ xs tj r' M', Smp X V t2 xs tj r' M' → xs.length = 4 → tj.sponge.ground = none →
      AtO p i Q ret X.top rest 494 r' M' := fun _ _ _ _ hS hl hg => s247 he F hE hS hl hg k252
  have k468 : ∀ xs tj r' M', Smp X V t2 xs tj r' M' → xs.length = 3 → tj.sponge.ground = none →
      AtO p i Q ret X.top rest 468 r' M' := fun _ _ _ _ hS hl hg => s234 he F hE hS hl hg k494
  have k436 : ∀ xs tj r' M', Smp X V t2 xs tj r' M' → xs.length = 2 → tj.sponge.ground = none →
      AtO p i Q ret X.top rest 436 r' M' := fun _ _ _ _ hS hl hg => s218 he F hE hS hl hg k468
  have k404 : ∀ xs tj r' M', Smp X V t2 xs tj r' M' → xs.length = 1 → tj.sponge.ground = none →
      AtO p i Q ret X.top rest 404 r' M' := fun _ _ _ _ hS hl hg => s202 he F hE hS hl hg k436
  exact b149 he F hE hst hC fun _ _ h1 =>
    b162 he F hE hst h1 (fun _ _ hS hg => s187 he F hE hS rfl hg k404) k404

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.point_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.point_proof
