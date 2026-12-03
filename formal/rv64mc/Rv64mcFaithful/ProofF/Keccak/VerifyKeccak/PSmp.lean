/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSmp

  **The lanes' samples of `verify_keccak`** (labels 187 to 252, part B's tail): the invariant at each inlined
  `sample`'s `duplex` (`Smp`: the samples taken so far stored in the lanes' 80-byte buffer, the rest of `C252` but
  the fifth sample), carried by a change in the stack below `sp`, the sponge and the buffer's free part (`smq_mv`,
  `dx_mv` for one `duplex`),
  each site's `duplex` to the next site (`s187` to `s234`), and the last one to `C252` (`s247`).

  ## Main definitions

  * `PW`, `DW`, `Smq`, `Smp`

  ## Main results

  * `smq_mv`: the invariant carried by a step of the samples; `dx_mv`: one `duplex` and its sample stored
  * `c252_of`: the invariant with five samples gives `C252`
  * `samples_snoc`, `sample_dx`: the Model's samples, one more at the end
  * `s187`, `s202`, `s218`, `s234`, `s247`: the five sites
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSeg
import Rv64mcFaithful.ProofF.BytecodeNew.Members.Defs

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript.Sample (ground_tag sample_none sample_some with_none challenge_at)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

theorem align80 : alignSize 80 = 80 := by decide

/-- **The write set of the samples**: the stack below `sp`, the sponge, the lanes' buffer at `w` from byte `lo`. -/
def PW (X : Ctx) (w : Word) (lo : Nat) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) ∨
    (w.toNat + lo ≤ a.toNat ∧ a.toNat < w.toNat + 80)

/-- **Between the lanes' samples**: `C252`'s facts but the lanes' samples, with the transcript at `ts`, the samples
`xs` stored in the buffer at `x9`, `x8 = 1`. -/
def Smq (X : Ctx) (V : Vals) (t2 : Model.TState) (xs : List E) (ts : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bP bL, Fr X r M ∧ Heap X (bL ++ bP ++ bS) (vkS252 X.ls) M ∧ Run2 X V t2 ∧ Tr X ts M ∧
    Cont X (kSeg X.shape X.inst X.output V.seg) (kSegFail X.shape X.inst X.output V.seg) t2 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4) ∧
    EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP ∧
    BufH (r .x9) 80 bL ∧ ES M (r .x9) xs ∧ r .x8 = 1#64 ∧
    r .x18 = 1#64 ∧ r .x19 = 16#64 ∧ BufH (r .x20) 16 bS ∧ ES M (r .x20) V.seg ∧ r .x21 = holesA ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x25 = X.res ∧ r .x26 = X.ip

/-- **At a sample's `duplex`**: `Smq` with the samples `xs` the Model's from `t2`, to `tj`. -/
def Smp (X : Ctx) (V : Vals) (t2 : Model.TState) (xs : List E) (tj : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (Model.TM.samples xs.length).run t2 = some (xs, tj) ∧ Smq X V t2 xs tj r M

/-- Two distinct blocks in use are apart. -/
theorem at_disj {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} (hat : AllocAt ae M g lv)
    {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv) (hne : c ≠ b) : Disj b c :=
  BytecodeNew.Members.live_disj (List.pairwise_append.1 hat.1.2.2.1.disj).2.1 hb hc hne

theorem at_add {X : Ctx} (G : Geo X) {o k : Nat} (h : o + k < 0xa50) :
    (X.at_ o + BitVec.ofNat 64 k).toNat = X.sp.toNat + o + k := by
  rw [Rv64mc.toNat_add_ofNat (by rw [G.at (by omega)]; have := G.hi; rw [G.sp]; omega), G.at (by omega)]

/-- **`xs ++ es` from `p`**, from `xs` and the elements of `es` after it. -/
theorem es_append {M : MachineState} {p : Word} {xs es : List E} (h : ES M p xs)
    (he : ∀ k (h : k < es.length), EAtH M (p + BitVec.ofNat 64 (16 * (xs.length + k))) (Model.limbs es[k]))
    (hb : p.toNat + 16 * (xs.length + es.length) < 2 ^ 64) : ES M p (xs ++ es) := by
  refine ⟨by simp only [List.map_append, List.length_append, List.length_map, GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩
  simp only [List.map_append, List.length_append, List.length_map] at hk
  simp only [List.map_append]
  by_cases hkx : k < xs.length
  · have := h.2 k (by simpa using hkx)
    rwa [List.getElem_append_left (by simpa using hkx)]
  · have := he (k - xs.length) (by omega)
    rw [List.getElem_append_right (by simpa using hkx)]
    simp only [List.length_map, List.getElem_map, GenF.Layouts.E.byteSize]
    rwa [show xs.length + (k - xs.length) = k by omega] at this

set_option maxHeartbeats 400000 in
/-- **The invariant carried** by a change in `PW` past the samples stored: the sponge `s`, the samples `es` stored
after `xs`. -/
theorem smq_mv {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 tj : Model.TState}
    {xs es : List E} {r r' : Reg → Word} {M M' : MachineState} {s : Model.SpongeRust}
    (hS : Smq X V t2 xs tj r M) (hk : FrameW (PW X (r .x9) (16 * xs.length)) M M') (hc : M'.code = M.code)
    (hs : SpongeAt M' X.tr s)
    (hes : xs.length + es.length ≤ 5)
    (hel : ∀ k (h : k < es.length), EAtH M' (r .x9 + BitVec.ofNat 64 (16 * (xs.length + k))) (Model.limbs es[k]))
    (h2 : r' .x2 = X.sp) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9) (h18 : r' .x18 = r .x18)
    (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    Smq X V t2 (xs ++ es) { tj with sponge := s } r' M' := by
  obtain ⟨bS, bP, bL, hFr, hH, hR2, hT, hK, hSh, s80, s88, s48, hEV, hBL, hES9, e8, e18, e19, hB20, hES20, e21,
    e22, e23, e24, e25, e26⟩ := hS
  rcases hBL with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  rw [align80] at hbs
  obtain ⟨⟨g, hat, hhi⟩, hnd, hown, -⟩ := hH
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have htr := tr_ge G
  have hbm : b ∈ [b] ++ bP ++ bS ++ X.live := by simp
  have hbl : b ∉ X.live := (hown b (by simp)).1
  have hbh := block_heap hat hbm
  have hdl : ∀ c ∈ X.live, Disj b c := fun c hc =>
    at_disj hat hbm (by simp [hc]) fun e => hbl (e ▸ hc)
  have hnd' := List.nodup_append.1 (List.nodup_append.1 hnd).1
  have hsub : ∀ c ∈ bP ++ bS, c ∈ [b] ++ bP ++ bS ++ X.live := fun c hc => by
    simp only [List.mem_append] at hc ⊢; rcases hc with hc | hc <;> simp [hc]
  have hdP : ∀ c ∈ bP ++ bS, Disj b c := fun c hc => by
    refine at_disj hat hbm (hsub c hc) fun e => ?_
    rw [e] at hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hnd'.2.2 b (by simp) b hc rfl
    · exact (List.nodup_append.1 hnd).2.2 b (by simp) b hc rfl
  have hW : ∀ a, PW X (r .x9) (16 * xs.length) a → X.Wr a ∧
      (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
    rintro a (h | h | h)
    · exact stepW_fr G (StepW.stack h.1 h.2)
    · exact sw_fr G (.inr (.inr h))
    · refine stepW_fr G (StepW.free (by omega) (by omega) fun c hc hm => ?_)
      have := hdl c hc
      simp only [Hole.Mem, Hole.stop] at hm
      unfold Disj Hole.stop at this
      omega
  have hFr' : Fr X r' M' := Fr.keep_gen G hFr hk hW hc h2
  have hat' : AllocAt X.env.alloc M' g ([b] ++ bP ++ bS ++ X.live) := by
    refine allocAt_frame hat hk fun a h => ?_
    rcases h with h | h | h
    · exact keepA_out hat.1 ⟨by omega, by omega⟩
    · exact keepA_out hat.1 ⟨by omega, by omega⟩
    · exact keepA_live hat.1 (by omega) hbm ⟨by omega, by simp only [Hole.stop]; omega⟩
  have hTr' : Tr X { tj with sponge := s } M' := by
    refine tr_gen G hae hT hk (fun a h => ?_) hs
    rcases h with h | h | h
    · exact .inl (StepW.stack h.1 (by omega))
    · exact .inr h
    · refine .inl (StepW.free (by omega) (by omega) fun c hc hm => ?_)
      have := hdl c hc
      simp only [Hole.Mem, Hole.stop] at hm
      unfold Disj Hole.stop at this
      omega
  have nF : ∀ a : Word, X.sp.toNat ≤ a.toNat → a.toNat < X.top.toNat → ¬ PW X (r .x9) (16 * xs.length) a := by
    rintro a h1 h2 (h | h | h) <;> omega
  have hsl : ∀ o, o < 0xa50 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hk _ (nF _ (by rw [G.at ho]; omega) (by rw [G.at ho]; omega))
  have nB : ∀ c ∈ bP ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.addr + c.size →
      ¬ PW X (r .x9) (16 * xs.length) x := by
    intro c hc x h1 h2 hx
    have := hdP c hc
    have := block_heap hat (hsub c hc)
    unfold Disj Hole.stop at *
    rcases hx with h | h | h <;> omega
  have hEV' : EVecAtH M' (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP := by
    refine hEV.keep hk ⟨nF _ ?_ ?_, nF _ ?_ ?_, nF _ ?_ ?_⟩ fun c hc => nB c (by simp [hc])
    all_goals first
      | (rw [at_add G (by simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; norm_num)];
         simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len]; omega)
  have hseg : V.seg.length = 1 := seg_length (Ctx.depth12 hFr.1) hR2
  have hES20' : ES M' (r' .x20) V.seg := by
    rw [h20]
    refine elist_frame hES20 hk fun x h1 h2 => ?_
    rcases hB20 with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
    · omega
    rw [align16] at hcs
    simp only [List.length_map, hseg] at h2
    exact nB c (by simp) x (by omega) (by omega)
  have hES9' : ES M' (r' .x9) (xs ++ es) := by
    rw [h9]
    refine es_append (elist_frame hES9 hk fun x h1 h2 => ?_) hel (by omega)
    simp only [List.length_map] at h2
    rintro (h | h | h) <;> omega
  refine ⟨bS, bP, [b], hFr', ⟨⟨g, hat', hhi⟩, hnd, hown, live_keep G hFr'.2.2.2.1⟩, hR2, hTr', hK,
    ⟨(hsl _ (by norm_num)).trans hSh.1, (hsl _ (by norm_num)).trans hSh.2⟩, (hsl _ (by norm_num)).trans s80,
    (hsl _ (by norm_num)).trans s88, (hsl _ (by norm_num)).trans s48, hEV', ?_, hES9', h8.trans e8, h18.trans e18,
    h19.trans e19, h20 ▸ hB20, hES20', h21.trans e21, h22.trans e22, h23.trans e23, h24.trans e24, h25.trans e25,
    h26.trans e26⟩
  rw [h9]
  exact .inr ⟨by decide, b, rfl, hba, by rw [hbs, align80]⟩

theorem duplex_ground (r : Model.SpongeRust) : r.duplex.ground = r.ground := by
  simp only [Model.SpongeRust.duplex]

/-- With no ground challenge, a sample is `duplex`'s challenge. -/
theorem sample_dx {r : Model.SpongeRust} (hg : r.ground = none) :
    r.sample = (Model.challengeRust r.duplex.state, r.duplex) := sample_none hg

/-! ## The Model's samples, one at the end -/

/-- **One more sample, at the end**. -/
theorem samples_snoc : ∀ (j : Nat) {t tj : Model.TState} {xs : List E},
    (Model.TM.samples j).run t = some (xs, tj) →
    (Model.TM.samples (j + 1)).run t = some (xs ++ [tj.sponge.sample.1], { tj with sponge := tj.sponge.sample.2 })
  | 0, t, tj, xs, h => by
    simp only [Model.TM.samples, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | j + 1, t, tj, xs, h => by
    have e : ∀ k, (Model.TM.samples (k + 1)).run t = ((Model.TM.samples k).run
        { t with sponge := t.sponge.sample.2 }).map fun p => (t.sponge.sample.1 :: p.1, p.2) := fun k => by
      simp only [Model.TM.samples, StateT.run, bind, StateT.bind, Model.TM.sample, Pure.pure, StateT.pure]
      rw [Option.bind_some]
      generalize Model.TM.samples k _ = o
      cases o <;> rfl
    rw [e] at h
    obtain ⟨⟨ys, tk⟩, hy, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [e, samples_snoc j hy]
    rfl

/-- The write set of `duplex` on the transcript's sponge, from this frame. -/
def DW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
    (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328)

set_option maxHeartbeats 400000 in
/-- **A sample by `duplex`**: from the invariant with no ground challenge, `duplex`'s frame and sponge, the
challenge's two lanes stored at the next entry of the buffer and the ground's tag cleared, the invariant with one
more sample, still no ground challenge. -/
theorem dx_mv {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r r' : Reg → Word} {M m1 : MachineState} (hS : Smp X V t2 xs tj r M)
    (hg : tj.sponge.ground = none) (hl : xs.length < 5) (hk1 : FrameW (DW X) M m1) (hc1 : m1.code = M.code)
    (hs1 : SpongeAt m1 X.tr tj.sponge.duplex) {a0 a1 : Word}
    (ha0 : a0.toNat = (r .x9).toNat + 16 * xs.length) (ha1 : a1.toNat = (r .x9).toNat + 16 * xs.length + 8)
    (h2 : r' .x2 = X.sp) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9) (h18 : r' .x18 = r .x18)
    (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    Smp X V t2 (xs ++ [tj.sponge.sample.1]) { tj with sponge := tj.sponge.sample.2 } r'
      (((m1.setMem a0 (m1.getMem (X.tr + 24#64))).setMem a1 (m1.getMem (X.tr + 32#64))).setMem X.tr 0#64) ∧
      tj.sponge.sample.2.ground = none := by
  obtain ⟨hrun, hS⟩ := hS
  obtain ⟨bS, bP, bL, -, ⟨⟨g, hat, -⟩, -⟩, -, -, -, -, -, -, -, -, hB, -⟩ := id hS
  rcases hB with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
  · omega
  subst hbe
  rw [align80] at hbs
  have hbh := block_heap hat (show b ∈ [b] ++ bP ++ bS ++ X.live by simp)
  have hsp := G.sp
  have hlo := G.lo
  have hl' := X.env.layout
  have htr := tr_ge G
  have hsm := sample_dx hg
  rw [hsm]
  have n0 : a0 ≠ X.tr := ne_toNat (by omega)
  have n1 : a1 ≠ X.tr := ne_toNat (by omega)
  have hk : FrameW (PW X (r .x9) (16 * xs.length)) M
      (((m1.setMem a0 (m1.getMem (X.tr + 24#64))).setMem a1 (m1.getMem (X.tr + 32#64))).setMem X.tr 0#64) :=
    have k0 : FrameW (PW X (r .x9) (16 * xs.length)) M m1 :=
      hk1.mono fun a h => by rcases h with h | h; exacts [.inl h, .inr (.inl h)]
    have w0 : PW X (r .x9) (16 * xs.length) a0 := .inr (.inr ⟨by omega, by omega⟩)
    have w1 : PW X (r .x9) (16 * xs.length) a1 := .inr (.inr ⟨by omega, by omega⟩)
    have w2 : PW X (r .x9) (16 * xs.length) X.tr := .inr (.inl ⟨le_refl _, by omega⟩)
    ((k0.setMem w0).setMem w1).setMem w2
  have hs2 : SpongeAt ((m1.setMem a0 (m1.getMem (X.tr + 24#64))).setMem a1 (m1.getMem (X.tr + 32#64))) X.tr
      tj.sponge.duplex :=
    hs1.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => by
      have := hx.1
      rw [MachineState.getMem_setMem_ne (ne_toNat (by omega)), MachineState.getMem_setMem_ne (ne_toNat (by omega))]
  have hs3 := hs2.clearGround (by omega)
  rw [with_none ((duplex_ground _).trans hg)] at hs3
  have hch := challenge_at hs1
  refine ⟨⟨?_, smq_mv G hae hS hk (by simp only [MachineState.code_setMem]; exact hc1) hs3 (by simp; omega)
    (fun k hk => ?_) h2 h8 h9 h18 h19 h20 h21 h22 h23 h24 h25 h26⟩, (duplex_ground _).trans hg⟩
  · have := samples_snoc _ hrun
    rw [hsm] at this
    simpa using this
  · simp only [List.length_singleton] at hk
    obtain rfl : k = 0 := by omega
    have e0 : r .x9 + BitVec.ofNat 64 (16 * (xs.length + 0)) + BitVec.ofNat 64 GenF.Layouts.E.c0 = a0 :=
      BitVec.eq_of_toNat_eq (by
        simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
    have e1 : r .x9 + BitVec.ofNat 64 (16 * (xs.length + 0)) + BitVec.ofNat 64 GenF.Layouts.E.c1 = a1 :=
      BitVec.eq_of_toNat_eq (by
        simp only [GenF.Layouts.E.c1]
        rw [Rv64mc.toNat_add_ofNat (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega),
          Rv64mc.toNat_add_ofNat (by omega)]; omega)
    simp only [EAtH, List.getElem_singleton, e0, e1]
    have n10 : a0 ≠ a1 := ne_toNat (by omega)
    constructor
    · rw [MachineState.getMem_setMem_ne n0, MachineState.getMem_setMem_ne n10, MachineState.getMem_setMem_eq]
      exact hch.1
    · rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq]
      exact hch.2

theorem smp_x2 {X : Ctx} {V : Vals} {t2 ts : Model.TState} {xs : List E} {r : Reg → Word} {M : MachineState}
    (hS : Smp X V t2 xs ts r M) : r .x2 = X.sp := by
  obtain ⟨-, -, -, -, hFr, -⟩ := hS
  exact hFr.2.1

/-- The lanes' buffer in the heap, 8-aligned. -/
theorem smq_buf {X : Ctx} {V : Vals} {t2 ts : Model.TState} {xs : List E} {r : Reg → Word} {M : MachineState}
    (hS : Smq X V t2 xs ts r M) : X.env.alloc.bottom ≤ (r .x9).toNat ∧ (r .x9).toNat + 80 ≤ X.env.alloc.top ∧
      (r .x9).toNat % 8 = 0 := by
  obtain ⟨bS, bP, bL, -, ⟨⟨g, hat, -⟩, -⟩, -, -, -, -, -, -, -, -, hB, -⟩ := id hS
  rcases hB with ⟨h0, -⟩ | ⟨-, b, hbe, hba, hbs⟩
  · omega
  subst hbe
  rw [align80] at hbs
  have := block_heap hat (show b ∈ [b] ++ _ ++ _ ++ X.live by simp)
  omega

/-- After `duplex`, no ground challenge: the tag is not `1`. -/
theorem dx_tag {m : MachineState} {a : Word} {s : Model.SpongeRust} (h : SpongeAt m a s) (hg : s.ground = none) :
    m.getMem a &&& 1#64 = 0#64 := by
  rcases ground_tag h with ⟨h0, -⟩ | ⟨e, -, hs, -⟩
  · exact h0
  · rw [hg] at hs; cases hs

theorem dx_ne1 {m : MachineState} {a : Word} {s : Model.SpongeRust} (h : SpongeAt m a s) (hg : s.ground = none) :
    m.getMem a ≠ 1#64 := fun e => by have := dx_tag h hg; rw [e] at this; exact absurd this (by decide)

/-- `duplex`'s frame, as `DW`. -/
theorem dw_of {X : Ctx} {M m1 : MachineState}
    (h : ∀ a, ¬StackW X.env X.sp
      (fun a => X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + GenF.Layouts.Sponge.byteSize) a →
      m1.getMem a = M.getMem a) : FrameW (DW X) M m1 :=
  fun a ha => h a ha

set_option rv_sym.heap true in
/-- **Label 187**: the first sample by `duplex`, to label 202. -/
theorem s187 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hS : Smp X V t2 xs tj r M) (hl : xs.length = 0) (hg : tj.sponge.ground = none)
    (k : ∀ xs' tj' r' M', Smp X V t2 xs' tj' r' M' → xs'.length = 1 → tj'.sponge.ground = none →
      AtO p i Q ret X.top rest 404 r' M') :
    AtO p i Q ret X.top rest 374 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨-, -, -, hFr, -, -, hT, -, -, -, -, -, -, -, -, h8, -, -, -, -, -, h22, -⟩ := hS.2
  have hb9 := smq_buf hS.2
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hs0 := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
    .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h22 h8)
  replace G : True → Geo X := fun _ => G
  replace hS : True → Smp X V t2 xs tj r M := fun _ => hS
  clear hFr hT
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [404, 436] with [hL, hnD] using [hDx tj.sponge]
  all_goals first
    | exact absurd hc (dx_ne1 hret1_16 ((duplex_ground _).trans hg))
    | (have hD := dx_mv (G trivial) hae (hS trivial) hg (by omega) (dw_of hret1_14) hret1_17 hret1_16
          (a0 := r .x9) (a1 := r .x9 + 8#64) (by omega) (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          (r' := Tactic.rf (r1 .x0) (r1 .x1) X.sp (r1 .x3) (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (1#64)
            (r .x9) (MachineState.getMem m1 (X.tr + 8#64)) (MachineState.getMem m1 (X.tr + 16#64))
            (MachineState.getMem m1 (X.tr + 24#64)) (MachineState.getMem m1 (X.tr + 32#64))
            (MachineState.getMem m1 X.tr)
            (r1 .x15) (r1 .x16) (r1 .x17) (r .x18) (r .x19) (r .x20) (r .x21) X.tr (r .x23)
            (r .x24) (r .x25) (r .x26) (r .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
          rfl hR_3.symm rfl rfl rfl rfl rfl hR_2.symm rfl rfl rfl rfl
       exact k _ _ _ _ hD.1 (by simp [hl]) hD.2)

set_option rv_sym.heap true in
/-- **Label 202**: sample 1 by `duplex`, to label 218. -/
theorem s202 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hS : Smp X V t2 xs tj r M) (hl : xs.length = 1) (hg : tj.sponge.ground = none)
    (k : ∀ xs' tj' r' M', Smp X V t2 xs' tj' r' M' → xs'.length = 2 → tj'.sponge.ground = none →
      AtO p i Q ret X.top rest 436 r' M') :
    AtO p i Q ret X.top rest 404 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨-, -, -, hFr, -, -, hT, -, -, -, -, -, -, -, -, h8, -, -, -, -, -, h22, -⟩ := hS.2
  have hb9 := smq_buf hS.2
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hs0 := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
    .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h22 h8)
  replace G : True → Geo X := fun _ => G
  replace hS : True → Smp X V t2 xs tj r M := fun _ => hS
  clear hFr hT
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [436, 468] with [hL, hnD] using [hDx tj.sponge]
  all_goals first
    | exact absurd hc (dx_ne1 hret1_16 ((duplex_ground _).trans hg))
    | (refine k _ _ _ _ (dx_mv (G trivial) hae (hS trivial) hg (by omega) (dw_of hret1_14) hret1_17 hret1_16
          (a0 := r .x9 + 16#64) (a1 := r .x9 + 24#64) (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 (by simp [hl]) (by rw [sample_dx hg, duplex_ground]; exact hg)
       all_goals first | rfl | exact hR_3.symm | exact hR_2.symm)

set_option rv_sym.heap true in
/-- **Label 218**: sample 2 by `duplex`, to label 234. -/
theorem s218 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hS : Smp X V t2 xs tj r M) (hl : xs.length = 2) (hg : tj.sponge.ground = none)
    (k : ∀ xs' tj' r' M', Smp X V t2 xs' tj' r' M' → xs'.length = 3 → tj'.sponge.ground = none →
      AtO p i Q ret X.top rest 468 r' M') :
    AtO p i Q ret X.top rest 436 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨-, -, -, hFr, -, -, hT, -, -, -, -, -, -, -, -, h8, -, -, -, -, -, h22, -⟩ := hS.2
  have hb9 := smq_buf hS.2
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hs0 := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
    .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h22 h8)
  replace G : True → Geo X := fun _ => G
  replace hS : True → Smp X V t2 xs tj r M := fun _ => hS
  clear hFr hT
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [468, 494] with [hL, hnD] using [hDx tj.sponge]
  all_goals first
    | exact absurd hc (dx_ne1 hret1_16 ((duplex_ground _).trans hg))
    | (refine k _ _ _ _ (dx_mv (G trivial) hae (hS trivial) hg (by omega) (dw_of hret1_14) hret1_17 hret1_16
          (a0 := r .x9 + 32#64) (a1 := r .x9 + 40#64) (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 (by simp [hl]) (by rw [sample_dx hg, duplex_ground]; exact hg)
       all_goals first | rfl | exact hR_3.symm | exact hR_2.symm)

set_option rv_sym.heap true in
/-- **Label 234**: sample 3 by `duplex`, to label 247. -/
theorem s234 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hS : Smp X V t2 xs tj r M) (hl : xs.length = 3) (hg : tj.sponge.ground = none)
    (k : ∀ xs' tj' r' M', Smp X V t2 xs' tj' r' M' → xs'.length = 4 → tj'.sponge.ground = none →
      AtO p i Q ret X.top rest 494 r' M') :
    AtO p i Q ret X.top rest 468 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨-, -, -, hFr, -, -, hT, -, -, -, -, -, -, -, -, h8, -, -, -, -, -, h22, -⟩ := hS.2
  have hb9 := smq_buf hS.2
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hs0 := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
    .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h22 h8)
  replace G : True → Geo X := fun _ => G
  replace hS : True → Smp X V t2 xs tj r M := fun _ => hS
  clear hFr hT
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [494, 504] with [hL, hnD] using [hDx tj.sponge]
  all_goals first
    | exact absurd (dx_tag hret1_16 ((duplex_ground _).trans hg)) hc
    | (refine k _ _ _ _ (dx_mv (G trivial) hae (hS trivial) hg (by omega) (dw_of hret1_14) hret1_17 hret1_16
          (a0 := r .x9 + 48#64) (a1 := r .x9 + 56#64) (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          (by rw [Rv64mc.toNat_add_ofNat (by omega)]; omega)
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 (by simp [hl]) (by rw [sample_dx hg, duplex_ground]; exact hg)
       all_goals first | rfl | exact hR_3.symm | exact hR_2.symm)


/-- **Label 252 from the last `duplex`**: the four samples stored, the fifth's lanes in `x10`, `x11`. -/
theorem c252_of {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r r' : Reg → Word} {M m1 : MachineState} (hS : Smp X V t2 xs tj r M) (hl : xs.length = 4)
    (hg : tj.sponge.ground = none) (hk1 : FrameW (DW X) M m1) (hc1 : m1.code = M.code)
    (hs1 : SpongeAt m1 X.tr tj.sponge.duplex)
    (h2 : r' .x2 = X.sp) (h9 : r' .x9 = r .x9) (h10 : r' .x10 = m1.getMem (X.tr + 24#64))
    (h11 : r' .x11 = m1.getMem (X.tr + 32#64)) (h18 : r' .x18 = r .x18)
    (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) :
    C252 X { V with lp := xs ++ [tj.sponge.sample.1] } { tj with sponge := tj.sponge.sample.2 } r' m1 := by
  obtain ⟨hrun, hS⟩ := hS
  have hrun5 := samples_snoc _ hrun
  rw [hl] at hrun5
  have hm := smq_mv (es := []) (r' := Function.update r' .x8 (r .x8)) G hae hS
    (hk1.mono fun a h => by rcases h with h | h; exacts [.inl h, .inr (.inl h)]) hc1 hs1 (by simp; omega)
    (fun k hk => absurd hk (by simp)) h2 (by simp) h9 h18 h19 h20 h21 h22 h23 h24 h25 h26
  rw [sample_dx hg] at hrun5 ⊢
  simp only [List.append_nil] at hm
  obtain ⟨bS, bP, bL, hFr, hH, hR2, hT, hK, hSh, s80, s88, s48, hEV, hB9, hE9, -, e18, e19, hB20, hE20, e21, e22,
    e23, e24, e25, e26⟩ := hm
  have hch := challenge_at hs1
  refine ⟨bS, bP, bL, ?_, hH, ⟨t2, hR2, hrun5⟩, hT, Cont.step252 hK hrun5, hSh, s80, s88, s48,
    instH_of G hFr.2.2.2.1, outH_of G hFr.2.2.2.1, hEV, ?_, ?_, ⟨h10.trans ?_, h11.trans ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_,
    ?_, ?_, ?_, ?_⟩
  · exact ⟨hFr.1, h2, hFr.2.2⟩
  · exact hB9
  · show ES m1 (r' .x9) ((xs ++ [_]).take 4)
    rw [List.take_left' hl]
    exact hE9
  · show _ = (Model.limbs ((xs ++ [_]).getD 4 0)).1
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simpa [hl] using hch.1
  · show _ = (Model.limbs ((xs ++ [_]).getD 4 0)).2
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simpa [hl] using hch.2
  exacts [e18, e19, hB20, hE20, e21, e22, e23, e24, e25, e26]

set_option rv_sym.heap true in
/-- **Label 247**: the fifth sample by `duplex`, to `C252`. -/
theorem s247 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t2 tj : Model.TState}
    {xs : List E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hS : Smp X V t2 xs tj r M) (hl : xs.length = 4) (hg : tj.sponge.ground = none)
    (k252 : ∀ V' t3 r' M', C252 X V' t3 r' M' → AtO p i Q ret X.top rest 504 r' M') :
    AtO p i Q ret X.top rest 494 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨-, -, -, hFr, -, -, hT, -, -, -, -, -, -, -, -, h8, -, -, -, -, -, h22, -⟩ := hS.2
  have hb9 := smq_buf hS.2
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hs0 := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs0
  have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
    .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
  have h2 : r .x2 = X.sp := hFr.2.1
  have hR := And.intro h2 (And.intro h22 h8)
  replace G : True → Geo X := fun _ => G
  replace hS : True → Smp X V t2 xs tj r M := fun _ => hS
  clear hFr hT
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [504] with [hL, hnD] using [hDx tj.sponge]
  refine k252 _ _ _ _ (c252_of (G trivial) hae (hS trivial) hl hg (dw_of hret1_14) hret1_17 hret1_16 ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals first | rfl | exact hR_2.symm

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.s187' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.s187

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.s247' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.s247
