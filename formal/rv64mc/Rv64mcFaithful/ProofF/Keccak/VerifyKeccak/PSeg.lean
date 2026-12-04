/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PSeg

  **Labels 109 to 149 of `verify_keccak`**: the segment samples' buffer (16 bytes from `ALLOCATOR`, or `halt`) and
  the inlined `sample` of its one challenge (the ground challenge, or `duplex` and lanes 0 and 1), to `C149`.

  ## Main results

  * `segA`: label 109 to `C149`, or `halt` (a stop without `Room`)
  * `at131`, `c149_mk`: the challenge's stores and `C149`
  * `tr_gen`, `seg_mid`, `alloc_frame`, `sponge_alloc`: the transcript and the frame through the allocation and the
    sponge's change
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFrame
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCont
import Rv64mc.Proof.Transcript.Sample
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.Proof.Transcript.Sample (ground_tag sample_none sample_some with_none challenge_at)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-- **The write set of labels 109 to 149**: a step's (the call's stack, the allocator's static, the heap outside the
blocks in use), the allocation's slot at `0x5c0`, the sponge. -/
def SW (X : Ctx) (a : Word) : Prop :=
  StepW X.env X.live X.sp a ∨ (X.sp.toNat + 0x5c0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x5d8) ∨
    (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328)

theorem tr_ge {X : Ctx} (G : Geo X) : X.top.toNat ≤ X.tr.toNat ∧ X.tr.toNat + 360 ≤ 0xc0000000 := by
  obtain ⟨-, -, -, ⟨htr, hhi⟩, -⟩ := G.pre
  rw [G.x2] at htr
  exact ⟨htr, hhi⟩

theorem sw_fr {X : Ctx} (G : Geo X) {a : Word} (h : SW X a) : X.Wr a ∧
    (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
    (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have ht := (tr_ge G).1
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact stepW_fr G h
  · exact ⟨.inl ⟨by omega, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩
  · refine ⟨.inr (.inl (.inr ⟨h1, ?_⟩)), .inr (by omega), .inr (by omega)⟩
    simp only [GenF.Layouts.Transcript.byteSize, show X.regs .x11 = X.tr from rfl]; omega

/-- **The transcript at `tk` with the sponge `s`** after a change in a step's write set at `top` (the frame, the
allocator's static, the heap outside the blocks in use) and the sponge's 328 bytes. -/
theorem tr_gen {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {M M' : MachineState} {W : Word → Prop}
    {tk : Model.TState} {s : Model.SpongeRust} (hT : Tr X tk M) (hk : FrameW W M M')
    (hW : ∀ a, W a → StepW X.env X.live X.top a ∨ (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328))
    (hs : SpongeAt M' X.tr s) : Tr X { tk with sponge := s } M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, -⟩ := G.pre
  rw [G.x2] at hrq
  replace hrq : ReadOk X.env X.top (proofAddr X.m X.tr) GenF.Layouts.Proof.byteSize := hrq
  replace hoff : OffFree X.env X.live (proofAddr X.m X.tr) GenF.Layouts.Proof.byteSize := hoff
  obtain ⟨hT, hq⟩ := hT
  have htr := tr_ge G
  have hlo := G.lo
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hst := X.env.stat_le_stack
  have hsw : ∀ x : Word, W x → (x.toNat < X.top.toNat ∧
      (X.env.alloc.bottom ≤ x.toNat → x.toNat < X.env.alloc.top → ∀ c ∈ X.live, ¬ c.Mem x.toNat) ∧
      (X.env.stackLimit.toNat ≤ x.toNat ∨ (X.env.alloc.heap ≤ x.toNat ∧
        x.toNat < X.env.alloc.heap + X.env.alloc.statSize) ∨
        (X.env.alloc.bottom ≤ x.toNat ∧ x.toNat < X.env.alloc.top))) ∨
      (X.tr.toNat ≤ x.toNat ∧ x.toNat < X.tr.toNat + 328) := by
    intro x hx
    rcases hW x hx with hx | hx
    · refine .inl ?_
      rcases hx with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h2, fun _ h => by omega, .inl h1⟩
      · exact h.elim
      · exact ⟨by omega, fun h _ => by omega, .inr (.inl ⟨h1, h2⟩)⟩
      · exact ⟨by omega, fun _ _ c hc hm => h3 ⟨c, hc, by simp, hm⟩, .inr (.inr ⟨h1, h2⟩)⟩
    · exact .inr hx
  have e : ∀ k, k < 360 → (X.tr + BitVec.ofNat 64 k).toNat = X.tr.toNat + k := fun k hk => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hpq : proofAddr M' X.tr = proofAddr M X.tr := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    rcases hsw _ hx with h | h
    · rw [e _ (by simp only [GenF.Layouts.Transcript.proof]; omega)] at h
      simp only [GenF.Layouts.Transcript.proof] at h
      omega
    · rw [e _ (by simp only [GenF.Layouts.Transcript.proof]; omega)] at h
      simp only [GenF.Layouts.Transcript.proof] at h
      omega
  refine ⟨trSpongeT _ _ _ _ _ _ _ tk.streamOffset _ hT (by simpa using hs) ?_ hk (fun x h1 h2 hx => ?_)
    (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_) hT.stream_le, hpq.trans hq⟩
  · refine (hk _ fun hx => ?_).trans hT.streamOffset
    rcases hsw _ hx with h | h <;>
      rw [e _ (by simp only [GenF.Layouts.Transcript.stream_offset]; omega)] at h <;>
      simp only [GenF.Layouts.Transcript.stream_offset] at h <;> omega
  · simp only [GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.byteSize] at h1 h2
    rcases hsw _ hx with h | h <;> omega
  · have hal := hT.proof.aligned
    have hpa := hT.proof_apart
    rw [hq] at h1 h2 hal hpa
    simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at h2 hoff hrq hpa
    rcases hsw _ hx with ⟨hs1, hs2, hs3⟩ | h
    · rcases hs3 with hs3 | ⟨hs4, hs5⟩ | ⟨hs4, hs5⟩
      · rcases hrq with h0 | ⟨-, h5 | h5⟩
        · simp at h0
        · omega
        · omega
      · rcases hoff with h0 | ⟨-, h3 | h3⟩ | ⟨b, hb, h3, h4⟩
        · simp at h0
        · omega
        · omega
        · have h8 := G.live hb
          rw [hae] at h8 hs4 hs5; simp only [AllocEnv.image] at h8 hs4 hs5; omega
      · rcases hoff with h0 | ⟨h3 | h3, -⟩ | ⟨b, hb, h3, h4⟩
        · simp at h0
        · omega
        · omega
        · exact hs2 hs4 hs5 b hb ⟨by omega, by simp only [Hole.stop]; omega⟩
    · rcases hrq with h0 | ⟨-, h5 | h5⟩
      · simp at h0
      · omega
      · omega
  · have := hT.proof.heap b hb
    unfold InHeapB at this
    have h8 := G.live (hbl b hb)
    rcases hsw _ hx with ⟨hs1, hs2, hs3⟩ | h
    · exact hs2 (by omega) (by omega) b (hbl b hb) ⟨by omega, by simp only [Hole.stop]; omega⟩
    · omega

theorem vkS149_eq (ls : Nat) : vkS149 ls = 16 := by
  simp [vkS149, vkS, charges, allocP, alignSize_16]

/-- **The heap at 149** from the segment buffer's allocation. -/
theorem heap_of_new {X : Ctx} (G : Geo X) {r : Reg → Word} {M : MachineState} {g g' : LHeap} {q : Nat}
    (hN : AllocNew X.env g X.live X.τ 16 8 q g' M) (hFr : Fr X r M) : Heap X [⟨q, 16⟩] (vkS149 X.ls) M := by
  have hst := hN.mem.1.2.2.1.stop_le_hi (List.mem_cons_self ..)
  have htop := hN.top
  rw [alignSize_16] at hst htop
  rw [vkS149_eq]
  refine ⟨⟨g', by simpa [alignSize_16] using hN.mem, htop⟩, List.nodup_singleton _, fun b hb => ?_,
    live_keep G hFr.2.2.2.1⟩
  rw [List.mem_singleton] at hb
  subst hb
  exact ⟨by simpa [alignSize_16] using hN.fresh, by simp only [Hole.stop] at hst ⊢; omega, hN.al8⟩

/-- **Label 149** from the challenge's two stores into the new buffer. -/
theorem c149_mk {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {t1 t2 : Model.TState} {e : E}
    {r r' : Reg → Word} {m : MachineState} {g g' : LHeap} {w v0 v1 : Word} {q : Nat} (hw : w.toNat = q)
    (hFr : Fr X r m) (hN : AllocNew X.env g X.live X.τ 16 8 q g' m) (hR1 : Run1 X t1)
    (hs : (Model.TM.samples X.sbits).run t1 = some ([e], t2)) (hT : Tr X t2 m)
    (hK : Cont X (kGrind X.shape X.inst X.output) (kGrindFail X.shape X.inst X.output) t1) (hSh : Sh X m)
    (s80 : m.getMem (X.at_ 0x80) = X.op) (e0 : v0 = (Model.limbs e).1) (e1 : v1 = (Model.limbs e).2)
    (h2 : r' .x2 = X.sp) (h18 : r' .x18 = 1#64) (h19 : r' .x19 = 16#64) (h20 : r' .x20 = w)
    (h21 : r' .x21 = X.regs .x15) (h22 : r' .x22 = X.tr) (h23 : r' .x23 = allocA)
    (h24 : r' .x24 = 12#64) (h25 : r' .x25 = X.res) (h26 : r' .x26 = X.ip) :
    C149 X ⟨[e], [], 0, 0, ⟨0, [], [], []⟩, ([], [], 0), 0, [], 0, ([], [], 0), []⟩ t2 r'
      ((m.setMem w v0).setMem (w + 8#64) v1) := by
  have hlo := hN.lo
  have hhi := hN.hi
  rw [alignSize_16] at hhi
  have hl := X.env.layout
  have hsp := G.sp
  have hglo := G.lo
  have htr := tr_ge G
  have e8 : (w + 8#64).toNat = q + 8 := by rw [BitVec.toNat_add, hw]; simp; omega
  have hW : ∀ a, (a = w ∨ a = w + 8#64) → (⟨q, alignSize 16⟩ : Hole).Mem a.toNat := by
    rintro a (rfl | rfl) <;> simp only [Hole.Mem, Hole.stop, alignSize_16] <;> omega
  have hk : FrameW (fun a => a = w ∨ a = w + 8#64) m ((m.setMem w v0).setMem (w + 8#64) v1) :=
    ((FrameW.refl _ m).setMem (.inl rfl)).setMem (.inr rfl)
  have hFr' : Fr X r' ((m.setMem w v0).setMem (w + 8#64) v1) :=
    Fr.keep_gen G hFr hk (fun a h => stepW_fr G (hN.stepW (hW a h))) (by simp only [MachineState.code_setMem]) h2
  have hN' := hN.keep hk fun a h => hN.keepA (hW a h)
  have hfs : ∀ a : Word, X.env.stackLimit.toNat ≤ a.toNat →
      ((m.setMem w v0).setMem (w + 8#64) v1).getMem a = m.getMem a := fun a ha => hk a fun h => by
    rcases h with rfl | rfl <;> omega
  have hsl : ∀ o, o < 0xa50 → ((m.setMem w v0).setMem (w + 8#64) v1).getMem (X.at_ o) = m.getMem (X.at_ o) :=
    fun o ho => hfs _ (by rw [G.at ho]; omega)
  have hsp' : SpongeAt ((m.setMem w v0).setMem (w + 8#64) v1) X.tr t2.sponge := by
    have := hT.1.sponge
    simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at this
    exact this.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => hfs x (by
      have := hx.1; omega)
  refine ⟨[⟨q, 16⟩], hFr', heap_of_new G hN' hFr', ⟨t1, hR1, hs⟩, tr_gen G hae hT hk
    (fun a h => .inl ((hN.stepW (hW a h)))) hsp', Cont.step149 hK hs, ⟨(hsl _ (by norm_num)).trans hSh.1,
    (hsl _ (by norm_num)).trans hSh.2⟩, (hsl _ (by norm_num)).trans s80, instH_of G hFr'.2.2.2.1,
    outH_of G hFr'.2.2.2.1, h18, h19, by rw [h20]; exact .inr ⟨by decide, _, rfl, hw.symm, alignSize_16.symm⟩, ?_, h21,
    h22, h23, h24, h25, h26⟩
  rw [h20]
  refine ⟨by simp only [List.map, List.length, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.map, List.length] at hk
  obtain rfl : k = 0 := by omega
  have n8 : w + 8#64 ≠ w := ne_toNat (by rw [e8, hw]; omega)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.map, List.getElem_cons_zero,
    Nat.mul_zero, BitVec.add_zero]
  refine ⟨?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne n8.symm, MachineState.getMem_setMem_eq, e0]
  · rw [MachineState.getMem_setMem_eq, e1]

set_option rv_sym.heap true in
/-- **Labels 131 to 149**: the challenge stored in the segment's buffer, to `C149`. -/
theorem at131 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {t1 t2 : Model.TState} {e : E}
    {r : Reg → Word} {m : MachineState} {g g' : LHeap} {w : Word} {q : Nat}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hw : w.toNat = q)
    (hFr : Fr X r m) (hN : AllocNew X.env g X.live X.τ 16 8 q g' m) (hR1 : Run1 X t1)
    (hs : (Model.TM.samples X.sbits).run t1 = some ([e], t2)) (hT : Tr X t2 m)
    (hK : Cont X (kGrind X.shape X.inst X.output) (kGrindFail X.shape X.inst X.output) t1) (hSh : Sh X m)
    (s80 : m.getMem (X.at_ 0x80) = X.op)
    (h8 : r .x8 = w + 8#64) (h9 : r .x9 = w + 24#64) (h11 : r .x11 = (Model.limbs e).1)
    (h12 : r .x12 = (Model.limbs e).2) (h18 : r .x18 = 1#64) (h19 : r .x19 = 16#64) (h20 : r .x20 = w)
    (h21 : r .x21 = X.regs .x15) (h22 : r .x22 = X.tr) (h23 : r .x23 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (h24 : r .x24 = 12#64) (h25 : r .x25 = X.res) (h26 : r .x26 = X.ip)
    (k149 : ∀ V t2 r M, C149 X V t2 r M → AtO p i Q ret X.top rest 298 r M) :
    AtO p i Q ret X.top rest 262 r m := by
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hA1 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := F.hL.d_ALLOCATOR.trans F.hDA
  have G := Geo.of he F hE
  subst he
  have hp := F.hp
  have hL := F.hL
  have hcode : m.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top m := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hlo := hN.lo
  have hhi := hN.hi
  have hal := hN.al8
  have hsp := G.sp
  have hR := And.intro h8 h9
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r m := fun _ => hFr
  replace hT : True → Tr X t2 m := fun _ => hT
  replace hN : True → AllocNew X.env g X.live X.τ 16 8 q g' m := fun _ => hN
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [298] with [hL]
  · refine k149 _ _ _ _ (c149_mk (G trivial) hae hw (hFr trivial) (hN trivial) hR1 hs (hT trivial) hK hSh s80 h11 h12
      (hFr trivial).2.1 h18 h19 h20 h21 h22 (h23.trans hA1) h24 h25 h26)
  all_goals first | exact absurd rfl hc | exact absurd rfl hc_1

theorem samples_one (t : Model.TState) :
    (Model.TM.samples 1).run t = some ([t.sponge.sample.1], { t with sponge := t.sponge.sample.2 }) := rfl

/-- **What the allocation's call leaves**: its frame (a step's write set at `sp`, the slot at `0x5c0`) and the
`used` store at the allocator's static, inside `SW`. -/
theorem alloc_frame {X : Ctx} (G : Geo X) {M m1 : MachineState} {A v : Word} (hA : A.toNat = X.env.alloc.heap)
    (h14 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a) : FrameW (SW X) M (m1.setMem A v) := by
  intro a ha
  have hsp := G.sp
  have hlo := G.lo
  have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
  simp only [SW, not_or, not_and, not_lt] at ha
  obtain ⟨n1, n2, n3⟩ := ha
  have nA : a ≠ A := fun e => n1 (StepW.static (by rw [e, hA]) (by rw [e, hA]; omega))
  rw [MachineState.getMem_setMem_ne nA, h14 a ?_]
  rintro (h | h | h | h)
  · exact n1 h
  all_goals have := congrArg BitVec.toNat h
  · rw [t0] at this; have := n2 (by omega); omega
  · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl
    have := n2 (by omega); omega
  · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl
    have := n2 (by omega); omega

theorem sw_top {X : Ctx} (G : Geo X) {a : Word} (h : SW X a) :
    StepW X.env X.live X.top a ∨ (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328) := by
  have hsp := G.sp
  have hlo := G.lo
  rcases h with h | ⟨h1, h2⟩ | h
  · exact .inl (h.mono (fun _ h => h) (by omega))
  · exact .inl (StepW.stack (by omega) (by omega))
  · exact .inr h

/-- The write set past the allocation: the stack below `sp`, the sponge. -/
def TW (X : Ctx) (a : Word) : Prop :=
  (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨ (X.tr.toNat ≤ a.toNat ∧ a.toNat < X.tr.toNat + 328)

/-- **Past the allocation**: the frame, the new block and the transcript with the sponge `s`, kept by `TW`. -/
theorem seg_mid {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {r r' : Reg → Word}
    {M m1 m' : MachineState} {g g' : LHeap} {q : Nat} {A v : Word} {t1 : Model.TState} {s : Model.SpongeRust}
    (hFr : Fr X r M) (hT : Tr X t1 M) (hA : A.toNat = X.env.alloc.heap)
    (h14 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a) (hc1 : m1.code = M.code)
    (hN : AllocNew X.env g X.live X.τ 16 8 q g' (m1.setMem A v)) (hk : FrameW (TW X) (m1.setMem A v) m')
    (hc2 : m'.code = m1.code) (h2 : r' .x2 = X.sp) (hs : SpongeAt m' X.tr s) :
    Fr X r' m' ∧ AllocNew X.env g X.live X.τ 16 8 q g' m' ∧ Tr X { t1 with sponge := s } m' ∧
      ∀ o, o < 0x5c0 → m'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have htr := tr_ge G
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hk0 := alloc_frame G (v := v) hA h14
  have hk1 : FrameW (SW X) M m' := fun a ha => (hk a fun h => ha (by
    rcases h with h | h
    · exact .inl (StepW.stack h.1 h.2)
    · exact .inr (.inr h))).trans (hk0 a ha)
  refine ⟨Fr.keep_gen G hFr hk1 (fun a h => sw_fr G h) (hc2.trans hc1) h2,
    hN.keep hk fun a h => keepA_out hN.mem.1 ?_, tr_gen G hae hT hk1 (fun a h => sw_top G h) hs,
    fun o ho => hk1 _ fun h => ?_⟩
  · rcases h with h | h <;> constructor <;> omega
  · have := G.at (o := o) (by omega)
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := (stepW_fr G h).2.1
      rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · omega
      · exact h.elim
      · omega
      · omega
    · omega
    · omega

/-- `ReqOk` on the registers. -/
theorem regs_of_req {X : Ctx} (G : Geo X) (h : ReqOk X) : X.regs .x15 = X.regs .x12 ∧ 4 ≤ (X.regs .x12).toNat := by
  obtain ⟨-, -, -, -, -, ⟨⟨hlen, -, -⟩, -⟩, -⟩ := G.pre
  obtain ⟨hl, -, h4⟩ := h
  refine ⟨?_, h4⟩
  rw [hlen, hl]
  exact BitVec.eq_of_toNat_eq (by simp [Ctx.ls])

/-- The sponge at the transcript after the allocation's call and the `used` store. -/
theorem sponge_alloc {X : Ctx} (G : Geo X) {M m1 : MachineState} {A v : Word} {t : Model.TState}
    (hA : A.toNat = X.env.alloc.heap) (hT : Tr X t M)
    (h14 : ∀ a, ¬(StepW X.env X.live X.sp a ∨ a = X.sp + 1472#64 ∨ a = X.sp + 1472#64 + 8 ∨
      a = X.sp + 1472#64 + 16) → m1.getMem a = M.getMem a) : SpongeAt (m1.setMem A v) X.tr t.sponge := by
  have hk := alloc_frame G (v := v) hA h14
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have htr := tr_ge G
  have hs := hT.1.sponge
  simp only [GenF.Layouts.Transcript.sponge, BitVec.add_zero] at hs
  have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := G.fr (o := 1472) (by norm_num)
  have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine hs.keep (by simp only [Layouts.Sponge.byteSize]; omega) fun x hx => ?_
  have h1 := hx.1
  have h2 := hx.2
  simp only [Layouts.Sponge.byteSize] at h2
  rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [hA]; omega)), h14 x ?_]
  rintro (h | h | h | h)
  · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  all_goals have := congrArg BitVec.toNat h
  · rw [t0] at this; omega
  · rw [BitVec.toNat_add, t0] at this; have : (8 : Word).toNat = 8 := rfl; omega
  · rw [BitVec.toNat_add, t0] at this; have : (16 : Word).toNat = 16 := rfl; omega

set_option rv_sym.heap true in
theorem segA {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {t1 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C109 X t1 r M) (k149 : ∀ V t2 r M, C149 X V t2 r M → AtO p i Q ret X.top rest 298 r M) :
    AtO p i Q ret X.top rest 218 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hH0, hR1, hTr, hK, hSh, s80, hIn, hOut, h18, h21, h26, h24, h22, h25⟩ := hC
  obtain ⟨⟨g, hat, hhi⟩, -, -, hlv⟩ := hH0
  have hgo := hat.1
  have hd : X.regs .x13 = 12#64 := G.pre.2.2.2.2.1
  have hnD : X.env.stackLimit.toNat + n.duplex + 0xa50 ≤ X.top.toNat := by
    have := F.room n.duplex (by simp [Needs.all]); omega
  have hDx := F.hDx
  have hp := F.hp
  have hL := F.hL
  have hAff := F.hA
  have hHl := F.hH
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hA1 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans F.hDA
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hA1, i1]; rfl
  have hAS : AllocAtS X.env M g X.live := ⟨by simpa using hat⟩
  obtain ⟨af1, af2, af3, af4⟩ := allocFacts X.env hWM
  have hhi' : g.list.hi ≤ X.τ := by simpa using hhi
  have ha := hAff.site hae (lv := X.live) hhi' eA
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
  have hR := And.intro h2 (And.intro h18 h22)
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr X t1 M := fun _ => hTr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [298, 282] with [hL] using [ha, hHl]
  · exact (hFr trivial).2.2.2.2.1
  · -- a ground challenge
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc_2
    have hq := hN.ptr (X.sp + 1472#64) rfl
    have hD : AllocNew X.env g X.live X.τ 16 8 q g' _ := hN.done (X.sp + 1488#64)
      (by rw [(G trivial).fr (o := 1488) (by norm_num), t0])
    have hsA := sponge_alloc (G trivial) eA (hTr trivial) hret1_14
      (v := m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (X.sp + 1488#64))
    have hl := X.env.layout
    have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
    have nA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ≠ X.tr := ne_toNat (by rw [eA]; omega)
    rcases ground_tag hsA with ⟨h0, -⟩ | ⟨e, -, hg, he0, he1⟩
    · rw [MachineState.getMem_setMem_ne nA.symm] at h0
      exact absurd h0 hc
    have hs2 := hsA.clearGround (by omega)
    obtain ⟨hFr', hN', hT', hsl⟩ := seg_mid (G trivial) hae (hFr trivial) (hTr trivial) eA hret1_14 hret1_17 hD
      ((FrameW.refl _ _).setMem (.inr ⟨le_refl _, by omega⟩)) (by simp only [MachineState.code_setMem])
      (r' := r1) hret1_1 hs2
    have hsm : (Model.TM.samples X.sbits).run t1 =
        some ([e], { t1 with sponge := { t1.sponge with ground := none } }) := by
      rw [sbits_eq hd, samples_one, sample_some hg]
    rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [(hwt 8 (by decide)).2, eA]; omega))] at he0
    rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [(hwt 16 (by decide)).2, eA]; omega))] at he1
    exact at131 rfl F (hE' trivial) hq ⟨hFr'.1, rfl, hFr'.2.2⟩ hN' hR1 hsm hT' hK
      ⟨(hsl _ (by norm_num)).trans hSh.1, (hsl _ (by norm_num)).trans hSh.2⟩ ((hsl _ (by norm_num)).trans s80) rfl rfl
      he0 he1 rfl rfl rfl h21 rfl rfl h24 h25 h26 k149
  · -- no ground challenge: `duplex`
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc_2
    have hq := hN.ptr (X.sp + 1472#64) rfl
    have hD : AllocNew X.env g X.live X.τ 16 8 q g' _ := hN.done (X.sp + 1488#64)
      (by rw [(G trivial).fr (o := 1488) (by norm_num), t0])
    have hsA := sponge_alloc (G trivial) eA (hTr trivial) hret1_14
      (v := m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (X.sp + 1488#64))
    have hl := X.env.layout
    have f6 := (X.env.alloc_fields.2.2.1 X.env.alloc.usedOff (by simp)).2
    have nA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ≠ X.tr := ne_toNat (by rw [eA]; omega)
    rcases ground_tag hsA with ⟨-, hg⟩ | ⟨e, h1, -⟩
    rotate_left
    · rw [MachineState.getMem_setMem_ne nA.symm] at h1
      exact absurd hc h1
    have hs2 := hsA.clearGround (by omega)
    rw [with_none hg] at hs2
    have hdst : DstOk X.env X.sp X.tr GenF.Layouts.Sponge.byteSize :=
      .inr (.inl ⟨by omega, by simp only [GenF.Layouts.Sponge.byteSize]; omega⟩)
    have hcode1 := hret1_17
    have h14a := hret1_14
    have hgN := hret1_1
    rv_symTH hp stop [262] with [hL, hnD] using [hDx t1.sponge]
    obtain ⟨hFr', hN', hT', hsl⟩ := seg_mid (G trivial) hae (hFr trivial) (hTr trivial) eA h14a hcode1 hD
      (fun a ha => by
        rw [hret1_14 a fun h => ha (by
          rcases h with h | h
          · exact .inl h
          · exact .inr (by simpa only [GenF.Layouts.Sponge.byteSize] using h))]
        exact MachineState.getMem_setMem_ne fun e => ha (.inr (by rw [e]; omega)))
      (by rw [hret1_17]; simp only [MachineState.code_setMem]) hret1_1 hret1_16
    have hsm : (Model.TM.samples X.sbits).run t1 =
        some ([Model.challengeRust t1.sponge.duplex.state], { t1 with sponge := t1.sponge.duplex }) := by
      rw [sbits_eq hd, samples_one, sample_none hg]
    have hch := challenge_at hret1_16
    exact at131 rfl F (hE' trivial) hq ⟨hFr'.1, rfl, hFr'.2.2⟩ hN' hR1 hsm hT' hK
      ⟨(hsl _ (by norm_num)).trans hSh.1, (hsl _ (by norm_num)).trans hSh.2⟩ ((hsl _ (by norm_num)).trans s80) rfl rfl
      hch.1 hch.2 rfl rfl rfl h21 rfl rfl h24 h25 h26 k149
  · intro fr st r' m' h2' hacc
    have t0 : (X.sp + 1472#64).toNat = X.sp.toNat + 1472 := (G trivial).fr (o := 1472) (by norm_num)
    have hn := AffErr.of_eq hret1_16 (w := X.sp + 1480#64)
      (by rw [(G trivial).fr (o := 1480) (by norm_num), t0]) hc
    have hnr := galloc_none_not_room hgo hhi' ⟨1, rfl⟩ hn
    refine hst fr st r' m' ⟨h2', .inl fun hr => hnr ?_⟩ hacc
    obtain ⟨h15, h4⟩ := regs_of_req (G trivial) hR1.1
    have hP := vkS_le 1 X.ls
    rw [← vkS149, vkS149_eq] at hP
    have e : vkPR X.regs X.m = vkP X.ls := by
      unfold vkPR Ctx.ls
      split_ifs with h
      · rfl
      · exact absurd ⟨h15.symm, h4⟩ h
    unfold Room at hr
    rw [e] at hr
    unfold Room
    rw [show (16#64 : Word).toNat = 16 from rfl, alignSize_16]
    exact le_trans (by omega) hr

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.segA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.segA
