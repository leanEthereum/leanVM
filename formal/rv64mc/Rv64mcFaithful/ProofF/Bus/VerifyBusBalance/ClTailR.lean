/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailR

  **Part B25 of `verify_bus_balance`, composed** (wave B2): `Cl` at label 2293 from `Tm5`, the ghost of `Fin`
  discharged (the frame words below `sp + 0x308` that `Fin` names, outside the spills, and `Fin`'s blocks are
  `Fin`'s); and `b25`, labels 2208 to 2292 from `Fin` to `Cl`.

  ## Main results

  * `Vx.cl_mk`: `Cl` from `Tm5`
  * `b25`: the part
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ClTailQ
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ErrOut

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Cl` from `Tm5`**: `Fin`'s fields read through the ghost; the spilled words are the registers `Fin` names. -/
theorem cl_mk {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState} {liveV : List Hole} {regsV : Reg → Word}
    {mV : MachineState} {b0 b1 : List Hole} {bf : Hole} {b2 b3 : List Hole}
    (h : Tm5 env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf liveV regsV mV b0 b1 bf b2 b3) :
    Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm (bf :: (b0 ++ b1 ++ b2 ++ b3)) M tf := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have F := h.gf.fin
  obtain ⟨τV, ⟨gV, hAV, -, -⟩, -⟩ := F.heap.budget
  have hown : ∀ b ∈ finOwn bL wb bp bm R0 regsV mV, b ∈ live := fun b hb =>
    h.heap.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hb)))))
  have W : ∀ x : Word, (spOf R0).toNat ≤ x.toNat → x.toNat < (spOf R0).toNat + 0x308 →
      (∀ c ∈ [0x1e8, 0x38, 0x98, 0x90, 0xc0, 0x1f8, 0x1f0], x.toNat ≠ (spOf R0).toNat + c) →
      m.getMem x = mV.getMem x := by
    intro x h1 h2 hx
    have nX : ∀ c, c < 0x5d0 → c ∈ [0x1e8, 0x38, 0x98, 0x90, 0xc0, 0x1f8, 0x1f0] →
        x ≠ spOf R0 + BitVec.ofNat 64 c := fun c hc hm e => hx c hm (by rw [e, V.frame_toNat hc])
    rw [h.gf.kf x h1 h2]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide)),
      MachineState.getMem_setMem_ne (nX _ (by decide) (by decide))]
  have Wc : ∀ c, c < 0x308 → c ∉ [0x1e8, 0x38, 0x98, 0x90, 0xc0, 0x1f8, 0x1f0] →
      m.getMem (spOf R0 + BitVec.ofNat 64 c) = mV.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hn =>
    W _ (by rw [V.frame_toNat (by omega)]; omega) (by rw [V.frame_toNat (by omega)]; omega) fun d hd e => hn (by
      rw [V.frame_toNat (by omega)] at e; exact (by omega : c = d) ▸ hd)
  have hag : Agr R0 (finOwn bL wb bp bm R0 regsV mV)
      (fun c => c ∈ [0x1e8, 0x38, 0x98, 0x90, 0xc0, 0x1f8, 0x1f0] ∨ 0x308 ≤ c) mV m :=
    ⟨fun c _ hw => Wc c (by omega) fun hm => hw (.inl hm), fun b hb y h1 h2 => h.gf.kb b hb y h1 h2⟩
  have s1e8 : m.getMem (spOf R0 + 0x1e8#64) = regsV .x8 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x1e8) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x1e8) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [MachineState.getMem_setMem_eq]
  have s38 : m.getMem (spOf R0 + 0x38#64) = regsV .x19 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x38) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x38) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  have s98 : m.getMem (spOf R0 + 0x98#64) = regsV .x20 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x98) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x98) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [MachineState.getMem_setMem_eq]
  have s90 : m.getMem (spOf R0 + 0x90#64) = regsV .x24 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x90) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x90) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  have sc0 : m.getMem (spOf R0 + 0xc0#64) = regsV .x18 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0xc0) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0xc0) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [MachineState.getMem_setMem_eq]
  have s1f8 : m.getMem (spOf R0 + 0x1f8#64) = regsV .x11 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x1f8) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x1f8) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), MachineState.getMem_setMem_eq]
  have s1f0 : m.getMem (spOf R0 + 0x1f0#64) = regsV .x12 := by
    rw [h.gf.kf _ (by rw [V.frame_toNat (c := 0x1f0) (by decide)]; omega)
      (by rw [V.frame_toNat (c := 0x1f0) (by decide)]; omega)]
    simp only [ms33, ms25]
    rw [show (0x1e8#64 : Word) = BitVec.ofNat 64 0x1e8 from rfl, show (0x38#64 : Word) = BitVec.ofNat 64 0x38 from rfl,
      show (0x98#64 : Word) = BitVec.ofNat 64 0x98 from rfl, show (0x90#64 : Word) = BitVec.ofNat 64 0x90 from rfl,
      show (0xc0#64 : Word) = BitVec.ofNat 64 0xc0 from rfl, show (0x1f8#64 : Word) = BitVec.ofNat 64 0x1f8 from rfl,
      show (0x1f0#64 : Word) = BitVec.ofNat 64 0x1f0 from rfl]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [V.fw_ne (by decide) (by decide) (by decide), V.fw_ne (by decide) (by decide) (by decide)]
    rw [MachineState.getMem_setMem_eq]
  have hl : ∀ {bs' : List Hole}, (∀ b ∈ bs', b ∈ finOwn bL wb bp bm R0 regsV mV) →
      ∀ b ∈ bs', ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → m.getMem y = mV.getMem y :=
    fun hb => hag.blk hb
  have hvc : vcapOf R0 m = (regsV .x18).toNat := by simp only [vcapOf, sc0]
  have h140 : m.getMem (spOf R0 + 0x140#64) = mV.getMem (spOf R0 + 0x140#64) := Wc 0x140 (by decide) (by decide)
  have ecl : clOwn bL wb bp bm (bf :: (b0 ++ b1 ++ b2 ++ b3)) R0 m =
      finOwn bL wb bp bm R0 regsV mV ++ bf :: (b0 ++ b1 ++ b2 ++ b3) := by
    simp only [clOwn, finOwn, hvc, h140]
  obtain ⟨hcl, hcap⟩ := (⟨h.claims, h.cap⟩ : _ ∧ _)
  have tv3 : M.tv.length = 3 := by
    obtain ⟨tm0, hm0⟩ := fin_memRun F.model
    exact mem_tvlen hm0
  refine ⟨h.fr, ⟨(Wc 0x160 (by decide) (by decide)).trans F.hd.ta, h.rk.2.2.2.1.trans F.hd.res,
      h.rk.2.2.2.2.2.trans F.hd.la, ⟨h.rk.2.2.2.2.1.trans F.hd.alloc.1,
        (Wc 0x150 (by decide) (by decide)).trans F.hd.alloc.2⟩,
      (Wc 0x130 (by decide) (by decide)).trans F.hd.lm, (Wc 0x128 (by decide) (by decide)).trans F.hd.lb, ?_⟩,
    ⟨⟨evec_keep F.kept.weights.1 (hag.hk (c := 0x2c0) (by decide) (by decide)) (hl fun b hb => by simp [hb]),
        (Wc 0x2c0 (by decide) (by decide)).trans F.kept.weights.2.1, ?_⟩,
      ⟨evec_keep F.kept.point.1 (hag.hk (c := 0x2d8) (by decide) (by decide)) (hl fun b hb => by simp [hb]),
        (Wc 0x2d8 (by decide) (by decide)).trans F.kept.point.2⟩, ?_, ?_⟩,
    ⟨evec_keep F.memory.1 (hag.hk (c := 0x2f0) (by decide) (by decide)) (hl fun b hb => by simp [hb]),
      (Wc 0x2f0 (by decide) (by decide)).trans F.memory.2⟩,
    ⟨hcl, ?_, ?_⟩, ⟨?_, ?_⟩, h.x8.trans (Wc 0x2e0 (by decide) (by decide)).symm, h.x24, ?_,
    (Wc 0xf0 (by decide) (by decide)).trans F.values_len, ?_, ?_, h.transcript, F.model, F.pt_mem, F.pt_bc,
    by have := h.mem_len; omega⟩
  · rw [show (0xf8#64 : Word) = BitVec.ofNat 64 0xf8 from rfl, show (0x100#64 : Word) = BitVec.ofNat 64 0x100 from rfl,
      Wc 0xf8 (by decide) (by decide), Wc 0x100 (by decide) (by decide)]
    exact F.hd.beta
  · rw [show (0x2c8#64 : Word) = BitVec.ofNat 64 0x2c8 from rfl, Wc 0x2c8 (by decide) (by decide)]
    exact F.kept.weights.2.2
  · rw [h140, hvc]
    rcases F.kept.values.1 with ⟨-, h0⟩ | ⟨hin, hle, hal⟩
    · omega
    · exact .inr ⟨fun b hb => hown b (by simp [hb]), hle, hal⟩
  · rw [h140]
    exact bufLive_esAt hAV F.kept.values.1 (by omega) F.kept.values.2 (hl fun b hb => by simp [hb])
  · have := hcap
    simp only [GenF.Layouts.Vec.cap] at this
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · intro b hb
    exact h.heap.perm.symm.subset (List.mem_append_left _ (by
      simp only [List.mem_cons, List.mem_append] at hb ⊢
      rcases hb with rfl | ((hb | hb) | hb) | hb
      · exact .inl (.inl (.inr (.inl rfl)))
      · exact .inl (.inl (.inl (.inr (.inr hb))))
      · exact .inl (.inl (.inl (.inr (.inl hb))))
      · exact .inl (.inr hb)
      · exact .inr hb))
  · rw [h.rk.2.2.1, s1e8]; exact F.mf
  · rw [s1f0, s1f8]; exact F.bf
  · rw [h.rk.1, h.rk.2.1, s38, s98, s90, show (0x108#64 : Word) = BitVec.ofNat 64 0x108 from rfl,
      Wc 0x108 (by decide) (by decide)]
    exact F.blocks
  · refine LayoutsAt.keep F.layouts (by omega) fun x hx => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · refine W x (by omega) (by omega) fun c hc => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    · exact h.gf.kb b (by simp [hb]) x h1 h2
  · rw [ecl]
    refine h.heap.perm_own (List.perm_iff_count.2 fun a => ?_)
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega

end Vx

open Rv64mc.ProofF.Bus.TryMap (TryMapC) in
open Rv64mc.ProofF.Bus.Claim (ClaimC) in
open Rv64mc.ProofF.Bus.ClaimsFrom (ClaimsFromC) in
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT) in
/-- **Part B25, labels 2208 to 2292**: from `Fin`, `try_map`, `Vec::from`, the memory and bytecode claims and their
two pushes (the first growing the capacity from two to four, the second not growing); to `Cl` at 2293. -/
theorem b25 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nT nF nC nG : Nat}
    (hT : TryMapC env p L.tryMapNeverShortCircuitCH2be087e3.idx nT) (hnT : 0x5d0 + nT ≤ need)
    (hF : ClaimsFromC env p L.«from».idx nF) (hnF : 0x5d0 + nF ≤ need)
    (hC : ClaimC env p L.closure0.idx nC) (hnC : 0x5d0 + nC ≤ need)
    (hG : GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx nG) (hnG : 0x5d0 + nG ≤ need)
    {bL wb bp bm : List Hole} {M : Mid} {tf : Model.TState}
    (h : Fin env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm M tf)
    (hk : ∀ live' regs' m' bk, Cl env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk M tf →
      Run p i Q ret top rest m0 4586 regs' m') :
    Run p i Q ret top rest m0 4416 regs m :=
  b25a V hT hnT h fun _ _ _ _ _ h1 => b25b V hF hnF h1 fun _ _ _ _ h2 => b25c V hC hnC h2 fun _ _ _ _ h3 =>
    b25d V hG hnG h3 fun _ _ _ _ h4 => b25e V h4 fun _ _ h5 => b25f V hC hnC h5 fun _ _ _ _ h6 =>
      b25g V h6 fun _ _ h7 => hk _ _ _ _ (V.cl_mk h7)

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.cl_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.cl_mk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b25
