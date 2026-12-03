/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Entry

  `Subspace::at`'s first part: the prologue, `Vec::with_capacity(roots.len())` (for a nonempty `roots` the inlined
  `GlobalAlloc::alloc`: `allocate_first_fit`, `halt` on `Err`, `used` raised), the header stored, the zip's length,
  the loop's spills, to the loop's head (index 328, `LoopI 0`) or the exit (index 370, `ExitI`).

  ## Main results

  * `entry`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Mk

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)
open Rv64mc.GenF.Verifier.Whir.Subspace.At (Link tmpl)

/-- `allocate_first_fit`'s arguments at the call. -/
def affR (L : Link) (top len : Word) : Reg → Word
  | .x10 => top + 0xffffffffffffff80#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => len <<< 3
  | _ => 0

set_option maxHeartbeats 600000 in -- three executor runs (prologue, allocation, both exits), two calls
set_option rv_sym.heap true in
theorem entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx) {need : Nat}
    (hn : 0xc0 ≤ need) (s : Model.SubspaceRust) (live : List Hole) (τ : Nat) {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => AtPre env s live [] τ regs m ∧ HeapPre env.alloc live [] τ m) ret
      top regs m)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (atP s regs m) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hloop : ∀ R M, LoopI env s live τ regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, ExitI env s live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  obtain ⟨g, hA, -, hτ⟩ := hH
  obtain ⟨-, hslot, ha8, hrd, hprot, hapart, bs, ⟨bs₁, bs₂, hr, hiv, rfl⟩, hbs⟩ := hP
  have e0 : regs .x11 + BitVec.ofNat 64 GenF.Layouts.Subspace.roots = regs .x11 := by
    simp [GenF.Layouts.Subspace.roots]
  rw [e0] at hr
  obtain ⟨rp, hrp, hrn, hrlt, hrA⟩ := kvec_fields hr fun b hb => hbs b (List.mem_append_left _ hb)
  obtain ⟨ip, hip, hin, hilt, hiA⟩ := kvec_fields hiv fun b hb => hbs b (List.mem_append_right _ hb)
  have e24 : ∀ c : Word, regs .x11 + BitVec.ofNat 64 GenF.Layouts.Subspace.inverses + c =
      regs .x11 + (24#64 + c) := fun c => by rw [BitVec.add_assoc]
  rw [e24] at hip hin
  simp only [show (24#64 + 8#64 : Word) = 32#64 from rfl, show (24#64 + 16#64 : Word) = 40#64 from rfl] at hip hin
  have hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat := by omega
  have hwin : (0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 48 ≤ 0xc0000000) := by
    rcases hrd with h | ⟨h1, -⟩
    · simp [GenF.Layouts.Subspace.byteSize] at h
    · have := inWindow_iff.1 h1
      simp only [GenF.Layouts.Subspace.byteSize] at this
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (regs .x11).isLt; omega)] at this
      omega
  have hsa : (regs .x11).toNat + 48 ≤ env.stackLimit.toNat ∨ (regs .x2).toNat ≤ (regs .x11).toNat := by
    rcases hrd with h | ⟨-, h2⟩
    · simp [GenF.Layouts.Subspace.byteSize] at h
    · simp only [GenF.Layouts.Subspace.byteSize] at h2; omega
  clear hrd e0 e24 hr hiv
  have hA1 : AllocAt env.alloc (pro m (regs .x2) regs) g live := allocAt_stack hA (pro_frame (by omega))
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  obtain ⟨i1, i2, i3, i4, i5, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have hHA : HolesAt (memNat (pro m (regs .x2) regs)) 0 8
      ((L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8) g.list.holes := by
    have h := hA1.2.2.2.2.2.2
    rw [i3, i4, i6, i1] at h
    rw [hA8]; exact h
  have hn8 : s.roots.length = 0 ∨ 8 * s.roots.length ≤ env.alloc.top + 8 := by
    rcases Nat.eq_zero_or_pos s.roots.length with h | h
    · exact .inl h
    · have := arr_heap hA (fun _ h => h) hrA h; omega
  have hni8 : s.inverses.length = 0 ∨ 8 * s.inverses.length ≤ env.alloc.top + 8 := by
    rcases Nat.eq_zero_or_pos s.inverses.length with h | h
    · exact .inl h
    · have := arr_heap hA (fun _ h => h) hiA h; omega
  have ha := haff g.list.holes
  rv_symTH hp stop [56, 70] with [hL, hlim] using [ha]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
  all_goals try (rw [hrn, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrlt, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega), show (8#64 : Word).toNat = 8 from rfl]; omega)
  · have hn : s.roots.length = 0 := (Rv64mc.Proof.Whir.len_zero hrlt).1 (hrn ▸ hc)
    rv_symTH hp stop [328, 370] with [hL, hlim]
    · rw [hrn]; exact hexit _ _ (exit_empty hlim hn hA hst (by simp [updReg_apply]))
    · exact absurd hc_1 hc
    · rw [hrn]; exact hexit _ _ (exit_empty hlim hn hA hst (by simp [updReg_apply]))
    · rw [hrn, hin, hn] at hc_2
      exact absurd ((ofNat_le hilt (by decide)).1 hc_2) (fun h => hc (by rw [hin]; congr; omega))
  have hn0 : s.roots.length ≠ 0 := fun h => hc (by rw [hrn, h])
  have h8n : (m.getMem (regs .x11 + 16#64) <<< 3).toNat = 8 * s.roots.length := by
    rw [hrn, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrlt, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have t80 : (regs .x2 + 0xffffffffffffff80#64).toNat = (regs .x2).toNat - 0x80 :=
    subK (k := 0x80) rfl (by omega)
  have t88 : (regs .x2 + 0xffffffffffffff88#64).toNat = (regs .x2).toNat - 0x78 :=
    subK (k := 0x78) rfl (by omega)
  have t90 : (regs .x2 + 0xffffffffffffff90#64).toNat = (regs .x2).toNat - 0x70 :=
    subK (k := 0x70) rfl (by omega)
  have t98 : (regs .x2 + 0xffffffffffffff98#64).toNat = (regs .x2).toNat - 0x68 :=
    subK (k := 0x68) rfl (by omega)
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (regs .x11 + 40#64).toNat = (regs .x11).toNat + 40 := toNat_add_ofNat (by omega)
  rv_symTH hp stop [328, 370] with [hL, hlim] using [hhalt]
  · -- `Err`: the halt, only without room
    have hz := alloc_site_err (regs := affR L (regs .x2) (m.getMem (regs .x11 + 16#64))) (hpost := hret1_16)
      (M := pro m (regs .x2) regs) (r' := r1) (s8 := regs .x2 + 0xffffffffffffff88#64) (hal := ⟨1, rfl⟩)
      (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) hc
    have := galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hz
    have e : atP s regs m = alignSize (8 * s.roots.length) := by
      simp [atP, abuf, hn0, GenF.Layouts.K.byteSize]
    rw [e, ← h8n]
    exact this
  all_goals
    obtain ⟨P, g', hgal, hP, hA2, hfr, hhi, ⟨hb1, hb2, hb3⟩, hstep⟩ :=
      alloc_site (offs_of_image hae) (M := pro m (regs .x2) regs)
        (regs := affR L (regs .x2) (m.getMem (regs .x11 + 16#64))) (r' := r1) (sp := regs .x2 + 0xffffffffffffff98#64)
        (s8 := regs .x2 + 0xffffffffffffff88#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (s := regs .x2 + 0xffffffffffffff90#64) hA1 hτ
        (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; rw [hA8, i1]; rfl)
        (by show _ ≤ (regs .x2 + 0xffffffffffffff80#64).toNat; omega)
        (by show (regs .x2 + 0xffffffffffffff80#64).toNat + 24 ≤ _; omega) ⟨1, rfl⟩ hret1_14 hret1_16
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 8; omega) (by assumption) eA
        (by show _ = (regs .x2 + 0xffffffffffffff80#64).toNat + 16; omega) rfl
  all_goals
    have hk : ∀ x : Word, (regs .x11).toNat ≤ x.toNat → x.toNat < (regs .x11).toNat + 48 →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (regs .x2 + 0xffffffffffffff90#64))).getMem x = m.getMem x := fun x h1 h2 =>
      (prot_step hprot (by omega) hstep h1 h2).trans (prot_stack hprot (pro_frame (by omega)) h1 h2)
    have hptr : m1.getMem (regs .x2 + 0xffffffffffffff80#64) = BitVec.ofNat 64 P := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hP
    have k8 := hk (regs .x11 + 8#64) (by omega) (by omega)
    have k32 := hk (regs .x11 + 32#64) (by omega) (by omega)
    have k40 := hk (regs .x11 + 40#64) (by omega) (by omega)
    rw [hrp] at k8
    rw [hip] at k32
    rw [hin] at k40
    simp only [k8, k32, k40, hrn, hptr] at *
    simp only [affR] at hA2 hfr hhi hb2
    rw [h8n] at hA2 hfr hhi hb2
    have hB : AllocB env live τ s.roots.length regs m P g' (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
        (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (regs .x2 + 0xffffffffffffff90#64))) := by
      refine ⟨hA2, hfr, hhi, hb1, hb2, hb3, ?_, fun a ha => step_above hstep (by omega) ha, ?_, by simp [hret1_17]⟩
      · exact ((pro_frame (by omega)).mono fun a h => HeapW.stack h.1 h.2).trans hstep fun a h =>
          StepW.heapW h (fun b hb _ => hb) (by omega)
      · refine EnvH.static_setMem hret1_15 ?_
        have := env.alloc_ok.2.2.2.2
        rw [eA]; omega
  all_goals clear hret1_14 hret1_16 hk hstep hA1 hHA hA hHO
  · exact absurd ((Rv64mc.Proof.Whir.len_zero (by omega)).1 hc) hn0
  · have hlt := (ofNat_lt hrlt hilt).1 hc_3
    rw [ofNat_shl3 (by omega), show 8 * s.roots.length = 8 * min s.roots.length s.inverses.length by omega]
    exact hloop _ _ (loop_alloc hlim (by omega) hB hrA hiA rfl rfl rfl rfl rfl rfl rfl)
  · have h0 := (Rv64mc.Proof.Whir.len_zero (by omega)).1 hc
    exact hexit _ _ (exit_alloc hlim hn0 (by omega) hB rfl)
  · have hle := (ofNat_le hilt hrlt).1 hc_3
    have h0 : s.inverses.length ≠ 0 := fun h => hc (by rw [h])
    rw [ofNat_shl3 (by omega), show 8 * s.inverses.length = 8 * min s.roots.length s.inverses.length by omega]
    exact hloop _ _ (loop_alloc hlim (by omega) hB hrA hiA rfl rfl rfl rfl rfl rfl rfl)

end Rv64mc.ProofF.Whir.SubspaceAt
