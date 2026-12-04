/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Mid

  **From the allocation to the return** (labels 51 to 168): the loop's bounds and the lane weights' pointer stored in
  the frame (labels 51 to 63, `mid`), then the loop (`loop`) and the exit (`exit`).

  ## Main results

  * `mid`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.Loop
import Rv64mcFaithful.ProofF.Keccak.NextWeights.Exit
import Rv64mcFaithful.ProofF.Keccak.NextWeights.Alloc

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH4a41f075.FromIter (Link tmpl)

set_option rv_sym.heap true in
/-- **From label 51**, `C102`, through the loop to the contract's continuation. -/
theorem mid {env : EnvH} {p : Lprog (Op Reg) Reg} {i needC : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hC : ClmulC env p L.clmul.idx needC) {Q : State rvIsa → Prop} {ret top : Word}
    {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {h1 : LHeap} {τ : Nat}
    {it q Zp : Word} {ws zs : List E} {s e : Nat}
    (hroom : env.stackLimit.toNat + 176 + needC ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hsp : regs .x2 = top) (hslot : top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∧
      (regs .x10).toNat % 8 = 0)
    (hlive : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.stop ≤ env.alloc.top)
    (hit : StableAt live top it 32)
    (hAst : StableAt live top (m.getMem it) 400) (hws : ws.length = 25)
    (hwsA : EListAt m (m.getMem it) (ws.map Model.limbs))
    (hVst : StableAt live top (m.getMem (it + 8#64)) 24) (hV8 : m.getMem (m.getMem (it + 8#64) + 8#64) = Zp)
    (hV16 : m.getMem (m.getMem (it + 8#64) + 16#64) = BitVec.ofNat 64 zs.length)
    (hZst : StableAt live top Zp (16 * zs.length)) (hzs : EListAt m Zp (zs.map Model.limbs))
    (hz64 : 64 ≤ zs.length) (hes : s < e) (he : e ≤ 1600)
    (hqb : env.alloc.bottom ≤ q.toNat ∧ q.toNat + 16 * (e - s) ≤ env.alloc.top ∧ q.toNat % 8 = 0)
    (hPR : PostRel live [] τ (nwP s e) (⟨q.toNat, 16 * (e - s)⟩ :: live))
    (hfresh : (⟨q.toNat, 16 * (e - s)⟩ : Hole) ∉ live)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m _ m' => HeapPost env.alloc live [] τ (nwP s e)
        (NwPost ws zs s e live [] τ regs m r' m') m') (fun regs m => HeapW env live [] NwOut regs m) ret top regs m
        r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState)
    (hX : C102 env top ret regs m live h1 ⟨q.toNat, 16 * (e - s)⟩ it q s (e - s) R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h8, h20, h11, h13, hSl, hF, hAt, hS, hcode⟩ := hX
  have htop : env.stackLimit.toNat ≤ top.toNat := by omega
  have hsl := hW.stackLimit_ge
  have hitw := stable_win hit hW htop hlive
  have hit8 := hit.1
  have hitS : it.toNat + 32 ≤ env.stackLimit.toNat ∨ top.toNat ≤ it.toNat := by
    have := env.layout
    rcases hit.2 with h | ⟨b, hb, h1, h2⟩
    · exact .inr h.1
    · have := hlive b hb; exact .inl (by omega)
  have hMA : M.getMem it = m.getMem it :=
    hF _ (stable_not_wr hit htop hlive (le_refl _) (by omega))
  have hMV : M.getMem (it + 8#64) = m.getMem (it + 8#64) :=
    stable_rd (k := 8) hF hit htop hlive (by omega) (by omega)
  have hR := And.intro h2 (And.intro h8 (And.intro h20 (And.intro h11 h13)))
  rv_introT hR
  rv_symTH hp stop [128] with [hL, hMA, hMV]
  · exfalso
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    omega
  have hn : 0 < e - s := by omega
  have hhe := hW.heapEnd_le
  have hse : s + (e - s) = e := by omega
  rw [hse]
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩ := hSl
  refine loop (regs := regs) (h1 := h1) hp hL hC hroom h16 hW hlive hAst hws hwsA hVst hV8 hV16 hZst hzs hz64
    (n := e - s) hse he
    (w28 := BitVec.ofNat 64 s + 18446744073709550016#64) (w18 := BitVec.ofNat 64 s - BitVec.ofNat 64 e)
    (by rw [BitVec.sub_eq_add_neg]; rfl) rfl hqb rfl ?_ (e - s - 1) _ _ ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, fun j hj => absurd hj (by omega)⟩
  · intro R' M' h2' h27' hSl' hF' hA' hS' hc' hel'
    refine exit hp (by omega) h16 hW hsp hslot (n := e - s) (q := q) (cap := e - s)
      (bs := [⟨q.toNat, 16 * (e - s)⟩])
      (by omega) hk R' M' ⟨h2', h27', hSl', le_refl _, by omega, by omega,
        .inr ⟨by omega, _, rfl, rfl, (alignSize_mul16 hn).symm⟩, .inr (by omega),
        ⟨h1, _, hA', hPR, rfl, fun b hb => by rw [List.mem_singleton] at hb; rw [hb]; exact hfresh⟩,
        hF', hS', hc', hel'⟩
  all_goals try (rv_mem; try rfl)
  · rw [show e - s - (e - s - 1 + 1) = 0 by omega]
  · exact hMV
  · rw [show 16 * (e - s - (e - s - 1 + 1)) + 8 = 8 by omega]
  · exact sl_st3 (by omega) ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16⟩
  · exact hMA
  · rv_frameTH
    all_goals exact .inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩
  · refine allocAt_keep hAt (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ?_
      fun a ha => ⟨by have := env.stat_le_stack; omega, by have := env.layout; omega⟩
    rv_frameTH
  · rv_staticTH
  · simp only [MachineState.code_setMem]; exact hcode

end Rv64mc.ProofF.Keccak.NextWeights
