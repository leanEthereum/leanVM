module

public import ProverAsm.Commit.X64.Finish.FinL
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Finish.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish

/-!
# `MerkleBuilder::finish`: after `realloc`

At `rv` (`frv_step`): a null block ends at `raw_vec::handle_error`, a stop entry; else the result
written with the new buffer and the tail call.
-/

namespace ProverAsm.Commit.X64.Finish

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Commit.MerkleBuilderFinish
open ProverAsm.Bus.X64.Coarsen (df_leaf usize_leaf eq64 and64 envAt_vars)

set_option Elab.async false

@[expose] public section

sym_walk wfRv := run code (jumpTable code) cuts fRv.i fRv.S

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {m0 : MachineData}

/-- A byte the runtime handed out is no stack byte and no byte `finish` only reads. -/
theorem handed_not (h : FinishPre rt S lanes σ0 st np up ups fp m0) {a : BitVec 64}
    (ha : σ0.own a ∨ Unm m0 a ∨ Xf st np a) :
    ¬scratchRet m0 S a ∧ ¬MineF σ0 S m0 (Xf st np) a := by
  have hrt := fpre_rt h
  refine ⟨fun hs => ?_, fun hm => ?_⟩
  · obtain ⟨hm, ho⟩ := stack_ok hrt hs
    rcases ha with ha | ha | ha
    · exact ho ha
    · unfold Unm at ha; rw [Option.isNone_iff_eq_none.mp ha] at hm; cases hm
    · exact xf_off h ha hs
  · rcases ha with ha | ha | ha
    · exact hm.2.1 ha
    · exact hm.not_unm ha
    · exact hm.2.2.2 ha

/-- **At `rv`**: the tail call with the new buffer, or `handle_error`. -/
theorem frv_step (hp : Placed code k) (h : FinishPre rt S lanes σ0 st np up ups fp m0) (hS : 64 ≤ S)
    (hdrop : DropSpec rt S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtR k m0 64 σ0 S (Xf st np) fRv (PFrv rt σ0 st np fp m0) g s) :
    Eventually (step1 Host.exe) (FDone rt S σ0 st np up ups fp m0) s := by
  have hrt := fpre_rt h
  have hX : ∀ a, Xf st np a → ¬scratchRet m0 S a := fun a => xf_off h
  obtain ⟨hdf, h24, h26, h27, h28, hfin, ⟨f, nf, hfp⟩, σ1, hσ, hth, hcase⟩ := hA.p
  obtain ⟨t, hft⟩ := Option.isSome_iff_exists.mp hfin
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hreg : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (fRv.envAt k g s.data).regions[r]? = some (b, sz) → RegOk σ0 S m0 (Xf st np) 64 b sz := by
    intro r b sz hb
    have hr : (fRv.envAt k g s.data).regions = [(g 17, 72), (g 5, 40), (g 4, 328)] := rfl
    rw [hr, base17 hA, h5, h4] at hb
    exact fregs_ok h (List.mem_cons_of_mem _ (List.mem_of_getElem? hb) |> fun hm => by
      simp only [List.mem_cons] at hm ⊢; tauto)
  have hb1 : (fRv.envAt k g s.data).regions[1]? = some (reg m0 .rdi, 40) := by
    show some (g 5, 40) = _; rw [h5]
  have hb2 : (fRv.envAt k g s.data).regions[2]? = some (reg m0 .rsi, 328) := by
    show some (g 4, 328) = _; rw [h4]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wfRv ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun s' ⟨hm, hc, hpc⟩ => ?_, fun s' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨_, by simp [stopEntries], hpc.1⟩),
    trivial⟩
  have hc1 := hc.1
  simp only [SBool.eval, Sym.eval, and64, eq64, Bool.not_eq_true', beq_eq_false_iff_ne] at hc1
  have h23 : g 23 ≠ 0 := hc1
  rcases hcase with ⟨h0, -⟩ | ⟨-, hl1, hby, hnw, hal, hhand⟩
  · exact absurd h0 h23
  have hlen := lenOf_pos (fpre_b h)
  obtain ⟨e1, e2, e3, e4⟩ := At2.tail_rt hA hm (lim := [(1, 0, 40)]) (by decide +kernel)
  have hso := fso_tail h hS hA rfl rfl (by decide) e4
  have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := [(1, 0, 40)]) (by decide +kernel) (by decide +kernel)
    (got_not_res h hS hA rfl rfl (by decide)) hσ
  have u0 := usize_leaf (off := 0) (v := .var 24) hm hb1 (by decide) (by decide +kernel)
  have u8 := usize_leaf (off := 8) (v := .var 23) hm hb1 (by decide) (by decide +kernel)
  have u16 := usize_leaf (off := 16) (v := .var 24) hm hb1 (by decide) (by decide +kernel)
  have u24 := usize_leaf (off := 24) (v := .var 27) hm hb1 (by decide) (by decide +kernel)
  have u32 := usize_leaf (off := 32) (v := .var 28) hm hb1 (by decide) (by decide +kernel)
  simp only [Sym.eval, envAt_vars, h24, h27, h28] at u0 u8 u16 u24 u32
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at u0
  have hrdi : reg s'.data .rdi = off (reg m0 .rsi) 272 := by
    rw [show reg s'.data .rdi = _ from hm.regs .rdi (.ptr 2 272) rfl]
    show (fRv.envAt k g s.data).base 2 + BitVec.ofInt 64 272 = _
    rw [Env.base_eq hb2]; rfl
  -- the drop's blocks, live and apart from the new buffer
  have hdlive : ∀ x ∈ fDrop st up ups f nf, 0 < x.2 → x ∈ σ1.live := by
    intro x hx hx2
    obtain ⟨-, htail, hXx, -, -, -⟩ := dblk h hfp hx
    rw [hl1]
    refine List.mem_cons_of_mem _ ((List.mem_erase_of_ne fun he => ?_).mpr (fpre_live h x htail hx2))
    subst he; unfold Apart at hXx; simp only at hXx; omega
  have hpw : σ1.live.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := hσ.2.1.2.1
  rw [hl1] at hpw
  have hapD : ∀ x ∈ fDrop st up ups f nf, 0 < x.2 → Apart (g 23) (32 * lenOf st) x.1 x.2 := by
    intro x hx hx2
    have := hdlive x hx hx2
    rw [hl1] at this
    rcases List.mem_cons.mp this with he | hm'
    · exfalso
      subst he
      exact (handed_not h (hhand 0 (by omega))).2 (dblk_mine h hfp hx (i := 0) hx2)
    · exact (List.pairwise_cons.mp hpw).1 x hm'
  refine ftail_done h hdrop hpc e1 e2 e3 ((df_leaf hm).trans hdf) hso hσ' hth
    (fun b hb hne => by rw [hl1]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr hb))
    (by rw [hl1]; exact List.mem_cons_self) (fun b hb => by
      rw [hl1] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr rfl
      · exact .inl (List.mem_of_mem_erase hb))
    hrdi hfp hft ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ hnw h23 (by omega)
    (fun i hi => (handed_not h (hhand i hi)).1) hhand hapD
  · exact u0
  · exact u8
  · exact u16
  · exact u24
  · exact u32
  · -- the nodes in the new buffer
    obtain ⟨hl, hbn⟩ := nodes_at (fpre_b h) hft
    intro i hi
    have hi' : i < 32 * lenOf st := by
      have := hi; rw [length_flatMap_digest, hl] at this; exact this
    rw [hm.sameOutside_within hA.wf (lim := [(1, 0, 40)]) (by decide +kernel) _ fun hin => ?_]
    · show s.data.dmem.get? _ = _
      rw [hby i (by simpa [NativeRustcX64.bytesOf] using hi')]
      congr 1
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hbn i hi]; rfl
    · -- the new buffer is not the result
      obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hin
      simp only [List.mem_singleton] at hq
      subst hq
      rw [hb1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨⟨hnwq, -⟩, -⟩ := fRs_off h (r := (reg m0 .rdi, cutTreeBytes)) List.mem_cons_self
      unfold NoWrap at hnwq
      obtain ⟨j, hj, hje⟩ := addr_of_range (b := reg m0 .rdi) (a := g 23 + BitVec.ofNat 64 i) (n := 40)
        (by simpa using h1) (by simpa [cutTreeBytes] using h2)
      exact (handed_not h (hhand i hi')).2 (hje ▸ q_mineF h hj)

end

end

end ProverAsm.Commit.X64.Finish
