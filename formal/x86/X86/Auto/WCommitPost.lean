module

public import X86.Auto.WCommitPre

/-!
# `commit`: `commit_words`' postcondition back as `commit`'s

`postC`: from `CWPost0 SX d d2` (the registry's entries kept) at the call's state `d`, `commit`'s `ResC` over `argsC m`
(the codeword and tree read the message only below its length, which the window's writes leave as at the entry) and
`Mem SX m d2`.
-/

namespace X86.Auto.WCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V
open X86.Pilot.WhirCommit (Args Blk LevelAt Res)
open X86.Pilot.SOCS0 (blk_of CWPost0 CWPost cwM_congr node_congr)

@[expose] public section

section
variable [XHostV] [AllocModel] {SX : Nat} {m d : MachineData}

omit [XHostV] in
theorem levelAt_of {a a' : Args} {d0 d1 d : DataMem} {lp : BitVec 64} {k : Nat} (hk : Kept d0 d1)
    (hn : a'.node = a.node) (hl : a'.ld = a.ld) (h : LevelAt a' d1 d lp k) : LevelAt a d0 d lp k :=
  ⟨by rw [← hl]; exact h.cap, by rw [← hl]; exact h.len, by rw [← hl]; exact blk_of hk h.blk, fun t ht j hj => by
    have := h.nodes t (by rw [hl]; exact ht) j hj
    unfold Args.nodeW at this ⊢
    rw [← hn]
    exact this⟩

/-- The message at the call, as at the entry. -/
theorem msgD (hv : PreV SX m) (c : CallAt SX m d) :
    ∀ i < lenOf m, word d.dmem (msgP m + BitVec.ofNat 64 (8 * i)) = word m.dmem (msgP m + BitVec.ofNat 64 (8 * i)) :=
  fun i hi => by
  have hs : SameOn m.dmem d.dmem (msgP m, 8 * lenOf m) := fun a ha =>
    c.wr a fun hr => hv.ro_win (y := (msgP m, 8 * lenOf m)) (by simp [ro]) ha (by omega) hr
  exact hs.word hv.cellM.2.1 (o := 8 * i) (by dsimp only; omega)

/-- **`ResC`** from `commit_words`'. -/
theorem resC (hv : PreV SX m) (c : CallAt SX m d) {d2 : DataMem} (r : Res d d2) :
    ResC (argsC m) (outP m) (BitVec.ofNat 64 (nl m)) 64#64 m.dmem d2 := by
  have ha := argsD hv c
  have hO : X86.Pilot.WhirCommit.outOf d = outP m := c.rdi
  have hk := c.kept
  have hmr := hv.mr_eq
  have hrw := hv.nl1
  have hmr0 : 0 < (argsC m).mr := by rw [hmr]; exact Nat.two_pow_pos _
  have hml : (argsC m).ml = (argsC m).rw * (argsC m).mr := by
    show lenOf m = nl m * (argsC m).mr
    rw [hmr]; exact hv.ml
  have hf : ∀ i < (argsC m).ml, word d.dmem (msgP m + BitVec.ofNat 64 (8 * i)) = (argsC m).msg i := msgD hv c
  have hcm := cwM_congr (argsC m) _ hrw hmr0 hml rfl hf
  have hnd := node_congr (argsC m) _ hrw hmr0 hml rfl hf
  obtain ⟨rcap, rlen, rnlv, rrw, rlw, rcwB, rcw, rlcap, rlvB, rlv⟩ := r
  rw [ha, hO] at *
  rw [c.rcx] at rrw
  rw [c.r8] at rlw
  exact ⟨rcap, rlen, rnlv, rrw, rlw, blk_of hk rcwB, fun i hi => (rcw i hi).trans (congrFun hcm i), rlcap,
    blk_of hk rlvB, fun k hk' => levelAt_of hk hnd rfl (rlv k hk')⟩

/-- The registry's bytes untouched by the window's writes. -/
theorem liveD (hv : PreV SX m) (c : CallAt SX m d) : live d.dmem = live m.dmem :=
  AllocModel.live_congr fun i hi => c.wr _ fun h =>
    not_in_apart hv.cell0.2.1 AllocModel.base_nw hv.cell0.2.2 (InRange.mono h (by omega)) (in_off base hi)

/-- **`Mem`** from `commit_words`'. -/
theorem memC (hv : PreV SX m) (c : CallAt SX m d) {d2 : MachineData} (q : CWPost0 SX d d2) : Mem SX m d2.dmem := by
  obtain ⟨⟨⟨-, hso, -⟩, hlv⟩, hrg⟩ := q
  have hW := c.W (SX := SX) (m := m) (d := d)
  have hO : X86.Pilot.WhirCommit.outOf d = outP m := c.rdi
  have hreg := liveD hv c
  refine ⟨fun a ha => ?_, fun a hs => ?_, fun r => hrg (Reg0Alloc.regInv_same r (fun q => congrFun hreg q) c.kept)⟩
  · have h1 : d.dmem.get? a = m.dmem.get? a := c.wr a fun h => ha (.inr (.inl h))
    have h2 : d2.dmem.get? a = d.dmem.get? a := hso a (by
      rintro (h | h | h | h)
      · exact ha (.inl (by rw [← hO]; exact h))
      · rw [hW] at h; exact ha (.inr (.inl (InRange.mono h (by omega))))
      · exact ha (.inr (.inr (.inl h)))
      · exact ha (.inr (.inr (.inr (by rw [← h1]; exact h)))))
    exact h2.trans h1
  · rw [hlv a (c.kept a hs), hreg]

end

end

end X86.Auto.WCommit
