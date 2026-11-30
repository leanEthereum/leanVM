module

public import X86.Pilot.BSNzFreeKit
public import X86.Pilot.BSZero6

/-!
# `deferred::bytecode_sums`: the nonzero branch's return

The walk `w244`: the pushes restored, the return (`Done`), `out` and the result's block as `A244` has them (`nz244`).
-/

namespace X86.Pilot.BS

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Deferred_bytecode_sums
open X86.Pilot.BSWalks

@[expose] public section

variable [XHost] [AllocModel]

/-- **The return**: `Done`. -/
theorem nz244 {k D : Nat} : Nz244 k D := fun ⟨hp, _⟩ m hpre r st h => by
  obtain ⟨hBm, hBn, hBg⟩ := B_ok hpre
  have hal := B_al hpre
  have hk := h.cf.kept
  have hBm1 : Mapped st.data.dmem (B m) 240 := hBm.of_kept hk
  let E := Env.ofMachine st.data [(B m, 240)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hBm1, hBn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B m + BitVec.ofNat 64 16 := h.rsp
  have hm : Match E S244 st.data := by match_with using [S244] [hrsp] [hal]
  ok_split w244_ok with c0kp c0bx c0bp c0sp c0r12 c0r13 c0r14 c0r15 c0mem c0rg
  walk_open hp w244 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hww : writesWithin w244.S0 [] = true := by rw [writesWithin, c0mem]; rfl
  have hf : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
    (hm1.sameOutside_within hwf hww).mono fun _ ⟨_, hp', _⟩ => absurd hp' List.not_mem_nil
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwd : ∀ a, word st1.data.dmem a = word st.data.dmem a := fun a => hf.word fun _ _ h => h
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_frame hpre (hf.mono fun _ h => h.elim)
  have hblk : blk m st1.data = r := (hwd _).trans h.o8
  have hF := h.rb.fresh
  have hsv : Saved m st1.data := by
    refine ⟨exit_saved hm1 (r := 0) rfl hBm1 w244_pops (fun x hx => ?_) (fun q hq hn => ?_), hk.trans hk1,
      hm1.df.trans h.cf.df⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨w0, w1, w2, w3, w4, w5, -⟩ := cf_words h.cf
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, w0⟩
      · exact ⟨by decide, w1⟩
      · exact ⟨by decide, w2⟩
      · exact ⟨by decide, w3⟩
      · exact ⟨by decide, w4⟩
      · exact ⟨by decide, w5⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops] at hn
  refine .done _ ⟨exit_ret (r := 0) (b := B m) (sz := 240) (o := 232) rfl hBm1 (by decide)
      (cf_words h.cf).2.2.2.2.2.2 hpc1,
    exit_rsp hm1 (r := 0) (b := B m) (sz := 240) (k := 240) rfl c0sp
      (by rw [← b232 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    (hwd _).trans h.o0, (hwd _).trans h.o16, by rw [hblk]; exact h.rb.ne,
    by rw [hblk]; exact ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk1, hF.2.2.2⟩,
    by rw [hblk, hl1]; exact h.rb.lv, fun q hq => (hl1 q).trans (h.lv q hq),
    fun t ht j hj => by rw [hblk, hwd]; simp only [res, h.nz, ↓reduceIte]; exact h.res t ht j hj, ?_, hsv⟩
  refine (h.fr.trans hf).mono fun q hq => ?_
  rcases hq with (hq | hq | hq | hq) | hq
  · exact .inl hq
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inr hq)))
  · exact hq.elim

end

end X86.Pilot.BS
