/-
  Rv64mcFaithful.ProofF.Keccak.Open.PSumC

  **`keccak::open`'s two kernels and the zero row** (labels 101 to 122, the second half of `SumGoal`), and
  `sum_proof`. From `S101`: `sumcheck`'s value and the slot's capacity stored, `segments = eq_kernel(&point[pb..])`
  (F's `EqKernelC`, to label 111, `S111`); the slot's pointer and length stored, `slots = eq_kernel(&slot)` (to
  label 118, `S118`, which is `Mid`); `row = [ZERO; 64]` by `memset` (T's `MemsetGH`, to label 123, `LoopsAt`).

  Each call's write set, with the frame stores before it, lies in `FW`: an allocator step at `sp` or the frame's
  words at offsets `Fm`; `FW`'s lemmas keep the frame, the transcript and the vectors across it.

  ## Main definitions

  * `FW`, `S111`, `S118`

  ## Main results

  * `eslice_drop`, `kept_blk`, `evec_kept`
  * `sumC`, `sumD`, `sumE`, `sum_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PSum
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAA
import Rv64mc.Proof.Keccak.LinearTranspose

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT eqKernelRust_length)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-! ## Slices and kept regions -/

/-- **A slice's tail** from element `k`. -/
theorem eslice_drop {env : EnvH} {sp ptr len : Word} {xs : List E} {m : MachineState}
    (h : ESliceH env sp ptr len xs m) {k : Nat} (hk : k ≤ xs.length) :
    ESliceH env sp (ptr + BitVec.ofNat 64 (16 * k)) (BitVec.ofNat 64 (xs.length - k)) (xs.drop k) m := by
  obtain ⟨-, ⟨hb, hel⟩, hw⟩ := h
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb
  have e : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := Rv64mc.toNat_add_ofNat (by omega)
  refine ⟨by rw [List.length_drop], ⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [e, List.length_map, List.length_drop]; simp only [GenF.Layouts.E.byteSize]; omega
  · simp only [List.length_map, List.length_drop] at hj
    have := hel (k + j) (by simp only [List.length_map]; omega)
    simp only [List.getElem_map, List.getElem_drop, GenF.Layouts.E.byteSize] at this ⊢
    rw [BitVec.add_assoc, ofNat_add_ofNat, show 16 * k + 16 * j = 16 * (k + j) by ring]
    exact this
  · by_cases hd : xs.drop k = []
    · exact .inl hd
    · right
      have hlen : k < xs.length := by
        by_contra hc; exact hd (List.drop_eq_nil_of_le (by omega))
      rcases hw with h0 | ⟨hal, hwin, hst⟩
      · subst h0; simp at hlen
      simp only [GenF.Layouts.E.byteSize, List.length_drop] at hwin hst ⊢
      rw [inWindow_iff] at hwin ⊢
      rw [e]
      refine ⟨by omega, by omega, by omega⟩

/-- **A region inside a block in use is kept** by every callee that protects the block. -/
theorem kept_blk {env : EnvH} {lv : List Hole} {sp a : Word} {n : Nat} {b : Hole} (hb : b ∈ lv)
    (hbl : b.addr + b.size ≤ env.stackLimit.toNat) (h0 : env.alloc.bottom ≤ b.addr)
    (h0' : b.addr + b.size ≤ env.alloc.top) (h1 : b.addr ≤ a.toNat) (h2 : a.toNat + n ≤ b.addr + b.size) :
    KeptH env lv [] sp a n := by
  intro x hx1 hx2 hw
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  rcases hw with ⟨s1, -⟩ | hf | ⟨s1, s2⟩ | ⟨-, -, hp⟩
  · omega
  · exact hf
  · omega
  · exact hp ⟨b, hb, by simp, by unfold Hole.Mem; simp only [Hole.stop]; omega⟩

/-- **A `Vec<E>`'s tail from element `k`, kept and below the stack limit**, its buffer a block in use. -/
theorem evec_kept {env : EnvH} {M : MachineState} {a sp : Word} {xs : List E} {bs lv : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) (hs : ∀ b ∈ bs, b ∈ lv)
    (hbh : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top)
    (hbl : ∀ b ∈ bs, b.addr + b.size ≤ env.stackLimit.toNat) {k : Nat} (hk : k ≤ xs.length) :
    KeptH env lv [] sp (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (16 * k))
        (GenF.Layouts.E.byteSize * (xs.drop k).length) ∧
      (xs.drop k = [] ∨ (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (16 * k)).toNat +
        GenF.Layouts.E.byteSize * (xs.drop k).length ≤ env.stackLimit.toNat) := by
  obtain ⟨cap, ptr, buf, -, hp, -, hle, -, hpl, hbuf, rfl, -⟩ := VerifyLayer.evec_elems h
  simp only [List.length_map] at hle
  rw [hp, List.length_drop]
  simp only [GenF.Layouts.E.byteSize] at hpl hbuf ⊢
  by_cases hz : xs.length - k = 0
  · rw [hz]
    exact ⟨fun x h1 h2 => by omega, .inl (List.drop_eq_nil_of_le (by omega))⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hal := le_alignSize (16 * cap)
  have e : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := Rv64mc.toNat_add_ofNat (by omega)
  have hb := hbh b (by simp)
  have hl := hbl b (by simp)
  refine ⟨kept_blk (hs b (by simp)) hl hb.1 hb.2 (by rw [e]; omega) (by rw [e]; omega), .inr (by rw [e]; omega)⟩

/-- **A `Vec<E>` whose buffer is a block below the heap's end** has fewer than `2^27` elements. -/
theorem evec_len_lt {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) (hbh : ∀ b ∈ bs, b.addr + b.size ≤ 0x78000000) :
    xs.length < 2 ^ 27 := by
  obtain ⟨cap, ptr, buf, -, -, -, hle, -, -, hbuf, rfl, -⟩ := VerifyLayer.evec_elems h
  simp only [List.length_map] at hle
  simp only [GenF.Layouts.E.byteSize] at hbuf
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, -, hbs⟩
  · have : 2 ^ 27 > 0 := by norm_num
    omega
  have hal := le_alignSize (16 * cap)
  have := hbh b (by simp)
  have : (2 : Nat) ^ 27 = 134217728 := by norm_num
  omega

/-- `sumcheck`'s drift is within its peak. -/
theorem scD_le_scP (n : Nat) : scD n ≤ scP 3 n := by
  unfold scD scP sumcheckP
  split_ifs with h
  · subst h; simp [allocP]
  · omega

/-! ## The write sets of the calls -/

/-- **A call's write set with the frame stores before it**: an allocator step at `sp`, or the frame's words at the
offsets `Fm`. -/
def FW (X : Ctx) (lv : List Hole) (Fm : Nat → Prop) (a : Word) : Prop :=
  StepW X.env lv X.sp a ∨ (X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat ∧ Fm (a.toNat - X.sp.toNat))

section
variable {X : Ctx} (G : Geo X)
include G

theorem fw_slot {lv : List Hole} {Fm : Nat → Prop} {M M' : MachineState} (hk : FrameW (FW X lv Fm) M M')
    (hl : ∀ b ∈ X.live, b ∈ lv) {o : Nat} (ho : o < 0x770) (hn : ¬ Fm o) :
    M'.getMem (X.at_ o) = M.getMem (X.at_ o) := hk _ fun h => by
  have e := G.at ho
  rcases h with h | ⟨-, -, h⟩
  · have := (stepW_fr G (h.mono hl le_rfl)).2.1
    have := G.sp
    have := G.lo
    omega
  · rw [e, Nat.add_sub_cancel_left] at h; exact hn h

theorem fw_fr {lv : List Hole} {Fm : Nat → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW (FW X lv Fm) M M') (hl : ∀ b ∈ X.live, b ∈ lv)
    (hFm : ∀ k, Fm k → k < 0x708 ∧ k ≠ 0x30 ∧ k ≠ 0x78 ∧ k ≠ 0x80)
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  refine Fr.keep_slots hFr hk (fun a ha => ?_) hc h2
  rcases ha with h | ⟨h1, h3, h4⟩
  · have w := stepW_fr G (h.mono hl le_rfl)
    refine ⟨w.1, w.2.2, fun o ho _ e => ?_⟩
    have := G.at ho
    have := G.sp
    have := G.lo
    rw [e] at w
    rcases w.2.1 with h | h <;> omega
  · have hsp := G.sp
    have hlo := G.lo
    have hl' := X.env.layout
    have hst := X.env.stat_le_stack
    refine ⟨.inl ⟨by omega, by rw [G.x2]; omega⟩, .inr (by omega), fun o ho hs e => ?_⟩
    have := G.at ho
    rw [e, this, Nat.add_sub_cancel_left] at h4
    have := hFm o h4
    omega

theorem fw_top {lv : List Hole} {Fm : Nat → Prop} {a : Word} (h : FW X lv Fm a) : StepW X.env lv X.top a := by
  rcases h with h | ⟨h1, h3, -⟩
  · exact h.mono (fun b hb => hb) (by have := G.sp; omega)
  · exact .inl ⟨by have := G.sp; have := G.lo; omega, h3⟩

theorem fw_tr (hTK : TrKeepT) (hae : X.env.alloc = AllocEnv.image) {lv : List Hole} {Fm : Nat → Prop}
    {M M' : MachineState} {t : Model.TState} (hT : TranscriptAtH X.env M (X.regs .x11) t X.bs)
    (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11)) (hk : FrameW (FW X lv Fm) M M')
    (hl : ∀ b ∈ X.live, b ∈ lv) :
    TranscriptAtH X.env M' (X.regs .x11) t X.bs ∧ proofAddr M' (X.regs .x11) = proofAddr X.m (X.regs .x11) :=
  tr_top hTK G hae hT hq (hk.mono fun _ h => fw_top G h) hl

theorem fw_evec {lv : List Hole} {Fm : Nat → Prop} {M M' : MachineState} (hk : FrameW (FW X lv Fm) M M')
    {o : Nat} (ho : o + 24 ≤ 0x770) (hn : ¬ Fm o ∧ ¬ Fm (o + 8) ∧ ¬ Fm (o + 16)) {xs : List (Word × Word)}
    {bs : List Hole} (hs : ∀ b ∈ bs, b ∈ lv)
    (hbh : ∀ b ∈ bs, X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top)
    (hbl : ∀ b ∈ bs, b.addr + b.size ≤ X.env.stackLimit.toNat)
    (h : EVecAtH M (X.at_ o) xs bs) : EVecAtH M' (X.at_ o) xs bs := by
  have hsp := G.sp
  have hlo := G.lo
  have hl' := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hn' : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16) → ¬ FW X lv Fm (X.at_ o + BitVec.ofNat 64 k) := fun k hk' hw => by
    have e := G.at_off (o := o) (k := k) (by omega)
    rcases hw with (⟨s1, s2⟩ | hf | ⟨s1, s2⟩ | ⟨s1, s2, -⟩) | ⟨-, -, h⟩
    · omega
    · exact hf
    · omega
    · omega
    · rw [e, show X.sp.toNat + o + k - X.sp.toNat = o + k by omega] at h
      rcases hk' with rfl | rfl | rfl
      · exact hn.1 h
      · exact hn.2.1 h
      · exact hn.2.2 h
  refine EVecAtH.keep h hk ⟨hn' 0 (.inl rfl), hn' 8 (.inr (.inl rfl)), hn' 16 (.inr (.inr rfl))⟩
    fun b hb x h1 h2 hw => ?_
  have hb1 := hbh b hb
  have hb2 := hbl b hb
  rcases hw with (⟨s1, s2⟩ | hf | ⟨s1, s2⟩ | ⟨s1, s2, s3⟩) | ⟨s1, -, -⟩
  · omega
  · exact hf
  · omega
  · exact s3 ⟨b, hs b hb, by simp, by unfold Hole.Mem; simp only [Hole.stop]; omega⟩
  · omega

theorem fw_frame {lv : List Hole} {Fm : Nat → Prop} {o : Nat} (ho : o < 0x770) (h : Fm o) : FW X lv Fm (X.at_ o) := by
  have e := G.at ho
  have := G.sp
  have := G.lo
  exact .inr ⟨by omega, by omega, by rw [e, Nat.add_sub_cancel_left]; exact h⟩

omit G in
/-- **A callee's write set at `sp`**, its `Out` in the frame at offsets `Fm`, lies in `FW`. -/
theorem mw_fw {lv : List Hole} {Fm : Nat → Prop} {Out : Word → Prop}
    (hO : ∀ a, Out a → X.sp.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat ∧ Fm (a.toNat - X.sp.toNat)) {a : Word}
    (h : MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp Out a) : FW X lv Fm a := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inr (hO a h)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **A frame word outside a callee's `Out`** is outside its write set. -/
theorem mw_not {lv : List Hole} {Out : Word → Prop} {o : Nat} (ho : o < 0x770) (hO : ¬ Out (X.at_ o)) :
    ¬ MayWriteH X.env.stackLimit X.env.alloc lv [] X.sp Out (X.at_ o) := fun h => by
  have e := G.at ho
  have := G.sp
  have := G.lo
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
  · omega
  · exact hO h
  · omega
  · omega

theorem at_ne {o o' : Nat} (ho : o < 0x770) (ho' : o' < 0x770) (h : o ≠ o') : X.at_ o ≠ X.at_ o' :=
  ne_toNat (by rw [G.at ho, G.at ho']; omega)

end

/-! ## The segment kernel (labels 101 to 110) -/

/-- The memory after labels 101 to 103: `sumcheck`'s value and the slot's capacity stored at `0x8`, `0x10`,
`0x18`. -/
abbrev st3 (X : Ctx) (M : MachineState) (a b c : Word) : MachineState :=
  ((M.setMem (X.at_ 8) a).setMem (X.at_ 0x10) b).setMem (X.at_ 0x18) c

/-- **Label 111, the segment kernel returned**: `segments` at `0x2d8` (`bSeg`), `sumcheck`'s value at `0x10`, `0x8`,
the slot's capacity at `0x18`, its pointer and length in `x9`, `x8`. -/
def S111 (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ r .x22 = X.regs .x14 ∧
    (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t') ∧
    TranscriptAtH X.env M (X.regs .x11) t' X.bs ∧ proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11) ∧
    r .x9 = M.getMem (X.at_ 0x2f8) ∧ r .x8 = M.getMem (X.at_ 0x300) ∧
    M.getMem (X.at_ 0x18) = M.getMem (X.at_ 0x2f0) ∧
    M.getMem (X.at_ 0x10) = (Model.limbs v').1 ∧ M.getMem (X.at_ 0x8) = (Model.limbs v').2 ∧
    ∃ bS bSeg, EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS ∧
      EVecAtH M (X.at_ 0x2d8) (X.S.map Model.limbs) bSeg ∧
      (∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb) ∧ (∀ b ∈ bSeg, b ∉ X.live) ∧
      Hp X M (bSeg ++ bS ++ X.live) (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb))

/-- The offsets the stores of labels 101 to 103 and the segment kernel's slot write. -/
def Fm1 (k : Nat) : Prop := k = 8 ∨ k = 16 ∨ k = 24 ∨ (0x2d8 ≤ k ∧ k < 0x2f0)

/-- **Label 111 from the segment kernel's return.** -/
theorem s111_post (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {slot : List E}
    {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hFr : Fr X r M) (hAl : Al X M)
    (h22 : r .x22 = X.regs .x14)
    (hrun : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t'))
    (hT : TranscriptAtH X.env M (X.regs .x11) t' X.bs) (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11))
    (h18 : r .x18 = M.getMem (X.at_ 0x2f0)) (h9 : r .x9 = M.getMem (X.at_ 0x2f8))
    (h8 : r .x8 = M.getMem (X.at_ 0x300)) (h19 : r .x19 = (Model.limbs v').1) (h20 : r .x20 = (Model.limbs v').2)
    {bS : List Hole} (hev : EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS)
    (hbS : ∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb) {g : LHeap}
    (hat : AllocAt X.env.alloc M g (bS ++ X.live)) (hhi : g.list.hi ≤ X.τ + (X.a24 + scD X.sb))
    {Out : Word → Prop} (hO : ∀ a, Out a → X.sp.toNat + 0x2d8 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x2f0)
    {r' : Reg → Word} {m1 : MachineState} {h' : LHeap} {live' : List Hole}
    (hF : FrameW (MayWriteH X.env.stackLimit X.env.alloc (bS ++ X.live) [] X.sp Out)
      (st3 X M (r .x20) (r .x19) (r .x18)) m1)
    (hc : m1.code = M.code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bS ++ X.live) [] (X.τ + (X.a24 + scD X.sb)) (ekD (X.c.point.length - X.pb)) live')
    (hm : ∃ bufs, FreshBufs (bS ++ X.live) [] bufs live' ∧ EVecAtH m1 (X.at_ 0x2d8) (X.S.map Model.limbs) bufs)
    (h2 : r' .x2 = X.sp) (h22' : r' .x22 = r .x22) (h9' : r' .x9 = r .x9) (h8' : r' .x8 = r .x8) :
    S111 X slot v' t' r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hl : ∀ b ∈ X.live, b ∈ bS ++ X.live := fun b hb => List.mem_append_right _ hb
  have hF0 : FrameW (fun a => a = X.at_ 8 ∨ a = X.at_ 0x10 ∨ a = X.at_ 0x18) M
      (st3 X M (r .x20) (r .x19) (r .x18)) :=
    (((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  have hFW : FrameW (FW X (bS ++ X.live) Fm1) M m1 := by
    refine (hF0.mono fun a ha => ?_).trans hF fun a ha => mw_fw (fun a ha => ?_) ha
    · rcases ha with rfl | rfl | rfl
      · exact fw_frame G (by norm_num) (.inl rfl)
      · exact fw_frame G (by norm_num) (.inr (.inl rfl))
      · exact fw_frame G (by norm_num) (.inr (.inr (.inl rfl)))
    · have := hO a ha
      exact ⟨by omega, by omega, .inr (.inr (.inr ⟨by omega, by omega⟩))⟩
  have hFm : ∀ k, Fm1 k → k < 0x708 ∧ k ≠ 0x30 ∧ k ≠ 0x78 ∧ k ≠ 0x80 := fun k hk => by
    unfold Fm1 at hk; omega
  have nF : ∀ o, (o = 0x10 ∨ o = 0x18 ∨ o = 0x8) → ¬ Out (X.at_ o) := fun o ho h => by
    have := hO _ h; have := G.at (o := o) (by omega); omega
  have rd3 : ∀ o, (o = 0x10 ∨ o = 0x18 ∨ o = 0x8) → m1.getMem (X.at_ o) =
      (st3 X M (r .x20) (r .x19) (r .x18)).getMem (X.at_ o) := fun o ho =>
    hF _ (mw_not G (by omega) (nF o ho))
  have sl : ∀ o, o < 0x770 → ¬ Fm1 o → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    fw_slot G hFW hl ho hn
  have hbh : ∀ b ∈ bS ++ X.live, X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top :=
    fun b hb =>
    let h := block_heap ⟨g, hat, hhi⟩ hb; ⟨h.1, h.2.1⟩
  have hbl : ∀ b ∈ bS ++ X.live, b.addr + b.size ≤ X.env.stackLimit.toNat := fun b hb =>
    block_low ⟨g, hat, hhi⟩ hb
  have hat3 : AllocAt X.env.alloc (st3 X M (r .x20) (r .x19) (r .x18)) g (bS ++ X.live) :=
    Drop.VecVecForm.allocAt_above hat fun a ha => hF0 a fun h => by
      rcases h with rfl | rfl | rfl
      · have := G.at (o := 8) (by norm_num); omega
      · have := G.at (o := 0x10) (by norm_num); omega
      · have := G.at (o := 0x18) (by norm_num); omega
  obtain ⟨bufs, ⟨hp, hfr⟩, hvS⟩ := hm
  rw [List.diff_nil] at hp
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hTr := fw_tr G hTK hae hT hq hFW hl
  refine ⟨fw_fr G hFr hFW hl hFm hc h2, ⟨(sl 0x38 (by norm_num) (by unfold Fm1; omega)).trans hAl.1,
    (sl 0x40 (by norm_num) (by unfold Fm1; omega)).trans hAl.2⟩, h22'.trans h22, hrun, hTr.1, hTr.2,
    by rw [h9', h9, sl 0x2f8 (by norm_num) (by unfold Fm1; omega)],
    by rw [h8', h8, sl 0x300 (by norm_num) (by unfold Fm1; omega)], ?_, ?_, ?_, bS, bufs,
    fw_evec G hFW (by norm_num) (by unfold Fm1; omega) (fun b hb => List.mem_append_left _ hb)
      (fun b hb => hbh b (List.mem_append_left _ hb)) (fun b hb => hbl b (List.mem_append_left _ hb)) hev,
    hvS, hbS, fun b hb => ?_, h', BytecodeNew.AllocAt.perm hA' (hp.trans (by rw [List.append_assoc])), ?_⟩
  · rw [rd3 0x18 (by norm_num), sl 0x2f0 (by norm_num) (by unfold Fm1; omega), ← h18]
    exact MachineState.getMem_setMem_eq ..
  · rw [rd3 0x10 (by norm_num), ← h19]
    dsimp only [st3]
    rw [MachineState.getMem_setMem_ne (at_ne G (o := 0x10) (o' := 0x18) (by norm_num) (by norm_num) (by norm_num))]
    exact MachineState.getMem_setMem_eq ..
  · rw [rd3 0x8 (by norm_num), ← h20]
    dsimp only [st3]
    rw [MachineState.getMem_setMem_ne (at_ne G (o := 0x8) (o' := 0x18) (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (at_ne G (o := 0x8) (o' := 0x10) (by norm_num) (by norm_num) (by norm_num))]
    exact MachineState.getMem_setMem_eq ..
  · rcases hfr b hb with h | h
    · exact fun h' => h (List.mem_append_right _ h')
    · simp at h
  · have := hi_post hat3 hhi hA' hr hbt; omega


/-- **Before the segment kernel**: the frame and the allocator kept by the stores of labels 101 to 103, and
`point[pack_bits..]` as `eq_kernel`'s slice, kept by it, below the stack limit. -/
theorem s101_pre {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {r : Reg → Word} {M : MachineState}
    (hFr : Fr X r M) {bS : List Hole} {g : LHeap} (hat : AllocAt X.env.alloc M g (bS ++ X.live))
    (hpb : X.pb ≤ X.c.point.length) (a b c : Word) :
    Fr X r (st3 X M a b c) ∧ AllocAt X.env.alloc (st3 X M a b c) g (bS ++ X.live) ∧
      ESliceH X.env X.sp ((st3 X M a b c).getMem (X.regs .x14 + 32#64) + BitVec.ofNat 64 (16 * X.pb))
        (BitVec.ofNat 64 (X.c.point.length - X.pb)) (X.c.point.drop X.pb) (st3 X M a b c) ∧
      KeptH X.env (bS ++ X.live) [] X.sp ((st3 X M a b c).getMem (X.regs .x14 + 32#64) +
        BitVec.ofNat 64 (16 * X.pb)) (GenF.Layouts.E.byteSize * (X.c.point.drop X.pb).length) ∧
      (X.c.point.drop X.pb = [] ∨ ((st3 X M a b c).getMem (X.regs .x14 + 32#64) +
        BitVec.ofNat 64 (16 * X.pb)).toNat + GenF.Layouts.E.byteSize * (X.c.point.drop X.pb).length ≤
          X.env.stackLimit.toNat) ∧ X.c.point.length < 2 ^ 27 := by
  have hsp := G.sp
  have hlo := G.lo
  have hF0 : FrameW (fun w => w = X.at_ 8 ∨ w = X.at_ 0x10 ∨ w = X.at_ 0x18) M (st3 X M a b c) :=
    (((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))
  have hFr3 : Fr X r (st3 X M a b c) := by
    refine fw_fr G (Fm := fun k => k = 8 ∨ k = 16 ∨ k = 24) hFr (hF0.mono fun w hw => ?_) (fun b hb => hb)
      (fun k hk => by omega) (by simp only [MachineState.code_setMem]) hFr.1
    rcases hw with rfl | rfl | rfl
    · exact fw_frame G (by norm_num) (.inl rfl)
    · exact fw_frame G (by norm_num) (.inr (.inl rfl))
    · exact fw_frame G (by norm_num) (.inr (.inr rfl))
  have hat3 : AllocAt X.env.alloc (st3 X M a b c) g (bS ++ X.live) :=
    Drop.VecVecForm.allocAt_above hat fun w hw => hF0 w fun h => by
      rcases h with rfl | rfl | rfl
      · have := G.at (o := 8) (by norm_num); omega
      · have := G.at (o := 0x10) (by norm_num); omega
      · have := G.at (o := 0x18) (by norm_num); omega
  obtain ⟨bm, bp, bw, -, -, hpv, -, hbs⟩ := claim_fr G hFr3
  obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := G.pre
  have hbp : ∀ b ∈ bp, b ∈ bS ++ X.live := fun b hb =>
    List.mem_append_right _ (hbl b (by rw [hbs]; simp [hb]))
  have hH : Hp X (st3 X M a b c) (bS ++ X.live) g.list.hi := ⟨g, hat3, Nat.le_add_left _ _⟩
  obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hsl := VerifyLayer.evec_eslice (sp := X.sp) hpv (fun b hb => block_heap hH (hbp b hb))
    ⟨by rw [i11]; decide, by rw [i12]⟩
  have e32 : X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.ptr =
      X.regs .x14 + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [e32] at hsl
  have hk := evec_kept hpv (lv := bS ++ X.live) (sp := X.sp) hbp
    (fun b hb => let h := block_heap hH (hbp b hb); ⟨h.1, h.2.1⟩) (fun b hb => block_low hH (hbp b hb)) hpb
  rw [e32] at hk
  refine ⟨hFr3, hat3, eslice_drop hsl hpb, hk.1, hk.2, evec_len_lt hpv fun b hb => ?_⟩
  have := (block_heap hH (hbp b hb)).2.1
  rw [i12] at this
  omega

set_option rv_sym.heap true in
/-- **Labels 101 to 110**: the stores, `segments = eq_kernel(&point[pack_bits..])`, to label 111. -/
theorem sumC (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    {slot : List E} {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hS : S101 X slot v' t' r M)
    (hk : ∀ r M, S111 X slot v' t' r M → AtO p i Q ret X.top rest 222 r M) : AtO p i Q ret X.top rest 202 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hAl, h22, hrun, hT, hq, h18, h9, h8, h19, h20, h10, h11, bS, hev, hbS, g, hat, hhi⟩ := hS
  have hp := F.hp
  have hL := F.hL
  have hEK := F.hE
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hroom := F.roomE
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hstkE : X.env.stackLimit.toNat + nE ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have htail : X.c.point.length - X.pb < 59 := hE.tail
  have hpb : X.pb ≤ X.c.point.length := hE.logSteps.2
  have hpre := fun (_ : True) => s101_pre G hae hFr hat hpb (r .x20) (r .x19) (r .x18)
  have hlen : X.c.point.length < 2 ^ 27 := (hpre trivial).2.2.2.2.2
  have e14 : BitVec.ofNat 64 X.pb <<< 4 = BitVec.ofNat 64 (16 * X.pb) := shl4_eq (by omega)
  have e12 : BitVec.ofNat 64 X.c.point.length - BitVec.ofNat 64 X.pb = BitVec.ofNat 64 (X.c.point.length - X.pb) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)
  have hcl0 := claim_plen_word G.pre.2.2.2.2.2.2.1
  have hpl : pointLenAt X.regs X.m = X.c.point.length := by
    unfold pointLenAt
    rw [show X.regs .x14 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      X.regs .x14 + 40#64 from rfl, hcl0, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have t728 : (X.sp + 728#64).toNat = X.sp.toNat + 728 := G.at (o := 728) (by norm_num)
  have hR := hFr.1
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [222] with [hL] using [hEK (X.c.point.drop X.pb) (bS ++ X.live) [] (X.τ + (X.a24 + scD X.sb))]
  all_goals try rw [h22]
  all_goals try rw [h10]
  all_goals try rw [h11]
  all_goals try rw [e14]
  all_goals try rw [e12]
  · exact (claim_at (G trivial) hwin (o := 32) (by norm_num) (by norm_num)).2.1
  · exact (claim_at (G trivial) hwin (o := 32) (by norm_num) (by norm_num)).2.2
  · exact (hpre trivial).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · left
    rw [t728]
    simp only [GenF.Layouts.Vec.byteSize]
    have := (G trivial).hi
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [List.length_drop]
  · exact (hpre trivial).2.2.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact (hpre trivial).2.2.1.2.1.2
  · exact (hpre trivial).2.2.1.2.2
  · exact (hpre trivial).2.2.2.1
  · rcases (hpre trivial).2.2.2.2.1 with h | h
    · exact .inl h
    · right; right
      refine le_trans h ?_
      rw [t728]
      have := (G trivial).lo
      have := (G trivial).sp
      omega
  · rw [List.length_drop]; omega
  · exact ⟨g, (hpre trivial).2.1, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 ?_⟩ hacc
    unfold Room at hroom ⊢
    unfold openP at hroom
    rw [hpl] at hroom
    have := scD_le_scP X.sb
    have e1 : X.a24 = alignSize (24 * X.sb) := rfl
    have e2 : (shapeOf X.regs).slotBits = X.sb := rfl
    have e3 : (X.regs .x12).toNat - 4 = X.pb := rfl
    rw [e2, e3] at hroom
    rw [List.length_drop]
    simp only [ekP] at hroom
    omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [List.length_drop] at hr
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    refine hk _ _ (s111_post hTK (G trivial) hae (hFr trivial) hAl h22 hrun hT hq h18 h9 h8 h19 h20 hev hbS hat hhi
      (Out := fun a => (X.sp + 728#64).toNat ≤ a.toNat ∧
        a.toNat < (X.sp + 728#64).toNat + GenF.Layouts.Vec.byteSize)
      (fun a ha => by
        rw [t728] at ha; simp only [GenF.Layouts.Vec.byteSize] at ha; omega)
      (fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw))
      (by rw [hret1_17]; simp only [MachineState.code_setMem]) hA' hr hm.1 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x8 ..))


/-! ## The slot kernel (labels 111 to 117) -/

/-- The memory after labels 112 and 114: the slot's pointer and length stored at `0x20`, `0x28`. -/
abbrev st2 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (M.setMem (X.at_ 0x20) a).setMem (X.at_ 0x28) b

/-- **Label 118, the slot kernel returned**: `Mid`, the slot's `Vec` moved to `0x18`. -/
def S118 (X : Ctx) (slot : List E) (v' : E) (t' : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Al X M ∧ r .x22 = X.regs .x14 ∧ ∃ bS bSeg bT, Mid X slot v' t' M bS bSeg bT

/-- The offsets the stores of labels 112, 114 and the slot kernel's slot write. -/
def Fm2 (k : Nat) : Prop := k = 0x20 ∨ k = 0x28 ∨ (0x6f0 ≤ k ∧ k < 0x708)

/-- **Before the slot kernel**: the frame and the allocator kept by the stores, and the slot as `eq_kernel`'s
slice, kept by it, below the stack limit. -/
theorem s111_pre {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {r : Reg → Word} {M : MachineState}
    (hFr : Fr X r M) {lv bS : List Hole} {g : LHeap} (hat : AllocAt X.env.alloc M g lv) (hbS : ∀ b ∈ bS, b ∈ lv)
    {slot : List E} (hev : EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS) (a b : Word) :
    Fr X r (st2 X M a b) ∧ AllocAt X.env.alloc (st2 X M a b) g lv ∧
      ESliceH X.env X.sp (M.getMem (X.at_ 0x2f8)) (M.getMem (X.at_ 0x300)) slot (st2 X M a b) ∧
      KeptH X.env lv [] X.sp (M.getMem (X.at_ 0x2f8)) (GenF.Layouts.E.byteSize * slot.length) ∧
      (slot = [] ∨ (M.getMem (X.at_ 0x2f8)).toNat + GenF.Layouts.E.byteSize * slot.length ≤
        X.env.stackLimit.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hF0 : FrameW (fun w => w = X.at_ 0x20 ∨ w = X.at_ 0x28) M (st2 X M a b) :=
    ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hFr2 : Fr X r (st2 X M a b) := by
    refine fw_fr G (Fm := Fm2) hFr (hF0.mono fun w hw => ?_) (fun b hb => hb) (fun k hk => by unfold Fm2 at hk; omega)
      (by simp only [MachineState.code_setMem]) hFr.1
    rcases hw with rfl | rfl
    · exact fw_frame G (by norm_num) (.inl rfl)
    · exact fw_frame G (by norm_num) (.inr (.inl rfl))
  have nW : ∀ w : Word, X.sp.toNat + 0x30 ≤ w.toNat → ¬ (w = X.at_ 0x20 ∨ w = X.at_ 0x28) := fun w hw h => by
    rcases h with rfl | rfl
    · have := G.at (o := 0x20) (by norm_num); omega
    · have := G.at (o := 0x28) (by norm_num); omega
  have hat2 : AllocAt X.env.alloc (st2 X M a b) g lv :=
    Drop.VecVecForm.allocAt_above hat fun w hw => hF0 w fun h => by
      rcases h with rfl | rfl
      · have := G.at (o := 0x20) (by norm_num); omega
      · have := G.at (o := 0x28) (by norm_num); omega
  have hH : Hp X M lv g.list.hi := ⟨g, hat, Nat.le_add_left _ _⟩
  have hev2 : EVecAtH (st2 X M a b) (X.at_ 0x2f0) (slot.map Model.limbs) bS :=
    evec_keep G (fun w h => by
        rcases h with rfl | rfl
        · have := G.at (o := 0x20) (by norm_num); omega
        · have := G.at (o := 0x28) (by norm_num); omega)
      (fun k hk => nW _ (by rw [G.at_off (by omega)]; omega)) hH hbS hev hF0
  obtain ⟨i1, -, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hsl := VerifyLayer.evec_eslice (sp := X.sp) hev2 (fun b hb => block_heap hH (hbS b hb))
    ⟨by rw [i11]; decide, by rw [i12]⟩
  have e8 : X.at_ 0x2f0 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.at_ 0x2f8 := by rw [at_add]; rfl
  have e16 : X.at_ 0x2f0 + BitVec.ofNat 64 GenF.Layouts.Vec.len = X.at_ 0x300 := by rw [at_add]; rfl
  rw [e8, e16, hF0 _ (nW _ (by rw [G.at (by norm_num)]; omega)),
    hF0 _ (nW _ (by rw [G.at (by norm_num)]; omega))] at hsl
  have hk := evec_kept hev (lv := lv) (sp := X.sp) hbS
    (fun b hb => let h := block_heap hH (hbS b hb); ⟨h.1, h.2.1⟩) (fun b hb => block_low hH (hbS b hb))
    (k := 0) (Nat.zero_le _)
  simp only [e8, Nat.mul_zero, List.drop_zero] at hk
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
  exact ⟨hFr2, hat2, hsl, hk.1, hk.2⟩

/-- **Label 118 from the slot kernel's return**: `Mid`. -/
theorem s118_post (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {slot : List E}
    {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hFr : Fr X r M) (hAl : Al X M)
    (hrun : (Model.TM.sumcheck X.v 3 (List.replicate X.sb none)).run X.t = some ((slot, v'), t'))
    (hT : TranscriptAtH X.env M (X.regs .x11) t' X.bs) (hq : proofAddr M (X.regs .x11) = proofAddr X.m (X.regs .x11))
    (h9 : r .x9 = M.getMem (X.at_ 0x2f8)) (h8 : r .x8 = M.getMem (X.at_ 0x300))
    (s18 : M.getMem (X.at_ 0x18) = M.getMem (X.at_ 0x2f0)) (s10 : M.getMem (X.at_ 0x10) = (Model.limbs v').1)
    (s8 : M.getMem (X.at_ 0x8) = (Model.limbs v').2) {bS bSeg : List Hole}
    (hev : EVecAtH M (X.at_ 0x2f0) (slot.map Model.limbs) bS)
    (hvSeg : EVecAtH M (X.at_ 0x2d8) (X.S.map Model.limbs) bSeg)
    (hbS : ∀ b ∈ bS, b ∉ X.live ∧ b.stop ≤ X.τ + X.a24 + scD X.sb) (hbSeg : ∀ b ∈ bSeg, b ∉ X.live)
    {g : LHeap}
    (hat : AllocAt X.env.alloc M g (bSeg ++ bS ++ X.live))
    (hhi : g.list.hi ≤ X.τ + (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb)))
    (htail : X.c.point.length - X.pb < 59) (hsl : slot.length = X.sb)
    {Out : Word → Prop} (hO : ∀ a, Out a → X.sp.toNat + 0x6f0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x708)
    {r' : Reg → Word} {m1 : MachineState} {h' : LHeap} {live' : List Hole}
    (hF : FrameW (MayWriteH X.env.stackLimit X.env.alloc (bSeg ++ bS ++ X.live) [] X.sp Out)
      (st2 X M (r .x9) (r .x8)) m1)
    (hc : m1.code = M.code) (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bSeg ++ bS ++ X.live) [] (X.τ + (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb)))
      (ekD slot.length) live')
    (hm : ∃ bufs, FreshBufs (bSeg ++ bS ++ X.live) [] bufs live' ∧
      EVecAtH m1 (X.at_ 0x6f0) ((Model.eqKernelRust slot).map Model.limbs) bufs)
    (h2 : r' .x2 = X.sp) (h22' : r' .x22 = X.regs .x14) : S118 X slot v' t' r' m1 := by
  have hsp := G.sp
  have hlo := G.lo
  have hsb : X.sb ≤ 10 := slotBits_le _
  set lv := bSeg ++ bS ++ X.live with hlv
  have hl : ∀ b ∈ X.live, b ∈ lv := fun b hb => List.mem_append_right _ hb
  have hF0 : FrameW (fun a => a = X.at_ 0x20 ∨ a = X.at_ 0x28) M (st2 X M (r .x9) (r .x8)) :=
    ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hFW : FrameW (FW X lv Fm2) M m1 := by
    refine (hF0.mono fun a ha => ?_).trans hF fun a ha => mw_fw (fun a ha => ?_) ha
    · rcases ha with rfl | rfl
      · exact fw_frame G (by norm_num) (.inl rfl)
      · exact fw_frame G (by norm_num) (.inr (.inl rfl))
    · have := hO a ha
      exact ⟨by omega, by omega, .inr (.inr ⟨by omega, by omega⟩)⟩
  have nF : ∀ o, (o = 0x20 ∨ o = 0x28) → ¬ Out (X.at_ o) := fun o ho h => by
    have := hO _ h; have := G.at (o := o) (by omega); omega
  have rd : ∀ o, (o = 0x20 ∨ o = 0x28) → m1.getMem (X.at_ o) = (st2 X M (r .x9) (r .x8)).getMem (X.at_ o) :=
    fun o ho => hF _ (mw_not G (by omega) (nF o ho))
  have sl : ∀ o, o < 0x770 → ¬ Fm2 o → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    fw_slot G hFW hl ho hn
  have hbh : ∀ b ∈ lv, X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top := fun b hb =>
    let h := block_heap ⟨g, hat, hhi⟩ hb; ⟨h.1, h.2.1⟩
  have hbl : ∀ b ∈ lv, b.addr + b.size ≤ X.env.stackLimit.toNat := fun b hb => block_low ⟨g, hat, hhi⟩ hb
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by have := X.env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have hat2 : AllocAt X.env.alloc (st2 X M (r .x9) (r .x8)) g lv :=
    Drop.VecVecForm.allocAt_above hat fun a ha => hF0 a fun h => by
      rcases h with rfl | rfl
      · have := G.at (o := 0x20) (by norm_num); omega
      · have := G.at (o := 0x28) (by norm_num); omega
  obtain ⟨bufs, ⟨hp, hfr⟩, hvT⟩ := hm
  rw [List.diff_nil] at hp
  have hTr := fw_tr G hTK hae hT hq hFW hl
  have hev1 := fw_evec G hFW (o := 0x2f0) (by norm_num) (by unfold Fm2; omega)
    (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb))
    (fun b hb => hbh b (List.mem_append_left _ (List.mem_append_right _ hb)))
    (fun b hb => hbl b (List.mem_append_left _ (List.mem_append_right _ hb))) hev
  have hvSeg1 := fw_evec G hFW (o := 0x2d8) (by norm_num) (by unfold Fm2; omega)
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ hb))
    (fun b hb => hbh b (List.mem_append_left _ (List.mem_append_left _ hb)))
    (fun b hb => hbl b (List.mem_append_left _ (List.mem_append_left _ hb))) hvSeg
  have hperm : live'.Perm (bufs ++ bSeg ++ bS ++ X.live) := hp.trans (by simp only [hlv, List.append_assoc]; rfl)
  have hH' : Hp X m1 (bufs ++ bSeg ++ bS ++ X.live)
      (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb) + ekD X.sb) :=
    ⟨h', BytecodeNew.AllocAt.perm hA' hperm, by have := hi_post hat2 hhi hA' hr hbt; rw [hsl] at this; omega⟩
  have hSl : X.S.length = 2 ^ (X.c.point.length - X.pb) := by
    unfold Ctx.S; rw [eqKernelRust_length (by rw [List.length_drop]; omega), List.length_drop]
  have hTl : (Model.eqKernelRust slot).length = 2 ^ slot.length := eqKernelRust_length (by omega)
  have hbufs : ∀ b ∈ bufs, b ∈ bufs ++ bSeg ++ bS ++ X.live := fun b hb => by simp [hb]
  have hsegs : ∀ b ∈ bSeg, b ∈ bufs ++ bSeg ++ bS ++ X.live := fun b hb => by simp [hb]
  have e1 := evec_elems hH' hsegs hvSeg1 (by
    intro h; have := congrArg List.length h; simp only [List.length_map, List.length_nil, hSl] at this
    exact absurd this (by positivity))
  have e2 := evec_elems hH' hbufs hvT (by
    intro h; have := congrArg List.length h; simp only [List.length_map, List.length_nil, hTl] at this
    exact absurd this (by positivity))
  simp only [List.length_map] at e1 e2
  rw [show X.at_ 0x2d8 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.at_ 0x2e0 from at_add _ _] at e1
  rw [show X.at_ 0x6f0 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.at_ 0x6f8 from at_add _ _] at e2
  refine ⟨fw_fr G hFr hFW hl (fun k hk => by unfold Fm2 at hk; omega) hc h2,
    ⟨(sl 0x38 (by norm_num) (by unfold Fm2; omega)).trans hAl.1,
      (sl 0x40 (by norm_num) (by unfold Fm2; omega)).trans hAl.2⟩, h22', bS, bSeg, bufs, hrun, ?_,
    (sl 0x10 (by norm_num) (by unfold Fm2; omega)).trans s10, (sl 0x8 (by norm_num) (by unfold Fm2; omega)).trans s8,
    hvSeg1, hvT, hbS, ?_, hH', hTr.1, hTr.2, ⟨e1.2.1, e1.2.2.1, e1.2.2.2.1⟩,
    ⟨e2.2.1, by rw [← hTl]; exact e2.2.2.1,
      e2.2.2.2.1⟩⟩
  · refine evec_move hev1 ?_ ?_ ?_ fun _ _ _ _ _ => rfl
    · rw [sl 0x18 (by norm_num) (by unfold Fm2; omega), sl 0x2f0 (by norm_num) (by unfold Fm2; omega), s18]
    · rw [show X.at_ 0x18 + 8#64 = X.at_ 0x20 from at_add _ _, show X.at_ 0x2f0 + 8#64 = X.at_ 0x2f8 from at_add _ _,
        rd 0x20 (by norm_num), sl 0x2f8 (by norm_num) (by unfold Fm2; omega), ← h9]
      dsimp only [st2]
      rw [MachineState.getMem_setMem_ne (at_ne G (o := 0x20) (o' := 0x28) (by norm_num) (by norm_num) (by norm_num))]
      exact MachineState.getMem_setMem_eq ..
    · rw [show X.at_ 0x18 + 16#64 = X.at_ 0x28 from at_add _ _,
        show X.at_ 0x2f0 + 16#64 = X.at_ 0x300 from at_add _ _,
        rd 0x28 (by norm_num), sl 0x300 (by norm_num) (by unfold Fm2; omega), ← h8]
      exact MachineState.getMem_setMem_eq ..
  · intro b hb
    rcases List.mem_append.1 hb with h | h
    · exact hbSeg b h
    · rcases hfr b h with h' | h'
      · exact fun h'' => h' (List.mem_append_right _ h'')
      · simp at h'

set_option rv_sym.heap true in
/-- **Labels 111 to 117**: the slot's pointer and length stored, `slots = eq_kernel(&slot)`, to label 118. -/
theorem sumD (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    {slot : List E} {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hS : S111 X slot v' t' r M)
    (hk : ∀ r M, S118 X slot v' t' r M → AtO p i Q ret X.top rest 236 r M) : AtO p i Q ret X.top rest 222 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  obtain ⟨hFr, hAl, h22, hrun, hT, hq, h9, h8, s18, s10, s8, bS, bSeg, hev, hvSeg, hbS, hbSeg, g, hat, hhi⟩ := hS
  have hp := F.hp
  have hL := F.hL
  have hEK := F.hE
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hroom := F.roomE
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hstkE : X.env.stackLimit.toNat + nE ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have hsl : slot.length = X.sb := by have := sumcheck_length hrun; simpa using this
  have hsb : X.sb ≤ 10 := slotBits_le _
  have hpre := fun (_ : True) => s111_pre G hae hFr hat (fun b hb => List.mem_append_left _
    (List.mem_append_right _ hb)) hev (r .x9) (r .x8)
  have hpre' := fun (_ : True) => s111_pre G hae hFr hat (fun b hb => List.mem_append_left _
    (List.mem_append_right _ hb)) hev (M.getMem (X.at_ 0x2f8)) (r .x8)
  have hcl0 := claim_plen_word G.pre.2.2.2.2.2.2.1
  have t1776 : (X.sp + 1776#64).toNat = X.sp.toNat + 1776 := G.at (o := 1776) (by norm_num)
  have htail : X.c.point.length - X.pb < 59 := hE.tail
  have hpl : pointLenAt X.regs X.m = X.c.point.length := by
    have hpv := G.pre.2.2.2.2.2.2.1
    obtain ⟨bm, bp, bw, -, -, hpv, -⟩ := hpv
    obtain ⟨cap, ptr, buf, -, -, -, hle, hlt, -⟩ := VerifyLayer.evec_elems hpv
    unfold pointLenAt
    rw [show X.regs .x14 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      X.regs .x14 + 40#64 from rfl, hcl0, BitVec.toNat_ofNat]
    simp only [List.length_map] at hle
    exact Nat.mod_eq_of_lt (by omega)
  have hR := hFr.1
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [236] with [hL] using [hEK slot (bSeg ++ bS ++ X.live) []
    (X.τ + (X.a24 + scD X.sb + ekD (X.c.point.length - X.pb)))]
  · exact (hpre trivial).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · left
    rw [t1776]
    simp only [GenF.Layouts.Vec.byteSize]
    have := (G trivial).hi
    omega
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [h8]; exact (hpre trivial).2.2.1.1
  · rw [h9]; exact (hpre trivial).2.2.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [h9]; exact (hpre' trivial).2.2.1.2.1.2
  · rw [h9]; exact (hpre trivial).2.2.1.2.2
  · rw [h9]; exact (hpre trivial).2.2.2.1
  · rw [h9]
    rcases (hpre trivial).2.2.2.2 with h | h
    · exact .inl h
    · right; right
      refine le_trans h ?_
      rw [t1776]
      have := (G trivial).lo
      have := (G trivial).sp
      omega
  · exact ⟨g, (hpre trivial).2.1, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    refine hst fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 ?_⟩ hacc
    unfold Room at hroom ⊢
    unfold openP at hroom
    rw [hpl] at hroom
    have := scD_le_scP X.sb
    have e1 : X.a24 = alignSize (24 * X.sb) := rfl
    have e2 : (shapeOf X.regs).slotBits = X.sb := rfl
    have e3 : (X.regs .x12).toNat - 4 = X.pb := rfl
    rw [e2, e3] at hroom
    rw [hsl]
    have : ekD (X.c.point.length - X.pb) ≤ ekP (X.c.point.length - X.pb) := by
      simp only [ekD, ekP, eqKernelP]; omega
    simp only [ekP] at hroom this
    omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    refine hk _ _ (s118_post hTK (G trivial) hae (hFr trivial) hAl hrun hT hq h9 h8 s18 s10 s8 hev hvSeg hbS hbSeg
      hat hhi htail hsl
      (Out := fun a => (X.sp + 1776#64).toNat ≤ a.toNat ∧
        a.toNat < (X.sp + 1776#64).toNat + GenF.Layouts.Vec.byteSize)
      (fun a ha => by rw [t1776] at ha; simp only [GenF.Layouts.Vec.byteSize] at ha; omega)
      (fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw; exact hw))
      (by rw [hret1_17]; simp only [MachineState.code_setMem]) hA' hr hm.1 (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x22 ..).trans h22))

/-! ## The zero row (labels 118 to 122) -/

/-- The offsets `memset` writes: the row. -/
def Fm3 (k : Nat) : Prop := 0x2f0 ≤ k ∧ k < 0x6f0

/-- **Label 123 from `memset`'s return**: `Mid` kept, the row zero. -/
theorem s123_post (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {slot : List E}
    {v' : E} {t' : Model.TState} {r r' : Reg → Word} {M m1 : MachineState} (hS : S118 X slot v' t' r M)
    {Out : Word → Prop} (hO : ∀ a, Out a → X.sp.toNat + 0x2f0 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x6f0)
    (hF : FrameW (StackW X.env X.sp Out) M m1) (hc : m1.code = M.code)
    (hz : ∀ k, k < 0x400 → m1.getByte (X.at_ 0x2f0 + BitVec.ofNat 64 k) = 0#8) (hsp16 : X.sp.toNat % 16 = 0)
    (h2 : r' .x2 = X.sp) (h22 : r' .x22 = X.regs .x14) : LoopsAt X slot v' t' r' m1 := by
  obtain ⟨hFr, hAl, -, bS, bSeg, bT, hrun, hvS, hv1, hv2, hvSeg, hvT, hf1, hf2, ⟨g, hat, hhi⟩, hT, hq, hb1,
    hb2⟩ := hS
  have hsp := G.sp
  have hlo := G.lo
  have htop := G.hi
  set lv := bT ++ bSeg ++ bS ++ X.live with hlv
  have hl : ∀ b ∈ X.live, b ∈ lv := fun b hb => List.mem_append_right _ hb
  have hFW : FrameW (FW X lv Fm3) M m1 := hF.mono fun a ha => by
    rcases ha with h | h
    · exact .inl (.inl h)
    · have := hO a h
      exact .inr ⟨by omega, by omega, by unfold Fm3; omega⟩
  have sl : ∀ o, o < 0x770 → ¬ Fm3 o → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho hn =>
    fw_slot G hFW hl ho hn
  have hbh : ∀ b ∈ lv, X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top := fun b hb =>
    let h := block_heap ⟨g, hat, hhi⟩ hb; ⟨h.1, h.2.1⟩
  have hbl : ∀ b ∈ lv, b.addr + b.size ≤ X.env.stackLimit.toNat := fun b hb => block_low ⟨g, hat, hhi⟩ hb
  have hFr1 : Fr X r' m1 := fw_fr G hFr hFW hl (fun k hk => by unfold Fm3 at hk; omega) hc h2
  have hTr := fw_tr G hTK hae hT hq hFW hl
  have z : ∀ o, o + 8 ≤ 0x400 → o % 8 = 0 → m1.getMem (X.at_ 0x2f0 + BitVec.ofNat 64 o) = 0#64 := by
    intro o ho ho8
    have e := G.at_off (o := 0x2f0) (k := o) (by omega)
    refine Rv64mc.Proof.Keccak.LinearTranspose.getMem_eq_zero (by rw [e]; omega) (by rw [e]; omega) fun j hj => ?_
    rw [BitVec.add_assoc, ofNat_add_ofNat]
    exact hz (o + j) (by omega)
  refine ⟨hFr1, ⟨(sl 0x38 (by norm_num) (by unfold Fm3; omega)).trans hAl.1,
      (sl 0x40 (by norm_num) (by unfold Fm3; omega)).trans hAl.2⟩, h22, claim_fr G hFr1, ⟨bS, bSeg, bT, hrun,
    fw_evec G hFW (by norm_num) (by unfold Fm3; omega) (fun b hb => by simp [hlv, hb])
      (fun b hb => hbh b (by simp [hlv, hb])) (fun b hb => hbl b (by simp [hlv, hb])) hvS,
    (sl 0x10 (by norm_num) (by unfold Fm3; omega)).trans hv1, (sl 0x8 (by norm_num) (by unfold Fm3; omega)).trans hv2,
    fw_evec G hFW (by norm_num) (by unfold Fm3; omega) (fun b hb => by simp [hlv, hb])
      (fun b hb => hbh b (by simp [hlv, hb])) (fun b hb => hbl b (by simp [hlv, hb])) hvSeg,
    fw_evec G hFW (by norm_num) (by unfold Fm3; omega) (fun b hb => by simp [hlv, hb])
      (fun b hb => hbh b (by simp [hlv, hb])) (fun b hb => hbl b (by simp [hlv, hb])) hvT,
    hf1, hf2, ⟨g, Drop.VecVecForm.allocAt_above hat fun a ha => hF a fun h => by
      rcases h with h | h
      · omega
      · have := hO a h; omega, hhi⟩, hTr.1, hTr.2,
    by rw [sl 0x2e0 (by norm_num) (by unfold Fm3; omega)]; exact hb1,
    by rw [sl 0x6f8 (by norm_num) (by unfold Fm3; omega)]; exact hb2⟩, ?_⟩
  refine ⟨?_, fun k hk => ?_⟩
  · rw [G.at (by norm_num)]; simp only [List.length_map, List.length_replicate, GenF.Layouts.E.byteSize]; omega
  · simp only [List.length_map, List.length_replicate] at hk
    simp only [List.getElem_map, List.getElem_replicate, Model.limbs_zero]
    refine ⟨?_, ?_⟩
    · rw [BitVec.add_assoc, ofNat_add_ofNat]
      exact z _ (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]; omega)
        (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]; omega)
    · rw [BitVec.add_assoc, ofNat_add_ofNat]
      exact z _ (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1]; omega)
        (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1]; omega)

set_option rv_sym.heap true in
/-- **Labels 118 to 122**: `row = [ZERO; 64]` by `memset`, to the loops' set-up (label 123). -/
theorem sumE (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (hE : Entry X need ret)
    {slot : List E} {v' : E} {t' : Model.TState} {r : Reg → Word} {M : MachineState} (hS : S118 X slot v' t' r M)
    (hk : ∀ r M, LoopsAt X slot v' t' r M → AtO p i Q ret X.top rest 246 r M) :
    AtO p i Q ret X.top rest 236 r M := by
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  subst he
  have hp := F.hp
  have hL := F.hL
  have hMs := F.hMs
  have hcode : M.code = X.m.code := hS.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have htop : 0x770 ≤ X.top.toNat := top_ge F
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hspn : X.sp.toNat = X.top.toNat - 0x770 := G.sp
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hstk0 : X.env.stackLimit.toNat + 0 ≤ X.sp.toNat := by have := G.lo; omega
  have hWs : WindowsH X.env X.sp M := hWM.callee (by omega)
  have t752 : (X.sp + 752#64).toNat = X.sp.toNat + 752 := G.at (o := 752) (by norm_num)
  have htp := G.hi
  have h22 := hS.2.2.1
  have hR := hS.1.1
  replace G : True → Geo X := fun _ => G
  replace hS : True → S118 X slot v' t' r M := fun _ => hS
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [246] with [hL] using [hMs]
  · exact (hS trivial).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · refine hk _ _ (s123_post hTK (G trivial) hae (hS trivial)
      (Out := fun a => (X.sp + 752#64).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (X.sp + 752#64).toNat + 1024)
      (fun a ha => by rw [t752] at ha; omega) (fun a ha => hret1_14 a fun hw => ha hw)
      hret1_18 (fun k hk => (hret1_16 k hk).trans rfl) hsp16 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x22 ..).trans h22))


/-- **O-B, `SumGoal`**: `sumcheck`, the equalities freed, the two kernels and the zero row. -/
theorem sum_proof (hTK : TrKeepT) : SumGoal env p i L nS nE nC need := by
  intro X Q ret rest r M he F hE hst hS hkL hkE
  exact sumA he F hE hst hS (fun slot v' t' _ _ h => sumB hTK he F hE h fun _ _ h =>
    sumC hTK he F hE hst h fun _ _ h => sumD hTK he F hE hst h fun _ _ h => sumE hTK he F hE h (hkL slot v' t')) hkE

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.sum_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.sum_proof
