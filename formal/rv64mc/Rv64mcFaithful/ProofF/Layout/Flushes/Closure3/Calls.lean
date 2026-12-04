/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Calls

  **Closure 3's calls and stores at a cut**: a call owning some of the cut's blocks, its `Out` a frame slot below the
  saves, keeps `Cut` with its blocks replaced by the call's at the bound raised by its drift (`cut_callO`), and keeps
  the frame slots outside its `Out` and every other block's words (`KpX`); `fresh_call` (`col`, `prod`) and
  `addScaled_call` make the calls through `ContractTH.call`, the callee's `HeapStop` mapped to `Stops`. Stores into
  the frame's slots below the saves keep `Cut` (`Cut.store`). As `Counted/Calls.lean` and `Tables/CallAS.lean`, for
  this frame.

  ## Main results

  * `heapW_imgX`, `kpX_of_frame`, `cut_callO`, `fresh_call`, `col_call`, `prod_call`, `addScaled_call`
  * `Cut.store`, `Cut.regs`, `Cut.perm`, `stops_mono`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Defs
import Rv64mcFaithful.ProofF.Layout.Tables.CallAS

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Auto (allocAt_frame keepA_out)
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning `own`, its `Out` inside the
slots `[o, o + n)`: the stack below the frame, those slots, the allocator's static, the heap outside the unowned
blocks of `lv`. -/
theorem heapW_imgX (hO : Ok V L nC nP nS nD A) {lv own : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M : MachineState} {o n : Nat}
    (h2 : regs .x2 = spX V)
    (hOut : ∀ a, Out regs M a → (spX V).toNat + o ≤ a.toNat ∧ a.toNat < (spX V).toNat + o + n)
    {a : Word} (h : HeapW V.env lv own Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat) ∨
      ((spX V).toNat + o ≤ a.toNat ∧ a.toNat < (spX V).toNat + o + n) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, c ∉ own → ¬ c.Mem a.toNat) := by
  have hae := hO.hae
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · rw [h2] at h; exact .inl h
  · exact .inr (.inl (hOut a h))
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
  · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
    exact .inr (.inr (.inr ⟨h1, h3, fun c hc hco hm => hp ⟨c, hc, hco, hm⟩⟩))

/-- **What a call owning `own` keeps**: the frame slots outside its `Out`, every word of a block of `lk`, in use and
not owned. -/
theorem kpX_of_frame (hO : Ok V L nC nP nS nD A) {lv own lk : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word} {M M' : MachineState} {g : LHeap}
    {o n : Nat} (h2 : regs .x2 = spX V)
    (hOut : ∀ a, Out regs M a → (spX V).toNat + o ≤ a.toNat ∧ a.toNat < (spX V).toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hlk : ∀ c ∈ lk, c ∈ lv ∧ c ∉ own)
    (hf : FrameW (HeapW V.env lv own Out regs M) M M') : KpX V lk o n M M' := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨fun o' ho' hw => hf _ fun h => ?_, fun c hc a ha => hf _ fun h => ?_⟩
  · have := slX_toNat hO ho'
    rcases heapW_imgX hO h2 hOut h with h | h | h | h <;> omega
  · have hb := blk_img hO.hae hA (hlk c hc).1
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases heapW_imgX hO h2 hOut h with h | h | h | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h c (hlk c hc).1 (hlk c hc).2 ha

/-- **`Cut` after a call owning the blocks `own` of the cut** (`Bo ++ own`), entered at `τ + D` from the frame's
`sp`, its `Out` inside the slots `[o, o + n)` below the saves, its live set its blocks `bufs` and the entry's without
`own`, at drift `c`: `Cut` at `D + c` with `own` replaced by `bufs`, and `KpX` for the other blocks. -/
theorem cut_callO (hO : Ok V L nC nP nS nD A) {D c : Nat} {Bo own bufs : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat}
    (hB : Cut V D (Bo ++ own) r M g lv) (h2 : regs .x2 = spX V)
    (hOut : ∀ a, Out regs M a → (spX V).toNat + o ≤ a.toNat ∧ a.toNat < (spX V).toNat + o + n)
    (ho : o + n ≤ 0x48) (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv own (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv.diff own)) (hfresh : ∀ b ∈ bufs, b ∉ lv ∨ b ∈ own)
    (hfr : FrameW (HeapW V.env lv own Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = spX V) :
    Cut V (D + c) (Bo ++ bufs) r' M' g' lv' ∧ KpX V Bo o n M M' := by
  obtain ⟨-, hsv, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hown := hO.own
  rw [hown, List.diff_nil] at hp
  have hnd : (Bo ++ own ++ V.live).Nodup := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdj : ∀ b ∈ Bo, b ∉ own := fun b hb ho =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b hb b ho rfl
  have hBl : ∀ b ∈ Bo ++ own, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_left _ hb)
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hbs' : ∀ b ∈ Bo ++ own, b ∉ V.live ∧ b.stop ≤ V.τ + D := fun b hb => by
    rcases hbs b hb with h | h
    · rw [hown] at h; exact absurd h (List.not_mem_nil)
    · exact h
  have hdiff : (lv.diff own).Perm (Bo ++ V.live) := by
    have h1 : lv.Perm (own ++ (Bo ++ V.live)) := hp.trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _)
    simpa only [Tables.diff_append_self] using h1.diff_right own
  have hp' : lv'.Perm (Bo ++ bufs ++ V.live.diff V.own) := by
    rw [hown, List.diff_nil]
    exact hperm.trans ((hdiff.append_left bufs).trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  have hnew : ∀ b ∈ lv', b ∉ V.live → b.stop ≤ V.τ + (D + c) := fun b hb hbl => by
    by_cases hbl' : b ∈ lv
    · rcases List.mem_append.1 (hp.subset hbl') with h | h
      · have := (hbs' b h).2; omega
      · exact absurd h hbl
    · have := hrel.2 b hb hbl'; omega
  have hK := kpX_of_frame hO h2 hOut hA (fun c hc => ⟨hBl c (List.mem_append_left _ hc), hdj c hc⟩) hfr
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.hheap
  refine ⟨⟨h2', savedX_slots hsv fun o' h1 h3 => hK.1 o' h3 (by omega),
    ⟨hA', hp', fun b hb => .inr ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · have := hbs' b (List.mem_append_left _ hb); exact ⟨this.1, by omega⟩
    · have hnl : b ∉ V.live := by
        rcases hfresh b hb with h | h
        · exact fun hl => h (hlv b hl)
        · exact (hbs' b (List.mem_append_right _ h)).1
      exact ⟨hnl, hnew b (hperm.symm.subset (List.mem_append_left _ hb)) hnl⟩
  · have hss := V.env.stat_le_stack
    have hae := hO.hae
    rcases heapW_imgX hO h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
        fun b hb => h4 b (hlv b hb) fun ho => (hbs' b (List.mem_append_right _ ho)).1 hb

theorem stops_mono {P P' : Nat} (h : Stops V P) (hP : P' ≤ P) : Stops V P' :=
  fun fr st r' m' ⟨h10, hr⟩ => h fr st r' m' ⟨h10, fun hroom => hr (by unfold Room at *; omega)⟩

/-- **A call of a contract returning a fresh `Form` into a frame slot** (`ColC`'s and `ProdC`'s shape: owning
nothing, the slot `sp + o` in `a0`, peak and drift `c`): from `Cut` at `D`, the continuation at `pc + 1` gets `Cut`
at `D + c` with the `Form`'s blocks added, the `Form` at the slot, the callee-saved registers, and `KpX`; the callee's
`HeapStop` is the closure's `Stops` at any `P ≥ D + c`. -/
theorem fresh_call (hO : Ok V L nC nP nS nD A) {f nF c : Nat} {F : (Reg → Word) → Form}
    (hC : ContractTH V.env V.p f nF
      (fun live own _ regs _ => own = [] ∧ HdrH live own (regs .x2) (regs .x10).toNat GenF.Layouts.Form.byteSize)
      (fun live _ _ regs _ _ m' live' => FreshForm (F regs) live regs m' live') Layout.FormOut (fun _ _ => c)
      (fun _ _ => c))
    (hn : V.env.stackLimit.toNat + 0xb0 + nF ≤ V.top.toNat) {D P : Nat} (hP : D + c ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Cut V D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some f) {o : Nat}
    (ho : o + 24 ≤ 0x48) (ho8 : o % 8 = 0) (h10 : r .x10 = spX V + BitVec.ofNat 64 o)
    (hk : ∀ r' M' g' lv' bc, Cut V (D + c) (B ++ bc) r' M' g' lv' →
      FormAtH M' (spX V + BitVec.ofNat 64 o) (F (updReg r .x1 rv)) bc → AbiRegs (spX V) r r' →
      KpX V B o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.al
  have h2 := hB.hsp
  have u2 : updReg r .x1 rv .x2 = spX V := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = spX V + BitVec.ofNat 64 o := (Concat.upd_ne (by decide)).trans h10
  have e10 := slX_toNat hO (o := o) (by omega)
  have hOut : ∀ a, Layout.FormOut (updReg r .x1 rv) M a → (spX V).toNat + o ≤ a.toNat ∧
      a.toNat < (spX V).toNat + o + 24 := fun a ha => by
    unfold Layout.FormOut at ha; rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  unfold At
  refine ContractTH.call hC (live := lv) (own := []) (τ := V.τ + D) hO.hp hi hc (by rw [h2]; omega) hB.static
    (by rw [h2]; omega) (by rw [h2]; exact (hO.win.after hB.code).callee (by omega)) hB.heap.1 (by simp)
    hB.heap.2.2.2 ⟨rfl, ?_⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; omega)⟩
  · intro r' m' g' live' hA' hrel ⟨bufs, hF, hperm, hfresh⟩ habi hfr' hst' hcode'
    rw [u10] at hF
    rw [h2] at habi
    obtain ⟨hB', hK⟩ := cut_callO hO (Bo := B) (own := []) (by rwa [List.append_nil]) u2 hOut (by omega) hA' hrel
      (by rwa [List.diff_nil]) (fun b hb => .inl (hfresh b hb)) hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF (Concat.abiRegs_upd habi) hK

/-- **A `col` call** (`ColC`): `col(a1, a2)` into the slot `sp + o`, at `D + colP`. -/
theorem col_call (hO : Ok V L nC nP nS nD A) {D P : Nat} (hP : D + colP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Cut V D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.col.idx) {o : Nat}
    (ho : o + 24 ≤ 0x48) (ho8 : o % 8 = 0) (h10 : r .x10 = spX V + BitVec.ofNat 64 o)
    (hk : ∀ r' M' g' lv' bc, Cut V (D + colP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (spX V + BitVec.ofNat 64 o) (colRust (r .x11).toNat (r .x12).toNat) bc → AbiRegs (spX V) r r' →
      KpX V B o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  refine fresh_call hO (F := fun regs => colRust (regs .x11).toNat (regs .x12).toNat) hO.hcol hO.stkC hP hS hB hi hc
    ho ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide)] at h3

/-- **A `prod` call** (`ProdC`): `prod(a1, a2, a3)` into the slot `sp + o`, at `D + prodP`. -/
theorem prod_call (hO : Ok V L nC nP nS nD A) {D P : Nat} (hP : D + prodP ≤ P) (hS : Stops V P)
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Cut V D B r M g lv) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.prod.idx) {o : Nat}
    (ho : o + 24 ≤ 0x48) (ho8 : o % 8 = 0) (h10 : r .x10 = spX V + BitVec.ofNat 64 o)
    (hk : ∀ r' M' g' lv' bc, Cut V (D + prodP) (B ++ bc) r' M' g' lv' →
      FormAtH M' (spX V + BitVec.ofNat 64 o) (prodRust (r .x11).toNat (r .x12).toNat (r .x13).toNat) bc →
      AbiRegs (spX V) r r' → KpX V B o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  refine fresh_call hO (F := fun regs => prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) hO.hprod
    hO.stkP hP hS hB hi hc ho ho8 h10 fun r' M' g' lv' bc h1 h3 h4 h5 => hk r' M' g' lv' bc h1 ?_ h4 h5
  rwa [Concat.upd_ne (r := .x11) (by decide), Concat.upd_ne (r := .x12) (by decide),
    Concat.upd_ne (r := .x13) (by decide)] at h3

/-- **A `+` of two `Form`s at frame slots** (`add_scaled(&mut self, &other, ONE)`): `self`, `f` at the slot
`sp + o`, its blocks `bs` the last of the cut's, owned by the call; `other`, `g` at the slot `sp + o2`, its blocks
among the others `Bo`. The continuation at `pc + 1` gets `Cut` at `D + addScaledP f g cap` with `bs` replaced by the
sum's blocks, `addRust f g` at `sp + o` with its capacity `capTo`'s, the callee-saved registers, and `KpX` for `Bo`;
the callee's `HeapStop` is the closure's `Stops` at any `P` above. -/
theorem addScaled_call (hO : Ok V L nC nP nS nD A) {f g : Form} {cap : Nat} {D P : Nat}
    (hP : D + addScaledP f g cap ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Cut V D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho : o + 24 ≤ 0x48) (ho8 : o % 8 = 0)
    (hq2 : o2 + 24 ≤ 0x48) (hq8 : o2 % 8 = 0) (h10 : r .x10 = spX V + BitVec.ofNat 64 o)
    (h11 : r .x11 = spX V + BitVec.ofNat 64 o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64)
    (hF : FormAtH M (spX V + BitVec.ofNat 64 o) f bs) (hcap : memNat M (spX V + BitVec.ofNat 64 o).toNat = cap)
    (hG : FormAtH M (spX V + BitVec.ofNat 64 o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs, Cut V (D + addScaledP f g cap) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (spX V + BitVec.ofNat 64 o) (addRust f g) bufs →
      memNat M' (spX V + BitVec.ofNat 64 o).toNat = capTo cap (addRust f g).terms.length →
      AbiRegs (spX V) r r' → KpX V Bo o 24 M M' → At V (pc + 1) r' M') :
    At V pc r M := by
  have hfr := hO.fr
  have hal := hO.al
  have hstk := hO.stkS
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = spX V := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = spX V + BitVec.ofNat 64 o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = spX V + BitVec.ofNat 64 o2 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = 1#64 := (Concat.upd_ne (by decide)).trans h12
  have u13 : updReg r .x1 rv .x13 = 0#64 := (Concat.upd_ne (by decide)).trans h13
  have e10 := slX_toNat hO (o := o) (by omega)
  have e11 := slX_toNat hO (o := o2) (by omega)
  have hOut : ∀ a : Word, (updReg r .x1 rv .x10).toNat ≤ a.toNat ∧
      a.toNat < (updReg r .x1 rv .x10).toNat + GenF.Layouts.Form.byteSize →
      (spX V).toNat + o ≤ a.toNat ∧ a.toNat < (spX V).toNat + o + 24 := fun a ha => by
    rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  have hlv : ∀ b ∈ Bo ++ bs, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (Bo ++ bs).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  have hmem : memNat M (updReg r .x1 rv .x10).toNat = cap := by rw [u10]; exact hcap
  unfold At
  refine ContractTH.call (hO.has f g) (live := lv) (own := bs) (τ := V.τ + D) hO.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact (hO.win.after hB.code).callee (by omega)) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨?_, by rw [u10]; exact hF, (List.nodup_append.1 hnd).2.1, ?_, gbs, by rw [u11]; exact hG, fun b hb =>
      ⟨hlv b (List.mem_append_left _ (hgb b hb)), fun ho => (List.nodup_append.1 hnd).2.2 b (hgb b hb) b ho rfl,
        ?_⟩⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · rw [u2, u11, e11]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · have := blk_img hO.hae hA (hlv b (List.mem_append_left _ (hgb b hb)))
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [hmem]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, hF', hperm, hfresh, hcap'⟩ habi hfr' hst' hcode'
    rw [u10, u12, u13, Tables.ofLimbsW_one] at hF'
    rw [u10, u12, u13, Tables.ofLimbsW_one, hcap] at hcap'
    rw [h2] at habi
    have hrel' : PostRel lv bs (V.τ + D) (addScaledP f g cap) live' :=
      ⟨hrel.1, fun b hb hn => by have := hrel.2 b hb hn; rw [hmem] at this; exact this⟩
    obtain ⟨hB', hK⟩ := cut_callO hO hB u2 hOut ho hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF' hcap' (Concat.abiRegs_upd habi) hK

/-- **A cut's registers swapped** for others with the same `sp`. -/
theorem Cut.regs {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : Cut V D B r M g lv) (h2 : r' .x2 = spX V) : Cut V D B r' M g lv :=
  ⟨h2, h.saved, h.heap, h.frame, h.static, h.code⟩

/-- **A cut's blocks up to order.** -/
theorem Cut.perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Cut V D B r M g lv) (hB : B.Perm B') : Cut V D B' r M g lv :=
  ⟨h.hsp, h.saved, ⟨h.heap.1, h.heap.2.1.trans (hB.append_right _),
    fun b hb => h.heap.2.2.1 b (hB.symm.subset hb), h.heap.2.2.2⟩, h.frame, h.static, h.code⟩

/-- **A cut at a higher drift.** -/
theorem Cut.mono {D D' : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : Cut V D B r M g lv) (hD : D ≤ D') : Cut V D' B r M g lv :=
  ⟨h.hsp, h.saved, ⟨h.heap.1, h.heap.2.1,
    fun b hb => (h.heap.2.2.1 b hb).imp id fun ⟨h1, h2⟩ => ⟨h1, by omega⟩,
    by have := h.heap.2.2.2; omega⟩, h.frame, h.static, h.code⟩

/-- **`Cut` after stores** into the frame's slots below the saves. -/
theorem Cut.store (hO : Ok V L nC nP nS nD A) {D : Nat} {B : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv)
    (hF : ∀ a : Word, ¬((spX V).toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat + 0x48) → M'.getMem a = M.getMem a)
    (hcode : M'.code = M.code) (h2 : r' .x2 = spX V) : Cut V D B r' M' g lv := by
  have hfr0 := hO.fr
  have hl := V.env.layout
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hO.win
  have hF' : FrameW (fun a : Word => (spX V).toNat ≤ a.toNat ∧ a.toNat < (spX V).toNat + 0x48) M M' := hF
  refine ⟨h2, savedX_slots hB.saved fun o' h1 h3 => hF _ ?_, ⟨allocAt_frame hB.heap.1 hF' fun a ha =>
    keepA_out hB.heap.1.1 ⟨by omega, by omega⟩, hB.heap.2⟩, FrameW.trans hB.frame hF' fun a ha =>
    StepW.stack (by omega) (by omega), EnvH.static_frameW hB.static hF' fun a ha => .inr (by omega),
    hcode.trans hB.code⟩
  have := slX_toNat hO (o := o') (by omega)
  omega

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.col_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.col_call

/--
info: 'Rv64mc.ProofF.Layout.Closure3.prod_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.prod_call

/--
info: 'Rv64mc.ProofF.Layout.Closure3.addScaled_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.addScaled_call
