/-
  Rv64mcFaithful.ProofF.Layout.Tables.CallAS

  **`Form + Form` inside `tables`**: a call of `Form::add_scaled` (`AddScaledC`) with weight `ONE`, adding a borrowed
  one-term `Form` (`other`) at a frame slot into a `Form` at another frame slot (`self`), whose blocks the call owns:
  it regrows `self`'s terms' buffer and clones `other`'s monomial. `base_callO` is `Call.lean`'s `base_call` for a
  call that owns blocks of `Base`; `addScaled_call` makes the call at the charge `asP`, the callee's `HeapStop` mapped
  to the part's `Stops`. The `KpO` lemmas read the finished tables back after a call or a run of frees.

  ## Main results

  * `heapW_imgO`, `kpO_of_frameO`, `diff_append_self`, `base_callO`
  * `addScaledP_le_asP`, `ofLimbsW_one`, `addScaled_call`
  * `Kp.kpO`, `ebuf_keep`, `KpO.tabAt`, `KpO.kept`, `KpO.fin3`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Call

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **A heap contract's write set on the image**, entered from the frame's `sp` owning `own`, its `Out` inside the
slots `[o, o + n)`: `heapW_img` with the owned blocks writable. -/
theorem heapW_imgO (hO : Ok V L need) {lv own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M : MachineState} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) {a : Word}
    (h : HeapW V.env lv own Out regs M a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) ∨
      (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, c ∉ own → ¬ c.Mem a.toNat) := by
  have hae := hO.fx.hae
  rcases h with h | h | h | ⟨h1, h3, hp⟩
  · rw [h2] at h; exact .inl h
  · exact .inr (.inl (hOut a h))
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inr (.inl h))
  · rw [hae] at h1 h3; simp only [AllocEnv.image] at h1 h3
    exact .inr (.inr (.inr ⟨h1, h3, fun c hc hco hm => hp ⟨c, hc, hco, hm⟩⟩))

/-- **What a call owning `own` keeps**: the frame slots outside its `Out`, every word of a block in use it does not
own. -/
theorem kpO_of_frameO (hO : Ok V L need) {lv own lk : List Hole}
    {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {M M' : MachineState} {g : LHeap} {o n : Nat} (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n)
    (hA : AllocAt V.env.alloc M g lv) (hlk : ∀ c ∈ lk, c ∈ lv ∧ c ∉ own)
    (hf : FrameW (HeapW V.env lv own Out regs M) M M') : KpO V lk o n M M' := by
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨fun o' ho' hw => hf _ fun h => ?_, fun c hc a ha => hf _ fun h => ?_⟩
  · have := sl_toNat hO ho'
    rcases heapW_imgO hO h2 hOut h with h | h | h | h <;> omega
  · have hb := blk_heap hO hA (hlk c hc).1
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases heapW_imgO hO h2 hOut h with h | h | h | ⟨-, -, h⟩
    · omega
    · omega
    · omega
    · exact h c (hlk c hc).1 (hlk c hc).2 ha

theorem diff_append_self (own X : List Hole) : (own ++ X).diff own = X := by
  induction own with
  | nil => simp
  | cons a own ih => rw [List.diff_cons, List.cons_append, List.erase_cons_head, ih]

/-- **`Base` after a call owning the blocks `own` of `Base`** (`Bo ++ own`), entered at `τ + D` from the frame's
`sp`, its `Out` inside the slots `[o, o + n)`, its live set its blocks `bufs` and the entry's without `own`, at drift
`c`: `Base` at `D + c` with `own` replaced by `bufs`, and `KpO` for the other blocks. -/
theorem base_callO (hO : Ok V L need) {D c : Nat} {Bo own bufs : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole} {regs : Reg → Word}
    {Out : (Reg → Word) → MachineState → Word → Prop} {o n : Nat}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ own) r M g lv) (h2 : regs .x2 = V.sp)
    (hOut : ∀ a, Out regs M a → V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + n) (ho1 : 0x18 ≤ o)
    (ho2 : o + n ≤ 0x598) (hA' : AllocAt V.env.alloc M' g' lv') (hrel : PostRel lv own (V.τ + D) c lv')
    (hperm : lv'.Perm (bufs ++ lv.diff own)) (hfresh : ∀ b ∈ bufs, b ∉ lv ∨ b ∈ own)
    (hfr : FrameW (HeapW V.env lv own Out regs M) M M') (hst : V.env.Static M') (hcode : M'.code = M.code)
    (h2' : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + c) (Bo ++ bufs) r' M' g' lv' ∧ KpO V Bo o n M M' := by
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hbs, hhi⟩, hF, -, hcd⟩ := hB
  have hfr0 := hO.fr
  have hnd : (Bo ++ own ++ V.live).Nodup := hp.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hdj : ∀ b ∈ Bo, b ∉ own := fun b hb ho =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b hb b ho rfl
  have hBl : ∀ b ∈ Bo ++ own, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_left _ hb)
  have hlv : ∀ b ∈ V.live, b ∈ lv := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hdiff : (lv.diff own).Perm (Bo ++ V.live) := by
    have h1 : lv.Perm (own ++ (Bo ++ V.live)) := hp.trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _)
    simpa only [diff_append_self] using h1.diff_right own
  have hp' : lv'.Perm (Bo ++ bufs ++ V.live) :=
    hperm.trans ((hdiff.append_left bufs).trans (by
      rw [← List.append_assoc]; exact List.perm_append_comm.append_right _))
  have hnew : ∀ b ∈ lv', b ∉ V.live → b.stop ≤ V.τ + (D + c) := fun b hb hbl => by
    by_cases hbl' : b ∈ lv
    · rcases List.mem_append.1 (hp.subset hbl') with h | h
      · have := (hbs b h).2; omega
      · exact absurd h hbl
    · have := hrel.2 b hb hbl'; omega
  have hK := kpO_of_frameO hO h2 hOut hA (fun c hc => ⟨hBl c (List.mem_append_left _ hc), hdj c hc⟩) hfr
  have e : ∀ o', o' < 0x600 → (o' < 0x18 ∨ 0x598 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h3 => hK.1 o' h1 (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  obtain ⟨h0, hA0, -, hτ0⟩ := hO.fx.hheap
  refine ⟨⟨h2', ⟨(e _ (by decide) (by decide)).trans s1, (e _ (by decide) (by decide)).trans s2,
    (e _ (by decide) (by decide)).trans s3, (e _ (by decide) (by decide)).trans s4,
    (e _ (by decide) (by decide)).trans s5, (e _ (by decide) (by decide)).trans s6,
    (e _ (by decide) (by decide)).trans s7, (e _ (by decide) (by decide)).trans s8,
    (e _ (by decide) (by decide)).trans s9, (e _ (by decide) (by decide)).trans s10,
    (e _ (by decide) (by decide)).trans s11, (e _ (by decide) (by decide)).trans s12,
    (e _ (by decide) (by decide)).trans s13⟩, (e _ (by decide) (by decide)).trans hsr,
    ⟨hA', hp', fun b hb => ?_, Concat.hi_le_new V.env.alloc_ok.2.1 hA0 hτ0 hA' hnew
      fun b _ hbl => hA0.1.2.2.1.stop_le_hi hbl |>.trans hτ0⟩,
    FrameW.trans hF hfr fun a hw => ?_, hst, hcode.trans hcd⟩, hK⟩
  · rcases List.mem_append.1 hb with hb | hb
    · have := hbs b (List.mem_append_left _ hb); exact ⟨this.1, by omega⟩
    · have hnl : b ∉ V.live := by
        rcases hfresh b hb with h | h
        · exact fun hl => h (hlv b hl)
        · exact (hbs b (List.mem_append_right _ h)).1
      exact ⟨hnl, hnew b (hperm.symm.subset (List.mem_append_left _ hb)) hnl⟩
  · have hss := V.env.stat_le_stack
    have hae := hO.fx.hae
    rw [sp_add]
    rcases heapW_imgO hO h2 hOut hw with h | h | h | ⟨h1, h3, h4⟩
    · exact StepW.stack h.1 (by omega)
    · exact StepW.stack (by omega) (by omega)
    · exact StepW.static (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
    · exact StepW.free (by rw [hae]; simp only [AllocEnv.image]; omega)
        (by rw [hae]; simp only [AllocEnv.image]; omega)
        fun b hb => h4 b (hlv b hb) fun ho => (hbs b (List.mem_append_right _ ho)).1 hb

/-- **`add_scaled`'s peak is at most `asP lf deg`** when `self` has `lf` terms (capacity `cap ≥ lf`) and `other`
one term of degree `deg`. -/
theorem addScaledP_le_asP {f g : Form} {t : List Nat × LeanVM.Parameters.E} {cap lf deg : Nat}
    (hlf : f.terms.length = lf) (hc : lf ≤ cap) (hg : g.terms = [t]) (hd : t.1.length = deg) :
    addScaledP f g cap ≤ asP lf deg := by
  unfold addScaledP asP monoCost
  rw [hg, hlf]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, hd]
  have : growsP GenF.Layouts.VecUsizeE.byteSize cap (lf + (0 + 1)) ≤
      alignSize (GenF.Layouts.VecUsizeE.byteSize * max (2 * lf) 4) := by
    rw [growsP]
    split
    · exact Nat.zero_le _
    · obtain rfl : cap = lf := by omega
      rw [growsP_zero (by omega), Nat.add_zero]
  omega

/-- `ONE`'s limbs: the weight `(1, 0)` of every `+`. -/
theorem ofLimbsW_one : Model.ofLimbsW (1#64, 0#64) = 1 := by
  have h := Model.ofLimbsW_limbs 1
  rw [Model.limbs_one, Model.eOne] at h
  exact h

/-- **A `+` of two `Form`s at frame slots** (`add_scaled(&mut self, &other, ONE)`): `self`, `f` with `lf` terms at
the slot `sp + o`, its blocks `bs` the last of `Base`'s, owned by the call; `other`, `g` with one term of degree
`deg` at the slot `sp + o2`, its blocks among the others `Bo`. The continuation at `pc + 1` gets `Base` at
`D + asP lf deg` with `bs` replaced by the sum's blocks, `addRust f g` at `sp + o`, the callee-saved registers, and
`KpO` for `Bo`; the callee's `HeapStop` is the part's `Stops` at any `P ≥ D + asP lf deg`. -/
theorem addScaled_call (hO : Ok V L need) {f g : Form} {t : List Nat × LeanVM.Parameters.E} {lf deg : Nat}
    (hlf : f.terms.length = lf) (hg : g.terms = [t]) (hd : t.1.length = deg) {D P : Nat}
    (hP : D + asP lf deg ≤ P) (hS : Stops V P) {Bo bs gbs : List Hole} {r : Reg → Word} {M : MachineState}
    {gh : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ bs) r M gh lv) {pc : Nat}
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx) {o o2 : Nat} (ho1 : 0x18 ≤ o) (ho2 : o + 24 ≤ 0x598)
    (ho8 : o % 8 = 0) (hq2 : o2 + 24 ≤ 0x600) (hq8 : o2 % 8 = 0) (h10 : r .x10 = sl V.sp o)
    (h11 : r .x11 = sl V.sp o2) (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) (hF : FormAtH M (sl V.sp o) f bs)
    (hG : FormAtH M (sl V.sp o2) g gbs) (hgb : ∀ b ∈ gbs, b ∈ Bo)
    (hk : ∀ r' M' g' lv' bufs, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + asP lf deg) (Bo ++ bufs) r' M' g' lv' →
      FormAtH M' (sl V.sp o) (addRust f g) bufs → AbiRegs V.sp r r' → KpO V Bo o 24 M M' →
      At V (pc + 1) r' M') :
    At V pc r M := by
  obtain ⟨nC, hC, hn⟩ := hO.callees.addScaled
  have hfr := hO.fr
  have hal := hO.fx.al
  have hstk := hO.fx.stk
  rw [sp_add] at hal hstk
  have h2 := hB.hsp
  have hA := hB.heap.1
  have u2 : updReg r .x1 rv .x2 = V.sp := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg r .x1 rv .x10 = sl V.sp o := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg r .x1 rv .x11 = sl V.sp o2 := (Concat.upd_ne (by decide)).trans h11
  have u12 : updReg r .x1 rv .x12 = 1#64 := (Concat.upd_ne (by decide)).trans h12
  have u13 : updReg r .x1 rv .x13 = 0#64 := (Concat.upd_ne (by decide)).trans h13
  have e10 := sl_toNat hO (o := o) (by omega)
  have e11 := sl_toNat hO (o := o2) (by omega)
  have hOut : ∀ a : Word, (updReg r .x1 rv .x10).toNat ≤ a.toNat ∧
      a.toNat < (updReg r .x1 rv .x10).toNat + GenF.Layouts.Form.byteSize →
      V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24 := fun a ha => by
    rw [u10, e10] at ha; simp only [GenF.Layouts.Form.byteSize] at ha; omega
  have hlv : ∀ b ∈ Bo ++ bs, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hnd : (Bo ++ bs).Nodup :=
    (List.nodup_append.1 (hB.heap.2.1.nodup_iff.1 (canon_nodup hA.1.2.2.1))).1
  obtain ⟨cap, -, -, -, hcap0, -, -, hcl, hcap, -⟩ := id hF
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, BitVec.add_zero] at hcap0
  have hmem : memNat M (updReg r .x1 rv .x10).toNat = cap := by
    rw [u10]; unfold memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcap0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap]
  have hle := addScaledP_le_asP hlf (hlf ▸ hcl) hg hd
  unfold At
  refine ContractTH.call (hC f g) (live := lv) (own := bs) (τ := V.τ + D) hO.fx.hp hi hc (by rw [h2]; omega)
    hB.static (by rw [h2]; omega) (by rw [h2]; exact (hO.pre.2.after hB.code).callee (by omega)) hA
    (fun b hb => hlv b (List.mem_append_right _ hb)) hB.heap.2.2.2
    ⟨?_, by rw [u10]; exact hF, (List.nodup_append.1 hnd).2.1, ?_, gbs, by rw [u11]; exact hG, fun b hb =>
      ⟨hlv b (List.mem_append_left _ (hgb b hb)), fun ho => (List.nodup_append.1 hnd).2.2 b (hgb b hb) b ho rfl,
        ?_⟩⟩ ?_ ?_
  · rw [u2, u10, e10]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · rw [u2, u11, e11]
    exact ⟨by omega, .inl ⟨by omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
  · have := blk_heap hO hA (hlv b (List.mem_append_left _ (hgb b hb)))
    rw [u10, e10]; exact .inr (by simp only [Hole.stop]; omega)
  · intro fr st r' m' ⟨h10', hr⟩
    exact hS fr st r' m' ⟨h10', fun hroom => hr (by unfold Room at *; rw [hmem]; omega)⟩
  · rintro r' m' g' live' hA' hrel ⟨bufs, hF', hperm, hfresh, -⟩ habi hfr' hst' hcode'
    rw [u10, u12, u13, ofLimbsW_one] at hF'
    rw [h2] at habi
    have hrel' : PostRel lv bs (V.τ + D) (asP lf deg) live' :=
      ⟨hrel.1, fun b hb hn => by have := hrel.2 b hb hn; rw [hmem] at this; omega⟩
    obtain ⟨hB', hK⟩ := base_callO hO hB u2 hOut ho1 ho2 hA' hrel' hperm hfresh hfr' hst' hcode' habi.1
    exact hk r' m' g' live' bufs hB' hF' (Concat.abiRegs_upd habi) hK

theorem Kp.kpO {lv : List Hole} {Ms M : MachineState} (h : Kp V lv Ms M) (o n : Nat) : KpO V lv o n Ms M :=
  ⟨fun o' ho' _ => h.1 o' ho', h.2⟩

/-- **A padding buffer is kept** with the words of its blocks. -/
theorem ebuf_keep {M M' : MachineState} {p : Word} {es : List (Word × Word)} {bs : List Hole}
    (h : EBufH M p es bs) (hk : ∀ c ∈ bs, ∀ a : Word, c.Mem a.toNat → M'.getMem a = M.getMem a) :
    EBufH M' p es bs := by
  obtain ⟨hov, hbuf, hel⟩ := h
  refine ⟨hov, hbuf, fun k hk1 => ?_⟩
  obtain ⟨e0, e1⟩ := hel k hk1
  rcases hbuf with ⟨h0, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have hal := le_alignSize' (GenF.Layouts.E.byteSize * es.length)
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hov hal hcs e0 e1 ⊢
  have hpk : (p + BitVec.ofNat 64 (16 * k)).toNat = p.toNat + 16 * k := toNat_add_ofNat (by omega)
  have kw : ∀ o, o < 16 → M'.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) =
      M.getMem (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) := fun o ho => by
    have e : (p + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o).toNat = p.toNat + 16 * k + o := by
      rw [toNat_add_ofNat (by omega), hpk]
    exact hk c (List.mem_singleton_self _) _ (by simp only [Hole.Mem, Hole.stop, hca, hcs]; omega)
  exact ⟨(kw 0 (by decide)).trans e0, (kw 8 (by decide)).trans e1⟩

theorem KpO.tabAt {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {a : Nat}
    (ha : a + 48 ≤ 0x600) (hw : a + 48 ≤ o ∨ o + n ≤ a) {pa : Word} {t : TableRust} {bs : List Hole}
    (h : TabAt Ms (sl V.sp a) pa t bs) (hbs : ∀ b ∈ bs, b ∈ lv) : TabAt M (sl V.sp a) pa t bs := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  exact ⟨b1, b2, hK.flushes ha hw h1 (fun b hb => hbs b (List.mem_append_left _ hb)),
    ebuf_keep h2 fun c hc x hx => hK.2 c (hbs c (List.mem_append_right _ hc)) x hx, rfl⟩

theorem KpO.kept {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M)
    (hw : 0x60 ≤ o ∨ o + n ≤ 0x30) {r r' : Reg → Word} {bs : List Hole} (h : Kept V.sp r Ms bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) (h21 : r' .x21 = r .x21) (h19 : r' .x19 = r .x19) : Kept V.sp r' M bs := by
  obtain ⟨b, bk, h1, h2, h3, h4, rfl⟩ := h
  rw [← h21] at h1 h3
  rw [← h19] at h4
  exact ⟨b, bk, h1, h2, h3, hK.tabAt (by decide) (by omega) h4 fun c hc => hbs c (List.mem_cons_of_mem _ hc), rfl⟩

theorem KpO.fin3 {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M)
    (hw : 0xf0 ≤ o ∨ o + n ≤ 0x18) {bs : List Hole} (h : Fin3 V.sp Ms bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    Fin3 V.sp M bs := by
  obtain ⟨b0, b1, b2, h0, h1, h2, rfl⟩ := h
  have e : ∀ o', 0x18 ≤ o' → o' < 0x30 → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') :=
    fun o' h1 h2 => hK.1 o' (by omega) (by omega)
  refine ⟨b0, b1, b2, ?_, ?_, ?_, rfl⟩
  · rw [e 0x28 (by decide) (by decide)]
    exact hK.tabAt (by decide) (by omega) h0 fun c hc => hbs c (by simp [hc])
  · rw [e 0x20 (by decide) (by decide)]
    exact hK.tabAt (by decide) (by omega) h1 fun c hc => hbs c (by simp [hc])
  · rw [e 0x18 (by decide) (by decide)]
    exact hK.tabAt (by decide) (by omega) h2 fun c hc => hbs c (by simp [hc])

end Rv64mc.ProofF.Layout.Tables
