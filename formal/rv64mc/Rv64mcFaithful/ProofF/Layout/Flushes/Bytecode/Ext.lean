/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Ext

  **`bytecode`'s concatenation between its `spec_extend` calls**: the state after `k` calls (`SE`), the
  concatenation's vector in the frame's slot `sp + 32` at capacity `operands.len() + 1` holding the first `k` slices'
  `Form`s (the head vector's one, then `operands`), its blocks new since the entry beside the head vector's two,
  and one call (`ext_call`, through `SpecExtendFormC` by `ContractTH.call`, as `Concat.call_ok`): the capacity holds
  every slice, so the reserve allocates nothing and the call's peak is the slice's clones.

  ## Main definitions

  * `cvOf`, `ssOf`, `SE`, `RE`

  ## Main results

  * `pf_ge`, `RE.of_abi`, `ext_call`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Head

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- The concatenation's slot, `sp + 32`, `top - 176`. -/
abbrev cvOf (top : Word) : Word := top + 18446744073709551440#64

/-- The two slices the concatenation joins: the head vector's one `Form`, then `operands`. -/
abbrev ssOf (R0 : Reg → Word) (operands : List Form) : List (List Form) := [[headF R0], operands]

/-- **The state after `k` `spec_extend` calls**: the vector at `cvOf top` at capacity `operands.len() + 1` holding
the first `k` slices, owning `B`, beside the head vector's blocks (`HC` at `64` plus `spentC`); the head `Form` and
its words, the `Flushes` pointer at `sp + 24`. -/
structure SE (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (operands : List Form) (q0 q1 k : Nat) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop where
  cap : M.getMem (cvOf top) = BitVec.ofNat 64 (operands.length + 1)
  vec : ∃ B, FormsAtH M (cvOf top) ((ssOf R0 operands).take k).flatten B ∧
    HC env top ret R0 m0 live τ (64 + Concat.spentC (ssOf R0 operands) k) (B ++ [⟨q1, 40⟩, ⟨q0, 24⟩]) M g lv
  head : FormAtH M (BitVec.ofNat 64 q0) (headF R0) [⟨q1, 40⟩]
  w0 : M.getMem (BitVec.ofNat 64 q0) = 1#64
  w8 : M.getMem (BitVec.ofNat 64 q0 + 8#64) = BitVec.ofNat 64 q1
  w16 : M.getMem (BitVec.ofNat 64 q0 + 16#64) = 1#64
  t0 : M.getMem (BitVec.ofNat 64 q1) = 0#64
  s24 : M.getMem (top + 18446744073709551432#64) = R0 .x10
  q0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0
  q1b : env.alloc.bottom ≤ q1 ∧ q1 + 40 ≤ env.alloc.top ∧ q1 % 8 = 0

/-- **The callee-saved registers the concatenation keeps**: `sp`, the allocator's addresses, `count`, the head
vector's buffer, `operands`' pointer, length and capacity. -/
structure RE (R0 : Reg → Word) (m0 : MachineState) (top : Word) (operands : List Form) (q0 : Nat)
    (R : Reg → Word) : Prop where
  r2 : R .x2 = spOf top
  r8 : R .x8 = 0xa0002010#64
  r19 : R .x19 = R0 .x11
  r22 : R .x22 = BitVec.ofNat 64 q0
  r24 : R .x24 = 0xa0002008#64
  r25 : R .x25 = m0.getMem (R0 .x13 + 8#64)
  r26 : R .x26 = BitVec.ofNat 64 operands.length
  r27 : R .x27 = m0.getMem (R0 .x13)

theorem RE.of_abi {R0 : Reg → Word} {m0 : MachineState} {top : Word} {operands : List Form} {q0 : Nat}
    {R r' : Reg → Word} (h : RE R0 m0 top operands q0 R) (ha : AbiRegs (R .x2) R r') :
    RE R0 m0 top operands q0 r' := by
  obtain ⟨a2, a8, -, -, a19, -, -, a22, -, a24, a25, a26, a27⟩ := ha
  exact ⟨a2.trans h.r2, a8.trans h.r8, a19.trans h.r19, a22.trans h.r22, a24.trans h.r24, a25.trans h.r25,
    a26.trans h.r26, a27.trans h.r27⟩

/-- **The peak covers the head vector and the concatenation.** -/
theorem pf_ge (f : Flushes) (operands : List Form) (R0 : Reg → Word) :
    64 + concatP (ssOf R0 operands) ≤ PF f operands R0 := by
  have a24 : alignSize 24 = 24 := by decide
  have a40 : alignSize 40 = 40 := by decide
  unfold PF bytecodeP ssOf headF
  simp only [GenF.Layouts.Form.byteSize, GenF.Layouts.VecUsizeE.byteSize, a24, a40]
  omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The `k`-th `spec_extend` call**: the vector at `cvOf top`, the `k`-th slice from `a1` (its blocks the entry's
or the head's term buffer, its `Form`s inside a block of the entry's or the head vector's buffer), to the state after
`k + 1` calls; the callee's stop is `bytecode`'s. -/
theorem ext_call (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    (hstop : Stop env p Q τ f operands R0 m0) {k pc : Nat} (hk : k < 2) {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) {q0 q1 : Nat}
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : SE env top ret R0 m0 live τ operands q0 q1 k M g lv) (hc : rvIsa.callee p R tgt = some L.specExtend.idx)
    (h2 : R .x2 = spOf top) (h10 : R .x10 = cvOf top) {sbs : List Hole}
    (hsl : FormSliceAtH M (R .x11) ((ssOf R0 operands)[k]'(by simpa using hk)) sbs)
    (hsb : ∀ b ∈ sbs, b ∈ live ∨ b = ⟨q1, 40⟩)
    (h12 : (R .x12).toNat = (R .x11).toNat + 24 * ((ssOf R0 operands)[k]'(by simpa using hk)).length)
    (hsrc : (ssOf R0 operands)[k]'(by simpa using hk) = [] ∨ ((R .x11).toNat % 8 = 0 ∧ ∃ b,
      (b ∈ live ∨ b = ⟨q0, 24⟩) ∧ b.addr ≤ (R .x11).toNat ∧
      (R .x11).toNat + 24 * ((ssOf R0 operands)[k]'(by simpa using hk)).length ≤ b.stop))
    (hk' : ∀ r' M' g' lv', SE env top ret R0 m0 live τ operands q0 q1 (k + 1) M' g' lv' → AbiRegs (R .x2) R r' →
      At p i Q ret top rest (pc + 1) r' M') :
    At p i Q ret top rest pc R M := by
  have hk2 : k < (ssOf R0 operands).length := by simpa using hk
  obtain ⟨hcap, ⟨B, hB, hC⟩, hhead, hw0, hw8, hw16, ht0, hs24, hq0b, hq1b⟩ := hS
  have hA := hC.mem
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hstk := F.stkS
  have hal := F.al
  have hsl0 := hw.stackLimit_ge
  have hlt := F.len_lt
  have hlen : ((ssOf R0 operands).take k).flatten.length + ((ssOf R0 operands)[k]'hk2).length ≤
      operands.length + 1 := by
    have := Concat.len_pre hk2
    simpa [Nat.add_comm] using this
  have eV : (cvOf top).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have hcapN : memNat M (cvOf top).toNat = operands.length + 1 := Concat.memNat_of_getMem hcap (by omega)
  obtain ⟨ebs', rfl⟩ := Concat.forms_own hB
  generalize hown : oldBlocks (memNat M (cvOf top).toNat) (memNat M ((cvOf top).toNat + 8)) 24 = ow at hB hC
  have hnd : (ow ++ ebs' ++ [(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩] ++ live).Nodup :=
    hC.perm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hlvb : ∀ b ∈ lv, b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hA.1.2.2.1.block b hb
    have := hA.1.2.1
    omega
  have hmem : ∀ b, b ∈ ow ++ ebs' ++ [(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩] ++ live → b ∈ lv := fun b hb => hC.perm.mem_iff.2 hb
  have hownB : ∀ b ∈ ow, b ∈ lv := fun b hb => hmem b (by simp [hb])
  have hliveL : ∀ b ∈ live, b ∈ lv := fun b hb => hmem b (by simp [hb])
  have hnew : ∀ b ∈ ow ++ ebs', b ∉ live := fun b hb => (hC.new b (List.mem_append_left _ hb)).1
  have hlnown : ∀ b ∈ live, b ∉ ow := fun b hb ho => hnew b (List.mem_append_left _ ho) hb
  have hqnown : ∀ b, b = (⟨q1, 40⟩ : Hole) ∨ b = ⟨q0, 24⟩ → b ∉ ow := fun b hb ho => by
    have hd := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b
      (List.mem_append_left _ ho) b (by rcases hb with rfl | rfl <;> simp)
    exact hd rfl
  have hq1l : (⟨q1, 40⟩ : Hole) ∈ lv := hmem _ (by simp)
  have hq0l : (⟨q0, 24⟩ : Hole) ∈ lv := hmem _ (by simp)
  have u2 : updReg R .x1 rv .x2 = spOf top := (Concat.upd_ne (by decide)).trans h2
  have u10 : updReg R .x1 rv .x10 = cvOf top := (Concat.upd_ne (by decide)).trans h10
  have u11 : updReg R .x1 rv .x11 = R .x11 := Concat.upd_ne (by decide)
  have u12 : updReg R .x1 rv .x12 = R .x12 := Concat.upd_ne (by decide)
  have hsbs : ∀ b ∈ sbs, b ∈ lv ∧ b ∉ ow := fun b hb => by
    rcases hsb b hb with h | rfl
    · exact ⟨hliveL b h, hlnown b h⟩
    · exact ⟨hq1l, hqnown _ (.inl rfl)⟩
  refine ContractTH.call (F.hse ((ssOf R0 operands).take k).flatten ((ssOf R0 operands)[k]'hk2) ebs')
    (live := lv) (own := ow) (τ := τ + (64 + Concat.spentC (ssOf R0 operands) k)) F.hp hi hc
    (by rw [h2, eS]; omega) hC.static (by rw [h2, eS]; omega)
    ((hw.after hC.code).callee (by rw [h2, eS]; omega)) hA hownB hC.hi ?_ ?_ ?_
  · -- `SpecExtendPre`
    rw [SpecExtendPre, u2, u10, u11, u12]
    refine ⟨⟨by rw [eV]; omega, .inl ⟨by rw [eS, eV]; omega, by rw [eV]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩⟩,
      hown.symm, hB, fun b hb => ⟨hmem b (by simp [hb]), fun ho => ?_,
        .inr (by have := hlvb b (hmem b (by simp [hb])); rw [eV]; omega)⟩,
      h12, ?_, ?_, sbs, hsl, fun b hb => ⟨(hsbs b hb).1, (hsbs b hb).2,
        .inr (by have := hlvb b (hsbs b hb).1; rw [eV]; omega)⟩⟩
    · exact (List.nodup_append.1 (List.nodup_append.1 (List.nodup_append.1 hnd).1).1).2.2 b ho b hb rfl
    · rcases hsrc with h0 | ⟨h8, b, hb, h3, h4⟩
      · exact .inl (by rw [h0]; rfl)
      · have hbl : b ∈ lv ∧ b ∉ ow := by
          rcases hb with hb | rfl
          · exact ⟨hliveL b hb, hlnown b hb⟩
          · exact ⟨hq0l, hqnown _ (.inr rfl)⟩
        exact .inr ⟨h8, .inr ⟨b, hbl.1, hbl.2, h3, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · rcases hsrc with h0 | ⟨-, b, hb, -, h4⟩
      · exact .inl h0
      · have hbl : b ∈ lv := by rcases hb with hb | rfl; exacts [hliveL b hb, hq0l]
        have := hlvb b hbl
        exact .inr (.inr (by rw [eV, h12]; omega))
  · -- the callee's stop is `bytecode`'s
    intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    have hsp := Concat.spent_succ hk2
    have hle := Concat.spent_le (ssOf R0 operands) (k + 1)
    have hpf := pf_ge f operands R0
    rw [u10, hcapN]
    unfold Room at hroom ⊢
    unfold specExtendP reserveP
    split_ifs <;> omega
  · -- the state after the call
    intro r' m' g' live' hA' hrel ⟨bufs, bs', hB', hbs', hlive', hfresh, hcap'⟩ habi hfr' hst' hcode'
    rw [u10] at hB' hcap'
    rw [hcapN] at hcap'
    unfold specExtendCap at hcap'
    split_ifs at hcap' with hcc
    swap; · omega
    have hperm' : live'.Perm ((bs' ++ [⟨q1, 40⟩, ⟨q0, 24⟩]) ++ live) := by
      have h1 : (lv.diff ow).Perm (ebs' ++ [⟨q1, 40⟩, ⟨q0, 24⟩] ++ live) := by
        have := hC.perm.diff_right ow
        rwa [List.append_assoc, List.append_assoc, Concat.append_diff_self, ← List.append_assoc] at this
      refine hlive'.trans ((List.Perm.append_left bufs h1).trans ?_)
      simp only [← List.append_assoc]
      exact List.Perm.append_right _ (List.Perm.append_right _ hbs'.symm)
    have hmono : Concat.spentC (ssOf R0 operands) k ≤ Concat.spentC (ssOf R0 operands) (k + 1) := by
      rw [← Concat.spent_succ hk2]; omega
    have hB'l : ∀ b ∈ bs' ++ [⟨q1, 40⟩, ⟨q0, 24⟩], b ∉ live ∧
        b.stop ≤ τ + (64 + Concat.spentC (ssOf R0 operands) (k + 1)) := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 (hbs'.mem_iff.1 hb) with hb | hb
        · rcases hfresh b hb with hn | ho
          · refine ⟨fun hl => hn (hliveL b hl), ?_⟩
            have := hrel.2 b (hlive'.mem_iff.2 (List.mem_append_left _ hb)) hn
            have hs := Concat.spent_succ hk2
            rw [u10, hcapN] at this
            unfold specExtendP reserveP at this
            split_ifs at this; omega
          · have := hC.new b (List.mem_append_left _ (List.mem_append_left _ ho)); exact ⟨this.1, by omega⟩
        · have := hC.new b (List.mem_append_left _ (List.mem_append_right _ hb)); exact ⟨this.1, by omega⟩
      · have := hC.new b (List.mem_append_right _ hb); exact ⟨this.1, by omega⟩
    have hW : ∀ a, ¬ StepW env live top a → ¬ HeapW env lv ow FormOut (updReg R .x1 rv) M a := fun a ha hw' =>
      ha (by
        rcases hw' with ⟨h1, h3⟩ | ⟨h1, h3⟩ | h1 | ⟨h1, h3, hp⟩
        · rw [u2, eS] at h3; exact StepW.stack h1 (by omega)
        · rw [u10, eV] at h1 h3
          exact StepW.stack (by omega) (by simp only [GenF.Layouts.Form.byteSize] at h3; omega)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp ⟨b, hliveL b hb, hlnown b hb, hm⟩⟩)))
    have hkeep : ∀ a : Word, top.toNat - 208 ≤ a.toNat → a.toNat < top.toNat →
        ¬ (top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 152) → m'.getMem a = M.getMem a :=
      fun a h1 h3 h4 => HeapW.keeps hfr' (by rw [u2, eS]; omega)
        (by unfold FormOut; rw [u10, eV]; simp only [GenF.Layouts.Form.byteSize]; omega) (by omega) (by omega)
    have hkb : ∀ b, b = (⟨q1, 40⟩ : Hole) ∨ b = ⟨q0, 24⟩ → ∀ y : Word, b.Mem y.toNat → m'.getMem y = M.getMem y :=
      fun b hb y hy => hfr' y (Memory.notW_blk hw hA (by rcases hb with rfl | rfl; exacts [hq1l, hq0l])
        (hqnown b hb) hy (by
          unfold FormOut; rw [u10, eV]
          have := hlvb b (by rcases hb with rfl | rfl; exacts [hq1l, hq0l])
          simp only [Hole.Mem, Hole.stop] at hy this; simp only [GenF.Layouts.Form.byteSize]; omega))
    have e184 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
    have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; omega
    have hP1 : (BitVec.ofNat 64 q1).toNat = q1 := by rw [BitVec.toNat_ofNat]; omega
    have k0 : ∀ j, j < 24 → m'.getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) =
        M.getMem (BitVec.ofNat 64 q0 + BitVec.ofNat 64 j) := fun j hj =>
      hkb _ (.inr rfl) _ (by
        simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega), hP0]; omega)
    refine hk' r' m' g' live'
      { cap := Concat.getMem_of_memNat hcap',
        vec := ⟨bs', by rw [flatten_take_succ hk2]; exact hB', ?_⟩,
        head := ?_,
        w0 := by rw [hkb _ (.inr rfl) _ (by simp only [Hole.Mem, Hole.stop, hP0]; omega), hw0],
        w8 := by rw [← hw8, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, k0 8 (by omega)],
        w16 := by rw [← hw16, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, k0 16 (by omega)],
        t0 := by rw [hkb _ (.inl rfl) _ (by simp only [Hole.Mem, Hole.stop, hP1]; omega), ht0],
        s24 := by rw [hkeep _ (by rw [e184]; omega) (by rw [e184]; omega) (by rw [e184]; omega), hs24],
        q0b := hq0b, q1b := hq1b }
      (Concat.abiRegs_upd habi)
    · refine { mem := hA', perm := hperm', new := hB'l, hi := ?_,
               frame := fun a ha => (hfr' a (hW a ha)).trans (hC.frame a ha),
               saved := saved_keep (by omega) hC.saved fun a h1 h3 => hkeep a (by omega) h3 (by omega),
               static := hst', code := hcode'.trans hC.code }
      obtain ⟨h0, hA0, -, hτ0⟩ := F.hheap
      exact Concat.hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA'
        (fun b hb hbl => (hB'l b (by
          rcases List.mem_append.1 (hperm'.mem_iff.1 hb) with h | h
          · exact h
          · exact absurd h hbl)).2)
        fun b _ hbl => (F.live_bound hbl).2.2.1
    · refine Concat.formEl_keep M m' _ _ _ hhead (by rw [hP0]; omega) (fun y h1 h3 => ?_) fun y ⟨b, hb, hm⟩ => ?_
      · exact hkb _ (.inr rfl) y (by simp only [Hole.Mem, Hole.stop]; rw [hP0] at h1 h3; omega)
      · rw [List.mem_singleton] at hb; subst hb; exact hkb _ (.inl rfl) y hm

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.ext_call' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.ext_call
