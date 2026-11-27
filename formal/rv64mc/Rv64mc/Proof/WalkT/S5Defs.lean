/-
  Rv64mc.Proof.WalkT.S5Defs

  What the part `S5` of `walk` (template labels 285 to 524) needs besides its runs. `I285` gives the column claims'
  buffer only as `ClaimsV` (`Live`), not apart from the `Layout`'s, the bus forms' and the openings' heap objects,
  while `S5` pushes claims into that buffer's spare capacity; so `S5` is proved from `I285s`, `I285` with the
  separation `H5`: the buffer allocated in `walk`, and the `Layout` (`LayS`), `W3` and the openings kept by every
  memory agreeing below `NEXT` outside the buffer, at and above `top`, and on the frame words `LayS` and `W3` read
  (`Rl`). Along the part the state keeps `Rl` to the first state (`Ms`), `BaseM`, and the column claims `ClaimsV`
  in the first buffer or one allocated since (`St5`); a store into the claims' buffer (`St5.heap`), into the frame
  (`St5.frame`) and a call (`St5.call`) keep it.

  ## Main definitions

  * `W5`, `Rl`, `H5`, `I285s`, `S5s`, `St5`

  ## Main results

  * `Rl.trans`, `H5.get`, `base_heap`, `St5.heap`, `St5.frame`, `St5.call`
-/

import Rv64mc.Proof.WalkT.S4Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_keep vecT_buf)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The frame words `LayS` and `W3` read: `sp + 0x50` to `sp + 0x70`, `sp + 0x78` to `sp + 0x88`, the `Layout`. -/
def W5 (top b : Word) : Prop :=
  (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1152) ∨
    (top.toNat - 1144 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
    (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560)

/-- **`X` agrees with `Ms`** below `NEXT Ms` outside `[lo, hi)`, at and above `top`, on the words `W5`, `NEXT` no
    lower. -/
def Rl (env : Env) (top : Word) (Ms X : MachineState) (lo hi : Nat) : Prop :=
  (env.next Ms).toNat ≤ (env.next X).toNat ∧
    (∀ b : Word, b.toNat < (env.next Ms).toNat → (b.toNat < lo ∨ hi ≤ b.toNat) → X.getMem b = Ms.getMem b) ∧
    (∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = Ms.getMem b) ∧ (∀ b : Word, W5 top b → X.getMem b = Ms.getMem b)

/-- **The separation `S5` needs** of the column claims' buffer (capacity `c`, pointer `q`) at `M`: allocated in
    `walk` (at or above the entry's `NEXT`), and the `Layout`, `W3` and the proof's openings kept by every memory
    `Rl` to `M` outside the buffer. -/
def H5 (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (c q : Word) : Prop :=
  (c.toNat = 0 ∨ (env.next m).toNat ≤ q.toNat) ∧
    ∀ X, Rl env top M X q.toNat (q.toNat + 48 * c.toNat) →
      LayS env top regs X ∧ W3 env top X ∧ OpeningsT env X (regs .x13)

/-- **`I285` with the separation `H5`** of the column claims' buffer (capacity `s7`, pointer `sp + 0x90`). -/
def I285s : Inv := fun env ret top regs m R M =>
  I285 env ret top regs m R M ∧ H5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64))

/-- **`S5` from `I285s`**: the column claims' loop, the public input's two claims, to `I524` or `X192`. -/
def S5s (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 570 I285s [(1048, I524), (384, X192)]

theorem Rl.refl (h : (env.next M).toNat ≤ (env.next M).toNat := Nat.le_refl _) {lo hi : Nat} :
    Rl env top M M lo hi :=
  ⟨h, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **`Rl` along a step** agreeing with the earlier state on what `Rl` reads. -/
theorem Rl.step {Ms : MachineState} {lo hi : Nat} (h : Rl env top Ms M lo hi)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, (b.toNat < (env.next Ms).toNat ∧ (b.toNat < lo ∨ hi ≤ b.toNat)) ∨ top.toNat ≤ b.toNat ∨
      W5 top b → X.getMem b = M.getMem b) : Rl env top Ms X lo hi := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, fun b b1 b2 => (hk b (.inl ⟨b1, b2⟩)).trans (h2 b b1 b2),
    fun b hb => (hk b (.inr (.inl hb))).trans (h3 b hb), fun b hb => (hk b (.inr (.inr hb))).trans (h4 b hb)⟩

/-- **What `H5` gives** at a state `Rl` to its first. -/
theorem H5.get {Ms : MachineState} {c q : Word} (h : H5 env top regs m Ms c q)
    (hr : Rl env top Ms X q.toNat (q.toNat + 48 * c.toNat)) :
    LayS env top regs X ∧ W3 env top X ∧ OpeningsT env X (regs .x13) :=
  h.2 X hr

/-- **`BaseM` across a store into the heap** at or above the entry's `NEXT`, below `NEXT`. -/
theorem base_heap {a v : Word} (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hl := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  obtain ⟨hM, hT, hOw, h328⟩ := hB
  obtain ⟨hM', hn⟩ := hM.fresh (a := a) (v := v) slots (by omega) hlo hhi
  have ne : ∀ b : Word, (b.toNat < (env.next m).toNat ∨ top.toNat - 1264 ≤ b.toNat) →
      (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have tw : ∀ k, k ≤ 352 →
      (M.setMem a v).getMem (tr top + BitVec.ofNat 64 k) = M.getMem (tr top + BitVec.ofNat 64 k) :=
    fun k hk' => ne _ (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  have k328 : (M.setMem a v).getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := tw 328 (by omega)
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have pw : ∀ k, k < 48 → (M.setMem a v).getMem (regs .x13 + BitVec.ofNat 64 k) =
      M.getMem (regs .x13 + BitVec.ofNat 64 k) := fun k hk' => by
    have e : (regs .x13 + BitVec.ofNat 64 k).toNat = (regs .x13).toNat + k := toNat_add_ofNat (by omega)
    exact ne _ (by rcases hP1 with h | h <;> [left; right] <;> omega)
  have t0 : (M.setMem a v).getMem (tr top) = M.getMem (tr top) := by simpa using tw 0 (by omega)
  refine ⟨⟨hM', hT.of_get t0 (tw 320 (by omega)) k328 ?_ ?_, hOw.of_next (by rw [hn]) k328, k328.trans h328⟩, hn⟩
  · rw [h328]; exact pw 8 (by omega)
  · rw [h328]; exact pw 16 (by omega)

/-- **The state along `S5`**: `BaseM`, `Rl` to the first state `Ms` outside its claims' buffer `[q0, q0 + 48 c0)`,
    the column claims (capacity `c`, pointer `q`, length `l`) `ClaimsV`, their buffer the first one or allocated
    since `Ms`, at or above the entry's `NEXT`. -/
structure St5 (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 : Word)
    (M : MachineState) (c q l : Word) : Prop where
  base : BaseM env ret top regs m M
  rel : Rl env top Ms M q0.toNat (q0.toNat + 48 * c0.toNat)
  cl : ClaimsV env M c q l
  buf : c.toNat = 0 ∨ (q = q0 ∧ c = c0) ∨ (env.next Ms).toNat ≤ q.toNat
  ent : c.toNat = 0 ∨ (env.next m).toNat ≤ q.toNat

/-- The claims' buffer as numbers: an element's offset `48 j + o` inside it does not wrap, lies at or above
    `0x10000000` and below `NEXT`, 8-byte aligned. -/
theorem St5.win {Ms : MachineState} {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l) {j o : Nat}
    (hj : j < c.toNat) (ho : o + 8 ≤ 48) :
    (q + BitVec.ofNat 64 (48 * j + o)).toNat = q.toNat + 48 * j + o ∧ 0x10000000 ≤ q.toNat ∧
      q.toNat + 48 * c.toNat ≤ (env.next M).toNat ∧ q.toNat % 8 = 0 := by
  have hnl : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  rcases h.cl.1 with h0 | ⟨h1, h2, h3⟩
  · omega
  unfold Env.Live at h2
  have : 48 * j + o + 8 ≤ 48 * c.toNat := by omega
  have e : (q + BitVec.ofNat 64 (48 * j + o)).toNat = q.toNat + (48 * j + o) :=
    toNat_add_ofNat (by rw [Nat.mul_comm] at h2; omega)
  exact ⟨by rw [e]; omega, h1, by rw [Nat.mul_comm]; exact h2, h3⟩

/-- **`St5` across a store into the claims' buffer**, at element `j` (not below the length) and offset `o`. -/
theorem St5.heap {Ms : MachineState} {c0 q0 c q l v : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) {j o : Nat} (hj : j < c.toNat)
    (hl : l.toNat ≤ j) (ho : o + 8 ≤ 48) :
    St5 env ret top regs m Ms c0 q0 (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v) c q l := by
  obtain ⟨ea, h1, h2, h3⟩ := h.win hj ho
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  have htl := top.isLt
  have hent : (env.next m).toNat ≤ q.toNat := h.ent.resolve_left (by omega)
  obtain ⟨hB', hn⟩ := base_heap (a := q + BitVec.ofNat 64 (48 * j + o)) (v := v) h.base hC hlim
    (by rw [ea]; omega) (by rw [ea]; omega)
  have ne : ∀ b : Word, (b.toNat + 8 ≤ q.toNat + 48 * j + o ∨ q.toNat + 48 * j + o + 8 ≤ b.toNat ∨
      b.toNat ≠ q.toNat + 48 * j + o) → (M.setMem (q + BitVec.ofNat 64 (48 * j + o)) v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea]; omega))
  have hMs := h.rel.1
  refine ⟨hB', h.rel.step (by rw [hn]) fun b hb => ne b (.inr (.inr ?_)), ?_, h.buf, h.ent⟩
  · unfold W5 at hb
    rcases h.buf with h0 | ⟨rfl, rfl⟩ | h0
    · omega
    · omega
    · omega
  · obtain ⟨cb, cl, cc, ce⟩ := h.cl
    refine ⟨cb.mono (by rw [hn]), cl, cc, fun i hi => vecT_keep (ce i hi) (by rw [hn]) fun b b1 b2 => ne b ?_⟩
    have e : (q + BitVec.ofNat 64 (48 * i)).toNat = q.toNat + 48 * i := toNat_add_ofNat (by omega)
    rw [e] at b1 b2
    omega

/-- **`St5` across a store into the frame** below the saved slots, apart from the transcript and the words `W5`. -/
theorem St5.frame {Ms : MachineState} {c0 q0 c q l a v : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hlo : top.toNat - 1264 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat)
    (htr : a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat) (hw : ¬ W5 top a) :
    St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  obtain ⟨hB', -, hn⟩ := base_st_b h.base (hH.get h.rel).2.2 hC hlim hlo hhi htr
  have ne : ∀ b : Word, b ≠ a → (M.setMem a v).getMem b = M.getMem b := fun b hb => MachineState.getMem_setMem_ne hb
  have hMs := h.rel.1
  refine ⟨hB', h.rel.step (by rw [hn]) fun b hb => ne b fun e => ?_, claimsV_keep_b h.cl (by rw [hn])
    fun b hb => ne b fun e => by rw [e] at hb; omega, h.buf, h.ent⟩
  rw [e] at hb
  rcases hb with ⟨hb, -⟩ | hb | hb
  · omega
  · omega
  · exact hw hb

/-- **`St5` across a call** from `walk`'s stack pointer writing at most `out'`, words of the frame below the saved
    slots apart from `W5`, after which the transcript is `TranscriptAtT` with its proof's address kept. -/
theorem St5.call {Ms : MachineState} {c0 q0 c q l : Word} {out' : Word → Prop}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code)
    (hs : env.Static X) (hout : ∀ a, out' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (tr top)) (hP : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64))
    (hw : ∀ b, W5 top b → ¬ out' b) :
    St5 env ret top regs m Ms c0 q0 X c q l ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  obtain ⟨hB', -, rd, hbel⟩ := base_call_b h.base (hH.get h.rel).2.2 hC hlim hf hc hs hout hk hT hP
  have hMs := h.rel.1
  refine ⟨⟨hB', h.rel.step hf.1 fun b hb => ?_, claimsV_keep_b h.cl hf.1 hbel, ?_, h.ent⟩, rd, hbel⟩
  · rcases hb with ⟨hb, -⟩ | hb | hb
    · exact hbel _ (by omega)
    · exact rd b (by omega) fun ho => by have := hout b ho; omega
    · exact rd b (by unfold W5 at hb; omega) (hw b hb)
  · rcases h.buf with h0 | h0 | h0
    · exact .inl h0
    · exact .inr (.inl h0)
    · exact .inr (.inr (by omega))

end Rv64mc.Proof.WalkT
