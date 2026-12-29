module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Extend.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend

/-!
# `spec_extend`: the loop

From `head` before form `i` (`head_step`): an empty form (length `0`) gets the empty clone in its slot (root and
length `0`, `empty_slot`), then on to form `i + 1` or `done`; a nonempty form with a root `0` goes to `uw`, whose
`unwrap_failed` is a stop (`uw_step`); otherwise `clone_subtree`, back at `cl`. From `cl` (`cl_step`): the clone's
words copied from the frame to the slot (`slot_copy`, `cl_leaf`), then on to form `i + 1` or `done`. The loop ends
at `done` or a stop, by induction on the forms left (`loop`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Verifier.LayoutFormSpecExtend

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st1 : MachineState}
  {Sy : SState}

/-- An empty form's clone adds no block. -/
theorem heap_none {b' : Buf} {ts' : List (Option Node)} {d : MachineData} (hH : Heap rt σ0 b l fs m0 b' ts' d) :
    Heap rt σ0 b l fs m0 b' (ts' ++ [none]) d := by
  have e : (ts' ++ [none]).flatMap formBlocks = ts'.flatMap formBlocks := by simp [formBlocks]
  unfold Heap
  rw [e]
  exact hH

/-- **The slot's bytes are the heap's**: in the buffer, each `σX`'s or unmapped at the entry. -/
theorem slot_hp {b' : Buf} {ts' : List (Option Node)} {d : MachineData} {i : Nat}
    (hH : Heap rt σ0 b l fs m0 b' ts' d) (hroom : l + fs.length ≤ b'.cap) (hi : i < fs.length)
    (e35 : g 35 = b'.ptr + BitVec.ofNat 64 (24 * (l + (fs.take i).length))) (hti : (fs.take i).length = i) :
    ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j) := fun j hj => by
  obtain ⟨σ, -, -, -, -, -, -, hnb, -, -⟩ := hH
  rw [e35, addr_add]
  exact (buf_byte hnb (o := 24 * (l + (fs.take i).length) + j) (by rw [hti]; omega)).1

/-- **An empty form's clone**: after a leaf from `head` that writes the frame's bytes 24 to 48 and the slot, root
and length `0` in the slot, form `i`'s length `0`: the first `i + 1` clones. -/
theorem empty_slot (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {i : Nat}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 i) g st
        (rtRel (σX σ0 b).own))
    (hm : Match (head.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(0, 24, 48), (3, 0, 24)] = true)
    (hw0 : wrote Sy 3 0 (.lit 0) = true) (hw16 : wrote Sy 3 16 (.lit 0) = true)
    (hl0 : (head.envAt k g st.data).load 2 16 8 = BitVec.ofNat 64 0) :
    ∃ b' ts', g 32 = off b'.ptr (24 * l) ∧ Heap rt σ0 b l fs m0 b' ts' st1.data ∧
      FormSliceAt st1.data.dmem (off b'.ptr (24 * l)) (fs.take (i + 1)) ts' ∧ TreeHts m0 ts' ∧
      ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j) := by
  obtain ⟨-, hi, h31, -, -, b', ts', h32, hH, hsl, hth⟩ := hA.p
  obtain ⟨-, -, -, hroom, -⟩ := id hH
  have hti : (fs.take i).length = i := by simp only [List.length_take]; omega
  have e35 : g 35 = b'.ptr + BitVec.ofNat 64 (24 * (l + (fs.take i).length)) := by
    rw [(loop_bases hA).2, h32, h31, hti, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have e35' : g 35 = off (off b'.ptr (24 * l)) (24 * (fs.take i).length) := by
    rw [(loop_bases hA).2, h32, h31, hti]
  have hfr0 : (head.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    show some (g 17, 104) = _
    rw [base17 hA]
  obtain ⟨hH1, hsl1, -⟩ := heap_leaf h hC hA hm hw (by decide) hfr0 (fun bb n hb => by
      have hb' : some (g 35, 24) = some (bb, n) := hb
      cases hb'
      exact ⟨e35, rfl, by rw [hti]; omega⟩) hH hsl (fun _ hx => hx) (by rw [hti]; omega)
  -- form `i` has no term
  have hterms : fs[i].terms = [] := by
    have e := (src_len h hC hA hi h31).symm.trans hl0
    have e' := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (terms_lt h hi)] at e'
    exact List.length_eq_zero_iff.mp e'
  have u0 : UsizeAt st1.data.dmem (g 35 + BitVec.ofNat 64 0) 0 :=
    usize_leaf (v := .lit 0) hm (r := 3) rfl (by omega) (wrote_spec hw0)
  have u16 : UsizeAt st1.data.dmem (g 35 + BitVec.ofNat 64 16) 0 :=
    usize_leaf (v := .lit 0) hm (r := 3) rfl (by omega) (wrote_spec hw16)
  rw [BitVec.add_zero] at u0
  have hf : FormAt st1.data.dmem (off (off b'.ptr (24 * l)) (24 * (fs.take i).length)) fs[i] none := by
    rw [← e35']
    exact ⟨u0, u16, hterms⟩
  refine ⟨b', ts' ++ [none], h32, heap_none hH1, ?_, hth.snoc_none, slot_hp hH1 hroom hi e35 hti⟩
  rw [take_succ hi]
  exact Counted.formSlice_append hsl1 (slice_one hf)

/-- **The clone's words copied**: a leaf from `cl` that writes the clone's three words (on the frame at offset
24) to the slot. -/
theorem slot_copy {Ou : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 96 Ou Hh cl P g st (rtRel (σX σ0 b).own)) (hm : Match (cl.envAt k g st.data) Sy st1.data)
    (h36 : wrote Sy 3 0 (.var 36) = true) (h37 : wrote Sy 3 8 (.var 37) = true)
    (h38 : wrote Sy 3 16 (.var 38) = true) (h17 : g 17 = rspOf m0 - BitVec.ofNat 64 96) :
    Same st.data.dmem st1.data.dmem (fr m0 24) (g 35) 24 := by
  have key : ∀ o v, (⟨0, 24 + o, 8, .var v⟩ : Write) ∈ cl.words → o + 8 ≤ 24 →
      (∀ t < 8, findWrite 3 (o + t) Sy.mem = some (.var v, t)) → ∀ t < 8,
        st1.data.dmem.get? (g 35 + BitVec.ofNat 64 (o + t)) = st.data.dmem.get? (fr m0 24 + BitVec.ofNat 64 (o + t)) :=
    fun o v hw ho hwr t ht => by
      have e1 := bytes_at hm (r := 3) (b := g 35) (n := 24) rfl (off := o) (w := 8) ho hwr t ht
      rw [addr_add] at e1
      have e2 := hA.m.known _ hw t ht
      rw [Env.base_eq (b := g 17) (n := 104) rfl] at e2
      rw [e1, show fr m0 24 + BitVec.ofNat 64 (o + t) = g 17 + BitVec.ofNat 64 (24 + o + t) by
        rw [fr, addr_add, h17, Nat.add_assoc]]
      exact e2.symm
  intro j hj
  rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with hj0 | ⟨hj1, hj1'⟩ | hj2
  · have := key 0 36 (by simp [cl, loopCut]) (by omega) (wrote_spec h36) j hj0
    rwa [Nat.zero_add] at this
  · have := key 8 37 (by simp [cl, loopCut]) (by omega) (wrote_spec h37) (j - 8) (by omega)
    rwa [show 8 + (j - 8) = j by omega] at this
  · have := key 16 38 (by simp [cl, loopCut]) (by omega) (wrote_spec h38) (j - 16) (by omega)
    rwa [show 16 + (j - 16) = j by omega] at this

/-- **Form `i`'s clone in its slot**: after a leaf from `cl` that copies the clone's words from the frame to the
slot, the first `i + 1` clones. -/
theorem cl_leaf (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {i : Nat}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) cl (ClP rt σ0 b l fs m0 i) g st
        (rtRel (σX σ0 b).own))
    (hm : Match (cl.envAt k g st.data) Sy st1.data) (hw : writesWithin Sy [(3, 0, 24)] = true)
    (h36 : wrote Sy 3 0 (.var 36) = true) (h37 : wrote Sy 3 8 (.var 37) = true)
    (h38 : wrote Sy 3 16 (.var 38) = true) :
    ∃ b' ts', g 32 = off b'.ptr (24 * l) ∧ Heap rt σ0 b l fs m0 b' ts' st1.data ∧
      FormSliceAt st1.data.dmem (off b'.ptr (24 * l)) (fs.take (i + 1)) ts' ∧ TreeHts m0 ts' ∧
      ∀ j < 24, Hp (σX σ0 b) m0 g (g 35 + BitVec.ofNat 64 j) := by
  obtain ⟨-, hi, h31, -, -, b', ts', t', h32, hH, hsl, hfr, hth⟩ := hA.p
  obtain ⟨-, -, -, hroom, -⟩ := id hH
  have hti : (fs.take i).length = i := by simp only [List.length_take]; omega
  have e35 : g 35 = b'.ptr + BitVec.ofNat 64 (24 * (l + (fs.take i).length)) := by
    rw [(loop_bases hA).2, h32, h31, hti, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  have e35' : g 35 = off (off b'.ptr (24 * l)) (24 * (fs.take i).length) := by
    rw [(loop_bases hA).2, h32, h31, hti]
  have hfr0 : (cl.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    show some (g 17, 104) = _
    rw [base17 hA]
  obtain ⟨hH1, hsl1, hag⟩ := heap_leaf h hC hA hm hw (by decide) hfr0 (fun bb n hb => by
      have hb' : some (g 35, 24) = some (bb, n) := hb
      cases hb'
      exact ⟨e35, rfl, by rw [hti]; omega⟩) hH hsl
    (fun x hx => by rw [List.flatMap_append]; exact List.mem_append_left _ hx) (by rw [hti]; omega)
  -- the clone on the frame before the leaf, then in the slot
  rw [List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero] at hfr
  have hf0 : FormAt st.data.dmem (fr m0 24) fs[i] t' := by
    have := hfr.2 0 (by simp) (by simp)
    simpa [off] using this
  have hf1 : FormAt st1.data.dmem (g 35) fs[i] t' :=
    hf0.move (slot_copy hA hm h36 h37 h38 (base17 hA)) (hag.mono fun y hy => by
      rw [List.flatMap_append]
      exact List.mem_append_right _ (by simpa using hy))
  refine ⟨b', ts' ++ [t'], h32, hH1, ?_, hth, slot_hp hH1 hroom hi e35 hti⟩
  rw [take_succ hi]
  exact Counted.formSlice_append hsl1 (slice_one (by rw [← e35']; exact hf1))

sym_walk wUw := run code (jumpTable code) cuts uw.i uw.S

/-- **At `uw`**: `unwrap_failed`, a stop. -/
theorem uw_step {Ou : BitVec 64 → Prop} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hp : Placed code k)
        (hA : At2 k m0 96 Ou Hh uw P g st (rtRel (σX σ0 b).own)) :
    Eventually (step1 Host.exe) AtStop st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wUw ⟨rfl, trivial⟩ ?_
  exact ⟨fun st1 ⟨_, _, hpc⟩ => .done _ (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩), trivial⟩

sym_walk wHead := run code (jumpTable code) cuts head.i head.S

/-- **From `head` before form `i`**: an empty form's clone, on to form `i + 1` or `done`; a nonempty form's
`clone_subtree`, back at `cl`; or a stop. -/
theorem head_step (hp : Placed code k) (hcl : Clone.CloneSubtreeSpec rt Sr) (hS : specExtendStack Sr H ≤ S)
    (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) {i : Nat}
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 i) g st
        (rtRel (σX σ0 b).own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      (i + 1 < fs.length ∧
        ∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 (i + 1)) g' st'
            (rtRel (σX σ0 b).own)) ∨
      (∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g' st'
          (rtRel (σX σ0 b).own)) ∨
      ∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) cl (ClP rt σ0 b l fs m0 i) g' st'
          (rtRel (σX σ0 b).own)) st := by
  obtain ⟨hdf, hi, h31, h33, h34, -⟩ := hA.p
  have hn : fs.length < 2 ^ 64 := by have := len_lt h; omega
  have hlen := src_len h hC hA hi h31
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHead ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_,
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- an empty form, the last: `done`
    have hlast : i + 1 = fs.length := (last_iff hi hn h34 hc.1).mp rfl
    obtain ⟨b', ts', -, hH', hsl', hth', h3⟩ := empty_slot h hC hA hm
      (edgeOk2_within (σ := σlast) (A := head) (B := done) (p := 2) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ((eq_test _ 0 hc.2.1).mp rfl)
    exact .done _ (.inr (.inr (.inl
        ⟨_, next_done (h3 := h3) (lim := [(0, 24, 48), (3, 0, 24)]) hA hm hpc (by decide +kernel)
            (by decide +kernel) hlast h33 hH'
      hsl' hth' ((df_leaf hm).trans hdf)⟩)))
  · -- an empty form, not the last: `head`
    have hi1 : i + 1 < fs.length := by
      have := (last_iff hi hn h34 hc.1).not.mp Bool.false_ne_true
      omega
    obtain ⟨b', ts', h32, hH', hsl', hth', h3⟩ := empty_slot h hC hA hm
      (edgeOk2_within (σ := σstep) (A := head) (B := head) (p := 2) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) ((eq_test _ 0 hc.2.1).mp rfl)
    exact .done _ (.inr (.inl ⟨hi1, _, next_head (h3 := h3) (lim := [(0, 24, 48), (3, 0, 24)]) h hC hA hm hpc
        (by decide +kernel) (by decide +kernel) hi1 h31 h33
      h34 h32 hH' hsl' hth' ((df_leaf hm).trans hdf)⟩))
  · -- a nonempty form with a root `0`: `uw`, a stop
    exact Eventually.mono (uw_step hp (hA.next (B := uw) (σ := []) (p := 4) (lim := []) (P' := fun _ _ => True) hm hpc
      (by decide +kernel) (fresh2_none (by decide)) (loop_aliases (loop_bases hA).1 (loop_bases hA).2)
      (fun q hq => by cases hq)
      (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) ha)) .inr)
      trivial)) fun _ h => .inl h
  · -- a nonempty form: `clone_subtree`
    exact Eventually.mono (clone_call hcl hS h hC hA hm hpc (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl
      fun hi' he => absurd ((eq_test _ 0 hc.2.1).mpr (hlen.trans (by rw [he]; rfl))) Bool.false_ne_true)
      fun _ h => h.elim (fun h => .inr (.inr (.inr h))) .inl

sym_walk wCl := run code (jumpTable code) cuts cl.i cl.S

/-- **From `cl` after form `i`'s clone**: the clone in its slot, on to form `i + 1` or `done`. -/
theorem cl_step (hp : Placed code k) (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    {i : Nat} (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) cl (ClP rt σ0 b l fs m0 i) g st
        (rtRel (σX σ0 b).own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (i + 1 < fs.length ∧
        ∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 (i + 1)) g' st'
            (rtRel (σX σ0 b).own)) ∨
      ∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g' st'
          (rtRel (σX σ0 b).own)) st := by
  obtain ⟨hdf, hi, h31, h33, h34, -⟩ := hA.p
  have hn : fs.length < 2 ^ 64 := by have := len_lt h; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCl ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last form: `done`
    have hlast : i + 1 = fs.length := (last_iff hi hn h34 hc.1).mp rfl
    obtain ⟨b', ts', -, hH', hsl', hth', h3⟩ := cl_leaf h hC hA hm
      (edgeOk2_within (σ := σlast) (A := cl) (B := done) (p := 2) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨_, next_done (h3 := h3) (lim := [(3, 0, 24)]) hA hm hpc (by decide +kernel)
        (by decide +kernel) hlast h33 hH' hsl' hth'
      ((df_leaf hm).trans hdf)⟩)
  · -- on to form `i + 1`
    have hi1 : i + 1 < fs.length := by
      have := (last_iff hi hn h34 hc.1).not.mp Bool.false_ne_true
      omega
    obtain ⟨b', ts', h32, hH', hsl', hth', h3⟩ := cl_leaf h hC hA hm
      (edgeOk2_within (σ := σstep) (A := cl) (B := head) (p := 2) (by decide +kernel)) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact .done _ (.inl ⟨hi1, _, next_head (h3 := h3) (lim := [(3, 0, 24)]) h hC hA hm hpc (by decide +kernel)
        (by decide +kernel) hi1 h31 h33 h34 h32
      hH' hsl' hth' ((df_leaf hm).trans hdf)⟩)

/-- **The loop**: from `head` before form `i`, `done` or a stop, by induction on the forms left. -/
theorem loop (hp : Placed code k) (hcl : Clone.CloneSubtreeSpec rt Sr) (hS : specExtendStack Sr H ≤ S)
    (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) :
    ∀ j i g st, fs.length - i = j →
      At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 i) g st
          (rtRel (σX σ0 b).own) →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
        ∃ g', At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g' st'
            (rtRel (σX σ0 b).own)) st := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i g st hj hA
    have hi := hA.p.2.1
    refine Eventually.bind (head_step hp hcl hS h hC hA) fun st1 h1 => ?_
    rcases h1 with h1 | ⟨-, g1, hA1⟩ | hd | ⟨g1, hA1⟩
    · exact .done _ (.inl h1)
    · exact ih _ (by omega) (i + 1) g1 st1 rfl hA1
    · exact .done _ (.inr hd)
    · refine Eventually.bind (cl_step hp h hC hA1) fun st2 h2 => ?_
      rcases h2 with ⟨-, g2, hA2⟩ | hd
      · exact ih _ (by omega) (i + 1) g2 st2 rfl hA2
      · exact .done _ (.inr hd)

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
