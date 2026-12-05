/-
  Rv64mcFaithful.ProofF.Main.P3Leaf

  **A path's leaf copied** (labels 228 to 235), from `M3L`: the loop copies the leaf's word `w` from the input into
  its buffer, back to 228 with `w + 1` words copied, or with the leaf copied on to the siblings' count (`X236`). The
  loop reads nothing from the decoder, so its totality is an induction on the words left to copy at one measure.

  ## Main results

  * `store228`: the copy's store into the leaf's buffer, what it keeps
  * `next228`, `fin228`: back to `M3L`, or on to `X236`
  * `seg228`: `K228b` from the heads below its measure, `K400` and `SibsFits`
-/

import Rv64mcFaithful.ProofF.Main.P3Path

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## The store -/

/-- **The copy's store at 230**, at `t4 + 8 w` inside the leaf's block: its address, the paths' cuts' common part and
the heap kept, the frame's slots kept, no input word at it. -/
theorem store228 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx l w : Nat} {r : Reg → Word} {M : MachineState}
    (hC : M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w) {A v : Word}
    (hA : A = r .x29 + BitVec.ofNat 64 (8 * w)) :
    A.toNat = (r .x29).toNat + 8 * w ∧ V.env.alloc.bottom ≤ A.toNat ∧ A.toNat + 8 ≤ V.env.alloc.top ∧
      A.toNat % 8 = 0 ∧
      (∀ regs : Reg → Word, regs .x2 = r .x2 → regs .x20 = r .x20 → regs .x8 = r .x8 → regs .x21 = r .x21 →
        regs .x24 = r .x24 → Pq V.env V.words V.R0 V.m0 regs (M.setMem A v) h b bbs bst bop bpa nph npa q) ∧
      HeapM V.env lv (M.setMem A v) (bbs ++ bst ++ bop ++ bpa ++ bl) (pathsSpent h nph npa q + vecBytes l 8) ∧
      (∀ o, o < 0x1a0 → (M.setMem A v).getMem (sl V.R0 o) = M.getMem (sl V.R0 o)) ∧
      ∀ i, i < V.words.length → inputBase + BitVec.ofNat 64 (8 * i) ≠ A := by
  obtain ⟨hP, -, ⟨hw, hbuf, -⟩, -, -, hheap⟩ := hC
  have hfr := hP.hd.fr
  have hwf := hO.win
  unfold WinFacts at hwf
  have hfrn := hO.frn
  have hi := hO.img
  unfold ImgFacts at hi
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  obtain ⟨-, blk, rfl, hba, hbs⟩ := hbuf.resolve_left (fun h' => by omega)
  have hown : blk ∈ bbs ++ bst ++ bop ++ bpa ++ [blk] := by simp
  have hbH := hheap.heap _ hown
  unfold InHeapB at hbH
  have hsz := le_alignSize (8 * l)
  have eA : A.toNat = (r .x29).toNat + 8 * w := by rw [hA, toNat_add_ofNat (by omega)]
  have hMem : blk.Mem A.toNat := by unfold Hole.Mem Hole.stop; omega
  have hf : FrameW (fun a => a = A) M (M.setMem A v) := fun _ ha => MachineState.getMem_setMem_ne ha
  have hnO : ∀ x ∈ bbs ++ bst ++ bop ++ bpa, ¬ x.Mem A.toNat := fun x hx =>
    Rv64mc.ProofF.Main.HeapM.notMem hheap (List.mem_append_left _ hx) hown
      (ne_own hheap.nodup hx (List.mem_singleton_self _)) hMem
  have hsp : V.env.alloc.top < V.sp.toNat := by omega
  refine ⟨eA, by omega, by omega, by omega, fun regs h2' h20' h8' h21' h24' => ?_, ?_, fun o ho => ?_,
    fun i hi' he => ?_⟩
  · refine Pq.keep hO hP (fun x hx => hheap.heap x (List.mem_append_left _ hx))
      (hheap.nodup.sublist (List.sublist_append_left _ _)) hf ?_ (fun o _ => ?_) (by simp only [code_setMem'])
      h2' h20' h8' h21' h24'
    · rintro a rfl
      exact ⟨.inr (.inr ⟨by omega, by omega⟩), by omega, hnO⟩
    · exact MachineState.getMem_setMem_ne fun e => by
        have := congrArg BitVec.toNat e
        rw [hO.sl_toNat (by omega)] at this
        omega
  · exact Rv64mc.ProofF.Main.HeapM.keep hheap hf fun a ha => by
      subst ha
      exact ⟨.inl (by omega), .inr ⟨blk, by simp, hMem⟩⟩
  · exact MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e
      rw [hO.sl_toNat ho] at this
      omega
  · obtain ⟨-, eI, -⟩ := hO.input hfr hi'
    have := congrArg BitVec.toNat he
    rw [eI] at this
    omega

/-! ## Back to 228, or on to 236 -/

/-- **One word copied, more left**: at `M3L` with `w + 1` words copied. -/
theorem next228 (hO : Ok V L need) {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx l w : Nat} {r : Reg → Word} {M : MachineState}
    (hC : M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w) (hw1 : w + 1 < l)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = r .x9) (h10' : r' .x10 = r .x29 + BitVec.ofNat 64 (8 * l))
    (h11' : r' .x11 = r .x19 + BitVec.ofNat 64 (8 * w) + 8#64)
    (h12' : r' .x12 = r .x29 + BitVec.ofNat 64 (8 * w) + 8#64) (h18' : r' .x18 = r .x18) (h19' : r' .x19 = r .x19)
    (h21' : r' .x21 = r .x21) (h22' : r' .x22 = r .x22) (h23' : r' .x23 = r .x23) (h24' : r' .x24 = r .x24)
    (h26' : r' .x26 = r .x26) (h27' : r' .x27 = r .x27) (h29' : r' .x29 = r .x29) :
    M3L V.env V.words V.R0 V.m0 lv r' (M.setMem (r .x29 + BitVec.ofNat 64 (8 * w))
      (M.getMem (r .x19 + BitVec.ofNat 64 (8 * w)))) h b bbs bst bop bpa bl nph npa q idx l (w + 1) := by
  obtain ⟨eA, -, -, -, hPk, hheap', hsl, hin⟩ :=
    store228 hO hC (v := M.getMem (r .x19 + BitVec.ofNat 64 (8 * w))) rfl
  obtain ⟨hP, ⟨e40, hix, h23, h18, h26⟩, ⟨hw, hbuf, h10, h11, h12, hcp⟩, h27,
    ⟨pos, ⟨h19, hleft, hpos, hT⟩, h9e, h22, hlp⟩, -⟩ := hC
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have h8w : ∀ j, BitVec.ofNat 64 (8 * j) + 8#64 = BitVec.ofNat 64 (8 * (j + 1)) := fun j => by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  have hne : ∀ j, j < w → r .x29 + BitVec.ofNat 64 (8 * j) ≠ r .x29 + BitVec.ofNat 64 (8 * w) := fun j hj e => by
    have := congrArg BitVec.toNat e
    rw [eA, toNat_add_ofNat (by have := (r .x29 + BitVec.ofNat 64 (8 * w)).isLt; omega)] at this
    omega
  have hinp : ∀ j, j ≤ w → r .x19 + BitVec.ofNat 64 (8 * j) ≠ r .x29 + BitVec.ofNat 64 (8 * w) := fun j hj => by
    rw [h19, inputAddr_add]; exact hin _ (by omega)
  refine ⟨hPk r' (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
    ⟨(hsl _ (by decide)).trans e40, hix, h23'.trans h23, h18'.trans h18, h26'.trans h26⟩,
    ⟨hw1, by rw [h29']; exact hbuf, by rw [h10', h29'], by rw [h11', h19', BitVec.add_assoc, h8w],
      by rw [h12', h29', BitVec.add_assoc, h8w], fun j hj => ?_⟩, h27'.trans h27,
    ⟨pos, ⟨h19'.trans h19, hleft, hpos, hT⟩, by rw [h9', h19']; exact h9e, h22'.trans h22, hlp⟩, hheap'⟩
  rw [h29', h19', MachineState.getMem_setMem_ne (hinp j (by omega))]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [MachineState.getMem_setMem_ne (hne j hj)]; exact hcp j hj
  · exact MachineState.getMem_setMem_eq

/-- **The last word copied**: the leaf read from the input, at `X236`, the reader past the leaf. -/
theorem fin228 (hO : Ok V L need) {N : Nat} {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole}
    {nph npa : Nat} {q : Loop} {idx l w : Nat} {r : Reg → Word} {M : MachineState}
    (hC : M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w) (hw1 : w + 1 = l)
    (hmu : MuLe V (r .x19) 2 N)
    (r' : Reg → Word) (h2' : r' .x2 = V.sp) (h20' : r' .x20 = allocW V.env) (h8' : r' .x8 = r .x8)
    (h9' : r' .x9 = r .x9) (h13' : r' .x13 = r .x22 + 18446744073709551614#64) (h18' : r' .x18 = r .x18)
    (h19' : r' .x19 = r .x19) (h21' : r' .x21 = r .x21) (h22' : r' .x22 = r .x22) (h23' : r' .x23 = r .x23)
    (h24' : r' .x24 = r .x24) (h26' : r' .x26 = r .x26) (h27' : r' .x27 = r .x27) (h29' : r' .x29 = r .x29) :
    ∃ leaf : List K, X236 V.env V.words V.R0 V.m0 lv r' (M.setMem (r .x29 + BitVec.ofNat 64 (8 * w))
      (M.getMem (r .x19 + BitVec.ofNat 64 (8 * w)))) h b bbs bst bop bpa bl nph npa q idx leaf ∧
      MuLe V (r' .x19 + BitVec.ofNat 64 (8 * leaf.length)) 0 N := by
  obtain ⟨eA, -, -, -, hPk, hheap', hsl, hin⟩ :=
    store228 hO hC (v := M.getMem (r .x19 + BitVec.ofNat 64 (8 * w))) rfl
  obtain ⟨hP, ⟨e40, hix, h23, h18, h26⟩, ⟨hw, hbuf, h10, h11, h12, hcp⟩, h27,
    ⟨pos, ⟨h19, hleft, hpos, hT⟩, h9e, h22, hlp⟩, -⟩ := hC
  have hfr := hP.hd.fr
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hne : ∀ j, j < w → r .x29 + BitVec.ofNat 64 (8 * j) ≠ r .x29 + BitVec.ofNat 64 (8 * w) := fun j hj e => by
    have := congrArg BitVec.toNat e
    rw [eA, toNat_add_ofNat (by have := (r .x29 + BitVec.ofNat 64 (8 * w)).isLt; omega)] at this
    omega
  have hval : ∀ j (hj : j < l), (M.setMem (r .x29 + BitVec.ofNat 64 (8 * w))
      (M.getMem (r .x19 + BitVec.ofNat 64 (8 * w)))).getMem (r .x29 + BitVec.ofNat 64 (8 * j)) =
      V.words[pos + j]'(by omega) := fun j hj => by
    have hm := (hO.input hfr (i := pos + j) (by omega)).1
    rw [← inputAddr_add, ← h19] at hm
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show j < w + 1 by omega) with hj | rfl
    · rw [MachineState.getMem_setMem_ne (hne j hj), hcp j hj, hm]
    · rw [MachineState.getMem_setMem_eq, hm]
  set leaf : List K := ((V.words.drop pos).take l).map BF64.ofBitVec with hleaf
  have hll : leaf.length = l := by simp [hleaf]; omega
  have hTn : Tracks V.words (.sibCount q idx leaf) (V.words.drop (pos + leaf.length)) := by
    rw [hll]
    exact hT.next (by simp only [MainDecode.step, List.length_drop, hlp, ↓reduceIte, List.drop_drop, hleaf])
  obtain ⟨-, blk, rfl, hba, hbs⟩ := hbuf.resolve_left (fun h' => by omega)
  have hbH := hheap'.heap blk (by simp)
  unfold InHeapB at hbH
  have hsz := le_alignSize (8 * l)
  have hwf := hO.win
  unfold WinFacts at hwf
  refine ⟨leaf, ⟨hPk r' (h2'.trans hfr.sp.symm) (h20'.trans hfr.alloc.symm) h8' h21' h24',
    ⟨(hsl _ (by decide)).trans e40, hix, h23'.trans h23, by rw [h18', h18, hll], by rw [h26', h26, hll]⟩, ?_,
    h27'.trans h27, ⟨pos, h19'.trans h19, by omega, hTn, by rw [h9', h19']; exact h9e, h22'.trans h22, ?_⟩,
    by rw [hll]; exact hheap'⟩, ?_⟩
  · rw [h29']
    refine ⟨[blk], List.replicate l [], by omega, by omega, by simp only [GenF.Layouts.K.byteSize]; omega,
      .inr ⟨by simp only [GenF.Layouts.K.byteSize]; omega, blk, rfl, hba, by simp [hbs, hll, GenF.Layouts.K.byteSize]⟩,
      fun h0 => absurd h0 (by omega), by simp [hll], fun k hk hk' => ⟨?_, by simp⟩, by simp⟩
    rw [hll] at hk
    simp only [GenF.Layouts.K.byteSize]
    rw [hval k hk]
    simp [hleaf]
  · rw [h13', h22]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lit (k := 2) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [h19', h19, inputAddr_add, hll]
    exact fun p hp he => le_trans (muLe_of hlen (by omega) p hp he) (by
      have := hmu pos hpos h19; omega)

/-! ## Labels 228 to 235 -/

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **The copy loop** from `M3L` with `k` words left to copy, at measure `N`. -/
theorem loop228 (hO : Ok V L need) (hSF : SibsFits) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) :
    ∀ k, ∀ {h : Head} {b : Model.BytecodeRust} {bbs bst bop bpa bl lv : List Hole} {nph npa : Nat} {q : Loop}
      {idx l w : Nat} {r : Reg → Word} {M : MachineState}, l - w = k →
      M3L V.env V.words V.R0 V.m0 lv r M h b bbs bst bop bpa bl nph npa q idx l w → MuLe V (r .x19) 2 N →
      At V 456 r M := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ w _ _ hk hC _; have := hC.lf.1; omega
  | succ k ihk =>
  intro h b bbs bst bop bpa bl lv nph npa q idx l w r M hk hC hmu
  obtain ⟨eA, hlo, hhi, hal, -, -, -, hin⟩ := store228 hO hC (v := 0#64) rfl
  obtain ⟨hP, -, ⟨hw, hbuf, h10, h11, h12, hcp⟩, -, ⟨pos, ⟨h19, hleft, hpos, hT⟩, h9e, h22, hlp⟩, -⟩ := id hC
  have hfr := hP.hd.fr
  have h2 : r .x2 = V.sp := hfr.sp
  have h20 := hfr.alloc
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hlen : V.words.length < 2 ^ 24 := hfr.len
  have hwf := hO.win
  unfold WinFacts at hwf
  have hWs : WindowsH V.env V.top M := hO.fx.win.after hfr.code
  obtain ⟨-, eI, hwin⟩ := hO.input hfr (i := pos + w) (by omega)
  have e19 : r .x19 + BitVec.ofNat 64 (8 * w) = inputBase + BitVec.ofNat 64 (8 * (pos + w)) := by
    rw [h19, inputAddr_add]
  have hR := And.intro h2 (And.intro h20 (And.intro h10 (And.intro h11 h12)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [456, 472] with [hL] using []
  all_goals first
    | (rw [e19]; exact hwin)
    | (rw [e19, eI]; omega)
    | (rw [inWindow_iff]; omega)
    | omega
    | (with_reducible show RiscvZkvm.Rv64.noCodeAt _ _ _ = true
       exact WindowsH.noCodeAt_of_code hWs rfl (by rw [inWindow_iff]; omega) (by decide))
    | skip
  · -- 228: more words to copy
    have hw1 : w + 1 < l := by
      by_contra hn
      apply ‹¬r .x29 + BitVec.ofNat 64 (8 * w) + 8#64 = r .x29 + BitVec.ofNat 64 (8 * l)›
      rw [show l = w + 1 by omega, BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]
      exact congrArg (r .x29 + BitVec.ofNat 64 ·) (by omega)
    exact ihk (by omega) (next228 hO hC hw1 _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x8 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x29 ..)) hmu
  · -- 233 to 235: the leaf copied
    have hw1 : w + 1 = l := by
      have := congrArg BitVec.toNat ‹r .x29 + BitVec.ofNat 64 (8 * w) + 8#64 = r .x29 + BitVec.ofNat 64 (8 * l)›
      rw [toNat_add_ofNat (k := 8) (by omega), eA, toNat_add_ofNat (by omega)] at this
      omega
    obtain ⟨leaf, hX, hmu'⟩ := fin228 hO hC hw1 hmu _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x13 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x29 ..)
    exact seg236 hO hSF h400 N ih hX hmu'

/-- **Labels 228 to 235** from `M3L` at measure `N`. -/
theorem seg228 (hO : Ok V L need) (hSF : SibsFits) (h400 : K400 V) (N : Nat) (ih : ∀ m < N, HeadsB V m) :
    K228b V N := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨hC, hmu⟩ => loop228 hO hSF h400 N ih _ rfl hC hmu

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.seg228' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg228

end Rv64mc.ProofF.Main
