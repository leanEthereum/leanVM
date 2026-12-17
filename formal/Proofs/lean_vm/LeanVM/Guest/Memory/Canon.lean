/-
  LeanVM.Guest.Memory.Canon

  Re-choosing the dead outputs of a call tree: a `KECCAK`'s unread second output cell, set to its canonical word.
-/

module

public import LeanVM.Core.Memory.Retemp
public import LeanVM.Core.Value.KeccakLayout

/-!
# Dead outputs

A range row writes `20` bytes at byte `0` into a two-cell buffer it never reads. A valid tree constrains only those
bytes (`KeccakWrites`), so the second cell may hold anything past byte `4`, while the executor writes zero there.
`D f` lists the values of `f` that no statement names but as such a `KECCAK`'s second output (`DeadOk`, a decidable
check of the program), `canonE` is the word with the bytes the write constrains and zero elsewhere, and
`Tree.canon D` takes it at every dead value of every instance. The tree keeps its path, its callees, its `HeapBuf`s and
its placement, and stays valid on the same reader (`valid_canon`), because no atom but the `KECCAK` reads a dead value
(`atom_holds_canon` for the `KECCAK`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core
open LeanVM.Core.Value.Keccak (SlotTail)

@[expose] public section

/-- **The canonical second cell**: the low `32` bits of limb `0`, zero elsewhere. -/
def canonE (w : E) : E := ⟨⟨w.c0.lane &&& 0xFFFFFFFF⟩, 0, 0⟩

/-- The low `32` bits of a lane have the lane's bits `s` to `s + 7` below bit `32`. -/
theorem byte_low (a : UInt64) {s : ℕ} (hs : s + 8 ≤ 32) :
    ((a &&& 0xFFFFFFFF) >>> s.toUInt64).toUInt8 = (a >>> s.toUInt64).toUInt8 := by
  have h64 : s.toUInt64.toNat % 64 = s := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  have hm : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := by decide
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_and, hm, h64,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have : 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) := by rw [← Nat.pow_add]; congr 1; omega
  have h8 : 2 ^ 8 ∣ 2 ^ (32 - s) := Nat.pow_dvd_pow 2 (by omega)
  rw [this, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h8]

theorem slotTail_canonE (w : E) : SlotTail (canonE w) := by
  refine ⟨?_, by simp [E.limb, canonE]⟩
  have h : (canonE w).limb 0 = ⟨w.c0.lane &&& 0xFFFFFFFF⟩ := by simp [E.limb, canonE]
  rw [h]
  show (w.c0.lane &&& 0xFFFFFFFF) >>> 32 = 0
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  simp only [UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show (32 : ℕ) % 2 ^ 64 % 64 = 32 by decide, Nat.zero_mod]
  exact Nat.div_eq_of_lt (Nat.mod_lt _ (by decide))

/-- The first four bytes of a word are those of its low `32` bits. -/
theorem wordBytes_take_four (a : UInt64) :
    (Protocol.KeccakHash.wordBytes (a &&& 0xFFFFFFFF)).take 4 = (Protocol.KeccakHash.wordBytes a).take 4 := by
  have h0 := byte_low a (s := 0) (by omega)
  have h1 := byte_low a (s := 8) (by omega)
  have h2 := byte_low a (s := 16) (by omega)
  have h3 := byte_low a (s := 24) (by omega)
  simp only [Protocol.KeccakHash.wordBytes, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, Nat.reduceMul, List.cons_append, List.nil_append,
    List.take_succ_cons, List.take_zero, h0, h1, h2, h3]

/-- A write at byte `0` constrains only the first four bytes of its second cell. -/
theorem placedBytes_canonE (x y : E) : placedBytes 0 [x, canonE y] = placedBytes 0 [x, y] := by
  have h4 : ((K.toBytes ((canonE y).limb 0) ++ K.toBytes ((canonE y).limb 1))).take 4 =
      (K.toBytes (y.limb 0) ++ K.toBytes (y.limb 1)).take 4 := by
    have hc : (canonE y).limb 0 = ⟨y.c0.lane &&& 0xFFFFFFFF⟩ := by simp [E.limb, canonE]
    have hy : y.limb 0 = y.c0 := by simp [E.limb]
    rw [hc, hy]
    simp only [K.toBytes]
    rw [List.take_append_of_le_length (by simp), List.take_append_of_le_length (by simp)]
    exact wordBytes_take_four _
  have key : ∀ cz : List UInt8, (((K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)) ++ cz).drop 0).take 20 =
      (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)) ++ cz.take 4 := by
    intro cz
    have hl : (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1)).length = 16 := by simp [K.toBytes]
    rw [List.drop_zero, List.take_append, hl, List.take_of_length_le (by omega)]
  simp only [placedBytes, keccakValueBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_zero,
    Nat.mul_zero, key, h4]

/-- An atom names no dead value, but a `KECCAK` that writes `20` bytes at byte `0` into two cells names it as its
second output, and not as its first. -/
def atomDeadOk (D : List V) : Atom → Bool
  | .keccak ins outs fl =>
      D.all fun v ↦ !ins.contains v &&
        (!outs.contains v ||
          (fl.place == some 0 && outs.length == 2 && outs[0]? != some v && outs[1]? == some v))
  | a => D.all fun v ↦ !(atomUses a ++ atomTmps a).contains v

mutual
/-- A statement names no dead value but in such a `KECCAK`. -/
def stmtDeadOk (D : List V) : Stmt → Bool
  | .atom a => atomDeadOk D a
  | .ite c z n => !D.contains c && listDeadOk D z && listDeadOk D n
  | .match_ x arms => !D.contains x && armsDeadOk D arms
  | .call _ args rets => D.all fun v ↦ !args.contains v && !rets.contains v
  | .callIf c _ args => !D.contains c && D.all fun v ↦ !args.contains v
  | .dispatch x _ args rets => !D.contains x && D.all fun v ↦ !args.contains v && !rets.contains v
  | .ret vs => D.all fun v ↦ !vs.contains v

/-- `stmtDeadOk` of a block. -/
def listDeadOk (D : List V) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtDeadOk D s && listDeadOk D ss

/-- `stmtDeadOk` of arms. -/
def armsDeadOk (D : List V) : List (List Stmt) → Bool
  | [] => true
  | a :: as => listDeadOk D a && armsDeadOk D as
end

/-- **A function's dead values** `D`: named by no parameter and only as `atomDeadOk` describes. -/
def fnDeadOk (D : List V) (fn : Fn) : Bool :=
  listDeadOk D fn.body && D.all fun v ↦ !fn.params.contains v

/-- **Every function of the program has dead values `D fn.id` (`fnDeadOk`).** -/
def ProgDeadOk (P : Core.Program) (D : FnId → List V) : Prop := ∀ fn ∈ P, fnDeadOk (D fn.id) fn = true

variable (D : FnId → List V)

/-- The valuation of an instance of `f` with its dead values canonical. -/
def canonVal (f : FnId) (σ : Val) : Val := fun v ↦ if v ∈ D f then canonE (σ v) else σ v

mutual
/-- **The canonical tree**: every instance's dead values canonical. -/
def _root_.LeanVM.Core.Memory.Tree.canon : Tree → Tree
  | .node f σ bufs kids => .node f (canonVal D f σ) bufs (LeanVM.Core.Memory.Tree.canonKids kids)
  | .phantom f σ => .phantom f σ

/-- The canonical callees. -/
def _root_.LeanVM.Core.Memory.Tree.canonKids : List Tree → List Tree
  | [] => []
  | k :: ks => k.canon :: LeanVM.Core.Memory.Tree.canonKids ks
end

variable {D}

theorem canon_node {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} :
    (Tree.node f σ bufs kids).canon D = .node f (canonVal D f σ) bufs (Tree.canonKids D kids) := by
  rw [Tree.canon]

theorem canon_phantom {f : FnId} {σ : Val} : (Tree.phantom f σ).canon D = .phantom f σ := by
  rw [Tree.canon]

theorem canonKids_cons {k : Tree} {ks : List Tree} :
    Tree.canonKids D (k :: ks) = k.canon D :: Tree.canonKids D ks := by
  rw [Tree.canonKids]

theorem canonKids_nil : Tree.canonKids D [] = [] := by
  rw [Tree.canonKids]

/-! ## What a path names -/

theorem all_not_contains {D l : List V} : (D.all fun v ↦ !l.contains v) = true ↔ ∀ v ∈ D, v ∉ l := by
  simp [List.all_eq_true]

theorem canonVal_of_not_mem {f : FnId} {σ : Val} {v : V} (hv : v ∉ D f) : canonVal D f σ v = σ v := by
  simp [canonVal, hv]

/-- A path's event names no dead value, but as a `KECCAK` atom `atomDeadOk` describes. -/
def EvDead (D : List V) : Ev → Prop
  | .atom a => atomDeadOk D a = true
  | .inK c => ∀ v ∈ D, v ≠ c
  | .call _ args rets => ∀ v ∈ D, v ∉ args ++ rets
  | .skip _ args => ∀ v ∈ D, v ∉ args

/-- A path names no dead value but so. -/
def _root_.LeanVM.Core.Memory.Out.Dead (D : List V) : Out → Prop
  | .fall es => ∀ e ∈ es, EvDead D e
  | .ret es vs => (∀ e ∈ es, EvDead D e) ∧ ∀ v ∈ D, v ∉ vs
  | .stuck => True

theorem _root_.LeanVM.Core.Memory.Out.dead_pre {D : List V} {es : List Ev} (h : ∀ e ∈ es, EvDead D e) :
    ∀ {o : Out}, o.Dead D → (o.pre es).Dead D
  | .fall _, h' => fun e he ↦ (List.mem_append.mp he).elim (h e) (h' e)
  | .ret _ _, ⟨h1, h2⟩ => ⟨fun e he ↦ (List.mem_append.mp he).elim (h e) (h1 e), h2⟩
  | .stuck, _ => trivial

theorem _root_.LeanVM.Core.Memory.Out.dead_seq {D : List V} {k : Out} (hk : k.Dead D) : ∀ {o : Out}, o.Dead D → (o.seq k).Dead D
  | .fall _, h => Out.dead_pre h hk
  | .ret _ _, h => h
  | .stuck, _ => trivial

section Walk

variable {σ σ' : Val} {D : List V}

theorem pick_dead {x : V} {args rets : List V} (ha : ∀ v ∈ D, v ∉ args ++ rets) :
    ∀ (fs : List FnId) (j : ℕ), (pick σ x args rets j fs).Dead D
  | [], _ => trivial
  | f :: fs, j => by
      unfold pick
      split_ifs
      · intro e he
        rw [List.mem_singleton] at he
        subst he
        exact ha
      · exact pick_dead ha fs (j + 1)

theorem stmtDeadOk_ite {c : V} {z n : List Stmt} : stmtDeadOk D (.ite c z n) = true ↔
    c ∉ D ∧ listDeadOk D z = true ∧ listDeadOk D n = true := by
  simp [stmtDeadOk, and_assoc]

theorem stmtDeadOk_match {x : V} {arms : List (List Stmt)} : stmtDeadOk D (.match_ x arms) = true ↔
    x ∉ D ∧ armsDeadOk D arms = true := by
  simp [stmtDeadOk]

theorem stmtDeadOk_call {f : FnId} {args rets : List V} : stmtDeadOk D (.call f args rets) = true ↔
    ∀ v ∈ D, v ∉ args ++ rets := by
  simp only [stmtDeadOk, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro h v hv
    have := h v hv
    simp at this ⊢
    tauto
  · intro h v hv
    have := h v hv
    simp at this ⊢
    tauto

theorem stmtDeadOk_callIf {c : V} {f : FnId} {args : List V} : stmtDeadOk D (.callIf c f args) = true ↔
    c ∉ D ∧ ∀ v ∈ D, v ∉ args := by
  simp [stmtDeadOk, List.all_eq_true]

theorem stmtDeadOk_dispatch {x : V} {fs : List FnId} {args rets : List V} :
    stmtDeadOk D (.dispatch x fs args rets) = true ↔ x ∉ D ∧ ∀ v ∈ D, v ∉ args ++ rets := by
  simp only [stmtDeadOk, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun v hv ↦ ?_⟩
    have := h2 v hv
    simp at this ⊢
    tauto
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1, fun v hv ↦ ?_⟩
    have := h2 v hv
    simp at this ⊢
    tauto

theorem stmtDeadOk_ret {vs : List V} : stmtDeadOk D (.ret vs) = true ↔ ∀ v ∈ D, v ∉ vs := by
  simp [stmtDeadOk, List.all_eq_true]

mutual
theorem walk1_dead : ∀ (s : Stmt), stmtDeadOk D s = true → (walk1 σ s).Dead D
  | .atom a, h => fun e he ↦ by
      rw [List.mem_singleton] at he
      subst he
      exact h
  | .ite c z n, h => by
      obtain ⟨h1, h2, h3⟩ := stmtDeadOk_ite.mp h
      rw [walk1]
      refine Out.dead_pre (fun e he ↦ ?_) ?_
      · rw [List.mem_singleton] at he
        subst he
        exact fun v hv hvc ↦ h1 (hvc ▸ hv)
      · split_ifs
        · exact walk_dead z h2
        · exact walk_dead n h3
  | .match_ x arms, h => walkArms_dead x arms 0 (stmtDeadOk_match.mp h).2
  | .call f args rets, h => fun e he ↦ by
      rw [List.mem_singleton] at he
      subst he
      exact stmtDeadOk_call.mp h
  | .callIf c f args, h => by
      obtain ⟨h1, h2⟩ := stmtDeadOk_callIf.mp h
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact fun v hv hvc ↦ h1 (hvc ▸ hv)
      · split_ifs <;> simpa [EvDead] using h2
  | .dispatch x fs args rets, h => pick_dead (stmtDeadOk_dispatch.mp h).2 fs 0
  | .ret vs, h => ⟨fun _ he ↦ (List.not_mem_nil he).elim, stmtDeadOk_ret.mp h⟩

theorem walk_dead : ∀ (ss : List Stmt), listDeadOk D ss = true → (walk σ ss).Dead D
  | [], _ => fun e he ↦ (List.not_mem_nil he).elim
  | s :: ss, h => by
      simp only [listDeadOk, Bool.and_eq_true] at h
      rw [walk]
      exact Out.dead_seq (walk_dead ss h.2) (walk1_dead s h.1)

theorem walkArms_dead (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ), armsDeadOk D arms = true →
    (walkArms σ x j arms).Dead D
  | [], _, _ => trivial
  | a :: as, j, h => by
      simp only [armsDeadOk, Bool.and_eq_true] at h
      unfold walkArms
      split_ifs
      · exact walk_dead a h.1
      · exact walkArms_dead x as (j + 1) h.2
end

mutual
/-- A path ignores the dead values: it names only the conditions and selectors. -/
theorem walk1_dcongr (h : ∀ v, v ∉ D → σ' v = σ v) :
    ∀ (s : Stmt), stmtDeadOk D s = true → walk1 σ' s = walk1 σ s
  | .atom _, _ => rfl
  | .ite c z n, hs => by
      obtain ⟨h1, h2, h3⟩ := stmtDeadOk_ite.mp hs
      rw [walk1, walk1, h c h1, walk_dcongr h z h2, walk_dcongr h n h3]
  | .match_ x arms, hs => by
      obtain ⟨h1, h2⟩ := stmtDeadOk_match.mp hs
      rw [walk1, walk1]
      exact walkArms_dcongr h x (h x h1) arms 0 h2
  | .call .., _ => rfl
  | .callIf c f args, hs => by
      rw [walk1, walk1, h c (stmtDeadOk_callIf.mp hs).1]
  | .dispatch x fs args rets, hs => by
      rw [walk1, walk1]
      exact pick_congr (h x (stmtDeadOk_dispatch.mp hs).1) fs 0
  | .ret _, _ => rfl

theorem walk_dcongr (h : ∀ v, v ∉ D → σ' v = σ v) :
    ∀ (ss : List Stmt), listDeadOk D ss = true → walk σ' ss = walk σ ss
  | [], _ => rfl
  | s :: ss, hs => by
      simp only [listDeadOk, Bool.and_eq_true] at hs
      rw [walk, walk, walk1_dcongr h s hs.1, walk_dcongr h ss hs.2]

theorem walkArms_dcongr (h : ∀ v, v ∉ D → σ' v = σ v) (x : V) (hx : σ' x = σ x) :
    ∀ (arms : List (List Stmt)) (j : ℕ), armsDeadOk D arms = true → walkArms σ' x j arms = walkArms σ x j arms
  | [], _, _ => rfl
  | a :: as, j, hs => by
      simp only [armsDeadOk, Bool.and_eq_true] at hs
      unfold walkArms
      rw [hx, walk_dcongr h a hs.1, walkArms_dcongr h x hx as (j + 1) hs.2]
end

end Walk

/-! ## The core facts: what canonical dead values leave unchanged -/

theorem atomDeadOk_nonK {D : List V} {a : Atom} (h : ∀ ins outs fl, a ≠ .keccak ins outs fl)
    (hd : atomDeadOk D a = true) : ∀ v ∈ atomUses a ++ atomTmps a, v ∉ D := by
  cases a with
  | keccak i o f => exact absurd rfl (h i o f)
  | _ =>
    simp only [atomDeadOk, List.all_eq_true] at hd
    intro v hv hvD
    have := hd v hvD
    simp_all

/-- A `KECCAK`'s write at byte `0` does not see its second cell past its value. -/
theorem keccakWrites_canon {fl : KeccakFlags} {output : KeccakState} {x y : E} (hp : fl.place = some 0)
    (h : KeccakWrites fl output [x, y]) : KeccakWrites fl output [x, canonE y] := by
  simp only [KeccakWrites, hp] at h ⊢
  refine ⟨?_, by rw [placedBytes_canonE]; exact h.2⟩
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact h.1 _ (by simp)
  · simp [E.limb, canonE]

/-- A `KECCAK`'s relation survives its dead second output. -/
theorem keccak_holds_canon {D : FnId → List V} {f : FnId} {σ : Val} {rd : Reader} {ins outs : List V} {fl : KeccakFlags}
    (hk : atomDeadOk (D f) (.keccak ins outs fl) = true) (h : (Atom.keccak ins outs fl).Holds rd σ) :
    (Atom.keccak ins outs fl).Holds rd (canonVal D f σ) := by
  obtain ⟨hl, ho, hK⟩ := h
  simp only [atomDeadOk, List.all_eq_true] at hk
  have hi : ins.map (canonVal D f σ) = ins.map σ :=
    List.map_congr_left fun v hv ↦ canonVal_of_not_mem fun hvD ↦ by
      have := (hk v hvD)
      simp_all
  refine ⟨hl, by simpa using ho, ?_⟩
  by_cases hout : ∀ v ∈ outs, v ∉ D f
  · have : outs.map (canonVal D f σ) = outs.map σ :=
      List.map_congr_left fun v hv ↦ canonVal_of_not_mem (hout v hv)
    rw [hi, this]
    exact hK
  · push Not at hout
    obtain ⟨v, hvo, hvD⟩ := hout
    have hv := hk v hvD
    simp at hv
    obtain ⟨-, hv | ⟨⟨⟨hp, hlen⟩, h0⟩, h1⟩⟩ := hv
    · exact absurd hvo hv
    obtain ⟨a, b, rfl⟩ : ∃ a b, outs = [a, b] := by
      match outs, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hb : b = v := by simpa using h1
    subst hb
    have ha : a ∉ D f := fun haD ↦ by
      have := hk a haD
      simp at this
    have hbD : canonVal D f σ b = canonE (σ b) := by simp [canonVal, hvD]
    obtain ⟨input, hin, hw⟩ := hK
    simp only [List.map_cons, List.map_nil, canonVal_of_not_mem ha, hbD] at hw ⊢
    rw [hi]
    exact ⟨input, hin, keccakWrites_canon hp hw⟩

section Core

variable {P : Core.Program} (hD : ProgDeadOk P D) {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {σ : Val}
include hD hf

theorem find_deadOk : fnDeadOk (D f) fn = true := by
  have hid : fn.id = f := Program.id_of_find? hf
  have := hD fn (List.mem_of_find?_eq_some hf)
  rwa [hid] at this

/-- The canonical valuation takes the same path. -/
theorem walk_canon : walk (canonVal D f σ) fn.body = walk σ fn.body := by
  have h := find_deadOk hD hf
  simp only [fnDeadOk, Bool.and_eq_true] at h
  exact walk_dcongr (fun v hv ↦ canonVal_of_not_mem (by simpa using hv)) _ h.1

theorem canon_params : fn.params.map (canonVal D f σ) = fn.params.map σ := by
  have h := find_deadOk hD hf
  simp only [fnDeadOk, Bool.and_eq_true, all_not_contains] at h
  exact List.map_congr_left fun v hv ↦ canonVal_of_not_mem fun hvD ↦ h.2 v hvD hv

/-- On a path that returns, the returned values are not dead. -/
theorem canon_rets {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    vs.map (canonVal D f σ) = vs.map σ := by
  have h := find_deadOk hD hf
  simp only [fnDeadOk, Bool.and_eq_true] at h
  have hd := walk_dead (σ := σ) _ h.1
  rw [hw] at hd
  exact List.map_congr_left fun v hv ↦ canonVal_of_not_mem fun hvD ↦ hd.2 v hvD hv

/-- On a path that returns, every event is dead-ok. -/
theorem evDead_of_walk {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    ∀ e ∈ es, EvDead (D f) e := by
  have h := find_deadOk hD hf
  simp only [fnDeadOk, Bool.and_eq_true] at h
  have hd := walk_dead (σ := σ) _ h.1
  rw [hw] at hd
  exact hd.1

/-- On a path that returns, every event but a `KECCAK` names only values the canonical valuation keeps. -/
theorem evAgreeK_canon {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    ∀ e ∈ es, (∀ ins outs fl, e ≠ .atom (.keccak ins outs fl)) → ∀ v ∈ e.uses, canonVal D f σ v = σ v := by
  intro e he hK v hv
  have hd := evDead_of_walk hD hf hw e he
  refine canonVal_of_not_mem fun hvD ↦ ?_
  cases e with
  | atom a =>
      exact atomDeadOk_nonK (fun i o fl h ↦ hK i o fl (by rw [h])) hd v
        (List.mem_append_left _ hv) hvD
  | inK c => exact hd v hvD (by simpa [Ev.uses] using hv)
  | call g args rets => exact hd v hvD hv
  | skip g args => exact hd v hvD hv

/-- On a path that returns, every atom is `atomDeadOk`. -/
theorem atomDeadOk_of_walk {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) {a : Atom}
    (ha : Ev.atom a ∈ es) : atomDeadOk (D f) a = true :=
  evDead_of_walk hD hf hw _ ha

/-- **The events of a canonical path hold** on the same reader. -/
theorem events_holds_canon {rd : Reader} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) : ∀ e ∈ es, e.Holds rd (canonVal D f σ) := by
  intro e he
  have hd := evDead_of_walk hD hf hw e he
  cases e with
  | atom a =>
      by_cases hK : ∃ i o fl, a = .keccak i o fl
      · obtain ⟨i, o, fl, rfl⟩ := hK
        exact keccak_holds_canon (rd := rd) hd (hes _ he)
      · push Not at hK
        exact (atom_holds_congr a fun v hv ↦ canonVal_of_not_mem (atomDeadOk_nonK hK hd v hv)).mpr (hes _ he)
  | inK c =>
      have := hes _ he
      simp only [Ev.Holds] at this ⊢
      rw [canonVal_of_not_mem fun hc ↦ hd _ hc rfl]
      exact this
  | call _ _ _ => trivial
  | skip _ _ => trivial

theorem events_canon {bufs bufs' : List ℕ} {ks ks' : List Tree} :
    (Tree.node f (canonVal D f σ) bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  simp only [Tree.events, Tree.name, Tree.val, hf, walk_canon hD hf]

end Core

end

end LeanVM.Guest.Memory
