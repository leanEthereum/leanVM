module

public import ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop.Cuts
import ProverAsm.Heavy

/-!
# The drop of the map meets its contract

`dropMapTo`: `DropMapTo Stp rt S`, from the placed code and `free`'s contract. The function takes 48 bytes of stack.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks inRegions_nil null_test)
open ProverX64V3Clmul.Verifier.MapBTreeMap

@[expose] public section

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) (gv r0 : List Blk) : Pm := ⟨rt, S, 48, σ, m, [], gv, r0⟩

/-- The nodes: the root and the leaves from `a` on. -/
def nodes (r : BitVec 64) (l : Nat → BitVec 64) (a : Nat) : List Blk := (r, 288) :: (leaves a).map fun j ↦ (l j, 192)

/-- The ghosts of the nodes. -/
def Gh (r : BitVec 64) (l : Nat → BitVec 64) (g : Nat → BitVec 64) : Prop := g 50 = r ∧ ∀ j < 10, g (60 + j) = l j

/-- The node of a ghost. -/
def nodeOf (r : BitVec 64) (l : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 50 then r else l (j - 60)

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sf k : Nat} {σ σ' : RtState} {m : MachineData}
  {gv r0 L op op' : List Blk} {z : Pm} {nb j a : Nat} {A B : Cut2} {r : BitVec 64} {l : Nat → BitVec 64}
  {g : Nat → BitVec 64} {st : MachineState} {P : DataMem → Prop} {wr : List Nat}

/-! ## The nodes -/

omit [Host] in
theorem mem_leaves (h : j ∈ leaves a) : j < 10 := List.mem_range.mp (List.mem_of_mem_drop h)

omit [Host] in
theorem leaves_cons (h : j < 10) : leaves j = j :: leaves (j + 1) := by
  unfold leaves
  rw [List.drop_eq_getElem_cons (by rw [List.length_range]; exact h), List.getElem_range]

omit [Host] in
/-- The open regions are the nodes. -/
theorem blks_nodes (hrs : A.rs = e0.rs ++ opens a) (hg : Gh r l g) : blks 3 A g = nodes r l a := by
  unfold blks Cut.regions
  show List.drop 3 (A.rs.map _) = _
  rw [hrs, List.map_append]
  show (opens a).map (fun p ↦ (g p.1, p.2)) = _
  unfold opens nodes
  rw [List.map_cons, List.map_map, hg.1]
  refine congrArg _ (List.map_congr_left fun j hj ↦ ?_)
  show (g (60 + j), 192) = _
  rw [hg.2 j (mem_leaves hj)]

omit [Host] in
theorem nodes_sub (h : j < 10) : (nodes r l (j + 1)).Sublist (nodes r l j) := by
  unfold nodes
  rw [leaves_cons h, List.map_cons]
  exact (List.sublist_cons_self _ _).cons_cons _

omit [Host] in
theorem nodes_perm (h : j < 10) : (nodes r l j).Perm ([(l j, 192)] ++ nodes r l (j + 1)) := by
  unfold nodes
  rw [leaves_cons h, List.map_cons]
  exact List.Perm.swap ..

omit [Host] in
theorem opIn_sub (h : OpIn L op) (hs : op'.Sublist op) : OpIn L op' :=
  ⟨fun r hr ↦ h.1 r (hs.subset hr), h.2.sublist hs⟩

/-- Live blocks are open ranges. -/
theorem opIn_live {d : MachineData} (H : HeldO z L op P σ' d) : OpIn L L := by
  refine ⟨fun b hb ↦ ?_, ?_⟩
  · obtain ⟨-, h1, -, -, h2, -⟩ := H.apart.2.2 b (H.block hb)
    exact ⟨h2, h1, fun a ha ↦ ⟨b, hb, ha⟩⟩
  · have : (L ++ z.r0).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 :=
      (H.live.pairwise_iff fun h ↦ by unfold Apart at h ⊢; omega).mp H.apart.2.1
    exact (List.pairwise_append.mp this).1

/-! ## The entry's ghosts and words -/

/-- **A cut's free ghosts, set**: none of its regions and none of its values has them. -/
theorem AtO.setGs {f : Nat → BitVec 64} (hA : AtO z k nb [] A (fun _ ↦ L) (fun _ ↦ P) g st) (hn : A.rs.length = nb) :
    ∀ js : List Nat, (∀ j ∈ js, 18 ≤ j ∧ (∀ p ∈ A.rs, p.1 ≠ j) ∧ stFree (some j) A.S = true) →
      ∃ g', AtO z k nb [] A (fun _ ↦ L) (fun _ ↦ P) g' st ∧ ∀ j ∈ js, g' j = f j
  | [], _ => ⟨g, hA, fun _ h ↦ nomatch h⟩
  | j :: js, h => by
    obtain ⟨g', hB, hg⟩ := AtO.setGs hA hn js fun i hi ↦ h i (List.mem_cons_of_mem _ hi)
    obtain ⟨h1, h2, h3⟩ := h j List.mem_cons_self
    have hbl : ∀ g : Nat → BitVec 64, blks nb A g = [] := fun g ↦ by
      refine List.drop_eq_nil_of_le ?_
      rw [← hn]
      exact Nat.le_of_eq (List.length_map _)
    obtain ⟨-, σ', H⟩ := hB.p
    rw [hbl] at H
    refine ⟨setG g' j (f j), At2.update hB h1 h2 h3 (fun _ ↦ Iff.rfl) ⟨(fun _ h ↦ nomatch h), σ', by rw [hbl]; exact H⟩,
      fun i hi ↦ ?_⟩
    by_cases e : i = j
    · rw [e]
      exact setG_eq
    · rw [setG_ne e]
      exact hg i ((List.mem_cons.mp hi).resolve_left e)

/-- **Words of any size that the memory holds**, known at the cut. -/
theorem AtO.learnB {bl : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AtO z k nb wr A bl P g st) (ws : List Write) (hws : ∀ w ∈ ws, ∀ i < w.n,
      st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
        some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i)) :
    AtO z k nb wr { A with words := A.words ++ ws } bl P g st :=
  ⟨hA.pc, hA.fixed, hA.wf, { hA.m with
    known := fun w hw i hi ↦ by
      rcases List.mem_append.mp hw with hw | hw
      · exact hA.m.known w hw i hi
      · exact hws w hw i hi },
    hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩

omit [Host] in
/-- A byte of a word. -/
theorem word_byte {d : DataMem} {b : BitVec 64} {n x i : Nat} (h : ProverAsm.Runtime.WordAt d b n x) (hn : n ≤ 8)
    (hi : i < n) : d.get? (b + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 x) i) := by
  have hx : x < 2 ^ 64 := by
    rw [← h.2]
    exact Nat.lt_of_lt_of_le (wordOf_lt_pow d b n)
      ((Nat.pow_le_pow_right (by decide) hn).trans (show 256 ^ 8 ≤ 2 ^ 64 by decide))
  rw [ProverAsm.Runtime.WordAt.get? h hi, Sym.byteOf, Nat.pow_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-- The words of the tree. -/
theorem tree_known {kv : Nat → Nat × Nat} (hT : TreeAt st.data.dmem r l kv) (hg : Gh r l g) : ∀ w ∈ treeWs 0, ∀ i < w.n,
    st.data.dmem.get? ((e2.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (e2.envAt k g st.data)) i) := by
  have b3 : (e2.envAt k g st.data).base 3 = r := (Env.base_eq (n := 288) rfl).trans hg.1
  have bl : ∀ j < 10, (e2.envAt k g st.data).base (4 + j) = l j := fun j hj ↦ by
    refine (Env.base_eq (b := g (60 + j)) (n := 192) ?_).trans (hg.2 j hj)
    interval_cases j <;> rfl
  have W : ∀ {q : Nat} {b : BitVec 64} {o n : Nat} {v : Sym} {x : Nat}, (e2.envAt k g st.data).base q = b →
      ProverAsm.Runtime.WordAt st.data.dmem (off b o) n x → n ≤ 8 → v.eval (e2.envAt k g st.data) = BitVec.ofNat 64 x →
      ∀ i < n, st.data.dmem.get? ((e2.envAt k g st.data).base q + BitVec.ofNat 64 (o + i)) =
        some (Sym.byteOf (v.eval (e2.envAt k g st.data)) i) := fun {q b o n v x} hb h hn hv i hi ↦ by
    rw [hb, hv, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact word_byte h hn hi
  have U : ∀ {a : BitVec 64} {x : Nat}, UsizeAt st.data.dmem a x → ProverAsm.Runtime.WordAt st.data.dmem a 8 x :=
    fun h ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hp : ∀ {q : Nat} {b : BitVec 64}, (e2.envAt k g st.data).base q = b →
      (Sym.ptr q 0).eval (e2.envAt k g st.data) = BitVec.ofNat 64 b.toNat := fun {q b} h ↦ by
    show (e2.envAt k g st.data).base q + BitVec.ofInt 64 0 = _
    rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact BitVec.add_zero _
  intro w hw
  simp only [treeWs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hw
  rcases hw with (rfl | rfl) | ⟨j, hj, hw⟩
  · exact W (o := 0) (n := 8) (v := .lit 0) b3 (by rw [hz]; exact U hT.parent) (by decide) rfl
  · exact W (o := 186) (n := 2) (v := .lit 9) b3 hT.len (by decide) rfl
  · have hj10 := mem_leaves hj
    obtain ⟨p1, p2, p3⟩ := hT.leafParent j hj10
    rcases hw with rfl | rfl | rfl | rfl
    · exact W (o := 192 + 8 * j) (n := 8) (v := .ptr (4 + j) 0) b3 (U (hT.edges j hj10)) (by decide) (hp (bl j hj10))
    · exact W (o := 0) (n := 8) (v := .ptr 3 0) (bl j hj10) (by rw [hz]; exact U p1) (by decide) (hp b3)
    · exact W (o := 184) (n := 2) (v := .lit j) (bl j hj10) p2 (by decide) rfl
    · exact W (o := 186) (n := 2) (v := .lit (leafLen j)) (bl j hj10) p3 (by decide) rfl

/-! ## The steps -/

/-- A node is not null. -/
theorem null_false {lb : List Blk} {d : MachineData} (H : HeldO z L op P σ' d) (hs : blks 3 A g ⊆ L)
    {c : SBool × Bool} (hc : c.1.eval (A.envAt k g st.data) = c.2) (hn : nullC lb.length c = true)
    (hl : A.rs.length = lb.length) : False := by
  unfold nullC at hn
  split at hn
  · rename_i q q'
    obtain ⟨rfl, h3, hq⟩ := of_decide_eq_true hn
    have h0 := (null_test (.ptr q 0) hc).mpr rfl
    have hr : (A.regions g)[q]? = some (g (A.rs[q]'(by omega)).1, (A.rs[q]'(by omega)).2) := by
      rw [Cut.regions_get, List.getElem?_eq_getElem (by omega)]
      rfl
    have hb : (g (A.rs[q]'(by omega)).1, (A.rs[q]'(by omega)).2) ∈ blks 3 A g := by
      refine List.mem_of_getElem? (i := q - 3) ?_
      unfold blks
      rw [List.getElem?_drop, show 3 + (q - 3) = q by omega]
      exact hr
    obtain ⟨-, -, hne, -⟩ := H.apart.2.2 _ (H.block (hs hb))
    refine hne ?_
    have h1 : (A.envAt k g st.data).base q + BitVec.ofInt 64 0 = 0 := h0
    rw [Env.base_eq (env := A.envAt k g st.data) hr] at h1
    exact (BitVec.add_zero _).symm.trans h1
  · cases hn

/-- A walk to a cut with one node less open. -/
theorem cut_step {ns : List Nat} {c : Option (Nat × Nat)} (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok)
    (hck : toCut ns A B c = true)
    (hs : ∀ g, Gh r l g → blks 3 A g ⊆ L) (hop : ∀ g g', Gh r l g → Gh r l g' → (blks 3 B g').Sublist (blks 3 A g))
    (hA : AtO (pm rt S σ m gv r0) k 3 [] A (fun _ ↦ L) (fun g _ ↦ Gh r l g) g st) :
    Eventually (step1 Host.exe)
      (fun st1 ↦ ∃ g', AtO (pm rt S σ m gv r0) k 3 [] B (fun _ ↦ L) (fun g _ ↦ Gh r l g) g' st1) st := by
  obtain ⟨-, σ0, H0⟩ := hA.p
  have hg := H0.box _ fun _ _ _ ↦ rfl
  unfold toCut at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walk hp hA (cuts := B.i :: ns) (jt := J) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold cutS at h <;> split at h
  · rename_i e
    rw [e]
    trivial
  · cases h
  swap
  · cases h
  rename_i i e
  rw [e] at hpc
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp h
    exact (null_false (lb := A.rs.map fun _ ↦ (0, 0)) H0 (hs g hg) (mem_of_allOf hcs hc) (by
      rw [List.length_map]
      exact hn) (List.length_map _).symm).elim
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, hq⟩, ok⟩, ck⟩ := h
  have hgo : ∀ i, gOf (shut c) (A.envAt k g st.data) i = g i := fun i ↦ by
    cases c with
    | none => rfl
    | some c =>
      obtain ⟨v, q⟩ := c
      have hq : A.rs[q]?.map (·.1) = some v :=
        of_decide_eq_true (List.all_eq_true.mp hq (v, q) (List.mem_singleton_self _))
      unfold gOf sv shut
      show ((List.lookup i [(v, Sym.ptr q 0)]).getD (.var i)).eval _ = _
      by_cases e : i = v
      · subst e
        rw [List.lookup_cons_self]
        show (A.envAt k g st.data).base q + BitVec.ofInt 64 0 = _
        obtain ⟨p, hp', rfl⟩ := Option.map_eq_some_iff.mp hq
        rw [Env.base_eq (env := A.envAt k g st.data) (b := g p.1) (n := p.2) (by
          show (A.regions g)[q]? = _
          rw [Cut.regions_get, hp']
          rfl)]
        exact BitVec.add_zero _
      · rw [List.lookup_cons, beq_eq_false_iff_ne.mpr e]
        rfl
  have hg' : Gh r l (gOf (shut c) (A.envAt k g st.data)) :=
    ⟨(hgo 50).trans hg.1, fun j hj ↦ (hgo _).trans (hg.2 j hj)⟩
  exact .done _ ⟨_, AtO.edge (B := B) (σs := shut c) (bl' := fun _ ↦ L) (P' := fun g _ ↦ Gh r l g) C hA hm hpc
    ok ck fun σ' H ↦ H.move .rfl (opIn_sub H.opn (hop g _ hg hg')) fun _ _ ↦ hg'⟩

/-- **A leaf's `free`.** -/
theorem free_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (hS : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf)
    (hj : j < 10) (hA : AtO (pm rt S σ m gv r0) k 3 [] (Q j) (fun _ ↦ nodes r l j) (fun g _ ↦ Gh r l g) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (pm rt S σ m gv r0) k 3 [] (R j) (fun _ ↦ nodes r l (j + 1))
      (fun g _ ↦ Gh r l g) g' st1) ∨ Stp st1) st := by
  have hck := List.all_eq_true.mp ckQ j (List.mem_range.mpr hj)
  unfold toFree at hck
  split at hck
  swap
  · cases hck
  rename_i cs Sy lb i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨rfl, rfl, hret, rg⟩, ok⟩, ck⟩ := hck
  obtain ⟨-, σ0, H0⟩ := hA.p
  have hg := H0.box _ fun _ _ _ ↦ rfl
  have hop : blks 3 (Q j) g = nodes r l (j + 1) := blks_nodes rfl hg
  refine At2.walk hp hA (cuts := []) (jt := J) hw ⟨by
    show (Host.addrOf (k + (Q j).ret)).toBitVec = _
    rw [hret], trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : reg st1.data .rdi = l j := (hm.regs .rdi _ rg).trans (hg.2 j hj)
  refine (AtO.callC (B := R j) (Stp := Stp) (Sc := Sf) (gv := [(l j, 192)]) (rest := nodes r l (j + 1))
    (bl' := fun _ _ ↦ nodes r l (j + 1)) (P' := fun _ g _ ↦ Gh r l g) C hA hm hpc (freeBlkTo hfree (l j, 192)) ok ck hS
    (nodes_perm hj) (fun a ha ↦ hop ▸ ha) (fun _ _ h ↦ nomatch h) .nil (fun a ha ↦ (inRegions_nil ha).elim)
    (fun _ _ _ ↦ hrdi) fun σ' came d2 H hpost ↦ ?_).mono fun _ h ↦ h.imp_left fun ⟨_, g', h⟩ ↦ ⟨g', h⟩
  have hpost : came = [] := hpost
  subst hpost
  exact ⟨.rfl, fun _ _ _ ↦ hg⟩

/-- **The leaves from `j` on**, to the last one. -/
theorem leaves_step (hp : Placed code k) (C : (pm rt S σ m gv r0).Ok) (hS : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) :
    ∀ (n j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + n = 9 →
      AtO (pm rt S σ m gv r0) k 3 [] (Q j) (fun _ ↦ nodes r l j) (fun g _ ↦ Gh r l g) g st →
      Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (pm rt S σ m gv r0) k 3 [] (R 9) (fun _ ↦ nodes r l 10)
        (fun g _ ↦ Gh r l g) g' st1) ∨ Stp st1) st
  | 0, j, g, st, hj, hA => by
    obtain rfl : j = 9 := hj
    exact free_step hp C hS hfree (by decide) hA
  | n + 1, j, g, st, hj, hA => by
    refine Eventually.bind (free_step hp C hS hfree (by omega) hA) fun st1 h ↦
      h.elim (fun ⟨g1, h1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
    refine Eventually.bind (cut_step (B := Q (j + 1)) hp C
      (List.all_eq_true.mp ckR j (List.mem_range.mpr (by omega)))
      (fun g hg ↦ by rw [blks_nodes (a := j + 1) rfl hg])
      (fun g g' hg hg' ↦ ?_) h1) fun st2 ⟨g2, h2⟩ ↦
        leaves_step hp C hS hfree n (j + 1) g2 st2 (by omega) h2
    rw [blks_nodes (a := j + 1 + 1) rfl hg', blks_nodes (a := j + 1) rfl hg]
    exact nodes_sub (by omega)

/-- **The drop of the map meets its contract.** -/
theorem dropMapTo (hp : Placed code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : DropMapTo Stp rt S := by
  intro r l kv σ m ⟨h, w0, w1, w2, hT⟩
  rw [show Kraken.label! dropMapLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨r0, C⟩ := h.pm (F := 48) (wl := []) (by omega) fun _ h ↦ nomatch h
  have hob : ObjOk (pm rt S σ m (treeBlocks r l) r0) [(.rdi, 24)] [] := h.obj fun _ h ↦ nomatch h
  have hA := AtO.start (k := k) (syms := ["free"]) (ret := 0) (ro := [1]) (cs := []) (bd := []) (P := fun _ _ ↦ True) C
    hob (by decide) (by simp [CstOk]) (by simp) (by show 8 ≤ 48; decide) fun _ _ ↦ trivial
  have hfr : ∀ j ∈ (50 :: (List.range 10).map (60 + ·)), 18 ≤ j ∧ (∀ p ∈ e0.rs, p.1 ≠ j) ∧
      stFree (some j) e0.S = true := fun j hj ↦ by
      refine ⟨?_, ?_, List.all_eq_true.mp free0 j hj⟩
      · simp only [List.mem_cons, List.mem_map, List.mem_range] at hj
        omega
      · intro p hp' e
        have hp18 : p.1 ≤ 18 := by
          have : e0.rs.all (fun p ↦ decide (p.1 ≤ 18)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp this p hp')
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hj
        omega
  obtain ⟨g, hA, hgj⟩ := AtO.setGs (A := e0) (f := nodeOf r l) hA rfl _ hfr
  have hg : Gh r l g := ⟨hgj 50 List.mem_cons_self, fun j hj ↦ by
    rw [hgj (60 + j) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)), nodeOf,
      ite_eq_right (by omega), Nat.add_sub_cancel_left]⟩
  have hb1 : (e0.envAt k g m).base 1 = reg m .rdi := (Env.base_eq (n := 24) rfl).trans (hA.fixed.regs .rdi)
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hA1 : AtO (pm rt S σ m (treeBlocks r l) r0) k 3 [] e1 (fun _ ↦ treeBlocks r l) (fun _ _ ↦ True) g
      ⟨m, Host.addrOf k⟩ := AtO.learn hA (mapWs (.var 50)) fun w hw ↦ by
    simp only [mapWs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off ((e0.envAt k g m).base 1) 0) (g 50).toNat
      rw [hb1, hz, hg.1]
      exact w0
    · refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off ((e0.envAt k g m).base 1) 8) 1
      rw [hb1]
      exact w1
    · refine ⟨rfl, ?_⟩
      show UsizeAt m.dmem (off ((e0.envAt k g m).base 1) 16) 108
      rw [hb1]
      exact w2
  have hO := ckO
  rw [Bool.and_eq_true] at hO
  have hA2 : AtO (pm rt S σ m (treeBlocks r l) r0) k 3 [] e2 (fun _ ↦ treeBlocks r l) (fun g _ ↦ Gh r l g) g
      ⟨m, Host.addrOf k⟩ := by
    refine AtO.edge (B := e2) (σs := []) (bl' := fun _ ↦ treeBlocks r l) (P' := fun g _ ↦ Gh r l g) C hA1 hA1.m hA1.pc
      hO.1 hO.2 fun σ' H ↦ ?_
    have hop : blks 3 e2 (gOf [] (e1.envAt k g m)) = treeBlocks r l := blks_nodes (a := 0) rfl hg
    rw [hop]
    exact H.move .rfl (opIn_live H) fun _ _ ↦ hg
  have hA3 : AtO (pm rt S σ m (treeBlocks r l) r0) k 3 [] A0 (fun _ ↦ nodes r l 0) (fun g _ ↦ Gh r l g) g
      ⟨m, Host.addrOf k⟩ := AtO.learnB hA2 (treeWs 0) (tree_known (kv := kv) hT hg)
  have hsub : ∀ {A : Cut2} {a : Nat}, A.rs = e0.rs ++ opens a → ∀ g, Gh r l g → blks 3 A g ⊆ nodes r l a :=
    fun h g hg ↦ by
      rw [blks_nodes h hg]
  refine Eventually.bind (cut_step (B := A1) hp C ck0 (hsub (a := 0) rfl) (fun g g' hg hg' ↦ ?_) hA3)
    fun st1 ⟨g1, h1⟩ ↦ ?_
  · rw [blks_nodes (a := 0) rfl hg', blks_nodes (A := A0) (a := 0) rfl hg]
  refine Eventually.bind (cut_step (B := Q 0) hp C ckA (hsub (a := 0) rfl) (fun g g' hg hg' ↦ ?_) h1)
    fun st1 ⟨g1, h1⟩ ↦ ?_
  · rw [blks_nodes (a := 1) rfl hg', blks_nodes (a := 0) rfl hg]
    exact nodes_sub (by decide)
  refine Eventually.bind (leaves_step hp C hS hfree 9 0 g1 st1 rfl h1) fun st2 h ↦
    h.elim (fun ⟨g2, h2⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (cut_step (B := T) hp C ckT (hsub (a := 10) rfl) (fun _ _ _ _ ↦ List.nil_sublist _) h2)
    fun st3 ⟨g3, h3⟩ ↦ ?_
  have hck := ckE
  unfold toTail at hck
  split at hck
  swap
  · cases hck
  rename_i cs Sy lb hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨rfl, rg⟩, ck⟩ := hck
  obtain ⟨-, σ3, H3⟩ := h3.p
  have hg3 := H3.box _ fun _ _ _ ↦ rfl
  refine At2.walk hp h3 (cuts := []) (jt := J) hw ⟨trivial, trivial⟩ ⟨fun st4 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact (AtO.tailFree (b := (r, 288)) (rest := []) C h3 hm hpc hfree ck (by show Sf ≤ S; omega) .rfl
    ((hm.regs .rdi _ rg).trans hg3.1)).mono fun _ ⟨a1, a2, σ2, E⟩ ↦ .inl ⟨a1, a2, σ2, [], E, rfl⟩

end

#guard_axioms dropMapTo

end ProverAsm.Bus.X64.LayoutOf.Tail.MapDrop
