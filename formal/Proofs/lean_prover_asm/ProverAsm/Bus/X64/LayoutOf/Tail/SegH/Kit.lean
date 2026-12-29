module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.Cuts
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1234 to 1479: the steps of the tree's build

- `copyTo`, `moveTo`: `memcpy`, and `memmove` of no byte, in the form `CTo`;
- `St`: the state at a cut whose open regions are whole blocks, with the closed blocks `R` and what they hold;
- `St.cut`, `St.call`, `St.new`: a walk to a cut, a call, a `malloc` to the state where its block is open.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Tree

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks mal mal_ne null_test inRegions_one inRegions_nil inRegions_append
  inRegions_perm live_apart allocStop_of scratchRet_of_scratch)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverX64V3Clmul.KeccakGkr (Frame not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **At the cut `A`**: its open regions are whole blocks, `ex` and `R` are the closed ones, and `Q` holds of `R`. -/
abbrev St [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (k : Nat) (R : List Blk)
    (Q : DataMem → Prop) (A : Cut2) (ex : List Blk) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtO (lz rt S σ0 m0) k 8 [1] A (fun g ↦ ex ++ (blks 8 A g ++ R)) (fun _ d ↦ Q d) g st

/-- `Q` reads only the blocks `R`. -/
def Stays (R : List Blk) (Q : DataMem → Prop) : Prop := ∀ d d', Agr R d d' → Q d → Q d'

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ σ0 : RtState} {m m' m0 : MachineData}

/-! ## The copy functions -/

/-- What a function that writes only its stack and `ob` did. -/
theorem eff_own {ob : List Blk} (hc : CallOk rt S σ ob [] m) (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun a ↦ scratch m S a ∨ InRegions ob a)
    (hs : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hdf : m'.df = false) :
    Eff rt S σ σ (InRegions ob) [] [] m m' := by
  obtain ⟨hst, hinv, hla, hsc, hgs, hgo⟩ := hc.pre
  have hb : ∀ a, InRegions ob a → (m.dmem.get? a).isSome ∧ ¬ σ.own a ∧
      ¬ scratchRet m S a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := fun a ⟨b, hb, ha⟩ ↦
    (hc.rgs b hb).2.2 a ha
  have hsm : ∀ a, scratch m S a → (m.dmem.get? a).isSome := fun a ha ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset (scratchRet_of_scratch ha)
    exact hst.2.2 i hi
  refine ⟨((Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) hc.pre).ext hk hw (fun p hp ↦ ?_)
    fun l hl i hi h ↦ ?_).mono (fun p h ↦ h.elim False.elim id) fun _ h ↦ h.elim, hs, hdf,
    HoleKept.of_sameOutside hw fun a ha ↦ ha.elim (hsm a) fun h ↦ (hb a h).1, ⟨σ.live, .rfl, .rfl⟩,
    fun _ h ↦ nomatch h⟩
  · exact hp.elim (fun h ↦ hsc p (scratchRet_of_scratch h)) fun h ↦ (hb p h).2.1
  · exact h.elim (fun h ↦ hgo l hl i hi (scratchRet_of_scratch h)) fun h ↦ (hb _ h).2.2.2 l hl i hi rfl

/-- **`memcpy`** of `n` bytes. -/
theorem copyTo (h : MemcpySpec S) {n : Nat} (hn : 0 < n) : CTo Stp rt S "memcpy" (fun m ↦ [(reg m .rdi, n)])
    (fun m ↦ [(reg m .rdi, n)]) [] (fun _ m ↦ reg m .rdx = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      Mapped m.dmem (reg m .rsi) n ∧ NoWrap (reg m .rsi) n ∧ Apart (reg m .rdi) n (reg m .rsi) n)
    fun m came m' ↦ came = [] ∧ ∀ i < n, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) := by
  intro σ m ⟨hc, hx, hlt, hs, hnw, hap⟩
  obtain ⟨-, hdw, hr⟩ := hc.rgs (reg m .rdi, n) (List.mem_singleton_self _)
  have hrn : (reg m .rdx).toNat = n := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hst := hc.pre.1
  have hsa : Apart (reg m .rdi) n (rspOf m) 8 := by
    refine apart_of_disjoint hdw hst.2.1 hn (by decide) fun q hq hq' ↦ (hr q hq).2.2.1 ?_
    obtain ⟨s1, s2, -⟩ := hst
    unfold InRange at hq'
    unfold scratchRet InRange
    have he : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1
    bv_omega
  have hst0 : StackOk m 0 := ⟨Nat.zero_le _, hst.2.1, fun i hi ↦ by
    have := hst.2.2 (S + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    show (m.dmem.get? (rspOf m - 0#64 + BitVec.ofNat 64 i)).isSome = true
    rwa [BitVec.sub_zero]⟩
  refine (h m ⟨⟨hst0, ?_⟩, hst, hc.df⟩).mono fun st ⟨e1, e2, ⟨⟨d, ⟨_, hb, ho, hsv⟩, hd⟩, hk⟩, hdf⟩ ↦
    .inl ⟨e1, e2, σ, [], eff_own hc hk (fun p hp ↦ ?_) hsv.1 hdf, rfl, fun i hi ↦ ?_⟩
  · simp only [hrn]
    exact ⟨fun i hi ↦ (hr _ (inRange_base hi)).1, hs, hdw, hnw, hap, hsa⟩
  · simp only [hrn] at ho
    exact (hd p fun h ↦ hp (.inl h)).trans (ho p fun h ↦ hp (.inr (inRegions_one.mpr h)))
  · simp only [hrn] at hb
    have hq : st.data.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = d.get? (reg m .rdi + BitVec.ofNat 64 i) :=
      hd _ fun h ↦ (hr _ (inRange_base hi)).2.2.1 (scratchRet_of_scratch h)
    have hb' := hb i (by unfold NativeRustcX64.bytesOf; rw [List.length_map, List.length_range]; exact hi)
    rw [hq]
    refine hb'.trans ?_
    unfold NativeRustcX64.bytesOf
    rw [List.getElem_map, List.getElem_range]
    have := hs i hi
    cases hg : m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) with
    | none => rw [hg] at this; cases this
    | some v => rfl

/-- **`memmove`** of no byte. -/
theorem moveTo (h : MemmoveSpec S) : CTo Stp rt S "memmove" (fun _ ↦ []) (fun _ ↦ []) []
    (fun _ m ↦ reg m .rdx = 0 ∧ ¬ InRange (rspOf m) 8 (reg m .rdi)) fun _ came _ ↦ came = [] := by
  intro σ m ⟨hc, hx, hap⟩
  have hrn : (reg m .rdx).toNat = 0 := by rw [hx]; rfl
  have hst := hc.pre.1
  have hsa : Apart (reg m .rdi) 0 (rspOf m) 8 := by
    have h1 := hst.2.1
    unfold InRange at hap
    unfold Apart
    bv_omega
  refine (h m ⟨⟨hst, ?_⟩, hc.df⟩).mono fun st ⟨e1, e2, ⟨⟨d, ⟨_, _, ho, hsv⟩, hd⟩, hk⟩, hdf⟩ ↦
    .inl ⟨e1, e2, σ, [], eff_own hc hk (fun p hp ↦ ?_) hsv.1 hdf, rfl⟩
  · simp only [hrn]
    exact ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      Nat.le_of_lt (reg m .rdi).isLt, Nat.le_of_lt (reg m .rsi).isLt, hsa⟩
  · simp only [hrn] at ho
    exact (hd p fun h ↦ hp (.inl h)).trans (ho p fun h ↦ absurd h (Nat.not_lt_zero _))

/-! ## The steps -/

variable {R ex ex' : List Blk} {Q : DataMem → Prop} {A B C : Cut2} {g : Nat → BitVec 64} {st : MachineState}
  {ns : List Nat} {c : List (Nat × Nat)}

omit [Host] in
theorem lookup_shut {j : Nat} : ∀ {c : List (Nat × Nat)}, (shut c).lookup j = none ∨
    ∃ q, (j, q) ∈ c ∧ (shut c).lookup j = some (.ptr q 0)
  | [] => .inl rfl
  | (v, q) :: c => by
    show List.lookup j ((v, Sym.ptr q 0) :: shut c) = none ∨ _
    rw [show List.lookup j ((v, Sym.ptr q 0) :: shut c) = _ from List.lookup_cons]
    by_cases e : j = v
    · subst e
      exact .inr ⟨q, List.mem_cons_self, by simp [shut]⟩
    · have hne : (j == v) = false := beq_eq_false_iff_ne.mpr e
      rcases lookup_shut (j := j) (c := c) with h | ⟨q', h1, h2⟩
      · exact .inl (by rw [hne]; exact h)
      · exact .inr ⟨q', List.mem_cons_of_mem _ h1, by
          show List.lookup j ((v, Sym.ptr q 0) :: shut c) = _
          rw [List.lookup_cons, hne]
          exact h2⟩

/-- A cut that closes regions leaves the ghosts as they were. -/
theorem gOf_shut (hc : c.all (fun p ↦ decide (A.rs[p.2]?.map (·.1) = some p.1)) = true) :
    gOf (shut c) (A.envAt k g st.data) = g := by
  funext i
  unfold gOf sv
  rcases lookup_shut (j := i) (c := c) with h | ⟨q, h1, h2⟩
  · rw [h]
    rfl
  · rw [h2]
    show (A.envAt k g st.data).base q + BitVec.ofInt 64 0 = _
    obtain ⟨p, hp', he⟩ := Option.map_eq_some_iff.mp (of_decide_eq_true (List.all_eq_true.mp hc (i, q) h1))
    simp only at he
    subst he
    rw [Env.base_eq (env := A.envAt k g st.data) (b := g p.1) (n := p.2) (by
      show (A.regions g)[q]? = _
      rw [Cut.regions_get, hp']
      rfl)]
    exact BitVec.add_zero _

/-- An open region is not null. -/
theorem null_false {L op : List Blk} {P : DataMem → Prop} {z : Pm} {d : MachineData} (H : HeldO z L op P σ d)
    (hs : blks 8 A g ⊆ L) {c : SBool × Bool} (hc : c.1.eval (A.envAt k g st.data) = c.2)
    (hn : nullC A.rs.length c = true) : False := by
  unfold nullC at hn
  split at hn
  · rename_i q q'
    obtain ⟨rfl, h3, hq⟩ := of_decide_eq_true hn
    have h0 := (null_test (.ptr q 0) hc).mpr rfl
    have hr : (A.regions g)[q]? = some (g (A.rs[q]'hq).1, (A.rs[q]'hq).2) := by
      rw [Cut.regions_get, List.getElem?_eq_getElem hq]
      rfl
    have hb : (g (A.rs[q]'hq).1, (A.rs[q]'hq).2) ∈ blks 8 A g := by
      refine List.mem_of_getElem? (i := q - 8) ?_
      unfold blks
      rw [List.getElem?_drop, show 8 + (q - 8) = q by omega]
      exact hr
    obtain ⟨-, -, hne, -⟩ := H.apart.2.2 _ (H.block (hs hb))
    refine hne ?_
    have h1 : (A.envAt k g st.data).base q + BitVec.ofInt 64 0 = 0 := h0
    rw [Env.base_eq (env := A.envAt k g st.data) hr] at h1
    exact (BitVec.add_zero _).symm.trans h1
  · cases hn

/-- **A walk to a cut**, which may close some of the regions. -/
theorem St.cut (hp : Placed code k) (C : (lz rt S σ0 m0).Ok) (hck : toCut ns A B c = true)
    (hop : (blks 8 B g).Sublist (blks 8 A g)) (hpm : (ex' ++ (blks 8 B g ++ R)).Perm (ex ++ (blks 8 A g ++ R)))
    (hA : St rt S σ0 m0 k R Q A ex g st) :
    Eventually (step1 Host.exe) (St rt S σ0 m0 k R Q B ex' g) st := by
  obtain ⟨-, σ1, H0⟩ := hA.p
  unfold toCut at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walk hp hA (cuts := B.i :: ns) (jt := jH) hw (allOf_of_forall fun lf hl ↦ ?_)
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
    exact (null_false H0 (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) (mem_of_allOf hcs hc) hn).elim
  simp only [Bool.and_eq_true, decide_eq_true_eq, eF] at h
  obtain ⟨⟨rfl, hq⟩, ok, ck⟩ := h
  have hg : gOf (shut c) (A.envAt k g st.data) = g := gOf_shut hq
  have ok := edgeOk2_of_edgeOkF ok
  have := AtO.edge (B := B) (σs := shut c) (bl' := fun g ↦ ex' ++ (blks 8 B g ++ R)) (P' := fun _ d ↦ Q d) C hA hm hpc
    ok ck fun σ' H ↦ by
      rw [hg]
      refine H.move hpm ⟨fun r hr ↦ ?_, H.opn.2.sublist hop⟩ fun d hd ↦ H.box d fun a ha hn ↦
        hd a ((inRegions_perm hpm).mpr ha) fun ⟨b, hb, h⟩ ↦ hn ⟨b, hop.subset hb, h⟩
      obtain ⟨h1, h2, -⟩ := H.opn.1 r (hop.subset hr)
      exact ⟨h1, h2, fun a ha ↦ ⟨r, List.mem_append_right _ (List.mem_append_left _ hr), ha⟩⟩
  rw [hg] at this
  exact .done _ this

/-- A byte of the closed blocks is in no open region. -/
theorem off_open {z : Pm} {P : DataMem → Prop} {d : MachineData} {op O : List Blk}
    (H : HeldO z (ex ++ (O ++ R)) op P σ d) {a : BitVec 64} (ha : InRegions R a) : ¬ InRegions O a := fun h ↦
  live_apart (l := O) (l' := R) (r := ex ++ z.r0) H.apart (H.live.trans (by
    refine (List.perm_append_comm.append_right _).trans ?_
    rw [List.append_assoc])) h ha

/-- **A call**: `ob` are the ranges that it writes, in the open regions; `X` holds of the ghosts after it. -/
theorem St.call (hp : Placed code k) (C : (lz rt S σ0 m0).Ok) (hS : Sc + 912 ≤ S) (hQ : Stays R Q) {l : Label}
    {rs : List (Reg64 × Sym)} {resM clim : List (Nat × Nat × Nat)} {kp : List Write}
    (hck : toCall ns A B l rs [] resM clim kp = true)
    {ob wo : MachineData → List Blk} {gv : List Blk} {Pre : RtState → MachineData → Prop}
    {Post : MachineData → List Blk → MachineData → Prop} (hspec : CTo Stp rt Sc l ob wo gv Pre Post)
    (hrs : blks 8 B g = blks 8 A g) (hA : St rt S σ0 m0 k R Q A gv g st) {X : (Nat → BitVec 64) → Prop}
    (hcl : ∀ a, InLim (A.envAt k g st.data) clim a → InRegions (blks 8 A g) a)
    (hstep : ∀ (Sy : SState) (st1 : MachineState), Match (A.envAt k g st.data) Sy st1.data →
      (∀ q ∈ rs, reg st1.data q.1 = q.2.eval (A.envAt k g st.data)) →
      (∀ w ∈ kp, wordOk [] [] A.toCut A.toCut Sy w = true) →
      (∀ b ∈ ob st1.data, 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ a, InRange b.1 b.2 a → InRegions (blks 8 A g) a) ∧
      (ob st1.data).Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
      (∀ a, InRegions (wo st1.data) a → InLim (A.envAt k g st.data) clim a) ∧
      (∀ σ, HeldO (lz rt S σ0 m0) (gv ++ (blks 8 A g ++ R)) (blks 8 A g) Q σ st1.data →
        rspOf st1.data = (lz rt S σ0 m0).base → Pre σ st1.data) ∧
      ∀ came d2, Post st1.data came d2 → came = [] ∧ X (gC [] [] resM (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', (∀ j, (∀ q ∈ resM, q.2.2 ≠ j) → g' j = g j) ∧ X g' ∧
      St rt S σ0 m0 k R Q B [] g' st1) ∨ Stp st1) st := by
  obtain ⟨-, σ1, H0⟩ := hA.p
  unfold toCall at hck
  split at hck
  swap
  · cases hck
  rename_i lv hw
  have hck := List.all_eq_true.mp hck
  refine At2.walk hp hA (cuts := ns) (jt := jH) hw (allOf_of_forall fun lf hl ↦ ?_)
    (allOf_of_forall fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold callS at h <;> split at h
  · rename_i e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨-, rfl, hr⟩, -⟩, -⟩, -⟩ := h
    rw [e]
    show (Host.addrOf (k + A.ret)).toBitVec = _
    rw [hr]
  · rename_i e
    rw [e]
    trivial
  · cases h
  rotate_left
  · obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp h
    exact (null_false H0 (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) (mem_of_allOf hcs hc) hn).elim
  · cases h
  rename_i l' i e
  rw [e] at hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨rfl, rfl, -⟩, hargs⟩, hkp⟩, hk⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hstep lf.S st1 hm (fun q hq ↦
    hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp hargs q hq))) (List.all_eq_true.mp hkp)
  obtain ⟨ok, ck⟩ := bAnd hk
  have ok := callOk2_of_callOkX ok
  have hgj : ∀ d2 j, (∀ q ∈ resM, q.2.2 ≠ j) → gC [] [] resM (A.envAt k g st.data) d2 j = g j := fun d2 j hj ↦ by
    unfold gC
    rw [List.find?_nil, List.find?_eq_none.mpr fun q hq ↦ by simpa only [beq_iff_eq] using hj q hq]
    rfl
  have hin : ∀ {a}, InRegions (blks 8 A g) a → InRegions (blks 8 A g ++ R) a := fun h ↦ inRegions_append.mpr (.inl h)
  refine (AtO.callC (B := B) (Stp := Stp) (Sc := Sc) (gv := gv) (rest := blks 8 A g ++ R)
    (bl' := fun _ _ ↦ [] ++ (blks 8 A g ++ R))
    (P' := fun _ g' d ↦ ((∀ j, (∀ q ∈ resM, q.2.2 ≠ j) → g' j = g j) ∧ X g') ∧ Q d) C hA hm hpc hspec ok ck hS .rfl
    (fun a ha ↦ hin ha) (fun hsp b hb ↦ ?_) h2 h3 h4 fun σ' came d2 H hpost ↦ ?_).mono
      fun st2 h ↦ h.imp_left fun ⟨_, g', h⟩ ↦ ?_
  · obtain ⟨b1, b2, b3⟩ := h1 b hb
    refine ⟨b1, b2, fun a ha ↦ ⟨.inr (hin (b3 a ha)), fun hs ↦ ?_⟩⟩
    exact (C.stack_byte (C.callee_stack hsp hS hs)).2.1 (H0.block_byte (inRegions_append.mpr
      (.inr (hin (b3 a ha))))).2.2.2
  · obtain ⟨rfl, hx⟩ := h5 came d2 hpost
    have hQ1 := H.box _ fun _ _ _ ↦ rfl
    refine ⟨.rfl, fun hs d' hd' ↦ ⟨⟨hgj d2, hx⟩, hQ _ _ (fun a ha ↦ ?_) hQ1⟩⟩
    have hno := off_open H ha
    exact (hd' a (inRegions_append.mpr (.inr (inRegions_append.mpr (.inr ha)))) hno).trans
      (hs a (inRegions_append.mpr (.inr ha)) fun h ↦ hno (hcl a h))
  · obtain ⟨-, σ2, H2⟩ := h.p
    obtain ⟨⟨f1, f2⟩, -⟩ := H2.box _ fun _ _ _ ↦ rfl
    refine ⟨g', f1, f2, ?_⟩
    have hb : blks 8 B g' = blks 8 A g := by
      rw [← hrs]
      refine congrArg (List.drop 8) (List.map_congr_left fun p hp' ↦ ?_)
      have hB : B.rs = A.rs := by
        simp only [callCk, Bool.and_eq_true, decide_eq_true_eq] at ck
        exact ck.1.2
      simp only [callCk, Bool.and_eq_true] at ck
      have hp2 := List.all_eq_true.mp ck.2 p (hB ▸ hp')
      rw [Bool.and_eq_true] at hp2
      have : g' p.1 = g p.1 := f1 _ fun q hq e ↦ by
        have h3 := hp2.2
        simp only [exOf, List.map_nil, List.nil_append, Bool.not_eq_true'] at h3
        exact Bool.noConfusion (h3.symm.trans (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hq, e⟩)))
      simp only [this]
    have h' := AtO.named (bB := fun g ↦ [] ++ (blks 8 B g ++ R)) h (by rw [hb])
    exact weak h' fun _ h ↦ h.2

/-- **`malloc`** of ghost `j`, then the test: its block is open at `C`, or the code stops. -/
theorem St.new (hp : Placed code k) (O : (lz rt S σ0 m0).Ok) (hS : Sc + 912 ≤ S) (hQ : Stays R Q)
    (hstop : ∀ st, AllocStop st → Stp st) (hmal : MallocSpec rt Sc) {j sz : Nat} (hsz : 8 ≤ sz) (hsz' : sz < 2 ^ 64)
    (hck : toCall ns A B "malloc" [(.rdi, .lit sz)] [(.rax, j)] [] [] [] = true) (hnew : toNew B C j = true)
    (hrs : B.rs = A.rs) (hrc : C.rs = B.rs ++ [(j, sz)]) (h8 : 8 ≤ B.rs.length)
    (hA : St rt S σ0 m0 k R Q A [] g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', (∀ i, i ≠ j → g' i = g i) ∧ St rt S σ0 m0 k R Q C [] g' st1) ∨
      Stp st1) st := by
  obtain ⟨-, σ1, H0⟩ := hA.p
  have hblB : ∀ g' : Nat → BitVec 64, (∀ i, i ≠ j → g' i = g i) → (∀ p ∈ A.rs, p.1 ≠ j) → blks 8 B g' = blks 8 A g :=
    fun g' hg hj ↦ by
      show List.drop 8 (B.rs.map _) = List.drop 8 (A.rs.map _)
      rw [hrs]
      exact congrArg (List.drop 8) (List.map_congr_left fun p hp' ↦ by rw [hg _ (hj p hp')])
  refine Eventually.bind (p := fun st1 ↦ ∃ g', AtO (lz rt S σ0 m0) k 8 [1] B
    (fun g' ↦ mal (g' j) sz ++ (blks 8 A g ++ R)) (fun g' d ↦ (∀ i, i ≠ j → g' i = g i) ∧ Q d) g' st1 ∧
      ∀ p ∈ A.rs, p.1 ≠ j) ?_ fun st1 ⟨g1, hB, hj⟩ ↦ ?_
  · unfold toCall at hck
    split at hck
    swap
    · cases hck
    rename_i lv hw
    have hck := List.all_eq_true.mp hck
    refine At2.walk hp hA (cuts := ns) (jt := jH) hw (allOf_of_forall fun lf hl ↦ ?_)
      (allOf_of_forall fun lf hl st1 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold callS at h <;> split at h
    · rename_i e
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨-, rfl, hr⟩, -⟩, -⟩, -⟩ := h
      rw [e]
      show (Host.addrOf (k + A.ret)).toBitVec = _
      rw [hr]
    · rename_i e
      rw [e]
      trivial
    · cases h
    rotate_left
    · obtain ⟨c, hc, hn⟩ := List.any_eq_true.mp h
      exact (null_false H0 (fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) (mem_of_allOf hcs hc)
        hn).elim
    · cases h
    rename_i l' i e
    rw [e] at hpc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨rfl, rfl, -⟩, hargs⟩, -⟩, hk⟩ := h
    obtain ⟨ok, ck⟩ := bAnd hk
    have ok := callOk2_of_callOkX ok
    have hr := hm.regs _ _ (of_decide_eq_true (List.all_eq_true.mp hargs (.rdi, .lit sz) (List.mem_singleton_self _)))
    have hj : ∀ p ∈ A.rs, p.1 ≠ j := fun p hp' e ↦ by
      simp only [callCk, Bool.and_eq_true] at ck
      have hp2 := List.all_eq_true.mp ck.2 p hp'
      rw [Bool.and_eq_true] at hp2
      have := hp2.2
      simp [exOf, e] at this
    have hgi : ∀ d2 i, i ≠ j → gC [] [(.rax, j)] [] (A.envAt k g st.data) d2 i = g i := fun d2 i hi ↦ by
      unfold gC
      rw [List.find?_cons_of_neg (by simpa only [beq_iff_eq] using fun h : j = i ↦ hi h.symm), List.find?_nil]
      rfl
    have hgj : ∀ d2, gC [] [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := fun d2 ↦ by
      unfold gC
      rw [List.find?_cons_of_pos (by simp)]
    refine (AtO.alloc (B := B) (j := j) (sz := sz) (bl' := fun g' ↦ mal (g' j) sz ++ (blks 8 A g ++ R)) O hA hm hpc hmal
      hS ok ck ?_ hsz (fun d2 ↦ ?_) fun d2 d _ hq ↦ ⟨hgi d2, hq⟩).mono fun _ ⟨g', h⟩ ↦ ⟨g', h, hj⟩
    · show (reg st1.data .rdi).toNat = sz
      rw [show reg st1.data .rdi = _ from hr]
      show (BitVec.ofNat 64 sz).toNat = sz
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz']
    · simp only [hgj, List.nil_append]
  · unfold toNew at hnew
    split at hnew
    swap
    · cases hnew
    rename_i lv hw
    have hck := List.all_eq_true.mp hnew
    refine At2.walk hp hB (cuts := [C.i]) (jt := jH) hw (allOf_of_forall fun lf hl ↦ ?_)
      (allOf_of_forall fun lf hl st2 ⟨hm, hcs, hpc⟩ ↦ ?_) <;> have h := hck lf hl <;> unfold newS at h <;> split at h
    · rename_i e
      obtain ⟨-, rfl⟩ := of_decide_eq_true h
      rw [e]
      rfl
    · rename_i e
      rw [e]
      trivial
    · cases h
    · rename_i e
      obtain ⟨hl', -⟩ := of_decide_eq_true h
      rw [e] at hpc
      exact .done _ (.inr (hstop _ (allocStop_of hm hpc (.inl hl'))))
    · rename_i i e
      rw [e] at hpc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, hc⟩, ok⟩, ck⟩ := h
      have ok := edgeOk2_of_edgeOkF ok
      obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp hc
      obtain rfl := of_decide_eq_true hc2
      have hne : g1 j ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var j) (mem_of_allOf hcs hc1)).mp h)
      obtain ⟨-, σ2, H2⟩ := hB.p
      have hg1 := (H2.box _ fun _ _ _ ↦ rfl).1
      have hbB : blks 8 B g1 = blks 8 A g := hblB g1 hg1 hj
      have hbC : blks 8 C g1 = blks 8 A g ++ [(g1 j, sz)] := by
        rw [← hbB]
        show List.drop 8 (C.rs.map _) = List.drop 8 (B.rs.map _) ++ _
        rw [hrc, List.map_append, List.drop_append_of_le_length (by rw [List.length_map]; exact h8)]
        rfl
      refine .done _ (.inl ⟨g1, hg1, ?_⟩)
      refine AtO.edge (B := C) (σs := []) (bl' := fun g ↦ [] ++ (blks 8 C g ++ R)) (P' := fun _ d ↦ Q d) O hB
        hm hpc ok ck fun σ' H ↦ ?_
      show HeldO _ ([] ++ (blks 8 C g1 ++ R)) (blks 8 C g1) Q σ' _
      rw [mal_ne hne, hbB] at H
      have hpm : ([] ++ (blks 8 C g1 ++ R)).Perm ([(g1 j, sz)] ++ (blks 8 A g ++ R)) := by
        rw [hbC, List.nil_append, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      have hC : ∀ b ∈ blks 8 C g1, b ∈ [] ++ (blks 8 C g1 ++ R) := fun b hb ↦ List.mem_append_left R hb
      have hall : (blks 8 C g1).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
        have : (([] ++ (blks 8 C g1 ++ R)) ++ (lz rt S σ0 m0).r0).Pairwise
            fun (b b' : Blk) ↦ Apart b.1 b.2 b'.1 b'.2 :=
          ((H.live.trans (hpm.symm.append_right _)).pairwise_iff fun {x y} h ↦ by
            unfold Apart at h ⊢
            omega).mp H.apart.2.1
        rw [List.nil_append] at this
        exact (List.pairwise_append.mp (List.pairwise_append.mp this).1).1
      refine H.move hpm ⟨fun b hb ↦ ?_, hall⟩ fun d hd ↦ ?_
      · have hb' : b ∈ [(g1 j, sz)] ++ (blks 8 A g ++ R) := hpm.mem_iff.mp (hC b hb)
        obtain ⟨-, h1, -, -, h2, -⟩ := H.apart.2.2 b (H.block hb')
        exact ⟨h2, h1, fun a ha ↦ ⟨b, hC b hb, ha⟩⟩
      · have hR : ∀ a, InRegions R a → ¬ InRegions (blks 8 C g1) a := fun a ha hc ↦ by
          rw [hbC] at hc
          rcases inRegions_append.mp hc with h | h
          · exact off_open H ha h
          · exact live_apart (l := [(g1 j, sz)]) (l' := blks 8 A g ++ R) H.apart H.live h (inRegions_append.mpr
              (.inr ha))
        exact hQ st2.data.dmem d (fun a ⟨b, hb, h⟩ ↦
          hd a ⟨b, List.mem_append_right [] (List.mem_append_right _ hb), h⟩ (hR a ⟨b, hb, h⟩))
          (H.box _ fun _ _ _ ↦ rfl).2
    · cases h

end

#guard_axioms copyTo
#guard_axioms moveTo
#guard_axioms St.cut
#guard_axioms St.call
#guard_axioms St.new

end ProverAsm.Bus.X64.LayoutOf.Tail.Tree
