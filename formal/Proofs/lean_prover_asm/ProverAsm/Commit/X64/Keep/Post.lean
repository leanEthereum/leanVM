module

public import ProverAsm.Commit.X64.Keep.Root
public import ProverAsm.Contract.Commit.Equiv

/-!
# `commit_keeping`'s results (`cY`, `cY2` to the stop)

From the root's load the code copies the results to the commitment's and `ProverData`'s fields and stops at 3673
(`wY`, `wY2`): the root's 32 bytes to `2688`, the codeword's tag, plan and buffer (or `n_lanes`) to `2720`, the
table's 48 bytes from `1712` to `2792`, the tree's 40 bytes from `240` to `2840` and `row_words` to `2880`.

`post_leaf` proves `CommitPost` there, the codeword's clauses given. The cut's facts carry across the walk
(`px_walk`); the copied words are the fields (`usize_sym`, `byte_copy`); the root is the tree's last node
(`cutNodes_eq_append_root`), the tree the committed word's (`cutTreeModelAt_cutTreeAt`); the blocks the fragment
handed out are fresh (`fresh_of_freshK`). `cY_step` gives the codeword's first two cases from the rows in the
buffer (`RowsAt`, `ksAt_ofFn`), `cY2_step` its third from `n_lanes`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## Words and bytes -/

section

/-- **A word a leaf wrote** whose value is `v`: a `usize`. -/
theorem usize_sym [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r : Nat}
    {b : BitVec 64} {n o v : Nat} {x : Sym} (hb : env.regions[r]? = some (b, n)) (ho : o + 8 ≤ n)
    (hw : ∀ t < 8, findWrite r (o + t) Sy.mem = some (x, t)) (hx : x.eval env = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 64) : UsizeAt m.dmem (b + BitVec.ofNat 64 o) v := by
  have := ProverAsm.Bus.X64.Coarsen.usize_leaf hm hb ho hw
  rwa [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this

/-- **A byte a leaf copied** word by word from region `rs`, data memory at the cut. -/
theorem byte_copy [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} {n o rs os : Nat} (hb : env.regions[0]? = some (b, n)) (ho : o + 8 ≤ n)
    (hw : ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (.load rs os 8, t)) {t : Nat} (ht : t < 8)
    (hs : (env.mem0.get? (env.base rs + BitVec.ofNat 64 (os + t))).isSome) :
    m.dmem.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 t) = env.mem0.get? (env.base rs + BitVec.ofNat 64 (os + t)) := by
  rw [ProverAsm.Bus.X64.word_at hm hb ho hw t ht]
  show some (byteOf (env.load rs os 8) t) = _
  rw [byteOf_load ht (Nat.le_refl 8)]
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  rw [hy]
  rfl

/-- Two `usize`s at one address are one. -/
theorem usize_unique {d : DataMem} {a : BitVec 64} {v v' : Nat} (h : UsizeAt d a v) (h' : UsizeAt d a v') :
    v = v' := by
  have e := congrArg BitVec.toNat ((ProverAsm.Bus.X64.word_of_usizeAt h).symm.trans
    (ProverAsm.Bus.X64.word_of_usizeAt h'))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt h'.1] at e

theorem off_zero (a : BitVec 64) : off a 0 = a := BitVec.add_zero a

/-- **A `Vec` moved** with its three words. -/
theorem VecAt.move {d : DataMem} {a a' q : BitVec 64} {n : Nat} (h : VecAt d a q n)
    (hc : ∀ j ∈ [0, 8, 16], ∀ {v : Nat}, UsizeAt d (off a j) v → UsizeAt d (off a' j) v) : VecAt d a' q n := by
  obtain ⟨cap, h0, h8, h16, r⟩ := h
  refine ⟨cap, ?_, hc 8 (by decide) h8, hc 16 (by decide) h16, r⟩
  have := hc 0 (by decide) (v := cap) (by rw [off_zero]; exact h0)
  rwa [off_zero] at this

/-- **The table moved** with its 48 bytes' words; its buffers stay. -/
theorem NttAt.move {d : DataMem} {p p' ev tb : BitVec 64} {dim : Nat} (h : NttAt d p ev tb dim)
    (hc : ∀ j ∈ [0, 8, 16, 24, 32, 40], ∀ {v : Nat}, UsizeAt d (off p j) v → UsizeAt d (off p' j) v) :
    NttAt d p' ev tb dim := by
  obtain ⟨⟨hv, hk⟩, hv2, hk2⟩ := h
  refine ⟨⟨VecAt.move hv fun j hj v hu => hc j (by simp at hj ⊢; omega) hu, hk⟩,
    VecAt.move hv2 fun j hj v hu => ?_, hk2⟩
  rw [ProverAsm.Commit.X64.Finish.off_off] at hu ⊢
  exact hc (24 + j) (by simp at hj ⊢; omega) hu

/-- **The tree moved** with its 40 bytes' words; its nodes stay. -/
theorem CutTreeModelAt.move {d : DataMem} {p p' np : BitVec 64} {t : CutTree} (h : CutTreeModelAt d p np t)
    (hc : ∀ j ∈ [0, 8, 16, 24, 32], ∀ {v : Nat}, UsizeAt d (off p j) v → UsizeAt d (off p' j) v) :
    CutTreeModelAt d p' np t := by
  obtain ⟨hv, hd, h24, h32⟩ := h
  exact ⟨VecAt.move hv fun j hj v hu => hc j (by simp at hj ⊢; omega) hu, hd, hc 24 (by decide) h24, hc 32 (by decide) h32⟩

/-- Byte `c · j + t` of pieces of `c` bytes is byte `t` of piece `j`. -/
theorem getElem?_flatMap_const {α β : Type} {f : α → List β} {c : Nat} (hf : ∀ x, (f x).length = c) :
    ∀ (xs : List α) (j t : Nat) (hj : j < xs.length), t < c → (xs.flatMap f)[c * j + t]? = (f xs[j])[t]?
  | [], _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | x :: xs, 0, t, _, ht => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact ht)]
    rfl
  | x :: xs, j + 1, t, hj, ht => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.mul_succ]; omega), hf,
      show c * (j + 1) + t - c = c * j + t by rw [Nat.mul_succ]; omega]
    exact getElem?_flatMap_const hf xs j t (by simp only [List.length_cons] at hj; omega) ht

theorem length_toBytes (x : K) : x.toBytes.length = 8 := by
  simpa using ProverAsm.Contract.Commit.length_flatMap_toBytes [x]

/-- **Words in memory one by one** are their list: `R` rows of `c` words, word `r · c + l` the value `f r l`. -/
theorem ksAt_ofFn {d : DataMem} {a : BitVec 64} {R c : Nat} {f : Nat → Nat → K} (hnw : NoWrap a (8 * (R * c)))
    (h : ∀ r < R, ∀ l < c, BytesAt d (off a (8 * (r * c + l))) (f r l).toBytes) :
    KsAt d a (List.ofFn (n := R * c) fun i => f (i.val / c) (i.val % c)) := by
  refine ⟨by rw [List.length_ofFn]; exact hnw, fun i hi => ?_⟩
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_ofFn] at hi
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 8 ∧ i = 8 * j + t :=
    ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod i 8).symm⟩
  have hj : j < R * c := by omega
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hj
  have he := getElem?_flatMap_const length_toBytes (List.ofFn (n := R * c) fun i => f (i.val / c) (i.val % c)) j t
    (by rw [List.length_ofFn]; exact hj) ht
  have hr := h (j / c) ((Nat.div_lt_iff_lt_mul hc).mpr hj) (j % c) (Nat.mod_lt _ hc) t
    (by rw [length_toBytes]; exact ht)
  rw [Nat.div_add_mod' j c] at hr
  rw [← addr_add]
  refine hr.trans (congrArg some ?_)
  rw [List.getElem?_eq_getElem (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_ofFn]; omega),
    List.getElem?_eq_getElem (by rw [length_toBytes]; exact ht)] at he
  rw [Option.some.inj he]
  simp

/-- Entry `i < n` of `List.ofFn f`. -/
theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) {i : Nat} (hi : i < n) (x : α) :
    (List.ofFn f).getD i x = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The last of the digests `pre ++ [x]` at `a`. -/
theorem digests_last {d : DataMem} {a : BitVec 64} {pre : List LeanVM.Protocol.Digest256}
    {x : LeanVM.Protocol.Digest256} (h : DigestsAt d a (pre ++ [x])) :
    BytesAt d (a + BitVec.ofNat 64 (32 * pre.length)) (LeanVM.Protocol.KeccakHash.digestBytes x) := fun i hi => by
  have hl : (pre.flatMap LeanVM.Protocol.KeccakHash.digestBytes).length = 32 * pre.length := by
    simp only [List.length_flatMap, ProverAsm.Commit.X64.Finish.length_digestBytes, List.map_const',
      List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hi' : i < 32 := by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at hi
  have hlt : 32 * pre.length + i < ((pre ++ [x]).flatMap LeanVM.Protocol.KeccakHash.digestBytes).length := by
    rw [List.flatMap_append, List.length_append, hl]
    simp [ProverAsm.Commit.X64.Finish.length_digestBytes, hi']
  have e : ((pre ++ [x]).flatMap LeanVM.Protocol.KeccakHash.digestBytes)[32 * pre.length + i]? =
      (LeanVM.Protocol.KeccakHash.digestBytes x)[i]? := by
    rw [List.flatMap_append, List.getElem?_append_right (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]
    simp
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hi] at e
  rw [addr_add, h.2 _ hlt, Option.some.inj e]

/-- The root's words `wY`, `wY2` copy from region 4. -/
theorem rootW : ∀ j < 4, (2696 + 8 * j, Sym.load 4 (8 * j) 8) ∈ outW := by decide +kernel

/-- `standard(dim)`'s evaluations, `dim ≥ 1`, are some. -/
theorem nttEvals_pos {dim : Nat} (h : 0 < dim) : 0 < (nttEvals dim).length := by
  obtain ⟨n, rfl⟩ : ∃ n, dim = n + 1 := ⟨dim - 1, by omega⟩
  rw [nttEvals, List.range_succ_eq_map, List.flatMap_cons, List.length_append]
  simp [evalRow]

end

/-- **A result's word a leaf wrote**, `j` bytes into the frame slot `o` (region 0 the frame from `fragBase`). -/
theorem usize_out [Kraken.Labels] {env : Env} {Sy : SState} {m m0 : MachineData} (hm : Match env Sy m)
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) {o j v : Nat} {x : Sym}
    (hw : ∀ t < 8, findWrite 0 (o + 8 + j + t) Sy.mem = some (x, t)) (ho : o + j + 16 ≤ 2896)
    (hx : x.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) : UsizeAt m.dmem (off (frameAt m0 o) j) v := by
  rw [off_frame, ← fragBase_frame m0 (o := o + j) rfl]
  exact usize_sym hm h0 (by omega) (by rw [show o + j + 8 = o + 8 + j by omega]; exact hw) hx hv

/-! ## The blocks handed out -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **A block handed out along the fragment is fresh** at the end: its bytes were the runtime's or unmapped at the
start, so none is on the start's stack, and it is live, so none is the runtime's. -/
theorem fresh_of_freshK (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    {b : BitVec 64 × Nat} (hf : FreshK σ0 σ m0 b d) : Fresh S σ0 σ m0 d b.1 b.2 := by
  obtain ⟨hlive, hnl, hmap, hnw, hby⟩ := hf
  obtain ⟨⟨hS0, h8, hsm⟩, -, -, hro, -, -⟩ := h.2.2.2.1
  have hn : b.2 ≤ 2 ^ 64 := by unfold NoWrap at hnw; omega
  refine ⟨⟨hmap, hnw, fun i hi => ⟨(hby i hi).elim .inl fun h1 => .inr (.inl h1),
    live_not_own hrt.1.2.1 hlive (inRange_add b.1 hi hn), fun hs => ?_⟩⟩, hlive, hnl⟩
  rcases hby i hi with h1 | h1
  · exact hro _ hs h1
  · have hsub := Fragment.sub_toNat hS0
    obtain ⟨j, hj, he⟩ := Fragment.off_of_inRange
      (show NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) by unfold NoWrap; rw [hsub]; omega) hs
    have := hsm j hj
    rw [← he] at this
    unfold Unm at h1
    rw [Option.isNone_iff_eq_none.mp h1] at this
    cases this

/-- **A frame byte the fragment writes** is the start's stack (the callees' return slot) or one of
`CommitPost`'s regions: a result's field or a clobbered slot. -/
theorem slotW_post (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {a : BitVec 64}
    (ha : SlotW m0 a) : DispatchMem S σ0 pool wp T sc m0 a ∨ InRegions (proveCommitLoc.results m0) a ∨
      InRegions (proveCommitLoc.frame m0) a := by
  rcases ha with ha | ⟨r, hr, ha⟩
  · refine .inl (.inl ?_)
    have hS0 : S ≤ (rspOf m0).toNat := h.2.2.2.1.1.1
    have hl := (rspOf m0).isLt
    have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
    have hsub := Fragment.sub_toNat hS0
    rw [inRange_iff (by rw [hfb]; omega), hfb] at ha
    unfold scratch
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    omega
  · rcases List.mem_append.mp hr with hr | hr
    · exact .inr (.inr ⟨r, hr, ha⟩)
    · exact .inr (.inl ⟨r, hr, ha⟩)

/-- A live-in frame word as its ghost holds it. -/
theorem frameWord_ofNat (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {o : Nat}
    (ho : o + 8 ≤ 2888) : BitVec.ofNat 64 (frameWord m0 o) = word m0.dmem (frameAt m0 o) := by
  rw [← word_frameAt h.2.2.1.2.2.1 ho, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ## The stop -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- The codeword's clauses of `CommitPost` at `d`, its buffer handed out since `σ0` to `σ`. -/
def CodewordPost (S : Nat) (σ0 σ : RtState) (m0 : MachineData) (msg : List K) (d : MachineData) : Prop :=
  CodewordAt d.dmem (frameAt m0 2720) (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0)
      (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6))) msg ∧
    ∀ b ∈ (CodewordBuf d.dmem (frameAt m0 2720)).toList, ∃ n, b.2 ≤ n ∧ Fresh S σ0 σ m0 d b.1 n

/-- **The root at `2688`**: the tree's last node, copied from region 4 (`RootG`). -/
theorem root_post (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {X : Bool → Nat → RtState →
    (Nat → BitVec 64 × Nat) → MachineData → Prop} {A : Cut2} (hArs : A.rs = rsL ++ [(59, 32)])
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A
      (fun g d => PX rt S σ0 T pool wp cell sc m0 msg X g d ∧ RootG g) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy s.data)
    (W : ∀ {o : Nat} {x : Sym}, (o, x) ∈ outW → ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (x, t)) :
    DigestsAt s.data.dmem (frameAt m0 2688) [treeRoot (codeLogOf m0)
      (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)] := by
  have hrs : A.rs[0]? = some (17, 2888 + 8) := by rw [hArs]; rfl
  have h0 := Fragment.region0 hA hrs st.data
  have fa : ∀ o, Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8) = frameAt m0 o := fun o => fragBase_frame m0 rfl
  obtain ⟨-, -, -, -, -, -, -, σ, lines, -, -, -, -, ⟨t0, hct0, hN0, hc0, hn0, h580, n0, hle0, hfd0⟩, -⟩ := hA.p.1
  have hcN : t0.cut ≤ codeLogOf m0 := by rw [hc0]; unfold cutOf; split <;> omega
  show DigestsAt s.data.dmem (frameAt m0 2688) [treeRoot (codeLogOf m0)
    (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)]
  have hnodes := ProverAsm.Contract.Commit.Equiv.cutTreeNodes_eq t0 _ _ hN0 hcN hn0
  obtain ⟨pre, hpre⟩ := ProverAsm.Contract.Commit.Equiv.cutNodes_eq_append_root (codeLogOf m0) t0.cut
    (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) hcN
  generalize treeRoot (codeLogOf m0) (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) = r
    at hpre ⊢
  have hd := hct0.2.1
  rw [hnodes, hpre] at hd
  have hlast := digests_last hd
  have hlen0 : (cutTreeNodes t0).length = pre.length + 1 := by
    rw [hnodes, hpre, List.length_append]; rfl
  have hnw0 : n0 ≤ 2 ^ 64 := by have := hfd0.1.2.1; unfold NoWrap at this; omega
  have h58' : (g 58).toNat = pre.length + 1 := by
    rw [h580, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hlen0]
  obtain ⟨-, h59⟩ := hA.p.2
  have e59 : g 59 = g 57 + BitVec.ofNat 64 (32 * pre.length) := by rw [h59, h58', Nat.add_sub_cancel]
  have hb4 : (A.envAt k g st.data).base 4 = g 59 :=
    Env.base_eq (b := g 59) (n := 32) (by show (A.regions g)[4]? = _; rw [Cut.regions_get, hArs]; rfl)
  refine ⟨by simpa using noWrap_slot h (o := 2688) (n := 32) (by decide) (by decide), fun i hi => ?_⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hi ⊢
  have hi' : i < 32 := by rwa [ProverAsm.Commit.X64.Finish.length_digestBytes] at hi
  obtain ⟨j, tt, ht, rfl⟩ : ∃ j tt, tt < 8 ∧ i = 8 * j + tt :=
    ⟨i / 8, i % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod i 8).symm⟩
  have hw := rootW j (by omega)
  have hsrc : st.data.dmem.get? (g 59 + BitVec.ofNat 64 (8 * j + tt)) =
      some (LeanVM.Protocol.KeccakHash.digestBytes r)[8 * j + tt] := by
    rw [e59]
    exact hlast _ hi
  have hc := byte_copy hm h0 (o := 2696 + 8 * j) (by omega) (W hw) ht (by
    rw [hb4]; show (st.data.dmem.get? _).isSome; rw [hsrc]; rfl)
  have ea : Fragment.fragBase m0 + BitVec.ofNat 64 (2696 + 8 * j) + BitVec.ofNat 64 tt =
      frameAt m0 2688 + BitVec.ofNat 64 (8 * j + tt) := by
    rw [show 2696 + 8 * j = (2688 + 8 * j) + 8 by omega, fa, ← off_frame]
    exact addr_add _ _ _
  rw [← ea, hc, hb4]
  exact hsrc

/-- **The stop**, from the root's load `A` (`cY`, `cY2`) by a walk that copies the results (`wY`, `wY2`): the facts
at the cut and the copies give `CommitPost`, the codeword's clauses `hcw` given from its words `ws`. -/
theorem post_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {X : Bool → Nat → RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop} (hX : XKeep σ0 m0 X) {A : Cut2}
    (hArs : A.rs = rsL ++ [(59, 32)]) (hdirty : A.dirty = dirtyF)
    (hw128 : (⟨0, 128, 8, .var 25⟩ : Write) ∈ A.words) (hw168 : (⟨0, 168, 8, .var 23⟩ : Write) ∈ A.words)
    {g : Nat → BitVec 64} {st s : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A
      (fun g d => PX rt S σ0 T pool wp cell sc m0 msg X g d ∧ RootG g) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy s.data) (rsp : Sy.reg .rsp = some (.ptr 0 8))
    (rbp : Sy.reg .rbp = some (.var 28)) (r13 : Sy.reg .r13 = some (.var 22))
    (r14 : Sy.reg .r14 = some (.var 24)) {ws : List (Nat × Sym)} (hws : WordsIs Sy (outW ++ ws) = true)
    (hun : Untouched Sy [128, 168] = true) (hwr : writesWithin Sy limY = true)
    (hcw : ∀ deferred deep maxG σ lines, PlanG m0 (g 38).toNat g deferred deep maxG →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 s.data → X deferred deep σ lines s.data →
      CodewordPost S σ0 σ m0 msg s.data) :
    CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data := by
  have hrs : A.rs[0]? = some (17, 2888 + 8) := by rw [hArs]; rfl
  have h0 := Fragment.region0 hA hrs st.data
  have hF := h.2.2.1
  have hmap0 : Mapped m0.dmem (rspOf m0) 2888 := hF.2.2.1
  have hk : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hwr
  have W : ∀ {o : Nat} {x : Sym}, (o, x) ∈ outW → ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (x, t) :=
    fun hw => WordsIs.get hws (List.mem_append_left _ hw)
  have fa : ∀ o, Fragment.fragBase m0 + BitVec.ofNat 64 (o + 8) = frameAt m0 o := fun o => fragBase_frame m0 rfl
  -- a word of the results the walk wrote, of value `v`
  have U : ∀ {o j v : Nat} {x : Sym}, (o + 8 + j, x) ∈ outW → o + j + 16 ≤ 2896 →
      x.eval (A.envAt k g st.data) = BitVec.ofNat 64 v → v < 2 ^ 64 → UsizeAt s.data.dmem (off (frameAt m0 o) j) v :=
    fun hw ho hx hv => usize_out hm h0 (W hw) ho hx hv
  -- a frame word of the slot `o` of `n` bytes, apart from the walk's writes, as at the cut
  have back : ∀ {o n j v : Nat}, LimApart o n limY = true → o + n ≤ 2888 → j + 8 ≤ n →
      UsizeAt s.data.dmem (off (frameAt m0 o) j) v → UsizeAt st.data.dmem (off (frameAt m0 o) j) v :=
    fun {o n j v} hl hon hj hu => ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
      have hn : n ≤ 2 ^ 64 := by have := hF.2.1; unfold NoWrap at this; omega
      refine (hs1 _ fun hw => (lim_frame h h0 hon hl hw).2 ?_).symm
      show InRange (frameAt m0 o) n (frameAt m0 o + BitVec.ofNat 64 j + BitVec.ofNat 64 i)
      rw [addr_add]
      exact inRange_add _ (by omega) hn
  -- a word the walk copied from the slot `src` of `n` bytes
  have C : ∀ {src dst n j v : Nat}, LimApart src n limY = true → src + n ≤ 2888 → j + 8 ≤ n →
      dst + j + 16 ≤ 2896 → (dst + 8 + j, Sym.load 0 (src + 8 + j) 8) ∈ outW →
      UsizeAt s.data.dmem (off (frameAt m0 src) j) v → UsizeAt s.data.dmem (off (frameAt m0 dst) j) v :=
    fun {src dst n j v} hl hon hj hd hw hu => by
      have hst := back hl hon hj hu
      rw [off_frame, ← fa, show src + j + 8 = src + 8 + j by omega] at hst
      exact U hw hd (ProverAsm.Bus.X64.Coarsen.load_usize h0 hst) hst.1
  have hG := hA.p.1.1
  have hpx := px_walk h hS hX hA hrs hA.p.1 hm hwr (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, deferred, deep, maxG, hpl, σ, lines, ev, tb, hrt, ⟨hN, hft⟩,
    ⟨t, hct, htN, htc, htn, h58, hex⟩, hx⟩ := hpx
  obtain ⟨n, hle, hfd⟩ := hex
  have hlen : nLanesOf m0 = msg.length / 2 ^ (proveCommitLoc.logN m0 - 6) := by
    unfold nLanesOf; rw [h.2.2.2.2.2.2.2.2.2.2.1]
  have hρ1 := (plan_vals h).2.2.1
  have hN1 : 1 ≤ codeLogOf m0 := by unfold codeLogOf; omega
  have hcN : ∀ {t : CutTree}, t.cut = cutOf (codeLogOf m0) → t.cut ≤ codeLogOf m0 := fun hc => by
    rw [hc]; unfold cutOf; split <;> omega
  obtain ⟨hcw1, hcw2⟩ := hcw deferred deep maxG σ lines hpl hrt hx
  refine ⟨σ, ev, tb, g 57, ?rsp, ?regs, ?slots, ⟨lines, hrt⟩, fun p hp => hk p (hA.kept p hp), ?same, ?root, ?ntt,
    ?fev, ?ftb, by rw [← hlen]; exact hcw1, hcw2, ?rw, ?tree, ?nodes⟩
  case rsp =>
    show reg s.data .rsp = reg m0 .rsp
    rw [reg_frame hA hrs hm rsp (o := 0) rfl]
    exact BitVec.add_zero _
  case regs =>
    intro r hr
    simp only [proveCommitLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · refine (hm.regs _ _ rbp).trans ?_
      show g 28 = BitVec.ofNat 64 (frameWord m0 1696)
      rw [hG.1 28 (by omega) (by omega), frameWord_ofNat h (by omega)]
      rfl
    · refine (hm.regs _ _ r13).trans ?_
      show g 22 = BitVec.ofNat 64 (frameWord m0 136)
      rw [hG.1 22 (by omega) (by omega), frameWord_ofNat h (by omega)]
      rfl
    · refine (hm.regs _ _ r14).trans ?_
      show g 24 = BitVec.ofNat 64 (frameWord m0 1840)
      rw [hG.1 24 (by omega) (by omega), frameWord_ofNat h (by omega)]
      rfl
  case slots =>
    intro x hx
    simp only [proveCommitLoc, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have u := ProverAsm.Bus.X64.Coarsen.usize_known hA.m hm h0 (off := 128) (v := .var 25) (by decide) hw128
        (Untouched.get hun (by decide))
      rw [fa 120] at u
      refine ProverAsm.Bus.X64.wordAt_of_usizeAt ?_
      show UsizeAt _ _ (frameWord m0 1992)
      have e : (Sym.var 25).eval (A.envAt k g st.data) = g 25 := rfl
      rwa [e, hG.1 25 (by omega) (by omega), show startG m0 25 = word m0.dmem (frameAt m0 1992) from rfl,
        word_frameAt hmap0 (by omega)] at u
    · have u := ProverAsm.Bus.X64.Coarsen.usize_known hA.m hm h0 (off := 168) (v := .var 23) (by decide) hw168
        (Untouched.get hun (by decide))
      rw [fa 160] at u
      refine ProverAsm.Bus.X64.wordAt_of_usizeAt ?_
      show UsizeAt _ _ (frameWord m0 1832)
      have e : (Sym.var 23).eval (A.envAt k g st.data) = g 23 := rfl
      rwa [e, hG.1 23 (by omega) (by omega), show startG m0 23 = word m0.dmem (frameAt m0 1832) from rfl,
        word_frameAt hmap0 (by omega)] at u
  case same =>
    intro a ha
    have hst : st.data.dmem.get? a = m0.dmem.get? a := hA.frame a fun hx => ha (by
      rcases hx with hx | hx | hx | hx
      · exact slotW_post h hS (slotW_of_inLim hF.1 hF.2.1 h0 (by rw [hdirty]; decide) hx)
      · exact hx.elim
      · exact .inl hx.1
      · exact .inl (.inr (.inr (.inl hx))))
    exact (hs1 a fun hx => ha (slotW_post h hS (slotW_of_inLim hF.1 hF.2.1 h0 (by decide) hx))).trans hst
  case root => exact root_post h hArs hA hm (fun hw => WordsIs.get hws (List.mem_append_left _ hw))
  case ntt =>
    refine NttAt.move hN fun j hj v hu => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact C (src := 1712) (n := 48) (by decide) (by decide) (by decide) (by decide) (by decide) hu
  case fev =>
    exact fresh_of_freshK h hrt (hft _ List.mem_cons_self
      (Nat.mul_pos (by decide) (nttEvals_pos hN1))).1
  case ftb =>
    exact fresh_of_freshK h hrt (hft _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (Nat.mul_pos (by decide) hN1)).1
  case rw =>
    show UsizeAt s.data.dmem (frameAt m0 2880) (X64.rowWordsOf (msg.length / 2 ^ (proveCommitLoc.logN m0 - 6)))
    rw [← hlen, ← off_zero (frameAt m0 2880)]
    exact U (o := 2880) (j := 0) (x := .var 33) (by decide) (by decide) hG.2.2.2
      (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide))
  case tree =>
    have hct' : CutTreeModelAt s.data.dmem (frameAt m0 2840) (g 57) t := by
      refine CutTreeModelAt.move hct fun j hj v hu => ?_
      obtain ⟨⟨cap, -, u8, u16, -⟩, -⟩ := hct
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact C (src := 240) (n := 40) (by decide) (by decide) (by decide) (by decide) (by decide) hu
      · rw [usize_unique hu u8]
        exact U (x := .var 57) (by decide) (by decide) (by show g 57 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) (g 57).isLt
      · rw [usize_unique hu u16]
        exact U (x := .var 58) (by decide) (by decide) h58 u16.1
      · exact C (src := 240) (n := 40) (by decide) (by decide) (by decide) (by decide) (by decide) hu
      · exact C (src := 240) (n := 40) (by decide) (by decide) (by decide) (by decide) (by decide) hu
    have := ProverAsm.Contract.Commit.Equiv.cutTreeModelAt_cutTreeAt _ _ _ t (codeLogOf m0)
      (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) htN (hcN htc) htn hct'
    rwa [htc] at this
  case nodes =>
    refine ⟨n, ?_, hfd⟩
    show 32 * (cutNodes (codeLogOf m0) (cutOf (codeLogOf m0))
      (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)).length ≤ n
    rw [← htc, ← ProverAsm.Contract.Commit.Equiv.cutTreeNodes_eq t _ _ htN (hcN htc) htn]
    exact hle


/-- **The plan's words at `2728`**: `log_d`, `num_ntts`, `start`, `deep_start`, `max_g`. -/
theorem plan_post (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env} {Sy : SState}
    {m : MachineData} (hm : Match env Sy m) (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8))
    {ws : List (Nat × Sym)} (hws : WordsIs Sy (outW ++ ws) = true) {g : Nat → BitVec 64} (hg : ∀ j, env.vars j = g j)
    {b deep maxG : Nat} {deferred : Bool} (hpl : PlanG m0 b g deferred deep maxG) :
    UsizeAt m.dmem (off (frameAt m0 2720) 8) (codeLogOf m0) ∧ UsizeAt m.dmem (off (frameAt m0 2720) 16) (rwOf m0) ∧
      UsizeAt m.dmem (off (frameAt m0 2720) 24) (proveCommitLoc.rate m0) ∧
      UsizeAt m.dmem (off (frameAt m0 2720) 32) deep ∧ UsizeAt m.dmem (off (frameAt m0 2720) 40) (g 56).toNat := by
  obtain ⟨-, h57, -, -, h64, -, -⟩ := plan_vals h
  obtain ⟨g52, g53, g54, g55, -, hsd, hdN, -⟩ := hpl
  have W : ∀ {o : Nat} {x : Sym}, (o, x) ∈ outW → ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (x, t) :=
    fun hw => WordsIs.get hws (List.mem_append_left _ hw)
  have hρ : proveCommitLoc.rate m0 ≤ codeLogOf m0 := by unfold codeLogOf; omega
  exact ⟨usize_out hm h0 (x := .var 52) (W (by decide)) (by decide) ((hg 52).trans g52) (by omega),
    usize_out hm h0 (x := .var 53) (W (by decide)) (by decide) ((hg 53).trans g53) (by omega),
    usize_out hm h0 (x := .var 54) (W (by decide)) (by decide) ((hg 54).trans g54) (by omega),
    usize_out hm h0 (x := .var 55) (W (by decide)) (by decide) ((hg 55).trans g55) (by omega),
    usize_out hm h0 (x := .var 56) (W (by decide)) (by decide)
      ((hg 56).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])) (g 56).isLt⟩

/-- The lanes of the window of the whole domain are `CommitPost`'s. -/
theorem lane_whole (m0 : MachineData) (msg : List K) (buf : BitVec 64) :
    (keepArgs m0 msg 0 1 buf).lane = laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6)) := by
  show laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)) = _
  rw [show codeLogOf m0 - proveCommitLoc.rate m0 = proveCommitLoc.logN m0 - 6 by unfold codeLogOf; omega]

/-- **The codeword keeping the buffer** at `2720`: the tag the defer flag, the plan, the buffer's `Vec` with all
`2^N` rows, before the deep layers or the codeword itself; the buffer handed out along the fragment. -/
theorem codeword_kept (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env} {Sy : SState}
    {m : MachineData} (hm : Match env Sy m) (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8))
    (hws : WordsIs Sy (outW ++ keptOutW) = true) {g : Nat → BitVec 64} (hg : ∀ j, env.vars j = g j)
    (h43 : g 43 = BitVec.ofNat 64 (winWords m0 (g 38).toNat)) {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 m) {deferred : Bool} {deep maxG : Nat}
    (hpl : PlanG m0 (g 38).toNat g deferred deep maxG) (hx : XC σ0 T m0 msg g deferred deep σ lines m) :
    CodewordPost S σ0 σ m0 msg m := by
  obtain ⟨-, h57, -, hrw8, hrw64, -, -⟩ := plan_vals h
  obtain ⟨h38, h50, hrows, hfb, -, hal, hnz⟩ := hx
  obtain ⟨u8, u16, u24, u32, u40⟩ := plan_post h hm h0 hws hg hpl
  obtain ⟨-, -, -, -, -, hsd, hdN, -⟩ := hpl
  have W : ∀ {o : Nat} {x : Sym}, (o, x) ∈ outW ++ keptOutW → ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (x, t) :=
    fun hw => WordsIs.get hws hw
  have hW : winWords m0 (g 38).toNat = 2 ^ codeLogOf m0 * rwOf m0 := by rw [h38]; simp [winWords]
  have hnw : NoWrap (g 42) (8 * (2 ^ codeLogOf m0 * rwOf m0)) := by rw [← hW]; exact hfb.2.2.2.1
  have hW61 : 2 ^ codeLogOf m0 * rwOf m0 < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_left ((Nat.le_trans (Nat.le_add_left _ _) hnw).trans
      (by decide : 2 ^ 64 ≤ 8 * 2 ^ 61)) (by decide)) (by decide)
  have hW64 : 2 ^ codeLogOf m0 * rwOf m0 < 2 ^ 64 := Nat.lt_trans hW61 (by decide)
  have hpos : 0 < 2 ^ codeLogOf m0 * rwOf m0 := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have e43 : (Sym.var 43).eval env = BitVec.ofNat 64 (2 ^ codeLogOf m0 * rwOf m0) := by
    rw [← hW]; exact (hg 43).trans h43
  have u56 : UsizeAt m.dmem (off (frameAt m0 2720) 56) (g 42).toNat :=
    usize_out hm h0 (x := .var 42) (W (by decide)) (by decide)
      ((hg 42).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])) (g 42).isLt
  have u64 : UsizeAt m.dmem (off (frameAt m0 2720) 64) (2 ^ codeLogOf m0 * rwOf m0) :=
    usize_out hm h0 (x := .var 43) (W (by decide)) (by decide) e43 hW64
  have hvec : ∀ n, n = 2 ^ codeLogOf m0 * rwOf m0 → VecAt m.dmem (off (frameAt m0 2720) 48) (g 42) n := fun n hn => by
    subst hn
    refine ⟨_, usize_out hm h0 (x := .var 43) (W (by decide)) (by decide) e43 hW64, ?_, ?_, le_rfl, hW61, hnz, hal⟩
    · rw [ProverAsm.Commit.X64.Finish.off_off]; exact u56
    · rw [ProverAsm.Commit.X64.Finish.off_off]; exact u64
  have hrows' : ∀ r < 2 ^ codeLogOf m0, ∀ l < rwOf m0, BytesAt m.dmem (off (g 42) (8 * (r * rwOf m0 + l)))
      (if deferred = true then beforeDeepAt (codeLogOf m0) (proveCommitLoc.rate m0) deep
          (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6))) r l
        else codewordAt (codeLogOf m0) (proveCommitLoc.rate m0)
          (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6))) r l).toBytes := fun r hr l hl => by
    have := hrows r hr l hl
    rwa [lane_whole] at this
  have htag : UsizeAt m.dmem (frameAt m0 2720) (if deferred = true then 1 else 0) := by
    rw [← off_zero (frameAt m0 2720)]
    exact usize_out hm h0 (x := .var 50) (W (by decide)) (by decide) ((hg 50).trans h50) (by split <;> decide)
  have w0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt htag).2
  refine ⟨⟨u8, u16, u24, deep, (g 56).toNat, u32, u40, hsd, hdN, ?_⟩, ?_⟩
  · cases deferred with
    | false =>
      rw [ite_eq_right (show ¬(false = true) by decide)] at htag
      refine .inl ⟨htag, g 42, hvec _ (List.length_ofFn), ksAt_ofFn (f := fun r l => codewordAt (codeLogOf m0)
        (proveCommitLoc.rate m0) (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6))) r l) hnw
        fun r hr l hl => by have := hrows' r hr l hl; rwa [ite_eq_right (show ¬(false = true) by decide)] at this⟩
    | true =>
      rw [ite_eq_left rfl] at htag
      refine .inr (.inl ⟨htag, g 42, _, ⟨hvec _ (List.length_ofFn), ksAt_ofFn (f := fun r l => beforeDeepAt
        (codeLogOf m0) (proveCommitLoc.rate m0) deep
        (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (proveCommitLoc.logN m0 - 6))) r l) hnw
        fun r hr l hl => by have := hrows' r hr l hl; rwa [ite_eq_left rfl] at this⟩,
        by rw [List.length_ofFn]; exact hpos, fun r hr l hl => ?_⟩)
      have hrl : r * rwOf m0 + l < 2 ^ codeLogOf m0 * rwOf m0 := by
        have := Nat.mul_le_mul_right (rwOf m0) (show r + 1 ≤ 2 ^ codeLogOf m0 by omega)
        rw [Nat.succ_mul] at this
        omega
      have hd : (r * rwOf m0 + l) / rwOf m0 = r := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hl, Nat.add_zero]
      have hmd : (r * rwOf m0 + l) % rwOf m0 = l := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
      rw [List.length_ofFn, Nat.mod_eq_of_lt hrl, getD_ofFn _ hrl]
      dsimp only
      rw [hd, hmd]
  · intro b hb
    have hne : (if deferred = true then 1 else 0) ≠ 2 := by split <;> decide
    unfold CodewordBuf at hb
    rw [w0, ite_eq_right hne, (ProverAsm.Bus.X64.wordAt_of_usizeAt u56).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt u64).2,
      BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    simp only [Option.toList_some, List.mem_singleton] at hb
    subst hb
    refine ⟨_, le_rfl, ?_⟩
    have := fresh_of_freshK (S := S) h hrt hfb
    rwa [hW] at this

/-- **The codeword keeping nothing** at `2720`: the tag `2`, the plan, and `n_lanes`. -/
theorem codeword_nothing (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {env : Env}
    {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2888 + 8)) (hws : WordsIs Sy (outW ++ nothingOutW) = true)
    {g : Nat → BitVec 64} (hg : ∀ j, env.vars j = g j) (hG : GhostN m0 g) {σ : RtState} {b : Nat} {deferred : Bool}
    {deep maxG : Nat} (hpl : PlanG m0 b g deferred deep maxG) : CodewordPost S σ0 σ m0 msg m := by
  obtain ⟨-, -, -, -, -, hnl1, hnl64⟩ := start_vals h
  obtain ⟨u8, u16, u24, u32, u40⟩ := plan_post h hm h0 hws hg hpl
  obtain ⟨-, -, -, -, -, hsd, hdN, -⟩ := hpl
  have W : ∀ {o : Nat} {x : Sym}, (o, x) ∈ outW ++ nothingOutW → ∀ t < 8, findWrite 0 (o + t) Sy.mem = some (x, t) :=
    fun hw => WordsIs.get hws hw
  have htag : UsizeAt m.dmem (frameAt m0 2720) 2 := by
    rw [← off_zero (frameAt m0 2720)]
    exact usize_out hm h0 (x := .lit 2) (W (by decide)) (by decide) rfl (by decide)
  refine ⟨⟨u8, u16, u24, deep, (g 56).toNat, u32, u40, hsd, hdN, .inr (.inr ⟨htag, nLanesOf m0,
    usize_out hm h0 (x := .var 32) (W (by decide)) (by decide) ((hg 32).trans hG.2.2.1) (Nat.lt_of_le_of_lt hnl64 (by decide)),
    fun t => by rw [lane_whole m0 msg 0 |>.symm]; rfl⟩)⟩, ?_⟩
  intro b hb
  unfold CodewordBuf at hb
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt htag).2] at hb
  simp at hb


/-- **From `cY`: the results' copies**, the codeword keeping the buffer, to the stop with `CommitPost`. -/
theorem cY_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY (PYC rt S σ0 T pool wp cell sc m0 msg) g st) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 3673) ∧
      CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) st := by
  obtain ⟨-, -, v43, _, _, _, -, _, _, _, _, -, -, -, ⟨h38, -, -, hfb, -, -⟩⟩ := hA.p.1
  have hn8 : 8 * winWords m0 0 ≤ 2 ^ 64 := by
    have := hfb.2.2.2.1; rw [h38] at this; unfold NoWrap at this; omega
  have hA' : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY
      (fun g' d => PX rt S σ0 T pool wp cell sc m0 msg (XC σ0 T m0 msg g) g' d ∧ RootG g') g st :=
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  have h0 := Fragment.region0 hA (show cY.rs[0]? = some (17, 2888 + 8) from rfl) st.data
  obtain ⟨⟨rsp, rbp, r13, r14, hws, hun, hwr⟩, -⟩ := wY_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wY ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cY.envAt k g st.data) wY.S0 s.data := hm
  replace hpc : s.pc = Host.addrOf (k + 3673) := hpc
  exact .done _ ⟨hpc, post_leaf h hS (xKeepC g hn8) rfl rfl (by decide) (by decide) hA' hm rsp rbp r13 r14 hws hun
    hwr fun _ _ _ _ _ hpl hrt hx => codeword_kept h hm h0 hws (fun _ => rfl) v43 hrt hpl hx⟩

/-- **From `cY2`: the results' copies**, the plan keeping nothing, to the stop with `CommitPost`. -/
theorem cY2_step (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY2 (PY2 rt S σ0 T pool wp cell sc m0 msg) g st) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 3673) ∧
      CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) st := by
  have hG := hA.p.1.1
  have hA' : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cY2
      (fun g' d => PX rt S σ0 T pool wp cell sc m0 msg (fun _ _ _ _ _ => True) g' d ∧ RootG g') g st :=
    ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  have h0 := Fragment.region0 hA (show cY2.rs[0]? = some (17, 2888 + 8) from rfl) st.data
  obtain ⟨-, ⟨rsp, rbp, r13, r14, hws, hun, hwr⟩⟩ := wY_ok
  refine At2.walk (cuts := cuts) (jt := jt) hp hA wY2 ⟨trivial, trivial⟩ ⟨fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  replace hm : Match (cY2.envAt k g st.data) wY2.S0 s.data := hm
  replace hpc : s.pc = Host.addrOf (k + 3673) := hpc
  exact .done _ ⟨hpc, post_leaf h hS (fun _ _ _ _ _ _ hx _ _ => hx) rfl rfl (by decide) (by decide) hA' hm rsp rbp
    r13 r14 hws hun hwr fun _ _ _ _ _ hpl _ _ => codeword_nothing h hm h0 hws (fun _ => rfl) hG hpl⟩


#guard_axioms cY_step
#guard_axioms cY2_step
end

end

end ProverAsm.Commit.X64.Keep
