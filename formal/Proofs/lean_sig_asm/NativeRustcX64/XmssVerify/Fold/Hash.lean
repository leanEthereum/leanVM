module

public import Bridge.NativeRustcX64.Code.Common.Finalize.Names
public import Bridge.NativeRustcX64.Code.Common.Memcpy.Names
public import Bridge.NativeRustcX64.Code.Common.Update.Names

public import NativeRustcX64.XmssVerify.Fold.Head

/-!
# A level's hash and its end (x86-64)

From `b54` (`AtHead`): the hasher at `2736` updated with `P` (`b54`), the node's address (`b55`)
and the children (`b56`), and finalized to `304` (`b57`): the hash of `P | A | children` there at
`b58` (`hash`, to `AtTest`). Each block only sets a call's arguments, then calls (`hashCall`); a
call changing scratch keeps the frame, what the fold keeps and the level's registers
(`base_of_call`). `b58` puts the node, the hash's first 20 bytes, in its places and loops back to
`b53` for the next level, or on to `b59` after the last (`tail`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **At the loop's end `b58`**: the hash of the node's input from `cur` at `304`. -/
def AtTest (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 20 ∧ r.Frame m ∧ Kept r m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 304) (Keccak.hashBytes (r.pp ++ r.nodeAdrs z ++ r.children cur z))

/-- **At the comparison `b59`**: the node `node` in its places. -/
def AtCmp (r : Run) (node : List UInt8) (m : MachineData) : Prop :=
  node.length = 20 ∧ r.Frame m ∧ r.Inputs m ∧ Holds r m nodeLocs node 0

end

public section

/-- Mapped bytes are what `bytesOf` reads. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hv]
  rfl

section
variable [Labels] {r : Run}

/-- **A call changing scratch** (`.. 152` or `200 .. 4336`) keeps the frame, what the fold
keeps and the level's registers. -/
theorem base_of_call (hpre : r.Pre) {z : Nat} {m₁ m₂ : MachineData} (hc : r.AtCall m₁)
    (hK : Kept r m₁) (g : Regs r z m₁) (hS : Saved m₁ m₂)
    (hsp : rspOf m₂ = rspOf m₁ + 8#64) {a n N : Nat}
    (ha : a + n ≤ 152 ∨ 200 ≤ a ∧ a + n ≤ 4336)
    (hN : N ≤ finalizeStack) (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) :
    r.Frame m₂ ∧ Kept r m₂ ∧ Regs r z m₂ :=
  ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout,
    kept_call hpre hc hK ha hN hout, Regs.of_saved hS g⟩

/-- A hasher after a call changing the `n` bytes at `a`, that `update` filled. -/
theorem hasherAt_of_update (hpre : r.Pre) {m₁ m₂ : MachineData} (hF : r.Frame m₂) {a : Nat}
    (ha : a + 344 ≤ 6648) {x : List UInt8} (h : HasherAt r m₁ a x) {b n : Nat} {bs : List UInt8}
    (hb : BytesAt m₁.dmem (r.off b) bs) (hl : bs.length = n)
    (hup : ∀ x, Keccak.HasherHolds (bytesOf m₁.dmem (r.off a) 344) x →
      Keccak.HasherHolds (bytesOf m₂.dmem (r.off a) 344) (x ++ bytesOf m₁.dmem (r.off b) n)) :
    HasherAt r m₂ a (x ++ bs) := by
  have := hup x h.holds
  rw [← hl, bytesOf_of_bytesAt hb] at this
  exact ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF.2.2.2 ha).1, this⟩

end

variable [Host] {r : Run}

/-- **A block setting a call's arguments, then the call**: the block runs from `hashS` and writes
only the return address; at the call, the frame's bytes, what the fold keeps and the level's
registers kept; the callee's contract to its return at `j'`. -/
theorem hashCall (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') {S' : SState} {l : Label}
    (hx : exec ds hashS = some (S', .call l)) (hmem : S'.mem = [⟨1, 8, 8, .retAddr⟩])
    {z : Nat} {m : MachineData} (hF : r.Frame m) (hK : Kept r m) (g : Regs r z m)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → r.AtCall m₁ →
      Kept r m₁ → Regs r z m₁ →
      (∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6648 → BytesAt m.dmem (r.off o) bs →
        BytesAt m₁.dmem (r.off o) bs) →
      P m₁ ∧ ∀ m₂, rspOf m₂ = rspOf m₁ + 8#64 → Q m₁ m₂ →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc j'⟩)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8)) := by rfl)
    (h1 : S'.reg .rbx = some (.ptr 0 2736) := by rfl) (h2 : S'.reg .r12 = some (.reg .r12) := by rfl)
    (h3 : S'.reg .r13 = some (.reg .r13) := by rfl) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  subst hj
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  have hm₀ : Match (r.env m (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec) hashS m :=
    r.match_frame hpre hF ⟨known_ptr g.1, trivial⟩ trivial trivial trivial
  refine blk r hp hb (by rintro rfl; cases hx) hx hwf (fun _ _ ↦ rfl) hm₀ fun st hm hpc ↦ ?_
  have hc := Run.AtCall.of_match r hpre hF hm hwf hrsp (by simp [Run.frameWrites, hmem])
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 6648 → BytesAt m.dmem (r.off o) bs →
      BytesAt st.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_kept hpre hm hwf ho hb (by simp [Run.noWriteIn, hmem])
  have hK1 := kept_block hpre hm hwf hK (by simp [Run.noWriteIn, hmem])
  have g1 : Regs r z st.data :=
    ⟨regIs_ptr hm h1, regIs_reg hm h2 g.2.1, regIs_reg hm h3 g.2.2⟩
  obtain ⟨hP, k⟩ := h st.data hm hc hK1 g1 keep
  exact call_then hpc hspec hP fun st' hpc' hsp hq ↦ pc_at hpc' (k st'.data hsp hq)

/-- **`b54` to `b57`**: the node's hash, from `b54` to the loop's end `b58`. -/
theorem hash (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtHead r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b58Offset ∧ AtTest r z cur st.data)
      ⟨m, r.pc b54Offset⟩ := by
  obtain ⟨hz, hcl, hF, hK, g, hA0, hadr, hch⟩ := h
  have hlA := length_nodeAdrs r z
  have hlC := length_children r hz hcl
  -- `b54`: the hasher absorbs `P`
  refine hashCall hp hpre b54_in_code b54_next run_b54 rfl hF hK g hc.update
    fun m₁ hm hc₁ hK₁ g₁ k₁ ↦ ?_
  have r0 : Run.RegIs m₁ .rdi (r.off 2736) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₁ .rsi (r.off 180) := regIs_ptr hm rfl
  have r2 : (reg m₁ .rdx).toNat = 20 := toNat_of_lit hm rfl (by native_decide)
  have hA₁ : HasherAt r m₁ 2736 [] :=
    ⟨List.replicate 344 0, k₁ (by rw [List.length_replicate]; native_decide) hA0, Keccak.holds_new⟩
  refine ⟨r.update_pre hpre hc₁ r0 r1 r2 (by native_decide) (by native_decide) (by native_decide) hA₁.holds_some,
    fun m₂ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₂, hK₂, g₂⟩ := base_of_call hpre hc₁ hK₁ g₁ hS hsp (by native_decide) (by native_decide) hout
  have hA₂ : HasherAt r m₂ 2736 r.pp := by
    simpa using hasherAt_of_update hpre hF₂ (by native_decide) hA₁ (pp_at hK₁.1) (length_pp r) hup
  have kc₂ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2736 → BytesAt m.dmem (r.off o) bs →
      BytesAt m₂.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₁ (by native_decide) (by native_decide) hout (by omega) (by omega)
      (k₁ (by omega) hb)
  -- `b55`: the hasher absorbs the node's address
  refine hashCall hp hpre b55_in_code b55_next run_b55 rfl hF₂ hK₂ g₂ hc.update
    fun m₃ hm hc₃ hK₃ g₃ k₃ ↦ ?_
  have r0 : Run.RegIs m₃ .rdi (r.off 2736) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₃ .rsi (r.off 72) := regIs_ptr hm rfl
  have r2 : (reg m₃ .rdx).toNat = 22 := toNat_of_lit hm rfl (by native_decide)
  have hA₃ := hA₂.keep fun bs hl hb ↦ k₃ (by omega) hb
  have hadr₃ := k₃ (by omega) (kc₂ (by omega) hadr)
  refine ⟨r.update_pre hpre hc₃ r0 r1 r2 (by native_decide) (by native_decide) (by native_decide) hA₃.holds_some,
    fun m₄ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₄, hK₄, g₄⟩ := base_of_call hpre hc₃ hK₃ g₃ hS hsp (by native_decide) (by native_decide) hout
  have hA₄ := hasherAt_of_update hpre hF₄ (by native_decide) hA₃ hadr₃ hlA hup
  have kc₄ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2736 → BytesAt m₂.dmem (r.off o) bs →
      BytesAt m₄.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₃ (by native_decide) (by native_decide) hout (by omega) (by omega)
      (k₃ (by omega) hb)
  -- `b56`: the hasher absorbs the children
  refine hashCall hp hpre b56_in_code b56_next run_b56 rfl hF₄ hK₄ g₄ hc.update
    fun m₅ hm hc₅ hK₅ g₅ k₅ ↦ ?_
  have r0 : Run.RegIs m₅ .rdi (r.off 2736) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₅ .rsi (r.off 1136) := regIs_ptr hm rfl
  have r2 : (reg m₅ .rdx).toNat = 40 := toNat_of_lit hm rfl (by native_decide)
  have hA₅ := hA₄.keep fun bs hl hb ↦ k₅ (by omega) hb
  have hch₅ := k₅ (by omega) (kc₄ (by omega) (kc₂ (by omega) hch))
  refine ⟨r.update_pre hpre hc₅ r0 r1 r2 (by native_decide) (by native_decide) (by native_decide) hA₅.holds_some,
    fun m₆ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₆, hK₆, g₆⟩ := base_of_call hpre hc₅ hK₅ g₅ hS hsp (by native_decide) (by native_decide) hout
  have hA₆ := hasherAt_of_update hpre hF₆ (by native_decide) hA₅ hch₅ hlC hup
  -- `b57`: the hasher finalized to `304`
  refine hashCall hp hpre b57_in_code b57_next run_b57 rfl hF₆ hK₆ g₆ hc.finalize
    fun m₇ hm hc₇ hK₇ g₇ k₇ ↦ ?_
  have r0 : Run.RegIs m₇ .rdi (r.off 304) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₇ .rsi (r.off 2736) := regIs_ptr hm rfl
  have hA₇ := hA₆.keep fun bs hl hb ↦ k₇ (by omega) hb
  refine ⟨r.finalize_pre hpre hc₇ r0 r1 (by native_decide) (by native_decide) (by native_decide) hA₇.holds_some,
    fun m₈ hsp hq ↦ ?_⟩
  obtain ⟨hfin, hout, hS⟩ := r.finalize_out r0 r1 hq
  obtain ⟨hF₈, hK₈, g₈⟩ := base_of_call hpre hc₇ hK₇ g₇ hS hsp (by native_decide) (by native_decide) hout
  rw [Keccak.finalize_eq hA₇.holds] at hfin
  exact .done _ ⟨rfl, hz, hcl, hF₈, hK₈, g₈, hfin⟩

omit [Host] in
/-- `b58`'s test: another level unless `z + 1 = 32`. -/
theorem eval_loop [Labels] {m : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {z : Nat}
    (hz : z < 32) (h : Run.RegIs m .r12 (BitVec.ofNat 64 (z + 1))) :
    (SBool.not (.cmp .eq .W64 (.reg .r12) (.lit 32))).eval (r.env m vars ret) =
      !decide (z + 1 = 32) := by
  have h' : m.regs.get64 .r12 = BitVec.ofNat 64 (z + 1) := h
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Env.ofMachine_regs, h']
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp
  omega

/-- **`b58`**: the new node in its places, R13 the path's next node; back to `b53` for the next
level, or on to `b59` after the last. -/
theorem tail (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {cur : List UInt8} {m : MachineData}
    (h : AtTest r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦
      (z + 1 < 32 ∧ st.pc = r.pc b53Offset ∧ AtLevel r (z + 1) (r.foldStep cur z) st.data) ∨
        (z + 1 = 32 ∧ st.pc = r.pc b59Offset ∧ AtCmp r (r.foldStep cur z) st.data))
      ⟨m, r.pc b58Offset⟩ := by
  obtain ⟨hz, hcl, hF, hK, g, hout⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b58_in_code (List.cons_ne_nil _ _) run_b58 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf rfl (by native_decide)
  have hK' := kept_block hpre hm hwf hK (by native_decide)
  have hl := length_foldStep r cur z
  have hnode : BytesAt m.dmem (r.off 304) (r.foldStep cur z) := by
    rw [foldStep_eq]
    exact take_of_bytesAt hout 20
  have hH := movesFrom_sound hpre hm hwf (srcs := memLocs 304) (dsts := nodeLocs) (by native_decide)
    (holds_memLocs hl hnode)
  have hr13 : Run.RegIs st.data .r13 (r.off (4336 + 20 * (z + 1))) := by
    have h' : m.regs.get64 .r13 = r.off (4336 + 20 * z) := g.2.2
    unfold Run.RegIs reg
    rw [hm.regs .r13 _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
    omega
  have g1 : Run.RegIs st.data .r12 (BitVec.ofNat 64 (z + 1)) := regIs_reg hm rfl g.2.1
  have hpc' := pc_cond hpc
  rw [eval_loop hz g.2.1] at hpc'
  by_cases hz1 : z + 1 = 32
  · simp only [hz1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (Or.inr ⟨hz1, hpc'.trans (by rw [b58_next]), hl, hF', hK'.1, hH⟩)
  · simp only [hz1, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    exact .done _ (Or.inl ⟨by omega, hpc'.trans (labelAt r hp b53_in_code rfl), by omega, hl, hF',
      hK', g1, hr13, hH⟩)

end

end NativeRustcX64.XmssVerifyProof.Fold
