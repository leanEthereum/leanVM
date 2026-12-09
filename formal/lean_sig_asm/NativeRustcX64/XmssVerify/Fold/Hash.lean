module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Update.Names

public import NativeRustcX64.XmssVerify.Fold.Head

/-!
# A level's hash and its end (x86-64)

From `b57` (`AtHead`): the hasher at `2104` updated with `P` (`b57`) and the node's address
(`b58`), copied to `704` (`b59`), the copy updated with the children (`b60`) and finalized to
`2104` (`b61`): the hash of `P | A | children` there at `b62` (`hash`, to `AtTest`). Each block
only sets a call's arguments, then calls (`hashCall`); a call changing scratch keeps the frame,
the inputs, the carried facts and the level's registers (`base_of_call`). `b62` puts the node,
the hash's first 18 bytes, in its places and loops back to `b56` for the next level, or on to
`b63` after the last (`tail`).
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustc.Xmss NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify
  LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **At the loop's end `b62`**: the hash of the node's input from `cur` at `2104`. -/
def AtTest (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ cur.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧ r.Carry m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 2104) (Keccak.hashBytes (r.pp ++ r.nodeAdrs z ++ r.children cur z))

/-- **At the comparison `b63`**: the node `node` in its places. -/
def AtCmp (r : Run) (node : List UInt8) (m : MachineData) : Prop :=
  node.length = 18 ∧ r.Frame m ∧ r.Inputs m ∧ Holds r m nodeLocs node 0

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

/-- **A call changing scratch** (`216 .. 3400`) keeps the frame, the inputs, the carried facts and
the level's registers. -/
theorem base_of_call (hpre : r.Pre) {z : Nat} {m₁ m₂ : MachineData} (hc : r.AtCall m₁)
    (hI : r.Inputs m₁) (hC : r.Carry m₁) (g : Regs r z m₁) (hS : Saved m₁ m₂)
    (hsp : rspOf m₂ = rspOf m₁ + 8#64) {a n N : Nat} (ha : 216 ≤ a) (han : a + n ≤ 3400)
    (hN : N ≤ finalizeStack) (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) :
    r.Frame m₂ ∧ (r.Inputs m₂ ∧ r.Carry m₂) ∧ Regs r z m₂ :=
  ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout,
    kept_call hpre hc hI hC hS ha han hN hout, Regs.of_saved hS g⟩

/-- A hasher after a call changing the `n` bytes at `a`, that `update` filled. -/
theorem hasherAt_of_update (hpre : r.Pre) {m₁ m₂ : MachineData} (hF : r.Frame m₂) {a : Nat}
    (ha : a + 344 ≤ 5688) {x : List UInt8} (h : HasherAt r m₁ a x) {b n : Nat} {bs : List UInt8}
    (hb : BytesAt m₁.dmem (r.off b) bs) (hl : bs.length = n)
    (hup : ∀ x, Keccak.HasherHolds (bytesOf m₁.dmem (r.off a) 344) x →
      Keccak.HasherHolds (bytesOf m₂.dmem (r.off a) 344) (x ++ bytesOf m₁.dmem (r.off b) n)) :
    HasherAt r m₂ a (x ++ bs) := by
  have := hup x h.holds
  rw [← hl, bytesOf_of_bytesAt hb] at this
  exact ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF.2.2.2 ha).1, this⟩

end

variable [Host] {r : Run}

/-- **A block setting a call's arguments, then the call**: the block runs from `S₀` and writes
only the return address; at the call, the frame's bytes, the inputs, the carried facts and the
level's registers kept; the callee's contract to its return at `j'`. -/
theorem hashCall (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') {S₀ S' : SState} {l : Label}
    (hx : exec ds S₀ = some (S', .call l)) (hmem : S'.mem = [⟨1, 8, 8, .retAddr⟩])
    {z : Nat} {m : MachineData} (hF : r.Frame m) (hI : r.Inputs m) (hC : r.Carry m)
    (g : Regs r z m) (hm₀ : Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S₀ m)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → r.AtCall m₁ →
      r.Inputs m₁ → r.Carry m₁ → Regs r z m₁ →
      (∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5688 → BytesAt m.dmem (r.off o) bs →
        BytesAt m₁.dmem (r.off o) bs) →
      P m₁ ∧ ∀ m₂, rspOf m₂ = rspOf m₁ + 8#64 → Q m₁ m₂ →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc j'⟩)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8)) := by rfl)
    (h1 : S'.reg .rbx = some (.ptr 0 2104) := by rfl) (h2 : S'.reg .r12 = some (.reg .r12) := by rfl)
    (h3 : S'.reg .rbp = some (.reg .rbp) := by rfl) (h4 : S'.reg .r15 = some (.ptr 0 90) := by rfl) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  subst hj
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  refine blk r hp hb (by rintro rfl; cases hx) hx hwf (fun _ _ ↦ rfl) hm₀ fun st hm hpc ↦ ?_
  have hc := Run.AtCall.of_match r hpre hF hm hwf hrsp (by simp [Run.frameWrites, hmem])
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 5688 → BytesAt m.dmem (r.off o) bs →
      BytesAt st.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_kept hpre hm hwf ho hb (by simp [Run.noWriteIn, hmem])
  have hIC := kept_block hpre hm hwf hI hC (regIs_ptr hm h4)
    (by simp [Run.noWriteIn, hmem])
  have g1 : Regs r z st.data :=
    ⟨regIs_ptr hm h1, regIs_reg hm h2 g.2.1, regIs_reg hm h3 g.2.2⟩
  obtain ⟨hP, k⟩ := h st.data hm hc hIC.1 hIC.2 g1 keep
  exact call_then hpc hspec hP fun st' hpc' hsp hq ↦ pc_at hpc' (k st'.data hsp hq)

section
variable {z : Nat} {m : MachineData} {ret : BitVec 64}

theorem match_hashS (hpre : r.Pre) (hF : r.Frame m) (hC : r.Carry m) (g : Regs r z m) :
    Match (r.env m (fun _ ↦ 0) ret) hashS m :=
  r.match_frame hpre hF ⟨known_ptr g.1, known_ptr hC.1, trivial⟩ trivial trivial trivial

theorem match_hashS13 (hpre : r.Pre) (hF : r.Frame m) (hC : r.Carry m) (g : Regs r z m)
    (h13 : Run.RegIs m .r13 (r.off 704)) : Match (r.env m (fun _ ↦ 0) ret) hashS13 m :=
  r.match_frame hpre hF ⟨known_ptr g.1, known_ptr h13, known_ptr hC.1, trivial⟩ trivial trivial
    trivial

end

/-- **`b57` to `b61`**: the node's hash, from `b57` to the loop's end `b62`. -/
theorem hash (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtHead r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b62Offset ∧ AtTest r z cur st.data)
      ⟨m, r.pc b57Offset⟩ := by
  obtain ⟨hz, hcl, hF, hI, hC, g, hA0, hadr, hch⟩ := h
  have hlA := length_nodeAdrs r z
  have hlC := length_children r hz hcl
  -- `b57`: the hasher absorbs `P`
  refine hashCall hp hpre b57_in_code b57_next run_b57 rfl hF hI hC g (match_hashS hpre hF hC g)
    hc.2.2.1 fun m₁ hm hc₁ hI₁ hC₁ g₁ k₁ ↦ ?_
  have r0 : Run.RegIs m₁ .rdi (r.off 2104) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₁ .rsi (r.off 90) := regIs_ptr hm rfl
  have r2 : (reg m₁ .rdx).toNat = 18 := toNat_of_lit hm rfl (by decide)
  have hA₁ : HasherAt r m₁ 2104 [] :=
    ⟨List.replicate 344 0, k₁ (by rw [List.length_replicate]; decide) hA0, Keccak.holds_new⟩
  refine ⟨r.update_pre hpre hc₁ r0 r1 r2 (by decide) (by decide) (by decide) hA₁.holds_some,
    fun m₂ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₂, ⟨hI₂, hC₂⟩, g₂⟩ := base_of_call hpre hc₁ hI₁ hC₁ g₁ hS hsp (by decide)
    (by decide) (by decide) hout
  have hA₂ : HasherAt r m₂ 2104 r.pp := by
    simpa using hasherAt_of_update hpre hF₂ (by decide) hA₁ (pp_at hI₁) (length_pp r) hup
  have kc₂ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2104 → BytesAt m.dmem (r.off o) bs →
      BytesAt m₂.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₁ (by decide) (by decide) hout (by omega) (by omega)
      (k₁ (by omega) hb)
  -- `b58`: the hasher absorbs the node's address
  refine hashCall hp hpre b58_in_code b58_next run_b58 rfl hF₂ hI₂ hC₂ g₂
    (match_hashS hpre hF₂ hC₂ g₂) hc.2.2.1 fun m₃ hm hc₃ hI₃ hC₃ g₃ k₃ ↦ ?_
  have r0 : Run.RegIs m₃ .rdi (r.off 2104) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₃ .rsi (r.off 2032) := regIs_ptr hm rfl
  have r2 : (reg m₃ .rdx).toNat = 22 := toNat_of_lit hm rfl (by decide)
  have hA₃ := hA₂.keep fun bs hl hb ↦ k₃ (by omega) hb
  have hadr₃ := k₃ (by omega) (kc₂ (by omega) hadr)
  refine ⟨r.update_pre hpre hc₃ r0 r1 r2 (by decide) (by decide) (by decide) hA₃.holds_some,
    fun m₄ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₄, ⟨hI₄, hC₄⟩, g₄⟩ := base_of_call hpre hc₃ hI₃ hC₃ g₃ hS hsp (by decide)
    (by decide) (by decide) hout
  have hA₄ := hasherAt_of_update hpre hF₄ (by decide) hA₃ hadr₃ hlA hup
  have kc₄ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 2104 → BytesAt m₂.dmem (r.off o) bs →
      BytesAt m₄.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₃ (by decide) (by decide) hout (by omega) (by omega)
      (k₃ (by omega) hb)
  -- `b59`: the hasher copied to `704`
  refine hashCall hp hpre b59_in_code b59_next run_b59 rfl hF₄ hI₄ hC₄ g₄
    (match_hashS hpre hF₄ hC₄ g₄) hc.1 fun m₅ hm hc₅ hI₅ hC₅ g₅ k₅ ↦ ?_
  have r0 : Run.RegIs m₅ .rdi (r.off 704) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₅ .rsi (r.off 2104) := regIs_ptr hm rfl
  have r2 : (reg m₅ .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have h13 : Run.RegIs m₅ .r13 (r.off 704) := regIs_ptr hm rfl
  have hA₅ := hA₄.keep fun bs hl hb ↦ k₅ (by omega) hb
  refine ⟨r.memcpy_pre hpre hc₅ r0 r1 r2 (by decide) (by decide) (by decide),
    fun m₆ hsp hq ↦ ?_⟩
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out r0 r1 r2 hq
  obtain ⟨hF₆, ⟨hI₆, hC₆⟩, g₆⟩ := base_of_call hpre hc₅ hI₅ hC₅ g₅ hS hsp (by decide)
    (by decide) (by decide) hout
  have hB₆ : HasherAt r m₆ 704 (r.pp ++ r.nodeAdrs z) := by
    obtain ⟨b, hb, hh⟩ := hA₅
    rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb] at hcp
    exact ⟨b, hcp, hh⟩
  have hch₆ : BytesAt m₆.dmem (r.off 224) (r.children cur z) :=
    r.bytesAt_of_call hpre hc₅ (by decide) (by decide) hout (by omega) (by omega)
      (k₅ (by omega) (kc₄ (by omega) (kc₂ (by omega) hch)))
  have h13₆ : Run.RegIs m₆ .r13 (r.off 704) := RegIs.of_saved hS rfl h13
  -- `b60`: the copy absorbs the children
  refine hashCall hp hpre b60_in_code b60_next run_b60 rfl hF₆ hI₆ hC₆ g₆
    (match_hashS13 hpre hF₆ hC₆ g₆ h13₆) hc.2.2.1 fun m₇ hm hc₇ hI₇ hC₇ g₇ k₇ ↦ ?_
  have r0 : Run.RegIs m₇ .rdi (r.off 704) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₇ .rsi (r.off 224) := regIs_ptr hm rfl
  have r2 : (reg m₇ .rdx).toNat = 36 := toNat_of_lit hm rfl (by decide)
  have h13₇ : Run.RegIs m₇ .r13 (r.off 704) := regIs_ptr hm rfl
  have hB₇ := hB₆.keep fun bs hl hb ↦ k₇ (by omega) hb
  have hch₇ := k₇ (by omega) hch₆
  refine ⟨r.update_pre hpre hc₇ r0 r1 r2 (by decide) (by decide) (by decide) hB₇.holds_some,
    fun m₈ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₈, ⟨hI₈, hC₈⟩, g₈⟩ := base_of_call hpre hc₇ hI₇ hC₇ g₇ hS hsp (by decide)
    (by decide) (by decide) hout
  have hB₈ := hasherAt_of_update hpre hF₈ (by decide) hB₇ hch₇ hlC hup
  have h13₈ : Run.RegIs m₈ .r13 (r.off 704) := RegIs.of_saved hS rfl h13₇
  -- `b61`: the copy finalized to `2104`
  refine hashCall hp hpre b61_in_code b61_next run_b61 rfl hF₈ hI₈ hC₈ g₈
    (match_hashS13 hpre hF₈ hC₈ g₈ h13₈) hc.2.2.2.1 fun m₉ hm hc₉ hI₉ hC₉ g₉ k₉ ↦ ?_
  have r0 : Run.RegIs m₉ .rdi (r.off 2104) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₉ .rsi (r.off 704) := regIs_ptr hm rfl
  have hB₉ := hB₈.keep fun bs hl hb ↦ k₉ (by omega) hb
  refine ⟨r.finalize_pre hpre hc₉ r0 r1 (by decide) (by decide) (by decide) hB₉.holds_some,
    fun m₁₀ hsp hq ↦ ?_⟩
  obtain ⟨hfin, hout, hS⟩ := r.finalize_out r0 r1 hq
  obtain ⟨hF₁₀, ⟨hI₁₀, hC₁₀⟩, g₁₀⟩ := base_of_call hpre hc₉ hI₉ hC₉ g₉ hS hsp (by decide)
    (by decide) (by decide) hout
  rw [Keccak.finalize_eq hB₉.holds] at hfin
  exact .done _ ⟨rfl, hz, hcl, hF₁₀, hI₁₀, hC₁₀, g₁₀, hfin⟩

omit [Host] in
/-- `b62`'s test: another level unless `z + 1 = 32`. -/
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

/-- **`b62`**: the new node in its places, RBP the path's next node; back to `b56` for the next
level, or on to `b63` after the last. -/
theorem tail (hp : Placed code r.k) (hpre : r.Pre) {z : Nat} {cur : List UInt8} {m : MachineData}
    (h : AtTest r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦
      (z + 1 < 32 ∧ st.pc = r.pc b56Offset ∧ AtLevel r (z + 1) (r.foldStep cur z) st.data) ∨
        (z + 1 = 32 ∧ st.pc = r.pc b63Offset ∧ AtCmp r (r.foldStep cur z) st.data))
      ⟨m, r.pc b62Offset⟩ := by
  obtain ⟨hz, hcl, hF, hI, hC, g, hout⟩ := h
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) 0
  have hm0 : Match (r.env m (fun _ ↦ 0) 0) plainS m :=
    r.match_frame hpre hF trivial trivial trivial trivial
  refine blk r hp b62_in_code (List.cons_ne_nil _ _) run_b62 hwf (fun _ h ↦ nomatch h) hm0
    fun st hm hpc ↦ ?_
  have hF' := Run.Frame.of_match r hpre hF hm hwf rfl (by decide)
  have hIC := kept_block hpre hm hwf hI hC (regIs_reg hm rfl hC.1) (by decide)
  have hl := length_foldStep r cur z
  have hnode : BytesAt m.dmem (r.off 2104) (r.foldStep cur z) := by
    rw [foldStep_eq]
    exact take_of_bytesAt hout 18
  have hH := movesFrom_sound hpre hm hwf (srcs := memLocs 2104) (dsts := nodeLocs) (by decide)
    (holds_memLocs hl hnode)
  have hrbp : Run.RegIs st.data .rbp (r.off (3400 + 18 * (z + 1))) := by
    have h' : m.regs.get64 .rbp = r.off (3400 + 18 * z) := g.2.2
    unfold Run.RegIs reg
    rw [hm.regs .rbp _ rfl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, h', Run.off]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
    omega
  have g1 : Run.RegIs st.data .r12 (BitVec.ofNat 64 (z + 1)) := regIs_reg hm rfl g.2.1
  have hpc' := pc_cond hpc
  rw [eval_loop hz g.2.1] at hpc'
  by_cases hz1 : z + 1 = 32
  · simp only [hz1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc'
    exact .done _ (Or.inr ⟨hz1, hpc'.trans (by rw [b62_next]), hl, hF', hIC.1, hH⟩)
  · simp only [hz1, decide_false, Bool.not_false, ↓reduceIte] at hpc'
    exact .done _ (Or.inl ⟨by omega, hpc'.trans (labelAt r hp b56_in_code rfl), by omega, hl, hF',
      hIC.1, hIC.2, g1, hrbp, hH⟩)

end

end NativeRustcX64.XmssVerifyProof.Fold
