module

public import ProverAsm.Runtime.LibcWitness.Two

/-!
# The state of the job with one `Once`

`GInv`: the invariant of `pairJob` (`TwoEnd.lean` says what is proved of it): the claims made, the pointers in the words, the `Once` word's
three states, and where each running claim is (`At`). `moved_inv`, `start_inv`, `ret_inv`: it holds after each move, given what the move's
segment did (`Seg`).
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

variable [End] [Plc]

/-! ## Memories merged, and tilings -/

open Classical in
/-- The memory `A` on the bytes `P`, `B` off them. -/
noncomputable def merge (P : BitVec 64 → Prop) (A B : DataMem) : DataMem :=
  B.filter (fun q _ ↦ !decide (P q)) ∪ A.filter (fun q _ ↦ decide (P q))

omit [End] [Plc] in
theorem merge_in {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : P q) :
    (merge P A B).get? q = A.get? q := by
  unfold merge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_true, Bool.not_true]
  cases A[q]? <;> cases B[q]? <;> rfl

omit [End] [Plc] in
theorem merge_out {P : BitVec 64 → Prop} {A B : DataMem} {q : BitVec 64} (h : ¬ P q) :
    (merge P A B).get? q = B.get? q := by
  unfold merge
  simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_filter', h,
    decide_false, Bool.not_false]
  cases A[q]? <;> cases B[q]? <;> rfl

/-- **Each move can happen**: the machine has a next state, whose shared memory is `d`. -/
theorem moved_to (C : Conf) (w : Nat) (x : Option Running) (d : DataMem) (γ : Ghost) (n : Nat)
    (hl : ∀ q, D.Local q → (d.get? q).isSome) : ∃ C' : Conf, C.Moved D w x d γ n C' ∧ C'.mem = d := by
  refine ⟨⟨d, γ, n, fun v ↦ if v = w then x else
    (C.thr v).map fun r ↦ { r with st := ⟨{ r.st.data with dmem := merge D.Local r.st.data.dmem d }, r.st.pc⟩ }⟩,
    ⟨rfl, rfl, fun q ↦ ⟨fun _ ↦ rfl, hl q⟩, by simp, fun v hv ↦ ⟨fun h ↦ by simp [hv, h], fun r h ↦
      ⟨merge D.Local r.st.data.dmem d, by simp [hv, h], fun q ↦ ⟨fun hq ↦ merge_out hq, fun hq ↦ merge_in hq⟩⟩⟩⟩, rfl⟩

/-- The claims `cs` tile the tasks from `c` to `n`. -/
def Til : Nat → Nat → List Claim → Prop
  | c, n, [] => n = c
  | c, n, k :: ks => k.start = c ∧ c < k.stop ∧ k.stop ≤ n ∧ k.worker < 2 ∧ Til k.stop n ks

omit [End] [Plc] in
theorem Til.snoc {k : Claim} : ∀ {cs : List Claim} {c n : Nat}, Til c n cs → k.start = n → n < k.stop →
    k.worker < 2 → Til c k.stop (cs ++ [k])
  | [], c, n, h, h1, h2, h3 => by
    unfold Til at h
    subst h
    exact ⟨h1, h2, Nat.le_refl _, h3, rfl⟩
  | k' :: cs, c, n, h, h1, h2, h3 => ⟨h.1, h.2.1, by have := h.2.2.1; omega, h.2.2.2.1, h.2.2.2.2.snoc h1 h2 h3⟩

omit [End] [Plc] in
theorem Til.mem {k : Claim} : ∀ {cs : List Claim} {c n : Nat}, Til c n cs → k ∈ cs → k.start < k.stop ∧ k.stop ≤ n
  | k' :: cs, c, n, h, hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · exact ⟨by rw [h.1]; exact h.2.1, h.2.2.1⟩
    · exact h.2.2.2.2.mem hk

omit [End] [Plc] in
theorem Til.tiles {t : Nat} : ∀ {cs : List Claim} {c n : Nat}, Til c n cs → (∀ k ∈ cs, k.stop ≤ t) → t ≤ n →
    Tiles 2 c t cs
  | [], c, n, h, _, h2 => by unfold Til at h; unfold Tiles; omega
  | k :: cs, c, n, h, h1, h2 => ⟨h.1, h.2.1, h1 k List.mem_cons_self, h.2.2.2.1,
      h.2.2.2.2.tiles (fun k hk ↦ h1 k (List.mem_cons_of_mem _ hk)) h2⟩

/-! ## The words, and the bytes that the runtime never takes -/

/-- The word of task `a`; `slot 3` is the shared value. -/
def slot (a : Nat) : BitVec 64 := 0x9000#64 + BitVec.ofNat 64 (8 * a)

/-- The `Once` word. -/
abbrev onceW : BitVec 64 := 0x9010#64

omit [End] [Plc] in
theorem slotR {a : Nat} (ha : a < 4) {q : BitVec 64} (h : InRange (slot a) 8 q) :
    0x9000 + 8 * a ≤ q.toNat ∧ q.toNat < 0x9008 + 8 * a := by
  have e : slot a = BitVec.ofNat 64 (0x9000 + 8 * a) := by rw [slot, ← BitVec.ofNat_add]
  rw [e] at h
  have := rg h (by omega)
  omega

omit [End] [Plc] in
theorem onceR {q : BitVec 64} (h : InRange onceW 4 q) : 0x9010 ≤ q.toNat ∧ q.toNat < 0x9014 :=
  rg (A := 0x9010) (n := 4) h (by decide)

/-- A byte that is mapped and not the runtime's at the entry. -/
def Prot (q : BitVec 64) : Prop := (mem.get? q).isSome ∧ ¬ σ2.own q

theorem prot_low {q : BitVec 64} (h : q.toNat < 0x10000000) : Prot q :=
  ⟨mem_some (by omega), fun h ↦ by have := own2 h; omega⟩

theorem prot_local {q : BitVec 64} (h : D.Local q) : Prot q := ⟨(loc_ok h).1, (loc_ok h).2.1⟩

theorem low_shared {q : BitVec 64} (h : q.toNat < 0x10000000) : ¬ D.Local q := fun hl ↦ by have := loc hl; omega

theorem got_shared {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : ¬ D.Local (gotAddr l + BitVec.ofNat 64 i) :=
  fun h ↦ by
  have := gotAddr_bounds hl hi
  have := loc h
  omega

/-- The bytes that a claim of task `a` can write in shared memory. -/
def Zone (a : Nat) (q : BitVec 64) : Prop := InRange (slot a) 8 q ∨ InRange onceW 4 q ∨ InRange (slot 3) 8 q

omit [End] [Plc] in
theorem zoneR {a : Nat} (ha : a < 2) {q : BitVec 64} (h : Zone a q) : 0x9000 ≤ q.toNat ∧ q.toNat < 0x9020 := by
  rcases h with h | h | h
  · have := slotR (by omega) h; omega
  · have := onceR h; omega
  · have := slotR (by omega) h; omega

omit [End] [Plc] in
/-- `RtAt` depends on no byte that the runtime does not own and that is no GOT slot's. -/
theorem rtAt_frame {σ : RtState} {d d' : DataMem} (h : RtAt (wrt 64) σ d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ q, W q → (d'.get? q).isSome ∧ ¬ σ.own q) (hg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt (wrt 64) σ d' :=
  ⟨(wrt 64).inv_frame _ _ _ h.1 fun q hq ↦ hs q fun hw ↦ (hW q hw).2 hq,
    LiveApart.kept h.2.1 fun q hq ↦ by
      by_cases hw : W q
      · exact (hW q hw).1
      · rw [hs q hw]; exact hq,
    GotSlots.frame h.2.2 fun l hl i hi ↦ hs _ (hg l hl i hi)⟩

omit [End] [Plc] in
theorem scr_ret {m0 : MachineData} {q : BitVec 64} (hq : scratch m0 512 q) : scratchRet m0 512 q :=
  Nat.lt_of_lt_of_le (show (q - (rspOf m0 - BitVec.ofNat 64 512)).toNat < 512 from hq) (by decide)

omit [End] [Plc] in
/-- A scratch reads its cell and its line alone; the empty one has no line. -/
theorem scratchAt_same {d d' : DataMem} {cell : BitVec 64} (h : ScratchAt d cell scratchEmpty)
    (hs : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) : ScratchAt d' cell scratchEmpty := by
  have hc : ∀ i < 40, d'.get? (cell + BitVec.ofNat 64 i) = d.get? (cell + BitVec.ofNat 64 i) := fun i hi ↦
    hs _ (inRange_ofNat hi (by decide))
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, ⟨s, h32, hs32⟩, hal, hnw, -, hcm, hcnw⟩ := h
  have off : ∀ (o n : Nat), o + n ≤ 40 → ∀ i < n, d'.get? (cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n ho i hi ↦ by
    rw [addr_add]; exact hc _ (by omega)
  exact ⟨h0.of_agree fun i hi ↦ hc i (by omega), h8.of_agree (off 8 8 (by decide)), h16.of_agree (off 16 8 (by decide)),
    ⟨len, h24.of_agree (off 24 8 (by decide)), hlen⟩, ⟨s, h32.of_agree (off 32 1 (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ absurd hi (by simp [scratchEmpty]), fun i hi ↦ by rw [hc i hi]; exact hcm i hi, hcnw⟩

omit [End] [Plc] in
/-- Two different live blocks are apart. -/
theorem apart_of_mem {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) {b b' : BitVec 64 × Nat}
    (hb : b ∈ l) (hb' : b' ∈ l) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 := by
  induction h with
  | nil => cases hb
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hb with e | h2 <;> rcases List.mem_cons.1 hb' with e' | h3
    · exact absurd (e.trans e'.symm) hne
    · exact e ▸ h1 _ h3
    · exact e' ▸ Or.symm (h1 _ h2)
    · exact ih h2 h3

/-- `p` with `v` at `t`. -/
def upd (p : Nat → BitVec 64) (t : Nat) (v : BitVec 64) : Nat → BitVec 64 := fun a ↦ if a = t then v else p a

omit [End] [Plc] in
theorem upd_at (p : Nat → BitVec 64) (t : Nat) (v : BitVec 64) : upd p t v t = v := ite_eq_left rfl
omit [End] [Plc] in
theorem upd_ne {p : Nat → BitVec 64} {t a : Nat} {v : BitVec 64} (h : a ≠ t) : upd p t v a = p a := ite_eq_right h

/-! ## The invariant -/

/-- A pointer that `malloc(64)` returned during the dispatch: null, or a live block that was not live at the entry. -/
def Ok (σ : RtState) (p : BitVec 64) : Prop := p = 0 ∨ ((p, 64) ∈ σ.live ∧ (p, 64) ∉ σ2.live)

/-- A call `o` of `Once::call` that the claim entered at `m0` has open. -/
structure Open (m0 : MachineData) (o : OnceRun) : Prop where
  S : o.S = 128
  rsp : rspOf o.m = rspOf m0 - 32#64
  rdi : reg o.m .rdi = onceW
  ret : retOf o.m = Host.addrOf (jobAt + 12)
  saved : ∀ g, calleeSaved g = true → o.m.regs.get64 g = m0.regs.get64 g
  rsp1 : ∃ j ≤ 112, rspOf o.m1 = rspOf o.m - BitVec.ofNat 64 j
  mod : (rspOf o.m1).toNat % 16 = 8

/-- The frame of the open call, up to its return address, is as at the closure's entry. -/
def Frame (o : OnceRun) (d : DataMem) : Prop :=
  ∀ p, InRange (rspOf o.m1) ((rspOf o.m - rspOf o.m1).toNat + 8) p → d.get? p = o.m1.dmem.get? p

/-- Where a running claim is: `p` is the pointer of its first task's word, `v` the shared value's. -/
inductive At (r : Running) (p v : BitVec 64) : Prop
  | entry (hl : r.left = 5) (ho : r.once = none) (hp : p = 0)
      (hst : r.st = ⟨{ r.m0 with dmem := r.st.data.dmem }, Host.addrOf jobAt⟩)
  | own (hl : r.left = 4) (ho : r.once = none) (hpc : r.st.pc = Host.addrOf (jobAt + 6)) (hsp : rspOf r.st.data = rspOf r.m0 - 24#64)
      (hax : reg r.st.data .rax = p) (ha : WordAt r.st.data.dmem (rspOf r.m0 - 24#64) 8 (slot r.c.start).toNat)
      (hd : WordAt r.st.data.dmem (rspOf r.m0 - 16#64) 8 (0x9000#64).toNat)
      (hs : ∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) (hdf : r.st.data.df = false)
  | init (o : OnceRun) (hl : r.left = 3) (ho : r.once = some o) (hO : Open r.m0 o) (hv : v = 0)
      (hpc : r.st.pc = Host.addrOf initAt) (hsp : rspOf r.st.data = rspOf o.m1) (hdi : reg r.st.data .rdi = 0x9000#64)
      (hs : ∀ g, calleeSaved g = true → r.st.data.regs.get64 g = o.m1.regs.get64 g) (hdf : r.st.data.df = false)
      (hf : Frame o r.st.data.dmem)
  | value (o : OnceRun) (hl : r.left = 2) (ho : r.once = some o) (hO : Open r.m0 o)
      (hpc : r.st.pc = Host.addrOf (initAt + 5)) (hsp : rspOf r.st.data = rspOf o.m1 - 8#64) (hax : reg r.st.data .rax = v)
      (ha : WordAt r.st.data.dmem (rspOf o.m1 - 8#64) 8 (slot 3).toNat)
      (hs : ∀ g, calleeSaved g = true → r.st.data.regs.get64 g = o.m1.regs.get64 g) (hdf : r.st.data.df = false)
      (hf : Frame o r.st.data.dmem)
  | back (hl : 1 ≤ r.left ∧ r.left ≤ 3) (ho : r.once = none) (hpc : r.st.pc = Host.addrOf (jobAt + 12))
      (hsp : rspOf r.st.data = rspOf r.m0 - 24#64)
      (hs : ∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) (hdf : r.st.data.df = false)
  | fin (hl : r.left = 0) (ho : r.once = none) (hpc : r.st.pc = retOf r.m0) (hsp : rspOf r.st.data = rspOf r.m0 + 8#64)
      (hs : ∀ g, calleeSaved g = true → r.st.data.regs.get64 g = r.m0.regs.get64 g) (hdf : r.st.data.df = false)

/-- A running claim, in the shared memory `d`. -/
structure Rung (d : DataMem) (r : Running) (p v : BitVec 64) : Prop where
  rdi : reg r.m0 .rdi = 0x9000#64
  rsi : (reg r.m0 .rsi).toNat = r.c.start
  stack : StackOk r.m0 512
  /-- Its worker, and its stack at its worker's place. -/
  stk : r.c.worker < 2 ∧ ∀ q, scratchRet r.m0 512 q → D.Stk r.c.worker q
  mod : (rspOf r.m0).toNat % 16 = 8
  df : r.m0.df = false
  view : D.View d r.st.data.dmem
  ret : ∀ q, InRange (rspOf r.m0) 8 q → r.st.data.dmem.get? q = r.m0.dmem.get? q
  at_ : At r p v

/-- The `Once` word: INCOMPLETE, each claim made still running before its call of it; or RUNNING, one claim's call open; or
COMPLETE, the shared value in place. -/
def OnceSt (C : Conf) (cs : List Claim) (v : BitVec 64) : Prop :=
  (WordAt C.mem onceW 4 3 ∧ v = 0 ∧ (∀ w r, C.thr w = some r → r.once = none) ∧
    ∀ c ∈ cs, ∃ w r, C.thr w = some r ∧ r.c.start = c.start ∧ 4 ≤ r.left) ∨
  (OnceRunning C.mem onceW ∧ ∃ w r, C.thr w = some r ∧ r.once ≠ none) ∨
  (WordAt C.mem onceW 4 0 ∧ WordAt C.mem (slot 3) 8 v.toNat ∧ ∀ w r, C.thr w = some r → r.once = none)

/-- **The invariant**, with the claims made so far and the pointers of the words (`x.2 3` the shared value's). -/
structure GInv (x : List Claim × (Nat → BitVec 64)) (C : Conf) : Prop where
  rt : RtAt (wrt 64) C.gh.rt C.mem
  thr : SameThreads σ2 C.gh.rt
  tok : C.gh.tok = fun w ↦ lineTok (lines w)
  gone : C.gh.gone = fun _ ↦ False
  prot : ∀ q, Prot q → (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q
  same : ∀ q, Prot q → ¬ D.Local q → ¬ (0x9000 ≤ q.toNat ∧ q.toNat < 0x9020) → C.mem.get? q = mem.get? q
  til : Til 0 C.next x.1
  stop : ∀ c ∈ x.1, c.stop ≤ 2
  live : ∀ b ∈ σ2.live, b ∈ C.gh.rt.live
  /-- A block that the dispatch allocated has no byte that was data memory of the program's at the entry. -/
  fresh : ∀ b ∈ C.gh.rt.live, b ∈ σ2.live ∨ ∀ q, InRange b.1 b.2 q → ¬ Prot q
  ok : ∀ a, Ok C.gh.rt (x.2 a)
  inj : ∀ a b, a ≠ b → x.2 a = x.2 b → x.2 a = 0
  zero : ∀ a, C.next ≤ a → a ≠ 3 → x.2 a = 0
  done : ∀ c ∈ x.1, WordAt C.mem (slot c.start) 8 (x.2 c.start).toNat ∨
    ∃ w r, C.thr w = some r ∧ r.c.start = c.start ∧ 4 ≤ r.left
  once : OnceSt C x.1 (x.2 3)
  uniq : ∀ w w' r r', C.thr w = some r → C.thr w' = some r' → r.once ≠ none → r'.once ≠ none → w = w'
  run : ∀ w r, C.thr w = some r → (w < 2 ∧ r.c.worker = w) ∧ r.c ∈ x.1 ∧ Rung C.mem r (x.2 r.c.start) (x.2 3)
  dist : ∀ w w' r r', w ≠ w' → C.thr w = some r → C.thr w' = some r' → r.c.start ≠ r'.c.start

theorem GInv.start_lt {x C} (h : GInv x C) {c : Claim} (hc : c ∈ x.1) : c.start < 2 := by
  have := (h.til.mem hc).1
  have := h.stop c hc
  omega

theorem GInv.start_lt_next {x C} (_ : GInv x C) {c : Claim} (_ : c.start = C.next) (hc : ClaimOf 2 2 c) : c.start < 2 := by
  have := hc.1
  have := hc.2.1
  omega

omit [End] [Plc] in
/-- A claim with no open call does not depend on the shared value. -/
theorem At.value_ne {r : Running} {p v v' : BitVec 64} (h : At r p v) (ho : r.once = none) : At r p v' := by
  cases h with
  | entry a b c d => exact .entry a b c d
  | own a b c d e f g i j => exact .own a b c d e f g i j
  | init o a b => rw [ho] at b; cases b
  | value o a b => rw [ho] at b; cases b
  | back a b c d e f => exact .back a b c d e f
  | fin a b c d e f => exact .fin a b c d e f

/-- The bytes of the claim's stack that its place speaks of. -/
theorem stk_local {m0 : MachineData} (h : ∃ w < 2, ∀ q, scratchRet m0 512 q → D.Stk w q)
    {b : BitVec 64} {n : Nat} (hb : b.toNat + 512 ≥ (rspOf m0).toNat ∧ b.toNat + n ≤ (rspOf m0).toNat + 8) {q : BitVec 64}
    (hq : InRange b n q) : D.Local q := by
  obtain ⟨w, hw, h⟩ := h
  refine .inl (.inl ⟨w, hw, h q ?_⟩)
  have := (rspOf m0).isLt
  have := q.isLt
  have := b.isLt
  unfold InRange at hq
  unfold scratchRet InRange
  rw [BitVec.toNat_sub] at hq
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [End] [Plc] in
theorem sub_nat {a : BitVec 64} {k : Nat} (h : k ≤ a.toNat) : (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [End] [Plc] in
/-- The addresses of an open call. -/
theorem Open.addr {m0 : MachineData} {o : OnceRun} (hO : Open m0 o) (hs : 512 ≤ (rspOf m0).toNat) :
    (rspOf o.m).toNat = (rspOf m0).toNat - 32 ∧ (rspOf o.m1).toNat ≤ (rspOf o.m).toNat ∧ (rspOf o.m).toNat ≤ (rspOf o.m1).toNat + 112 ∧
      (rspOf o.m - rspOf o.m1).toNat = (rspOf o.m).toNat - (rspOf o.m1).toNat := by
  have h1 : (rspOf o.m).toNat = (rspOf m0).toNat - 32 := by rw [hO.rsp]; exact sub_nat (k := 32) (by omega)
  obtain ⟨j, hj, e⟩ := hO.rsp1
  have h2 : (rspOf o.m1).toNat = (rspOf o.m).toNat - j := by rw [e]; exact sub_nat (by omega)
  refine ⟨h1, by omega, by omega, ?_⟩
  rw [BitVec.toNat_sub]
  have := (rspOf o.m).isLt
  omega

/-- What a move leaves of the other workers' claims. -/
theorem rung_other {d d' : DataMem} {r : Running} {p v : BitVec 64} (h : Rung d r p v) {M : DataMem}
    (hM : ∀ q, (¬ D.Local q → M.get? q = d'.get? q) ∧ (D.Local q → M.get? q = r.st.data.dmem.get? q)) :
    Rung d' { r with st := ⟨{ r.st.data with dmem := M }, r.st.pc⟩ } p v := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hs := h3.1
  have h4' : ∃ w < 2, ∀ q, scratchRet r.m0 512 q → D.Stk w q := ⟨_, h4.1, h4.2⟩
  have loc8 : ∀ b : BitVec 64, b.toNat + 512 ≥ (rspOf r.m0).toNat ∧ b.toNat + 8 ≤ (rspOf r.m0).toNat + 8 → ∀ i < 8,
      M.get? (b + BitVec.ofNat 64 i) = r.st.data.dmem.get? (b + BitVec.ofNat 64 i) := fun b hb i hi ↦
    (hM _).2 (stk_local h4' hb (inRange_ofNat hi (by decide)))
  have fr : ∀ o, Open r.m0 o → Frame o r.st.data.dmem → Frame o M := fun o hO hf q hq ↦ by
    obtain ⟨a1, a2, a3, a4⟩ := hO.addr hs
    refine ((hM q).2 (stk_local h4' ?_ hq)).trans (hf q hq)
    omega
  refine ⟨h1, h2, h3, h4, h5, h6, fun q ↦ ⟨(hM q).1, fun hq ↦ ?_⟩, fun q hq ↦ ?_, ?_⟩
  · exact (congrArg Option.isSome ((hM q).2 hq)).trans ((h7 q).2 hq)
  · exact ((hM q).2 (stk_local (b := rspOf r.m0) (n := 8) h4' (by omega) hq)).trans (h8 q hq)
  · cases h9 with
    | entry a b c d => exact .entry a b c (by rw [d])
    | own a b c d e f g i j =>
      exact .own a b c d e (f.of_agree (loc8 _ (by rw [sub_nat (k := 24) (by omega)]; omega)))
        (g.of_agree (loc8 _ (by rw [sub_nat (k := 16) (by omega)]; omega))) i j
    | init o a b c d e f g i j k => exact .init o a b c d e f g i j (fr o c k)
    | value o a b c d e f g i j k =>
      obtain ⟨a1, a2, a3, -⟩ := c.addr hs
      exact .value o a b c d e f (g.of_agree (loc8 _ (by rw [sub_nat (k := 8) (by omega)]; omega))) i j (fr o c k)
    | back a b c d e f => exact .back a b c d e f
    | fin a b c d e f => exact .fin a b c d e f

/-- The footprints: a claim's own stack, its word, the closure's code word, and in the closure the shared value. -/
def gfp (_ : List Claim × (Nat → BitVec 64)) (C : Conf) (w : Nat) : Foot :=
  ⟨fun q ↦ ∃ r, C.thr w = some r ∧ (scratchRet r.m0 512 q ∨ InRange (slot r.c.start) 8 q ∨ InRange 0x9040#64 8 q ∨
      (r.once ≠ none ∧ InRange (slot 3) 8 q)),
    fun q ↦ ∃ r, C.thr w = some r ∧ (scratch r.m0 512 q ∨ InRange (slot r.c.start) 8 q ∨ (r.once ≠ none ∧ InRange (slot 3) 8 q))⟩

theorem gfp_grow {C C' : Conf} {w : Nat} {o : Option Running} {d : DataMem} {γ : Ghost} {n : Nat} (x x')
    (hC : C.Moved D w o d γ n C') : ∀ v, v ≠ w →
      (∀ q, (gfp x C v).rd q → (gfp x' C' v).rd q) ∧ ∀ q, (gfp x C v).wr q → (gfp x' C' v).wr q := by
  intro v hv
  refine ⟨fun q ⟨r, hr, hq⟩ ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_⟩ <;>
  · obtain ⟨M, hM, -⟩ := (hC.2.2.2.2 v hv).2 r hr
    exact ⟨_, hM, hq⟩

/-- What a segment does to the `Once`: nothing, or it opens the call, or it publishes. -/
def OnceStep (C : Conf) (x : List Claim × (Nat → BitVec 64)) (r : Running) (k : Nat) (on : Option OnceRun) (d : DataMem) (v : BitVec 64) :
    Prop :=
  (on = r.once ∧ (∀ q, InRange onceW 4 q ∨ InRange (slot 3) 8 q → d.get? q = C.mem.get? q) ∧ (v = x.2 3 ∨ r.once ≠ none) ∧
    (4 ≤ k ∨ r.left ≤ 3 ∨ WordAt C.mem onceW 4 0)) ∨
  (r.once = none ∧ on ≠ none ∧ WordAt C.mem onceW 4 3 ∧ OnceRunning d onceW) ∨
  (r.once ≠ none ∧ on = none ∧ WordAt d onceW 4 0 ∧ WordAt d (slot 3) 8 v.toNat)

/-- **What a segment of worker `w`'s claim `r` gives**, at its end `st'` with `k` segments left and the call `on` open. -/
structure Seg (C : Conf) (x : List Claim × (Nat → BitVec 64)) (w : Nat) (r : Running) (k : Nat) (on : Option OnceRun) (st' : MachineState)
    (γ' : Ghost) (p' : Nat → BitVec 64) : Prop where
  rt : RtAt (wrt 64) γ'.rt st'.data.dmem
  tok : γ'.tok = C.gh.tok
  gone : γ'.gone = C.gh.gone
  prot : ∀ q, Prot q → (st'.data.dmem.get? q).isSome ∧ ¬ γ'.rt.own q
  mem : ∀ q, Prot q → ¬ D.Local q → ¬ Zone r.c.start q → st'.data.dmem.get? q = C.mem.get? q
  live : ∀ b ∈ C.gh.rt.live, b ∈ γ'.rt.live
  ptr : ∀ b, b ≠ r.c.start → b ≠ 3 → p' b = x.2 b
  val : r.once = none → p' 3 = x.2 3
  ok : ∀ a, Ok γ'.rt (p' a)
  inj : ∀ a b, a ≠ b → p' a = p' b → p' a = 0
  word : k ≤ 3 → WordAt st'.data.dmem (slot r.c.start) 8 (p' r.c.start).toNat
  once : OnceStep C x r k on st'.data.dmem (p' 3)
  rung : ∀ d : DataMem, (∀ q, ¬ D.Local q → d.get? q = st'.data.dmem.get? q) →
    Rung d { r with left := k, st := st', once := on } (p' r.c.start) (p' 3)
  ghost : GhostStep w C.gh γ' r.st.data.dmem st'.data.dmem

omit [End] [Plc] in
theorem word_ne {d : DataMem} {a : BitVec 64} {n v v' : Nat} (h : WordAt d a n v) (h' : WordAt d a n v') (hne : v ≠ v') : False :=
  hne (WordAt.eq h h')

omit [End] [Plc] in
theorem running_ne {d : DataMem} {a : BitVec 64} {v : Nat} (h : OnceRunning d a) (h' : WordAt d a 4 v) (hv : v = 0 ∨ v = 3) : False := by
  rcases h with h | h <;> have := WordAt.eq h h' <;> omega

/-- **The invariant after a segment.** -/
theorem moved_inv {x C} (h : GInv x C) {w k : Nat} {r : Running} (hr : C.thr w = some r) {on : Option OnceRun} {st' : MachineState}
    {γ' : Ghost} {p' : Nat → BitVec 64} (S : Seg C x w r k on st' γ' p') {C' : Conf}
    (hC : C.Moved D w (some { r with left := k, st := st', once := on }) st'.data.dmem γ' C.next C') : GInv (x.1, p') C' := by
  obtain ⟨hw, hrc, hR⟩ := h.run w r hr
  have hs2 := h.start_lt hrc
  obtain ⟨m1, m2, m3, m4, m5⟩ := hC
  have hm : ∀ q, ¬ D.Local q → C'.mem.get? q = st'.data.dmem.get? q := fun q hq ↦ (m3 q).1 hq
  have hlow : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 0x10000000 → n ≤ 8 → ∀ i < n,
      C'.mem.get? (b + BitVec.ofNat 64 i) = st'.data.dmem.get? (b + BitVec.ofNat 64 i) := fun b n hb hn i hi ↦
    hm _ (low_shared (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hsl : ∀ a < 4, (slot a).toNat + 8 ≤ 0x10000000 := fun a ha ↦ by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have back : ∀ v r1, v ≠ w → C'.thr v = some r1 → ∃ r0 M, C.thr v = some r0 ∧
      r1 = { r0 with st := ⟨{ r0.st.data with dmem := M }, r0.st.pc⟩ } ∧
      ∀ q, (¬ D.Local q → M.get? q = C'.mem.get? q) ∧ (D.Local q → M.get? q = r0.st.data.dmem.get? q) := fun v r1 hv h1 ↦ by
    cases e : C.thr v with
    | none => rw [(m5 v hv).1 e] at h1; cases h1
    | some r0 =>
      obtain ⟨M, hM, hMq⟩ := (m5 v hv).2 r0 e
      exact ⟨r0, M, rfl, (Option.some.inj (hM.symm.trans h1)).symm, hMq⟩
  have cl : ∀ u ru, C'.thr u = some ru → ∃ r0, C.thr u = some r0 ∧ ru.c = r0.c := fun u ru hu ↦ by
    by_cases huw : u = w
    · subst huw
      obtain rfl := Option.some.inj (m4.symm.trans hu)
      exact ⟨r, hr, rfl⟩
    · obtain ⟨r0, M, e, rfl, -⟩ := back u ru huw hu
      exact ⟨r0, e, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, fun q hq ↦ ⟨?_, ?_⟩, fun q hq hl hsl' ↦ ?_, m2 ▸ h.til, h.stop, fun b hb ↦ ?_, fun b hb ↦ ?_, fun a ↦ ?_, S.inj,
    fun a ha h3 ↦ ?_, fun c hc ↦ ?_, ?_, fun v v' r1 r2 h1 h2 o1 o2 ↦ ?_, fun v r1 h1 ↦ ?_, fun v v' r1 r2 hv h1 h2 ↦ ?_⟩
  · rw [m1]
    exact rtAt_frame S.rt (W := D.Local) (fun q hq ↦ hm q hq) (fun q hq ↦ ⟨(m3 q).2 hq, (S.prot q (prot_local hq)).2⟩)
      fun l hl i hi ↦ got_shared hl hi
  · rw [m1]
    have := S.ghost.2.2.2.2.2.2.2
    exact ⟨this.1.trans h.thr.1, this.2.trans h.thr.2⟩
  · rw [m1, S.tok, h.tok]
  · rw [m1, S.gone, h.gone]
  · by_cases hl : D.Local q
    · exact (m3 q).2 hl
    · rw [hm q hl]; exact (S.prot q hq).1
  · rw [m1]; exact (S.prot q hq).2
  · rw [hm q hl, S.mem q hq hl fun hz ↦ hsl' (zoneR hs2 hz)]
    exact h.same q hq hl hsl'
  · rw [m1]; exact S.live b (h.live b hb)
  · rw [m1] at hb
    by_cases hbo : b ∈ C.gh.rt.live
    · exact h.fresh b hbo
    · refine .inr fun q hq hp ↦ ?_
      rcases S.ghost.2.2.2.2.1 b hb hbo q hq with h' | h' | ⟨a, ha, -⟩
      · exact (h.prot q hp).2 h'
      · have h1 : (r.st.data.dmem.get? q).isSome := by
          by_cases hl : D.Local q
          · exact (hR.view q).2 hl
          · rw [(hR.view q).1 hl]; exact (h.prot q hp).1
        rw [Option.isNone_iff_eq_none.1 h'] at h1
        cases h1
      · rw [h.tok] at ha; simp [lineTok, lines, scratchEmpty] at ha
  · rw [m1]; exact S.ok a
  · rw [m2] at ha
    have := h.til.mem hrc
    show p' a = 0
    rw [S.ptr a (by omega) h3]
    exact h.zero a ha h3
  · show WordAt _ _ 8 (p' c.start).toNat ∨ _
    have hc2 := h.start_lt hc
    by_cases hcs : c.start = r.c.start
    · by_cases hk : k ≤ 3
      · refine .inl ?_
        rw [hcs]
        exact (S.word hk).of_agree (hlow _ _ (hsl _ (by omega)) (by decide))
      · exact .inr ⟨w, _, m4, hcs.symm, by show 4 ≤ k; omega⟩
    · rw [S.ptr _ hcs (by omega)]
      rcases h.done c hc with hd | ⟨v, r1, h1, h2, h3⟩
      · refine .inl (hd.of_agree fun i hi ↦ ?_)
        have hin : InRange (slot c.start) 8 (slot c.start + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
        have h5 := slotR (by omega) hin
        rw [hlow _ _ (hsl _ (by omega)) (by decide) i hi]
        refine S.mem _ (prot_low (by omega)) (low_shared (by omega)) fun hz ↦ ?_
        rcases hz with h' | h' | h'
        · have := slotR (by omega) h'; omega
        · have := onceR h'; omega
        · have := slotR (by omega) h'; omega
      · have hvw : v ≠ w := fun e ↦ by
          rw [e, hr] at h1
          obtain rfl := Option.some.inj h1
          exact hcs h2.symm
        obtain ⟨M, hM, -⟩ := (m5 v hvw).2 r1 h1
        exact .inr ⟨v, _, hM, h2, h3⟩
  · -- the `Once`
    show OnceSt C' x.1 (p' 3)
    have hO4 := hlow onceW 4 (by decide) (by decide)
    have hS3 := hlow (slot 3) 8 (by decide) (by decide)
    rcases S.once with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
    · have hO' : ∀ i < 4, C'.mem.get? (onceW + BitVec.ofNat 64 i) = C.mem.get? (onceW + BitVec.ofNat 64 i) := fun i hi ↦
        (hO4 i hi).trans (s2 _ (.inl (inRange_ofNat hi (by decide))))
      have hS' : ∀ i < 8, C'.mem.get? (slot 3 + BitVec.ofNat 64 i) = C.mem.get? (slot 3 + BitVec.ofNat 64 i) := fun i hi ↦
        (hS3 i hi).trans (s2 _ (.inr (inRange_ofNat hi (by decide))))
      have hon : ∀ v r1, C'.thr v = some r1 → (∀ v r0, C.thr v = some r0 → r0.once = none) → r1.once = none := fun v r1 h1 hall ↦ by
        by_cases hvw : v = w
        · subst hvw
          obtain rfl := Option.some.inj (m4.symm.trans h1)
          exact s1.trans (hall _ _ hr)
        · obtain ⟨r0, M, e, rfl, -⟩ := back v r1 hvw h1
          exact hall v r0 e
      rcases h.once with ⟨t1, t2, t3, t4⟩ | ⟨t1, v, r1, t2, t3⟩ | ⟨t1, t2, t3⟩
      · refine .inl ⟨t1.of_agree hO', ?_, fun v r1 h1 ↦ hon v r1 h1 t3, fun c hc ↦ ?_⟩
        · rcases s3 with s3 | s3
          · rw [s3]; exact t2
          · exact absurd (t3 w r hr) s3
        · obtain ⟨v, r1, u1, u2, u3⟩ := t4 c hc
          by_cases hvw : v = w
          · subst hvw
            obtain rfl := Option.some.inj (hr.symm.trans u1)
            rcases s4 with s4 | s4 | s4
            · exact ⟨v, _, m4, u2, s4⟩
            · omega
            · exact (word_ne t1 s4 (by decide)).elim
          · obtain ⟨M, hM, -⟩ := (m5 v hvw).2 r1 u1
            exact ⟨v, _, hM, u2, u3⟩
      · refine .inr (.inl ⟨t1.imp (·.of_agree hO') (·.of_agree hO'), ?_⟩)
        by_cases hvw : v = w
        · subst hvw
          obtain rfl := Option.some.inj (hr.symm.trans t2)
          exact ⟨v, _, m4, by show on ≠ none; rw [s1]; exact t3⟩
        · obtain ⟨M, hM, -⟩ := (m5 v hvw).2 r1 t2
          exact ⟨v, _, hM, t3⟩
      · refine .inr (.inr ⟨t1.of_agree hO', ?_, fun v r1 h1 ↦ hon v r1 h1 t3⟩)
        rw [s3.resolve_right fun h' ↦ h' (t3 w r hr)]
        exact t2.of_agree hS'
    · exact .inr (.inl ⟨s4.imp (·.of_agree hO4) (·.of_agree hO4), w, _, m4, s2⟩)
    · refine .inr (.inr ⟨s3.of_agree hO4, s4.of_agree hS3, fun v r1 h1 ↦ ?_⟩)
      by_cases hvw : v = w
      · subst hvw
        obtain rfl := Option.some.inj (m4.symm.trans h1)
        exact s2
      · obtain ⟨r0, M, e, rfl, -⟩ := back v r1 hvw h1
        exact Classical.byContradiction fun ho ↦ hvw (h.uniq v w r0 r e hr ho s1)
  · -- one open call at a time
    have key : ∀ v r1, v ≠ w → C'.thr v = some r1 → r1.once ≠ none → on ≠ none → False := fun v r1 hvw h1 o1 o2 ↦ by
      obtain ⟨r0, M, e, rfl, -⟩ := back v r1 hvw h1
      rcases S.once with ⟨s1, -⟩ | ⟨-, -, s3, -⟩ | ⟨-, s2, -⟩
      · exact hvw (h.uniq v w r0 r e hr o1 (by rw [← s1]; exact o2))
      · rcases h.once with ⟨-, -, t3, -⟩ | ⟨t1, -⟩ | ⟨t1, -⟩
        · exact o1 (t3 v r0 e)
        · exact running_ne t1 s3 (.inr rfl)
        · exact word_ne t1 s3 (by decide)
      · exact o2 s2
    by_cases hv : v = w <;> by_cases hv' : v' = w
    · exact hv.trans hv'.symm
    · subst hv
      obtain rfl := Option.some.inj (m4.symm.trans h1)
      exact (key v' r2 hv' h2 o2 o1).elim
    · subst hv'
      obtain rfl := Option.some.inj (m4.symm.trans h2)
      exact (key v r1 hv h1 o1 o2).elim
    · obtain ⟨r3, M, e, rfl, -⟩ := back v r1 hv h1
      obtain ⟨r4, M', e', rfl, -⟩ := back v' r2 hv' h2
      exact h.uniq v v' r3 r4 e e' o1 o2
  · by_cases hvw : v = w
    · subst hvw
      obtain rfl := Option.some.inj (m4.symm.trans h1)
      exact ⟨hw, hrc, S.rung _ hm⟩
    · obtain ⟨r0, M, e, rfl, hMq⟩ := back v r1 hvw h1
      obtain ⟨a, b, c⟩ := h.run v r0 e
      have h0 := h.start_lt b
      refine ⟨a, b, ?_⟩
      show Rung _ _ (p' r0.c.start) (p' 3)
      rw [S.ptr _ (h.dist v w r0 r hvw e hr) (by omega)]
      have c' : Rung C.mem r0 (x.2 r0.c.start) (p' 3) := by
        by_cases ho : r.once = none
        · rw [S.val ho]; exact c
        · have h0n : r0.once = none := Classical.byContradiction fun ho' ↦ hvw (h.uniq v w r0 r e hr ho' ho)
          exact { c with at_ := c.at_.value_ne h0n }
      exact rung_other c' hMq
  · obtain ⟨r3, a1, a2⟩ := cl v r1 h1
    obtain ⟨r4, b1, b2⟩ := cl v' r2 h2
    rw [a2, b2]
    exact h.dist v v' r3 r4 hv a1 b1

/-- **The invariant after a claim's start**, with five segments to run. -/
theorem start_inv {x C} (h : GInv x C) {c : Claim} {m0 : MachineData} (hidle : C.thr c.worker = none)
    (hc : ClaimOf 2 2 c) (hn : c.start = C.next)
    (hp : ClaimPre 512 job widCell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) c m0)
    (hstk : ∀ q, scratchRet m0 512 q → D.Stk c.worker q) (hv : D.View C.mem m0.dmem) {C' : Conf}
    (hC : C.Moved D c.worker (some ⟨c, m0, 5, ⟨m0, job.entry⟩, none⟩) C.mem C.gh c.stop C') : GInv (x.1 ++ [c], x.2) C' := by
  obtain ⟨p1, p2, -, p4, p5, -, -, -, -, p10⟩ := hp
  obtain ⟨m1, m2, m3, m4, m5⟩ := hC
  have hm : ∀ q, ¬ D.Local q → C'.mem.get? q = C.mem.get? q := fun q hq ↦ (m3 q).1 hq
  have hlow : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 0x10000000 → n ≤ 8 → ∀ i < n,
      C'.mem.get? (b + BitVec.ofNat 64 i) = C.mem.get? (b + BitVec.ofNat 64 i) := fun b n hb hn i hi ↦
    hm _ (low_shared (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hsl : ∀ a < 4, (slot a).toNat + 8 ≤ 0x10000000 := fun a ha ↦ by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hlt := hc.1
  have cl : ∀ u ru, C'.thr u = some ru → (u = c.worker ∧ ru = ⟨c, m0, 5, ⟨m0, job.entry⟩, none⟩) ∨ (u ≠ c.worker ∧ ∃ r0 M, C.thr u = some r0 ∧
      ru = { r0 with st := ⟨{ r0.st.data with dmem := M }, r0.st.pc⟩ } ∧
      ∀ q, (¬ D.Local q → M.get? q = C'.mem.get? q) ∧ (D.Local q → M.get? q = r0.st.data.dmem.get? q)) :=
    fun u ru hu ↦ by
    by_cases huw : u = c.worker
    · subst huw
      exact .inl ⟨rfl, (Option.some.inj (m4.symm.trans hu)).symm⟩
    · cases e : C.thr u with
      | none => rw [(m5 u huw).1 e] at hu; cases hu
      | some r0 =>
        obtain ⟨M, hM, hMq⟩ := (m5 u huw).2 r0 e
        exact .inr ⟨huw, r0, M, rfl, (Option.some.inj (hM.symm.trans hu)).symm, hMq⟩
  have fwd : ∀ u r0, C.thr u = some r0 → ∃ ru, C'.thr u = some ru ∧ ru.c = r0.c ∧ ru.left = r0.left ∧ ru.once = r0.once := fun u r0 hu ↦ by
    have huw : u ≠ c.worker := fun e ↦ by rw [e, hidle] at hu; cases hu
    obtain ⟨M, hM, -⟩ := (m5 u huw).2 r0 hu
    exact ⟨_, hM, rfl, rfl, rfl⟩
  refine ⟨?_, by rw [m1]; exact h.thr, by rw [m1]; exact h.tok, by rw [m1]; exact h.gone, fun q hq ↦ ⟨?_, ?_⟩, fun q hq hl hsl ↦ ?_,
    m2 ▸ h.til.snoc hn (hn ▸ hc.1) hc.2.2, fun c' hc' ↦ ?_, by rw [m1]; exact h.live, by rw [m1]; exact h.fresh, by rw [m1]; exact h.ok, h.inj,
    fun a ha h3 ↦ h.zero a (by rw [m2] at ha; omega) h3, fun c' hc' ↦ ?_, ?_, fun v v' r1 r2 h1 h2 o1 o2 ↦ ?_, fun v r hr ↦ ?_,
    fun v v' r1 r2 hvv h1 h2 ↦ ?_⟩
  · rw [m1]
    exact rtAt_frame h.rt (W := D.Local) (fun q hq ↦ hm q hq) (fun q hq ↦ ⟨(m3 q).2 hq, (h.prot q (prot_local hq)).2⟩)
      fun l hl i hi ↦ got_shared hl hi
  · by_cases hl : D.Local q
    · exact (m3 q).2 hl
    · rw [hm q hl]; exact (h.prot q hq).1
  · rw [m1]; exact (h.prot q hq).2
  · rw [hm q hl]; exact h.same q hq hl hsl
  · rcases List.mem_append.1 hc' with hc' | hc'
    · exact h.stop c' hc'
    · obtain rfl := List.mem_singleton.1 hc'; exact hc.2.1
  · rcases List.mem_append.1 hc' with hc' | hc'
    · have h2 := h.start_lt hc'
      rcases h.done c' hc' with hd | ⟨v, r, h1, h2, h3⟩
      · exact .inl (hd.of_agree (hlow _ _ (hsl _ (by omega)) (by decide)))
      · obtain ⟨ru, e1, e2, e3, -⟩ := fwd v r h1
        exact .inr ⟨v, ru, e1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩
    · obtain rfl := List.mem_singleton.1 hc'
      exact .inr ⟨_, _, m4, rfl, show 4 ≤ 5 by decide⟩
  · have hO := hlow onceW 4 (by decide) (by decide)
    have hon : (∀ v r0, C.thr v = some r0 → r0.once = none) → ∀ v r1, C'.thr v = some r1 → r1.once = none := fun hall v r1 h1 ↦ by
      rcases cl v r1 h1 with ⟨-, rfl⟩ | ⟨-, r0, M, e, rfl, -⟩
      · rfl
      · exact hall v r0 e
    rcases h.once with ⟨t1, t2, t3, t4⟩ | ⟨t1, v, r1, t2, t3⟩ | ⟨t1, t2, t3⟩
    · refine .inl ⟨t1.of_agree hO, t2, hon t3, fun c' hc' ↦ ?_⟩
      rcases List.mem_append.1 hc' with hc' | hc'
      · obtain ⟨v, r, h1, h2, h3⟩ := t4 c' hc'
        obtain ⟨ru, e1, e2, e3, -⟩ := fwd v r h1
        exact ⟨v, ru, e1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩
      · obtain rfl := List.mem_singleton.1 hc'
        exact ⟨_, _, m4, rfl, show 4 ≤ 5 by decide⟩
    · obtain ⟨ru, e1, -, -, e4⟩ := fwd v r1 t2
      exact .inr (.inl ⟨t1.imp (·.of_agree hO) (·.of_agree hO), v, ru, e1, by rw [e4]; exact t3⟩)
    · exact .inr (.inr ⟨t1.of_agree hO, t2.of_agree (hlow _ _ (hsl 3 (by decide)) (by decide)), hon t3⟩)
  · rcases cl v r1 h1 with ⟨-, rfl⟩ | ⟨-, r3, M, a1, rfl, -⟩
    · exact absurd rfl o1
    rcases cl v' r2 h2 with ⟨-, rfl⟩ | ⟨-, r4, M', b1, rfl, -⟩
    · exact absurd rfl o2
    exact h.uniq v v' r3 r4 a1 b1 o1 o2
  · rcases cl v r hr with ⟨rfl, rfl⟩ | ⟨-, r0, M, e, rfl, hMq⟩
    · have := h.start_lt_next hn hc
      exact ⟨⟨hc.2.2, rfl⟩, List.mem_append_right _ (List.mem_singleton.2 rfl), p1, p2, p4, ⟨hc.2.2, hstk⟩, p5, p10,
        fun q ↦ ⟨fun hq ↦ ((hv q).1 hq).trans (hm q hq).symm, (hv q).2⟩, fun _ _ ↦ rfl,
        .entry rfl rfl (h.zero _ (Nat.le_of_eq hn.symm) (show c.start ≠ 3 by omega)) (by rw [host_job.2.1]; rfl)⟩
    · obtain ⟨a, b, c1⟩ := h.run v r0 e
      exact ⟨a, List.mem_append_left _ b, rung_other c1 hMq⟩
  · have old : ∀ u r0, C.thr u = some r0 → r0.c.start < c.start := fun u r0 hu ↦ by
      have := h.til.mem (h.run u r0 hu).2.1
      omega
    rcases cl v r1 h1 with ⟨a1, rfl⟩ | ⟨-, r3, M, a1, rfl, -⟩ <;> rcases cl v' r2 h2 with ⟨b1, rfl⟩ | ⟨-, r4, M', b1, rfl, -⟩
    · exact absurd (a1.trans b1.symm) hvv
    · have := old v' r4 b1; exact fun e ↦ by have e : c.start = r4.c.start := e; omega
    · have := old v r3 a1; exact fun e ↦ by have e : r3.c.start = c.start := e; omega
    · exact h.dist v v' r3 r4 hvv a1 b1

/-- **The invariant after a claim's end.** -/
theorem ret_inv {x C} (h : GInv x C) {w : Nat} {r : Running} (hr : C.thr w = some r) (hl : r.left = 0) (ho : r.once = none) {C' : Conf}
    (hC : C.Moved D w none C.mem C.gh C.next C') : GInv x C' := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := hC
  have hm : ∀ q, ¬ D.Local q → C'.mem.get? q = C.mem.get? q := fun q hq ↦ (m3 q).1 hq
  have hlow : ∀ (b : BitVec 64) (n : Nat), b.toNat + n ≤ 0x10000000 → n ≤ 8 → ∀ i < n,
      C'.mem.get? (b + BitVec.ofNat 64 i) = C.mem.get? (b + BitVec.ofNat 64 i) := fun b n hb hn i hi ↦
    hm _ (low_shared (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  have hsl : ∀ a < 4, (slot a).toNat + 8 ≤ 0x10000000 := fun a ha ↦ by
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have back : ∀ v r1, C'.thr v = some r1 → ∃ r0 M, C.thr v = some r0 ∧
      r1 = { r0 with st := ⟨{ r0.st.data with dmem := M }, r0.st.pc⟩ } ∧
      ∀ q, (¬ D.Local q → M.get? q = C'.mem.get? q) ∧ (D.Local q → M.get? q = r0.st.data.dmem.get? q) := fun v r1 h1 ↦ by
    have hv : v ≠ w := fun e ↦ by rw [e, m4] at h1; cases h1
    cases e : C.thr v with
    | none => rw [(m5 v hv).1 e] at h1; cases h1
    | some r0 =>
      obtain ⟨M, hM, hMq⟩ := (m5 v hv).2 r0 e
      exact ⟨r0, M, rfl, (Option.some.inj (hM.symm.trans h1)).symm, hMq⟩
  have fwd : ∀ u r0, C.thr u = some r0 → (4 ≤ r0.left ∨ r0.once ≠ none) →
      ∃ ru, C'.thr u = some ru ∧ ru.c = r0.c ∧ ru.left = r0.left ∧ ru.once = r0.once := fun u r0 hu hl' ↦ by
    have huw : u ≠ w := fun e ↦ by
      rw [e, hr] at hu
      obtain rfl := Option.some.inj hu
      rcases hl' with h | h
      · omega
      · exact h ho
    obtain ⟨M, hM, -⟩ := (m5 u huw).2 r0 hu
    exact ⟨_, hM, rfl, rfl, rfl⟩
  refine ⟨?_, by rw [m1]; exact h.thr, by rw [m1]; exact h.tok, by rw [m1]; exact h.gone, fun q hq ↦ ⟨?_, ?_⟩, fun q hq hl hsl ↦ ?_,
    m2 ▸ h.til, h.stop, by rw [m1]; exact h.live, by rw [m1]; exact h.fresh, by rw [m1]; exact h.ok, h.inj, by rw [m2]; exact h.zero, fun c hc ↦ ?_, ?_,
    fun v v' r1 r2 h1 h2 o1 o2 ↦ ?_, fun v r1 h1 ↦ ?_, fun v v' r1 r2 hvv h1 h2 ↦ ?_⟩
  · rw [m1]
    exact rtAt_frame h.rt (W := D.Local) (fun q hq ↦ hm q hq) (fun q hq ↦ ⟨(m3 q).2 hq, (h.prot q (prot_local hq)).2⟩)
      fun l hl i hi ↦ got_shared hl hi
  · by_cases hl : D.Local q
    · exact (m3 q).2 hl
    · rw [hm q hl]; exact (h.prot q hq).1
  · rw [m1]; exact (h.prot q hq).2
  · rw [hm q hl]; exact h.same q hq hl hsl
  · have h2 := h.start_lt hc
    rcases h.done c hc with hd | ⟨v, r1, h1, h2, h3⟩
    · exact .inl (hd.of_agree (hlow _ _ (hsl _ (by omega)) (by decide)))
    · obtain ⟨ru, e1, e2, e3, -⟩ := fwd v r1 h1 (.inl h3)
      exact .inr ⟨v, ru, e1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩
  · have hO := hlow onceW 4 (by decide) (by decide)
    have hon : (∀ v r0, C.thr v = some r0 → r0.once = none) → ∀ v r1, C'.thr v = some r1 → r1.once = none := fun hall v r1 h1 ↦ by
      obtain ⟨r0, M, e, rfl, -⟩ := back v r1 h1
      exact hall v r0 e
    rcases h.once with ⟨t1, t2, t3, t4⟩ | ⟨t1, v, r1, t2, t3⟩ | ⟨t1, t2, t3⟩
    · refine .inl ⟨t1.of_agree hO, t2, hon t3, fun c' hc' ↦ ?_⟩
      obtain ⟨v, r, h1, h2, h3⟩ := t4 c' hc'
      obtain ⟨ru, e1, e2, e3, -⟩ := fwd v r h1 (.inl h3)
      exact ⟨v, ru, e1, by rw [e2]; exact h2, by rw [e3]; exact h3⟩
    · obtain ⟨ru, e1, -, -, e4⟩ := fwd v r1 t2 (.inr t3)
      exact .inr (.inl ⟨t1.imp (·.of_agree hO) (·.of_agree hO), v, ru, e1, by rw [e4]; exact t3⟩)
    · exact .inr (.inr ⟨t1.of_agree hO, t2.of_agree (hlow _ _ (hsl 3 (by decide)) (by decide)), hon t3⟩)
  · obtain ⟨r3, M, a1, rfl, -⟩ := back v r1 h1
    obtain ⟨r4, M', b1, rfl, -⟩ := back v' r2 h2
    exact h.uniq v v' r3 r4 a1 b1 o1 o2
  · obtain ⟨r0, M, e, rfl, hMq⟩ := back v r1 h1
    obtain ⟨a, b, c⟩ := h.run v r0 e
    exact ⟨a, b, rung_other c hMq⟩
  · obtain ⟨r3, M, a1, rfl, -⟩ := back v r1 h1
    obtain ⟨r4, M', b1, rfl, -⟩ := back v' r2 h2
    exact h.dist v v' r3 r4 hvv a1 b1

theorem init_inv : GInv ([], fun _ ↦ 0) ⟨mem, ⟨σ2, fun w ↦ lineTok (lines w), fun _ ↦ False⟩, 0, fun _ ↦ none⟩ where
  rt := rtAt2
  thr := ⟨rfl, rfl⟩
  tok := rfl
  gone := rfl
  prot _ h := h
  same _ _ _ _ := rfl
  til := rfl
  stop _ h := by cases h
  live _ h := h
  fresh _ h := .inl h
  ok _ := .inl rfl
  inj _ _ _ _ := rfl
  zero _ _ _ := rfl
  done _ h := by cases h
  once := .inl ⟨once_mem, rfl, (fun _ _ h ↦ by cases h), (fun _ h ↦ by cases h)⟩
  uniq _ _ _ _ h := by cases h
  run _ _ h := by cases h
  dist _ _ _ _ _ h := by cases h

end ProverAsm.Runtime.LibcWitness.Two

end
