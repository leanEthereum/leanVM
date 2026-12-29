module

public import ProverAsm.Bus.X64.Sort.HeapK.Facts

/-!
# `heapsort`: each cut's step

From each cut the code reaches the return or another cut (`node`, `fact`) of smaller measure `μ`: the turns left
(ghost 18), then the cut's phase within the turn, the sift's node (ghost 22) within it. Each step follows the model
(`Model.Sort.Heap`) by its unfolding: `outer_succ`, `step`, `sift_eq` (`sift_no`, `sift_keep`, `sift_swap`) and the
child `pick` (`pick_left`, `pick_both`).
-/

namespace ProverAsm.Bus.X64.Sort.HeapK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub and15_toNat)

set_option Elab.async false

@[expose] public section

/-! ## The model's unfolding -/

section
variable {α : Type} [Inhabited α] {le : α → α → Prop} [DecidableRel le]

theorem getD_eq {L : List α} {j : Nat} (h : j < L.length) : L.getD j default = L[j] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem swapL_self {L : List α} {j : Nat} (h : j < L.length) : swapL L j j = L := by
  rw [swapL_eq h h]; simp

theorem sift_no {n : Nat} {L : List α} {node : Nat} (h : ¬2 * node + 1 < n) : sift le n L node = L := by
  rw [sift_eq, ite_eq_right h]

theorem pick_lt {n : Nat} {L : List α} {node : Nat} (h : 2 * node + 1 < n) : pick le n L node < n := by
  rcases pick_cases le n L node with h' | h' <;> omega

theorem sift_keep {n : Nat} {L : List α} {node : Nat} (h1 : 2 * node + 1 < n)
    (h2 : le (L.getD (pick le n L node) default) (L.getD node default)) : sift le n L node = L := by
  rw [sift_eq, ite_eq_left h1, ite_eq_right fun h => h.2 h2]

theorem sift_swap {n : Nat} {L : List α} {node : Nat} (h1 : 2 * node + 1 < n)
    (h2 : ¬le (L.getD (pick le n L node) default) (L.getD node default)) :
    sift le n L node = sift le n (swapL L node (pick le n L node)) (pick le n L node) := by
  rw [sift_eq, ite_eq_left h1, ite_eq_left ⟨pick_lt h1, h2⟩]

/-- The child picked when the right one is out. -/
theorem pick_left {n : Nat} {L : List α} {node : Nat} (h : ¬2 * node + 2 < n) :
    pick le n L node = 2 * node + 1 := by
  unfold pick; rw [ite_eq_right fun h' => h h'.1]

/-- The child picked from two. -/
theorem pick_both {n : Nat} {L : List α} {node : Nat} (h : 2 * node + 2 < n) :
    pick le n L node = 2 * node + 1 +
      (if le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default) then 0 else 1) := by
  unfold pick
  by_cases h' : le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default)
  · rw [ite_eq_right fun h'' => h''.2 h', ite_eq_left h']
  · rw [ite_eq_left ⟨h, h'⟩, ite_eq_right h']

end

/-! ## The table -/

/-- The cuts after the entry. -/
def node (s : Shape) : Nat → Cut2
  | 0 => top s | 1 => sw s | 2 => sw0 s | 3 => sf s | 4 => sf2 s | _ => c7 s

/-- The cuts' facts. -/
def fact (s : Shape) {α : Type} [Inhabited α] (rt : Runtime) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop)
    (le : α → α → Prop) [DecidableRel le] (xs : List α) (m0 : MachineData) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PTop s rt σ At le xs m0 | 1 => PSw s rt σ At le xs m0 | 2 => PSw0 s rt σ At le xs m0
  | 3 => PSf s rt σ At le xs m0 | 4 => PSf2 s rt σ At le xs m0 | _ => PC7 s rt σ At le xs m0

/-- The phase within a turn: the swap, then the sift by its node (ghost 22). -/
def ph : Nat → (Nat → BitVec 64) → Nat
  | 0, _ => 0
  | 1, _ | 2, _ => 2 ^ 68
  | 3, g => 3 * (2 ^ 64 - (g 22).toNat) + 3
  | 4, g => 3 * (2 ^ 64 - (g 22).toNat) + 2
  | _, g => 3 * (2 ^ 64 - (g 22).toNat) + 1

/-- The measure: the turns left (ghost 18), then the phase. -/
def μ (n : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat := 2 ^ 70 * (g 18).toNat + ph n g

theorem ph_lt (n : Nat) (g : Nat → BitVec 64) : ph n g < 2 ^ 70 := by
  have := (g 22).isLt
  unfold ph; split <;> omega

theorem ph_sf_lt (g : Nat → BitVec 64) : ph 3 g < 2 ^ 68 := by
  have := (g 22).isLt
  simp only [ph]; omega

/-- A step to a turn with fewer turns left. -/
theorem μ_lt18 {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : (g' 18).toNat < (g 18).toNat) :
    μ n' g' d' < μ n g d := by
  have := ph_lt n' g'
  unfold μ
  have : 2 ^ 70 * (g' 18).toNat + 2 ^ 70 ≤ 2 ^ 70 * (g 18).toNat := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  omega

/-- A step within the turn. -/
theorem μ_same {n n' : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : g' 18 = g 18)
    (hp : ph n' g' < ph n g) : μ n' g' d' < μ n g d := by
  unfold μ; rw [h]; omega

/-! ## The steps -/

section
variable [Host] {s : Shape} {α : Type} [Inhabited α] {At : DataMem → BitVec 64 → α → Prop}
  {le : α → α → Prop} [DecidableRel le] (C : Code s At le) {rt : Runtime} {S : Nat} {σ : RtState} {xs : List α}
  {m0 : MachineData} {k : Nat}

/-- What every step uses. -/
structure Hyp (C : Code s At le) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (k : Nat) :
    Prop where
  hp : Placed C.code k
  pre : Pre s rt S σ At xs m0
  hS : s.F ≤ S
  loc : Local At s.sz
  map : ElemMapped At s.sz
  mov : Moves At s.sz
  sorted : (heapsort le xs).Pairwise le

/-- Where a run ends. -/
abbrev DoneH (s : Shape) (rt : Runtime) (S : Nat) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop)
    (le : α → α → Prop) (xs : List α) (m0 : MachineData) : MachineState → Prop :=
  Done rt S σ At s.sz (List.Pairwise le) xs m0

/-- Where a run ends: at its return, the code calling no stop entry. -/
abbrev DoneHN (s : Shape) (rt : Runtime) (S : Nat) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop)
    (le : α → α → Prop) (xs : List α) (m0 : MachineData) : MachineState → Prop :=
  DoneS NoStop rt S σ At s.sz (List.Pairwise le) xs m0

/-- A step's end: the return, or a cut of smaller measure. -/
abbrev Next (s : Shape) (rt : Runtime) (S : Nat) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop)
    (le : α → α → Prop) [DecidableRel le] (xs : List α) (m0 : MachineData) (k n : Nat) (g : Nat → BitVec 64)
    (st : MachineState) : MachineState → Prop :=
  fun st' => DoneHN s rt S σ At le xs m0 st' ∨
    ∃ n' g', AtH s k S xs m0 (node s n') (fact s rt σ At le xs m0 n') g' st' ∧ μ n' g' st'.data < μ n g st.data

variable {C}

theorem Hyp.len_pos (h : Hyp C rt S σ xs m0 k) : 1 ≤ xs.length := h.pre.2.2.2.1

theorem Hyp.len_lt (h : Hyp C rt S σ xs m0 k) : xs.length < 2 ^ 63 := by
  have := h.pre.2.2.2.2.2.1
  have := Nat.le_mul_of_pos_left xs.length C.sz_pos
  omega

theorem Hyp.rsi (h : Hyp C rt S σ xs m0 k) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← h.pre.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] [Inhabited α] [DecidableRel le] in
theorem dirty_fr {c : Cut2} (h : c.dirty = frD s) : ∀ q ∈ c.dirty, q = (0, 0, s.F) := fun q hq => by
  rw [h, frD, List.mem_singleton] at hq; exact hq

omit [Host] in
theorem ww_edge {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ' A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h; exact h.1.1.2

omit [Host] in
theorem ww_ret {A : Cut2} {Sy : SState} {lim : List (Nat × Nat × Nat)} (h : retOk s A Sy lim = true) :
    writesWithin Sy lim = true := by
  simp only [retOk, exitOk, Bool.and_eq_true] at h; exact h.2

omit [Host] in
theorem at_elem {d : DataMem} {L : List α} (hv : ElemsAt At s.sz d (reg m0 .rdi) L) {j : Nat} (hj : j < L.length) :
    At d (ea s m0 j) (L.getD j default) := by
  rw [getD_eq hj]; exact hv j hj

omit [Host] in
theorem ea_zero (m0 : MachineData) : reg m0 .rdi = ea s m0 0 := by
  rw [ea, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

omit [Host] [Inhabited α] in
theorem elem_of (C : Code s At le) [Kraken.Labels] {E : Env} {x : Sym} {j : Nat} (h5 : E.vars 5 = reg m0 .rdi) (hj : j < 2 ^ 64)
    (hx : x.eval E = BitVec.ofNat 64 j) : (s.elemAt x).eval E = ea s m0 j := by
  rw [C.helem, h5, hx, toNat_ofNat_of hj]

/-- The frame's facts across a leaf that writes the frame only. -/
theorem base_fr (h : Hyp C rt S σ xs m0 k) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtH s k S xs m0 c P g st)
    (hc0 : c.rs[0]? = some (17, s.F + 8)) {L : List α} (hb : Base s rt σ At xs m0 L st.data) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (frW s) = true) :
    Base s rt σ At xs m0 L st'.data := by
  obtain ⟨hdf, hinv, hv, hL⟩ := hb
  obtain ⟨hinv', hv'⟩ := leaf_fr h.pre h.hS h.loc hA hc0 hm hw (by simp [Fr, frW]) hinv hL hv
  exact ⟨(Coarsen.df_leaf hm).trans hdf, hinv', hv', hL⟩

/-- An alias at a region's base. -/
theorem alias_at {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {x : Sym} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (B.envAt k g' d).regions[r]? = some (b, n)) (hx : x.eval (B.envAt k g' d) = b) :
    x.eval (B.envAt k g' d) = (B.envAt k g' d).base r + BitVec.ofInt 64 0 := by
  rw [Env.base_eq hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hx

/-- An alias at offset `o` of region `r`. -/
theorem alias_off {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData} {x : Sym} {r : Nat} {b : BitVec 64} {n : Nat}
    {o : Int} (hr : (B.envAt k g' d).regions[r]? = some (b, n)) (hx : x.eval (B.envAt k g' d) = b + BitVec.ofInt 64 o) :
    x.eval (B.envAt k g' d) = (B.envAt k g' d).base r + BitVec.ofInt 64 o := by
  rw [Env.base_eq hr]; exact hx

/-- The swap's slot is 16-byte aligned. -/
theorem align_sw (h : Hyp C rt S σ xs m0 k) {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hB0 : B.rs[0]? = some (17, s.F + 8)) (hB : B.bounds = alignSw) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 s.F) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d)).toNat < q.2 := by
  obtain ⟨hS0, -⟩ := stack_bounds h.pre
  have hal := pre_align h.pre
  have hF := C.F_al
  rw [hB]
  intro q hq
  simp only [alignSw, alignFactAt, List.mem_singleton] at hq
  subst hq
  have hb : (B.envAt k g' d).regions[0]? = some (g' 17, s.F + 8) := by
    show (B.regions g')[0]? = _; rw [Cut.regions_get, hB0]; rfl
  show (BinOp.apply .and .W64 ((B.envAt k g' d).base 0 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
  rw [and15_toNat, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, Env.base_eq hb, h17,
    rsp_sub (by have := h.hS; omega)]
  omega

/-! ### The entry -/

/-- **From the entry**: the loop's head, `len + len / 2` turns left. -/
theorem entry_step (h : Hyp C rt S σ xs m0 k) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtH s k S xs m0 (top s) (PTop s rt σ At le xs m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA : AtH s k S xs m0 (entry s) (fun _ d => d.df = false) (g0 m0 s.F) ⟨m0, Host.addrOf k⟩ :=
    entry_at h.pre h.hS
  obtain ⟨S0, hw, ok⟩ := C.wE
  have hn := h.len_lt
  have hl := h.len_pos
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  let E := (entry s).envAt k (g0 m0 s.F) m0
  have e4 : E.vars 4 = BitVec.ofNat 64 xs.length := (g0_reg (F := s.F) .rsi).trans h.rsi
  have e18 : gOf σE E 18 = BitVec.ofNat 64 (xs.length + xs.length / 2) := by
    show BinOp.apply .add .W64 (E.vars 4) (BinOp.apply .shr .W64 (E.vars 4) (BitVec.ofNat 64 1)) = _
    rw [Coarsen.add64, Coarsen.shr1, e4]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_of (by omega),
      toNat_ofNat_of (by omega), Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hb : Base s rt σ At xs m0 xs st'.data :=
    base_fr h hA rfl ⟨hA.p, h.pre.1.2.1, h.pre.2.1, rfl⟩ hm (ww_edge ok)
  exact .done _ ⟨_, to_cut (B := top s) h.pre h.hS h.map C.sz_pos hA rfl (elemRegs0 rfl) (fun q hq => by cases hq) hm hpc ok
    (limOk_frW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
    (fun q hq => by cases hq) ⟨xs, xs.length + xs.length / 2, hb, by omega, le_rfl, e18, rfl⟩⟩

/-! ### The loop's head -/

/-- **A turn starts**: the return (none: `len ≥ 1`), the next turn, a sift that builds the heap, or a swap. -/
theorem top_step (h : Hyp C rt S σ xs m0 k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtH s k S xs m0 (top s) (PTop s rt σ At le xs m0) g st) :
    Eventually (step1 Host.exe) (Next s rt S σ At le xs m0 k 0 g st) st := by
  obtain ⟨L, c, hb, hc1, hc2, h18, hE⟩ := hA.p
  obtain ⟨S0, S1, S2, S3, hw, -, ok1, ok2, ok3, ok3'⟩ := C.wTop
  have hn := h.len_lt
  have hlen := h.len_pos
  have e4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans h.rsi
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (top s).envAt k g st.data
  have hci : c - 1 < 2 ^ 64 := by omega
  have hlb : xs.length < 2 ^ 64 := by omega
  have eiT : iT.eval E = BitVec.ofNat 64 (c - 1) := by
    rw [ev_iT]; show g 18 - _ = _; rw [h18, ofNat_sub_ofNat hc1]
  have e4E : E.vars 4 = BitVec.ofNat 64 xs.length := e4
  have gei : (geC iT (.var 4)).eval E = decide (xs.length ≤ c - 1) := geC_of hci hlb eiT e4E
  have enode : xs.length ≤ c - 1 → nodeT.eval E = BitVec.ofNat 64 (c - 1 - xs.length) := fun hl => by
    rw [ev_nodeT]; show g 18 - _ - g 4 = _; rw [h18, e4, ofNat_sub_ofNat hc1, ofNat_sub_ofNat hl]
  have emin : (minS iT).eval E = BitVec.ofNat 64 (min (c - 1) xs.length) := minS_of hci hlb e4E eiT
  have ekid : xs.length ≤ c - 1 → (geC (kidS nodeT) (minS iT)).eval E =
      decide (min (c - 1) xs.length ≤ 2 * (c - 1 - xs.length) + 1) := fun hl =>
    geC_of (by omega) (by omega) (kidS_of (enode hl)) emin
  have hstep : outer le xs.length L c = outer le xs.length (step le xs.length L (c - 1)) (c - 1) := by
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rfl
  have hd := dirty_fr (c := top s) rfl
  have μ1 : ∀ {n'} {g' : Nat → BitVec 64} {d'}, g' 18 = BitVec.ofNat 64 (c - 1) → μ n' g' d' < μ 0 g st.data :=
    fun he => μ_lt18 (by rw [he, h18, toNat_ofNat_of hci, toNat_ofNat_of (by omega)]; omega)
  refine At2.walk h.hp hA (cuts := cuts s) (jt := C.jt) hw ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the return: none, `len ≥ 1`
    have c1 : (zeroC iT).eval E = true := hc.1
    have c3 : (geC iT (.var 4)).eval E = true := hc.2.2.1
    rw [zeroC_of hci eiT, decide_eq_true_eq] at c1
    rw [gei, decide_eq_true_eq] at c3
    omega
  · -- the next turn: the node has no child
    have c1 : (zeroC iT).eval E = false := hc.1
    have c2 : (geC (kidS nodeT) (minS iT)).eval E = true := hc.2.1
    have c3 : (geC iT (.var 4)).eval E = true := hc.2.2.1
    rw [zeroC_of hci eiT, decide_eq_false_iff_not] at c1
    rw [gei, decide_eq_true_eq] at c3
    rw [ekid c3, decide_eq_true_eq] at c2
    have hs : step le xs.length L (c - 1) = L := by
      unfold step; rw [ite_eq_left c3, sift_no (by omega)]
    have e18 : gOf σTT E 18 = BitVec.ofNat 64 (c - 1) := eiT
    refine .done _ (.inr ⟨0, _, to_cut (B := top s) h.pre h.hS h.map C.sz_pos hA rfl (elemRegs0 rfl) hd hm hpc ok1
      (limOk_frW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨L, c - 1, base_fr h hA rfl hb hm (ww_edge ok1), by omega, by omega, e18, by show outer _ _ _ _ = _; rw [← hs, ← hstep]; exact hE⟩,
      μ1 e18⟩)
  · -- the sift that builds the heap
    have c2 : (geC (kidS nodeT) (minS iT)).eval E = false := hc.1
    have c3 : (geC iT (.var 4)).eval E = true := hc.2.1
    rw [gei, decide_eq_true_eq] at c3
    rw [ekid c3, decide_eq_false_iff_not] at c2
    have hmin : min (c - 1) xs.length = xs.length := Nat.min_eq_right c3
    have e18 : gOf σTS E 18 = BitVec.ofNat 64 (c - 1) := eiT
    have e22 : gOf σTS E 22 = BitVec.ofNat 64 (c - 1 - xs.length) := enode c3
    have e23 : gOf σTS E 23 = BitVec.ofNat 64 (2 * (c - 1 - xs.length) + 1) := kidS_of (enode c3)
    have e24 : gOf σTS E 24 = BitVec.ofNat 64 (2 * (c - 1 - xs.length)) := by
      show BinOp.apply .add .W64 (nodeT.eval E) (nodeT.eval E) = _
      rw [Coarsen.add64, enode c3, ← BitVec.ofNat_add, Nat.two_mul]
    have hs : step le xs.length L (c - 1) = sift le xs.length L (c - 1 - xs.length) := by
      unfold step; rw [ite_eq_left c3]
    refine .done _ (.inr ⟨3, _, to_cut (B := sf s) h.pre h.hS h.map C.sz_pos hA rfl (elemRegs0 rfl) hd hm hpc ok2
      (limOk_frW s) rfl rfl rfl rfl (elemRegs0 rfl) (apartNone rfl) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      ⟨L, c - 1, c - 1 - xs.length, base_fr h hA rfl hb hm (ww_edge ok2),
        ⟨by omega, e18, emin, e22, by omega, by show outer _ _ _ _ = _; rw [hmin, ← hs, ← hstep]; exact hE⟩, e23, e24⟩, μ1 e18⟩)
  · -- the swap
    have c3 : (geC iT (.var 4)).eval E = false := hc.1
    rw [gei, decide_eq_false_iff_not] at c3
    have hs : outer le xs.length (step le xs.length L (c - 1)) (c - 1) = heapsort le xs := by rw [← hstep]; exact hE
    by_cases hi0 : c - 1 = 0
    · -- of element `0` with itself
      have e18 : gOf σTT E 18 = 0#64 := by rw [show gOf σTT E 18 = _ from eiT, hi0]
      have e5' : gOf σTT E 5 = ea s m0 0 := e5.trans (ea_zero m0)
      refine .done _ (.inr ⟨2, _, to_cut (B := sw0 s) h.pre h.hS h.map C.sz_pos hA rfl (elemRegs0 rfl) hd hm hpc ok3'
        (limOk_frW s) rfl rfl rfl rfl (elemRegs1 rfl e5' hlen) (apart0 rfl) (fun q hq => ?_)
        (align_sw h rfl rfl (by rw [← base17 hA]; rfl))
        ⟨L, base_fr h hA rfl hb hm (ww_edge ok3'), e18, by rw [← hi0]; exact hs⟩, μ1 (by rw [e18, hi0])⟩)
      have hr1 : ((sw0 s).envAt k (gOf σTT E) st'.data).regions[1]? = some (ea s m0 0, s.sz) := by
        show some (gOf σTT E 5, s.sz) = _; rw [e5']
      simp only [sw0, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_at hr1 e5'
      · exact alias_at hr1 (elem_of C e5 (by decide) e18)
    · -- of elements `0` and `i`
      have e18 : gOf (σTW s) E 18 = BitVec.ofNat 64 (c - 1) := eiT
      have e19 : gOf (σTW s) E 19 = ea s m0 (c - 1) := elem_of C e5 hci eiT
      have e5' : gOf (σTW s) E 5 = ea s m0 0 := e5.trans (ea_zero m0)
      have hne : gOf (σTW s) E 5 ≠ gOf (σTW s) E 19 := by
        rw [e5', e19]; exact fun he => hi0 (ea_inj h.pre C.sz_pos hlen (by omega) he).symm
      refine .done _ (.inr ⟨1, _, to_cut (B := sw s) h.pre h.hS h.map C.sz_pos hA rfl (elemRegs0 rfl) hd hm hpc ok3
        (limOk_frW s) rfl rfl rfl rfl (elemRegs2 rfl e5' hlen e19 (by omega)) (apart2 rfl hne) (fun q hq => ?_)
        (align_sw h rfl rfl (by rw [← base17 hA]; rfl))
        ⟨L, c - 1, base_fr h hA rfl hb hm (ww_edge ok3), by omega, by omega, e18, e19, hs⟩, μ1 e18⟩)
      simp only [sw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact alias_at (show ((sw s).envAt k (gOf (σTW s) E) st'.data).regions[1]? = some (ea s m0 0, s.sz) by
          show some (gOf (σTW s) E 5, s.sz) = _; rw [e5']) e5'
      · exact alias_at (show ((sw s).envAt k (gOf (σTW s) E) st'.data).regions[2]? = some (ea s m0 (c - 1), s.sz) by
          show some (gOf (σTW s) E 19, s.sz) = _; rw [e19]) (elem_of C e5 hci e18)

end

end

end ProverAsm.Bus.X64.Sort.HeapK
