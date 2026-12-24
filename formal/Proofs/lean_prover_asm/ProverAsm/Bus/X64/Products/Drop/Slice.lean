module

public import ProverAsm.Bus.X64.Products.Drop.SliceExec
public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Heavy

/-!
# The drops of slices of records of `Vec`s meet `SliceGlueSpec` (x86-64)

A slice's drop (`Sh`, checked by `Sh.Ok`) frees, in order, the addresses `SliceGlueSpec` lists:
record by record, each of its `V` `Vec`s' buffers. The caller names the blocks `bl` at those
addresses, so the run's blocks given back are always a prefix of `bl`, `bl.take n` after the first
`n` addresses (`RowSet.take_next`). The drop reads only the slice, which no block overlaps.

The run, on `Shim.Drop.Run`'s frame kit: the registers it keeps at record `i`, `Vec` `v` (`Inv`);
a record's `Vec`s (`vec_spec`); the move on, to the next record or the end (`next_spec`); the
records (`recs_spec`); the prologue (`pro_spec`); `drop_spec` assembles them, with the empty
slice's return.

`dropLeaves_spec`, `dropLayers_spec` and `dropGuard_spec` are the `Callees` fields `dropLeaves`,
`dropLayers` and `dropGuard`.
-/

namespace ProverAsm.Bus.X64.Products.Drop.Slice

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End ProverX64V3Clmul.DropGlue
open ProverX64V3Clmul.DropGlue.RowSet (upToL upToL_zero upToL_succ upToL_prefix vecFree_zero vecFree_ne
  wordOf_lt8 take_next take_all bytes_of_wordAt cz_eval kept_of_same)

/-! ## The addresses in the order the drop frees them -/

@[expose] public section

/-- Record `i` of the slice at `T`. -/
abbrev recA (sh : Sh) (T : BitVec 64) (i : Nat) : BitVec 64 := T + BitVec.ofNat 64 (sh.stride * i)

/-- The addresses the first `v` `Vec`s of the record at `a` free. -/
def vecL (d : DataMem) (a : BitVec 64) (v : Nat) : List (BitVec 64) :=
  upToL (fun v ↦ vecFree d (a + BitVec.ofNat 64 (24 * v))) v

/-- The addresses the first `i` records free. -/
def recL (sh : Sh) (d : DataMem) (T : BitVec 64) (i : Nat) : List (BitVec 64) :=
  upToL (fun i ↦ vecL d (recA sh T i) sh.V) i

end

public section

theorem free_eq (sh : Sh) (d : DataMem) (T : BitVec 64) (n : Nat) :
    arrayFree sh.stride T n (fun e ↦ fieldsFree 24 sh.V e (vecFree d)) = recL sh d T n := rfl

theorem recL_succ (sh : Sh) (d : DataMem) (T : BitVec 64) (i : Nat) :
    recL sh d T (i + 1) = recL sh d T i ++ vecL d (recA sh T i) sh.V := upToL_succ _ i

theorem vecL_succ (d : DataMem) (a : BitVec 64) (v : Nat) :
    vecL d a (v + 1) = vecL d a v ++ vecFree d (a + BitVec.ofNat 64 (24 * v)) := upToL_succ _ v

/-- Field `f` of the `Vec` `o` bytes into `a`. -/
theorem fieldOf_off (d : DataMem) (a : BitVec 64) (o f : Nat) :
    fieldOf d (a + BitVec.ofNat 64 o) f = wordOf d (a + BitVec.ofNat 64 (o + 8 * f)) 8 := by
  rw [fieldOf, add_add_ofNat]

/-- `x` is zero exactly when its value is. -/
theorem beq_zero (x : BitVec 64) : (x == 0#64) = decide (x.toNat = 0) := by
  by_cases h : x.toNat = 0
  · rw [decide_eq_true h, show x = 0#64 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)]
    rfl
  · rw [decide_eq_false h]
    exact beq_false_of_ne fun e ↦ h (by rw [e]; rfl)

/-- Two multiples of a positive `s` within `2^64`, `s·j ≤ s·n`, are equal as words exactly when
`j = n`. -/
theorem ofNat_mul_eq {s j n : Nat} (hs : 0 < s) (hj : 0 < j) (hjn : j ≤ n) (hn : s * n ≤ 2 ^ 64) :
    (BitVec.ofNat 64 (s * n) == BitVec.ofNat 64 (s * j)) = decide (j = n) := by
  by_cases h : j = n
  · subst h; simp
  · rw [decide_eq_false h]
    refine beq_false_of_ne fun e ↦ h ?_
    have e' := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e'
    have hlt : s * j < s * n := Nat.mul_lt_mul_of_pos_left (by omega) hs
    have hpos : 0 < s * j := Nat.mul_pos hs hj
    generalize 2 ^ 64 = M at hn e'
    rw [Nat.mod_eq_of_lt (by omega : s * j < M)] at e'
    rcases Nat.lt_or_eq_of_le hn with hn | hn
    · rw [Nat.mod_eq_of_lt hn] at e'
      omega
    · rw [hn, Nat.mod_self] at e'
      omega

theorem Sh.sl_len {sh : Sh} {a n : Nat} (h : a + n ≤ sh.code.length) : (sh.sl a n).length = n := by
  simp only [Sh.sl, List.length_take, List.length_drop]
  omega

theorem Sh.sl_in [Host] {sh : Sh} {k a n : Nat} (hp : Placed sh.code k) (h : a + n ≤ sh.code.length)
    (hn : 0 < n) : (sh.sl a n).IsInfixAt Host.prog (k + a) :=
  (show (sh.sl a n).IsInfixAt sh.code a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [Sh.sl_len h]; exact hn))

/-- `Vec` `v`'s blocks, and the jump on after the last, lie in the code. -/
theorem Sh.Ok.vb_le {sh : Sh} (hsh : sh.Ok) {v : Nat} (hv : v ≤ sh.V) : sh.vb v + 2 ≤ sh.code.length ∧
    sh.vb v + 5 * (sh.V - v) = sh.vb sh.V := by
  have := hsh.len
  simp only [Sh.vb] at *
  constructor <;> omega

theorem Sh.Ok.stride_pos {sh : Sh} (hsh : sh.Ok) : 0 < sh.stride := by
  have := hsh.pos; have := hsh.fits; omega

end

/-! ## The run -/

@[expose] public section

/-- The slice's length. -/
abbrev nOf (m0 : MachineData) : Nat := (reg m0 .rsi).toNat

/-- The slice, the drop's one object. -/
abbrev tObj (sh : Sh) (m0 : MachineData) : List Blk := [(reg m0 .rdi, sh.stride * nOf m0)]

/-- `Vec` `v` of record `i`. -/
abbrev vecA (sh : Sh) (m0 : MachineData) (i v : Nat) : BitVec 64 :=
  recA sh (reg m0 .rdi) i + BitVec.ofNat 64 (24 * v)

/-- The number of blocks given back before record `i`'s `Vec` `v`. -/
abbrev nAt (sh : Sh) (m0 : MachineData) (i v : Nat) : Nat :=
  (recL sh m0.dmem (reg m0 .rdi) i ++ vecL m0.dmem (recA sh (reg m0 .rdi) i) v).length

/-- The environment of record `i`: the frame and the record. -/
abbrev rEnv [Kraken.Labels] (sh : Sh) (m0 m : MachineData) (i : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm tF m0, (recA sh (reg m0 .rdi) i, sh.stride)] (fun _ ↦ 0) ret

/-- The environment of the frame alone. -/
abbrev nEnv [Kraken.Labels] (m0 m : MachineData) : Env := Env.ofMachine m [frm tF m0] (fun _ ↦ 0) 0

/-- **The run's invariant** at record `i`'s `Vec` `v`: `Tail` with the blocks before it given back,
RBX the slice, R15 the record's offset, R14 the slice's bytes, R12 `free`, RBP and R13 kept. -/
structure Inv [Host] (sh : Sh) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk)
    (m0 mp : MachineData) (i v : Nat) (st : MachineState) : Prop where
  tail : Tail tF rt S σ bl m0 mp (bl.take (nAt sh m0 i v)) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (sh.stride * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (sh.stride * nOf m0)
  r12 : st.data.regs.get64 .r12 = (Kraken.label! "free").toBitVec
  rbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp
  r13 : st.data.regs.get64 .r13 = m0.regs.get64 .r13
  lt : i < nOf m0

end

public section
variable [Host] {sh : Sh} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 mp : MachineData}
  {bl : List Blk}

theorem match_r {m : MachineData} {i : Nat} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P)
    (hb : m.regs.get64 .rbx = reg m0 .rdi) (h15 : m.regs.get64 .r15 = BitVec.ofNat 64 (sh.stride * i))
    (h12 : m.regs.get64 .r12 = (Kraken.label! "free").toBitVec) (ret : BitVec 64) :
    Match (rEnv sh m0 m i ret) (rS sh.stride) m :=
  match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hr.trans frm8.symm, h12, trivial⟩ trivial trivial
    ⟨by
      show BinOp.apply .add .W64 (m.regs.get64 .rbx) (m.regs.get64 .r15) = recA sh (reg m0 .rdi) i + BitVec.ofInt 64 0
      simp only [BinOp.apply, low_W64, ext_W64, hb, h15]
      exact (BitVec.add_zero _).symm, trivial⟩

theorem match_n {m : MachineData} (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 tF.P) : Match (nEnv m0 m) nS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frm8.symm, trivial⟩ trivial trivial trivial

section
variable (hsh : sh.Ok) (V : Pre tF rt S σ (tObj sh m0) bl m0) (P : Pushed tF rt S σ m0 mp)
include V

omit V [Host] in
theorem tObj_mem : (reg m0 .rdi, sh.stride * nOf m0) ∈ tObj sh m0 := List.mem_singleton_self _

theorem slice_noWrap : NoWrap (reg m0 .rdi) (sh.stride * nOf m0) := (V.obj _ tObj_mem).2.1

/-- `o` bytes into record `i`, `n` of them inside it, are in the slice. -/
theorem rWithin {i o n : Nat} (hi : i < nOf m0) (h : o + n ≤ sh.stride) (hn : 0 < n) :
    ProverX64V3Clmul.Shim.Drop.Within (recA sh (reg m0 .rdi) i + BitVec.ofNat 64 o) n (reg m0 .rdi)
      (sh.stride * nOf m0) := by
  rw [add_add_ofNat]
  refine within_add (slice_noWrap V) ?_ hn
  have : sh.stride * (i + 1) ≤ sh.stride * nOf m0 := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  omega

include hsh in
/-- Record `i`'s environment is well formed. -/
theorem rEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) {i : Nat} (hi : i < nOf m0) (ret : BitVec 64) :
    (rEnv sh m0 m i ret).WF := by
  have hW := rWithin V hi (o := 0) (n := sh.stride) (by omega) hsh.stride_pos
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hW
  have ha := V.area_obj (st := ⟨m, 0⟩) hk tObj_mem hW hsh.stride_pos
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩
    · exact ha.1
  · rw [List.mem_singleton] at he
    subst he
    exact ha.2

/-- The frame's environment is well formed. -/
theorem nEnv_wf {m : MachineData} (hk : Kept m0.dmem m.dmem) : (nEnv m0 m).WF :=
  wf_of_list (fun x hx ↦ by
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨V.frm_mapped (st := ⟨m, 0⟩) hk, V.frm_noWrap⟩)
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

section
variable {i v : Nat} {st : MachineState}

omit V in
theorem Inv.match_r (I : Inv sh rt S σ bl m0 mp i v st) (ret : BitVec 64) :
    Match (rEnv sh m0 st.data i ret) (rS sh.stride) st.data :=
  Slice.match_r I.tail.rsp I.rbx I.r15 I.r12 ret

include P in
/-- A word of record `i` at a state of the run: its entry value. -/
theorem Inv.load (I : Inv sh rt S σ bl m0 mp i v st) {o : Nat} (ho : o + 8 ≤ sh.stride) (ret : BitVec 64) :
    (rEnv sh m0 st.data i ret).load 1 o 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (recA sh (reg m0 .rdi) i + BitVec.ofNat 64 o) 8) := by
  have hW := rWithin V I.lt ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj V P tObj_mem hW⟩
  exact (V.area_obj (I.tail.kept P) tObj_mem hW (by decide)).1.1

end
end

/-! ## A record's `Vec`s, the move on, the records -/

section
variable (hsh : sh.Ok) (hp : Placed sh.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
  (V : Pre tF rt S σ (tObj sh m0) bl m0) (P : Pushed tF rt S σ m0 mp)
  (hB : bl.map (·.1) = recL sh m0.dmem (reg m0 .rdi) (nOf m0))

omit [Host] in
/-- The addresses before record `i`'s `Vec` `v`'s buffer, and it, are a prefix of the slice's. -/
theorem pre_prefix {i v : Nat} (hi : i < nOf m0) (hv : v < sh.V) :
    recL sh m0.dmem (reg m0 .rdi) i ++ vecL m0.dmem (recA sh (reg m0 .rdi) i) v ++
        vecFree m0.dmem (vecA sh m0 i v) <+: recL sh m0.dmem (reg m0 .rdi) (nOf m0) := by
  rw [List.append_assoc, ← vecL_succ]
  have h1 : vecL m0.dmem (recA sh (reg m0 .rdi) i) (v + 1) <+: vecL m0.dmem (recA sh (reg m0 .rdi) i) sh.V :=
    upToL_prefix _ (by omega)
  have h2 : recL sh m0.dmem (reg m0 .rdi) (i + 1) <+: recL sh m0.dmem (reg m0 .rdi) (nOf m0) :=
    upToL_prefix _ (by omega)
  rw [recL_succ] at h2
  exact ((List.prefix_append_right_inj _).mpr h1).trans h2

include hsh hp hdk hfree hSf V P hB in
/-- **Record `i`'s `Vec`s from `v` on**: their buffers given back, at the move on. -/
theorem vec_spec {i : Nat} : ∀ c v st, sh.V - v = c → v < sh.V → Inv sh rt S σ bl m0 mp i v st →
    st.pc = Host.addrOf (k + sh.vb v) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (sh.pro + 12)) ∧
      Inv sh rt S σ bl m0 mp i sh.V st') st := by
  have hlen := hsh.len
  have hfits := hsh.fits
  intro c
  induction c with
  | zero => intro v st hc hv; omega
  | succ c ih =>
  intro v st hc hv I hpc
  obtain ⟨-, htest, hcall⟩ := hsh.vecs v hv
  have hvb := hsh.vb_le (Nat.le_of_lt hv)
  have hvV := hsh.vb_le (Nat.le_refl sh.V)
  have hvs : sh.vb (v + 1) = sh.vb v + 5 := by simp only [Sh.vb]; omega
  -- The end of `Vec` `v`, its buffer given back if any: on to the next `Vec`'s, or the move on.
  have after : ∀ st5, Inv sh rt S σ bl m0 mp i (v + 1) st5 →
      (st5.pc = Host.addrOf (k + sh.vb (v + 1)) ∨ st5.pc = Kraken.label! (sh.nxt v)) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + (sh.pro + 12)) ∧
        Inv sh rt S σ bl m0 mp i sh.V st') st5 := by
    intro st5 I5 hpc5
    by_cases hlast : v + 1 < sh.V
    · have hpc5' : st5.pc = Host.addrOf (k + sh.vb (v + 1)) := by
        rcases hpc5 with h | h
        · exact h
        · simp only [h, Sh.nxt, hlast, ↓reduceIte]
          have hl := (hsh.vecs (v + 1) hlast).1
          exact hp.label hl
      exact ih (v + 1) st5 (by omega) hlast I5 hpc5'
    · have hV : v + 1 = sh.V := by omega
      rw [hV] at I5
      rcases hpc5 with h | h
      · -- The jump on after the last call.
        obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := hsh.jmp
        have hm := match_n (m0 := m0) I5.tail.rsp
        refine I5.tail.jump hdk (Sh.sl_in hp (by omega) (by decide)) hx ((nEnv_wf V) (I5.tail.kept P)) hm rfl
          hmem (hsame .rsp (by simp)) (by rw [h, ← hV]) fun st6 B6 hm6 _ hpc6 ↦ ?_
        have kp : ∀ r ∈ lRegs, st6.data.regs.get64 r = st5.data.regs.get64 r :=
          fun r hr ↦ kept_of_same hm hm6 hsame hr
        exact .done _ ⟨by rw [hpc6]; exact hp.label hsh.next.1,
          ⟨B6, (kp .rbx (by simp)).trans I5.rbx, (kp .r15 (by simp)).trans I5.r15,
            (kp .r14 (by simp)).trans I5.r14, (kp .r12 (by simp)).trans I5.r12, (kp .rbp (by simp)).trans I5.rbp,
            (kp .r13 (by simp)).trans I5.r13, I5.lt⟩⟩
      · simp only [Sh.nxt, hlast, ↓reduceIte] at h
        exact .done _ ⟨by rw [h]; exact hp.label hsh.next.1, I5⟩
  -- `Vec` `v`'s capacity's test.
  obtain ⟨S', x, hx, rfl, hmem, hsame⟩ := htest
  have hm := I.match_r 0
  have hcap : (rEnv sh m0 st.data i 0).load 1 (24 * v) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (vecA sh m0 i v) 0) := by
    rw [I.load V P (by omega) 0, fieldOf_off]
    simp only [Nat.mul_zero, Nat.add_zero]
  refine I.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((rEnv_wf hsh V) (I.tail.kept P) I.lt 0) hm rfl
    hmem (hsame .rsp (by simp)) hpc fun st1 B1 hm1 _ hpc1 ↦ ?_
  have kp : ∀ r ∈ lRegs, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  have I1 : Inv sh rt S σ bl m0 mp i v st1 :=
    ⟨B1, (kp .rbx (by simp)).trans I.rbx, (kp .r15 (by simp)).trans I.r15, (kp .r14 (by simp)).trans I.r14,
      (kp .r12 (by simp)).trans I.r12, (kp .rbp (by simp)).trans I.rbp, (kp .r13 (by simp)).trans I.r13, I.lt⟩
  rw [cz_eval hcap (wordOf_lt8 _ _)] at hpc1
  have hvl := vecL_succ m0.dmem (recA sh (reg m0 .rdi) i) v
  by_cases hz : fieldOf m0.dmem (vecA sh m0 i v) 0 = 0
  · -- No buffer.
    simp only [hz, decide_true, ↓reduceIte] at hpc1
    have hn : nAt sh m0 i (v + 1) = nAt sh m0 i v := by
      simp only [nAt, hvl, vecFree_zero hz, List.append_nil]
    exact after st1 { I1 with tail := by rw [hn]; exact I1.tail } (.inr hpc1)
  · -- The buffer given back.
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Sh.sl_len (by omega)] at hpc1
    have hpre := pre_prefix (sh := sh) (m0 := m0) I.lt hv
    rw [vecFree_ne hz] at hpre
    obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next hB hpre
    have hn1 : (recL sh m0.dmem (reg m0 .rdi) i ++ vecL m0.dmem (recA sh (reg m0 .rdi) i) v ++
        [ptrOf m0.dmem (vecA sh m0 i v) 1]).length = nAt sh m0 i (v + 1) := by
      simp only [nAt, hvl, vecFree_ne hz, List.append_assoc]
    rw [hn1] at hbt
    obtain ⟨S'', x', hx', rfl, hmem', hrsp', hkeep', hrdi'⟩ := hcall
    have hm1' := I1.match_r (Host.addrOf (k + (sh.vb v + 3) + (sh.sl (sh.vb v + 3) 2).length)).toBitVec
    have hdv : (Sym.load 1 (24 * v + 8) 8).eval (rEnv sh m0 st1.data i
        (Host.addrOf (k + (sh.vb v + 3) + (sh.sl (sh.vb v + 3) 2).length)).toBitVec) = b.1 := by
      rw [hb1]
      show _ = BitVec.ofNat 64 (fieldOf m0.dmem (vecA sh m0 i v) 1)
      rw [fieldOf_off]
      exact I1.load V P (by omega) _
    refine B1.call V P hdk hSf hfree (Sh.sl_in hp (by omega) (by decide)) hx'
      ((rEnv_wf hsh V) (B1.kept P) I.lt _) rfl hm1' rfl rfl hmem' hrsp' hkeep' hrdi' hdv
      (by rw [hpc1, Nat.add_assoc]) (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩ fun st3 B3 hpc3 hsv3 _ ↦ ?_
    have kc : ∀ r, calleeSaved r = true → st3.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦
      (hsv3.1 r hr).trans (kp r (by cases r <;> simp_all [calleeSaved, lRegs]))
    refine after st3 ⟨by rw [hbt]; exact B3, (kc .rbx rfl).trans I.rbx, (kc .r15 rfl).trans I.r15,
      (kc .r14 rfl).trans I.r14, (kc .r12 rfl).trans I.r12, (kc .rbp rfl).trans I.rbp, (kc .r13 rfl).trans I.r13,
      I.lt⟩ (.inl ?_)
    rw [hpc3, Sh.sl_len (by omega), show k + (sh.vb v + 3) + 2 = k + sh.vb (v + 1) by rw [hvs]; omega]

omit hfree hSf in
include hsh hp hdk V P hB in
/-- **The end** (`i + 1` the slice's length): the pops and the return. -/
theorem end_spec {i : Nat} (hi : i + 1 = nOf m0) (st : MachineState)
    (B : Tail tF rt S σ bl m0 mp (bl.take (nAt sh m0 i sh.V)) st) (hrbp : st.data.regs.get64 .rbp = m0.regs.get64 .rbp)
    (hr13 : st.data.regs.get64 .r13 = m0.regs.get64 .r13) (hpc : st.pc = Host.addrOf (k + (sh.vb sh.V + 1))) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  have hvV := hsh.vb_le (Nat.le_refl sh.V)
  obtain ⟨-, SR, xR, hxR, rfl, hmemR, hrspR, hsvR, hbpR, hr13R⟩ := hsh.ends
  have hd : bl.take (nAt sh m0 i sh.V) = bl := by
    rw [show nAt sh m0 i sh.V = (recL sh m0.dmem (reg m0 .rdi) (nOf m0)).length by
      simp only [nAt, ← recL_succ, hi]]
    exact take_all hB
  rw [hd] at B
  have hcov : Cover tF m0 st SR := by
    refine Cover.of fun r hr ↦ ?_
    cases r <;> first
      | exact absurd hr (by decide)
      | exact .inr ⟨hrbp, hbpR⟩
      | exact .inr ⟨hr13, hr13R⟩
      | exact .inl ⟨_, List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
      | exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  exact ret_done V P hdk B (rest := []) (Sh.sl_in hp (by omega) (by omega)) hxR ((nEnv_wf V) (B.kept P))
    (match_n B.rsp) hmemR hrspR hsvR hcov hpc

include hsh hp hdk hfree hSf V P hB in
/-- **The records from record `i` on**: each record's `Vec`s, the move on, the end. -/
theorem recs_spec : ∀ c i st, nOf m0 - (i + 1) = c → Inv sh rt S σ bl m0 mp i 0 st →
    st.pc = Host.addrOf (k + sh.vb 0) → Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  have hv0 := hsh.vb_le (Nat.zero_le sh.V)
  have h16 : sh.pro + 12 + 4 = sh.vb 0 := by simp only [Sh.vb]
  intro c
  induction c with
  | zero => ?_
  | succ c ih => ?_
  all_goals
    intro i st hc I hpc
    refine Eventually.bind (vec_spec hsh hp hdk hfree hSf V P hB _ 0 st rfl hsh.pos I hpc) fun st1 ⟨hpc1, I1⟩ ↦ ?_
    obtain ⟨-, S', x, hx, rfl, hmem, hsame, h15'⟩ := hsh.next
    have hm := match_n (m0 := m0) I1.tail.rsp
    refine I1.tail.test hdk (Sh.sl_in hp (by omega) (by decide)) hx ((nEnv_wf V) (I1.tail.kept P)) hm rfl hmem
      (hsame .rsp (by simp)) hpc1 fun st2 B2 hm2 _ hpc2 ↦ ?_
    have kp : ∀ r ∈ [Reg64.rsp, .rbx, .rbp, .r12, .r13, .r14], st2.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hr ↦ kept_of_same hm hm2 hsame hr
    have hcond : (SBool.cmp .eq .W64 (.reg .r14) (.bin .add .W64 (.lit sh.stride) (.reg .r15))).eval
        (nEnv m0 st1.data) = decide (i + 1 = nOf m0) := by
      simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
        I1.r14, I1.r15]
      rw [← BitVec.ofNat_add, show sh.stride + sh.stride * i = sh.stride * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]]
      exact ofNat_mul_eq hsh.stride_pos (by omega) I1.lt (by have h := slice_noWrap V; unfold NoWrap at h; omega)
    rw [hcond] at hpc2
  · -- The last record: the end.
    have hi : i + 1 = nOf m0 := by have := I1.lt; omega
    simp only [hi, decide_true, ↓reduceIte] at hpc2
    exact end_spec hsh hp hdk V P hB hi st2 B2 ((kp .rbp (by simp)).trans I1.rbp)
      ((kp .r13 (by simp)).trans I1.r13) (by rw [hpc2]; exact hp.label hsh.ends.1)
  · -- On to record `i + 1`.
    have hi : i + 1 ≠ nOf m0 := by omega
    simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc2
    rw [Sh.sl_len (by omega)] at hpc2
    have hn : nAt sh m0 (i + 1) 0 = nAt sh m0 i sh.V := by
      simp only [nAt, recL_succ, vecL, upToL_zero, List.append_nil]
    refine ih (i + 1) st2 (by omega)
      ⟨by rw [hn]; exact B2, (kp .rbx (by simp)).trans I1.rbx, ?_, (kp .r14 (by simp)).trans I1.r14,
        (kp .r12 (by simp)).trans I1.r12, (kp .rbp (by simp)).trans I1.rbp, (kp .r13 (by simp)).trans I1.r13,
        by have := I1.lt; omega⟩ ?_
    · rw [hm2.regs .r15 _ h15']
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, I1.r15]
      rw [← BitVec.ofNat_add, show sh.stride + sh.stride * i = sh.stride * (i + 1) by rw [Nat.mul_succ, Nat.add_comm]]
    · rw [hpc2]
      rw [Nat.add_assoc, h16]

end

end

/-! ## The prologue and the contract -/

@[expose] public section

/-- The entry's environment: the frame and `free`'s GOT slot. -/
abbrev env0 [Kraken.Labels] (m0 : MachineData) : Env :=
  Env.ofMachine m0 [frm tF m0, (gotAddr "free", 8)] (fun _ ↦ 0) 0

end

public section
variable [Host] {sh : Sh} {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {m0 : MachineData}
  {bl : List Blk}

section
variable (V : Pre tF rt S σ (tObj sh m0) bl m0)
include V

/-- The entry's environment is well formed. -/
theorem env0_wf : (env0 m0).WF := by
  have hg := V.area_got (st := ⟨m0, 0⟩) (fun _ h ↦ h)
  refine wf_of_list (fun x hx ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨V.frm_mapped (st := ⟨m0, 0⟩) (fun _ h ↦ h), V.frm_noWrap⟩
    · exact hg.1
  · rw [List.mem_singleton] at he
    subst he
    exact hg.2

/-- The entry's symbolic state describes the entry. -/
theorem match0 : Match (env0 m0) eS m0 := by
  have hm := match_ofMachine (m := m0) (regions := [frm tF m0, (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := 0) (sregions := [56, 8]) (known := [(.rsp, .ptr 0 48)]) (labels := [])
    (bounds := []) (aliases := [(.label "free@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
    ⟨((frame_rsp (m := m0) (rest := [(gotAddr "free", 8)]) (tF.P + 8) 0).trans (BitVec.add_zero _)).symm, trivial⟩
    trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval] using
    bytes_of_wordAt (V.pre.2.2.2.2.1.1 "free" (by decide)).1 i hi

end

/-- **The prologue**, from the entry's environment at `pro`: the pushes, then the records. -/
theorem pro_spec (hsh : sh.Ok) (hp : Placed sh.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (V : Pre tF rt S σ (tObj sh m0) bl m0) (hB : bl.map (·.1) = recL sh m0.dmem (reg m0 .rdi) (nOf m0))
    (hn : 0 < nOf m0) {Sx : SState} (hbody : sh.ProBody Sx) (st : MachineState) (hm : Match (env0 m0) Sx st.data)
    (hpc : st.pc = Host.addrOf (k + sh.pro)) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (Done tF rt S σ bl m0) st := by
  have hv0 := hsh.vb_le (Nat.zero_le sh.V)
  have hwf0 := env0_wf V
  obtain ⟨S', x, hx, rfl, hfind, hwr, hrsp1, hrbx, hr14, hr15, hr12, hrbp, hr13⟩ := hbody
  have hst : st = ⟨st.data, Host.addrOf (k + sh.pro)⟩ := by rw [← hpc]
  rw [hst]
  refine df_then hdk (exec_then (R := fun st' ↦ Match (env0 m0) S' st'.data ∧
      PcOk (env0 m0) (.jump sh.lLoop) (Host.addrOf (k + sh.pro + (sh.sl sh.pro 11).length)) st')
    (Sh.sl_in hp (by simp only [Sh.vb] at hv0; omega) (by decide)) hx hwf0 (fun _ h ↦ by cases h) hm
    fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  have P := V.pushed hwf0 hm1 hfind hwr hrsp1
  have I0 : Inv sh rt S σ bl m0 st1.data 0 0 st1 :=
    { tail := ⟨P.rsp, hdf1.trans hdf, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _⟩
      rbx := by rw [hm1.regs .rbx _ hrbx]; rfl
      r15 := by rw [hm1.regs .r15 _ hr15, Nat.mul_zero]; rfl
      r14 := by
        rw [hm1.regs .r14 _ hr14, hsh.cnt, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
      r12 := by rw [hm1.regs .r12 _ hr12]; rfl
      rbp := by rw [hm1.regs .rbp _ hrbp]; rfl
      r13 := by rw [hm1.regs .r13 _ hr13]; rfl
      lt := hn }
  exact recs_spec hsh hp hdk hfree hSf V P hB _ 0 st1 rfl I0 (by rw [hpc1]; exact hp.label hsh.pro.2.1)

/-- The drop's precondition from its contract's, its stack `S - 48` for `free`. -/
theorem pre_of {S : Nat} (hS : 48 ≤ S)
    (h : GluePre rt S σ (tObj sh m0) (arrayFree sh.stride (reg m0 .rdi) (nOf m0)
      (fun e ↦ fieldsFree 24 sh.V e (vecFree m0.dmem))) [] bl m0) :
    Pre tF rt (S - 48) σ (tObj sh m0) bl m0 := by
  obtain ⟨hrt, hdf, hobj, hga, -, hnd, hlive, hbl, -⟩ := h
  have eS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  obtain ⟨hmap, hnw, hown⟩ := hobj _ List.mem_cons_self
  refine
    { ok := ⟨by decide, by decide⟩
      pre := by rw [eS]; exact hrt
      df := hdf
      obj := fun o ho ↦ ?_
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS]; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  rw [List.mem_singleton] at ho
  subst ho
  exact ⟨hmap, hnw, fun i hi ↦ by rw [eS]; exact hown i hi, hga _ List.mem_cons_self⟩

omit [Host] in
/-- `testq %rsi, %rsi`'s zero flag: an empty slice. -/
theorem tzRsi_eval [Kraken.Labels] (m : MachineData) (rs : List Blk) (v : Nat → BitVec 64) (ret : BitVec 64) :
    tzRsi.eval (Env.ofMachine m rs v ret) = decide ((reg m .rsi).toNat = 0) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, Env.ofMachine_regs,
    BitVec.and_self]
  exact beq_zero _

/-- **A slice's drop meets `SliceGlueSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack. -/
theorem drop_spec (hsh : sh.Ok) (hp : Placed sh.code k) (hdk : DfKept) (hfree : FreeSpec rt Sf)
    (hS : Sf + 48 ≤ S) : SliceGlueSpec sh.entry sh.stride sh.V sh.test rt S := by
  intro σ bl m0 ⟨hne, hpre⟩
  have V := pre_of (by omega) hpre
  have hB : bl.map (·.1) = recL sh m0.dmem (reg m0 .rdi) (nOf m0) := hpre.2.2.2.2.1
  have hSf : Sf ≤ S - 48 := by omega
  have eSS : S - 48 + tF.P + 8 = S := by show S - 48 + 40 + 8 = S; omega
  rw [hp.label hsh.pro.1]
  have fin : ∀ st, Eventually (step1 Host.exe) (Done tF rt (S - 48) σ bl m0) st →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
        GluePost rt S σ bl m0 st'.data) st := fun st h ↦
    Eventually.bind h fun st hd ↦ by
      obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
      exact .done _ ⟨hpc, hrsp, by rw [← eSS]; exact hpost⟩
  have hwf0 := env0_wf V
  have hm0 := match0 V
  obtain ⟨-, -, hrest⟩ := hsh.pro
  cases ht : sh.test with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hrest
    exact fin _ (pro_spec hsh hp hdk hfree hSf V hB (hne ht) hrest ⟨m0, Host.addrOf (k + 0)⟩ hm0
      (by simp [Sh.pro, ht]) V.df)
  | true =>
    simp only [ht, ↓reduceIte] at hrest
    obtain ⟨hlen3, lret, S1, x, hx, hpx⟩ := hrest
    obtain ⟨rfl, hmem1, hbody, hret⟩ := hpx
    have hpro : sh.pro = 3 := by simp [Sh.pro, ht]
    refine df_then hdk (exec_then (R := fun st' ↦ Match (env0 m0) S1 st'.data ∧
        PcOk (env0 m0) (.cond tzRsi sh.lRet) (Host.addrOf (k + 0 + (sh.sl 0 3).length)) st')
      (Sh.sl_in hp (by omega) (by decide)) hx hwf0 (fun _ h ↦ by cases h) hm0
      fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
    simp only [PcOk] at hpc1
    rw [tzRsi_eval, Sh.sl_len (by omega)] at hpc1
    by_cases hn : nOf m0 = 0
    · -- The empty slice: the return.
      simp only [hn, decide_true, ↓reduceIte] at hpc1
      obtain ⟨S2, y, hy, rfl, hmem2, hrsp2, hcs2⟩ := hret
      have hst1 : st1 = ⟨st1.data, Host.addrOf (k + (sh.code.length - 2))⟩ := by
        rw [← hp.label lret, ← hpc1]
      rw [hst1]
      refine df_then hdk (exec_then (R := fun st' ↦ Match (env0 m0) S2 st'.data ∧
          PcOk (env0 m0) (.ret (.load 0 48 8)) (Host.addrOf (k + (sh.code.length - 2) +
            (sh.sl (sh.code.length - 2) 2).length)) st')
        (Sh.sl_in hp (by omega) (by decide)) hy hwf0 (fun _ h ↦ by cases h) hm1
        fun st' h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ ?_
      have hbl : bl = [] := by
        have h := hB
        rw [hn] at h
        exact List.map_eq_nil_iff.mp h
      have hd2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf0 hmem2
      refine ⟨?_, ?_, σ, RtPost.of_frame (fun r hr ↦ ?_)
        ((Frame.refl (W := scratch m0 S) (G := InBlocks bl) hpre.1).congr hd2)
        (fun _ h ↦ h), by rw [hbl]; rfl, hdf2.trans (hdf1.trans V.df)⟩
      · simp only [PcOk] at hpc2
        rw [hpc2]
        exact load_ret (F := 48) (rest := [(gotAddr "free", 8)]) (m := m0)
          (StackOk.mono V.pre.1 (by show 48 ≤ S - 48 + 40 + 8; omega)) fun _ _ ↦ rfl
      · show st2.data.regs.get64 .rsp = _
        rw [hm2.regs .rsp _ hrsp2]
        exact frame_rsp (m := m0) (rest := [(gotAddr "free", 8)]) 48 8
      · have hr' : r ∈ csRegs := by cases r <;> first | exact absurd hr (by decide) | simp [csRegs]
        rw [hm2.regs r _ (hcs2 r hr')]
        rfl
    · -- A nonempty slice: the prologue.
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
      exact fin _ (pro_spec hsh hp hdk hfree hSf V hB (Nat.pos_of_ne_zero hn) hbody st1 hm1
        (by rw [hpc1, hpro]) (hdf1.trans V.df))

end

/-! ## The three drops -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- **`drop_glue::<[Leaves]>` meets its contract**, the `Callees` field `dropLeaves`, using `free`'s
contract with `Sf ≤ S - 48` bytes of stack. -/
theorem dropLeaves_spec (hp : Placed ProverX64V3Clmul.Bus.GkrLeavesLeaves.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : SliceGlueSpec dropLeavesLabel 96 4 true rt S :=
  drop_spec (sh := leaves) leaves_ok hp hdk hfree hS

/-- **`drop_glue::<[QuaternaryLayerState]>` meets its contract**, the `Callees` field `dropLayers`. -/
theorem dropLayers_spec (hp : Placed ProverX64V3Clmul.Bus.GkrQuaternaryLayerStateQuaternaryLayerState.code k)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) :
    SliceGlueSpec dropLayersLabel 104 4 false rt S :=
  drop_spec (sh := layers) layers_ok hp hdk hfree hS

/-- **`drop_glue::<array::Guard<Vec<Range<usize>>>>` meets its contract**, the `Callees` field
`dropGuard`. -/
theorem dropGuard_spec (hp : Placed ProverX64V3Clmul.Std.ArrayGuard.code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : SliceGlueSpec dropGuardLabel 24 1 true rt S :=
  drop_spec (sh := guard) guard_ok hp hdk hfree hS

end

#guard_axioms dropLeaves_spec
#guard_axioms dropLayers_spec
#guard_axioms dropGuard_spec

end ProverAsm.Bus.X64.Products.Drop.Slice
