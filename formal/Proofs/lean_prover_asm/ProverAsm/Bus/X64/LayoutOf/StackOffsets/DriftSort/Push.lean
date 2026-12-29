module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Depth
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.WalksM
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.QsCall

/-!
# `drift::sort`: the push

`ps_step`: from `ps`, the previous run (ghost 25) and its depth (49) pushed at the stack's length
(26) on every leaf (`wPs_push`, `stackAt_push`); the next run becomes the previous one. Then:
- a run's creation (`hd`) when words are left past the next run;
- else the last push: the empty run, depth `0`, then the merge loop (`mh`) or, the stack one entry
  long, the push again (`ps`);
- with no next run the merges have left the bottom's empty run and one run of all the words
  (`end_run`): sorted, the return (`x`); unsorted, the final `quicksort` of all of `v`, which the
  eager mode never reaches (its runs are sorted).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Model.Sort
open ProverAsm.Commit.X64 (ult_toNat eq_toNat add_toNat sub_toNat bsr_toNat)
open ProverAsm.Commit.X64.Absorb (shr_apply_toNat)
open ScratchSort (Hv BornApart)

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

theorem frameCut_x : FrameCut x := ⟨rfl, fun q hq => by simpa [x] using hq⟩

/-- The facts at the return: `v` sorted. -/
def PX (m0 : MachineData) (sizes xs : List Nat) (_ : Nat → BitVec 64) (d : MachineData) : Prop :=
  UsizesAt d.dmem (reg m0 .rdi) (keySort sizes xs)

/-! ## The stack -/

/-- **The stack after the push**: the run (25) and its depth (49) at the stack's length (26). -/
theorem stackAt_push [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 824)) (hw : PushW Sy = true) {rs ds : List Nat}
    (h : StackAt env.mem0 b rs ds) (hn : (env.vars 26).toNat = rs.length) (h66 : rs.length < 66) :
    StackAt m.dmem b (rs ++ [(env.vars 25).toNat]) (ds ++ [(env.vars 49).toNat]) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [List.length_append, List.length_singleton] at hi
  have hw' := List.all_eq_true.mp hw i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hw'
  obtain ⟨hB, hE⟩ := hw'
  have hc : (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env = decide (rs.length = i) := by
    show CmpOp.apply .eq .W64 (env.vars 26) (BitVec.ofNat 64 i) = _
    rw [eq_toNat, hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hword := Coarsen.usize_leaf (off := 240 + 8 * i) hm hb (by omega) hE
  have hbyte : m.dmem.get? (b + BitVec.ofNat 64 (174 + i)) = some (byteOf ((pushB i).eval env) 0) := by
    rw [hm.mem 0 b 824 hb (174 + i) (by omega)]
    unfold memByte
    rw [hB]
  rcases Nat.lt_or_ge i rs.length with hlt | hge
  · have hne : decide (rs.length = i) = false := by simp; omega
    obtain ⟨hu, hby⟩ := h.2 i hlt
    have e1 : (pushE i).eval env = BitVec.ofNat 64 rs[i] := by
      show (if (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env then _ else _) = _
      rw [hc, hne]
      exact Coarsen.load_usize hb hu
    have e2 : (pushB i).eval env = BitVec.ofNat 64 (ds.getD i 0 % 256) := by
      show (if (SBool.cmp .eq .W64 (.var 26) (.lit i)).eval env then _ else _) = _
      rw [hc, hne]
      show Env.load env 0 (174 + i) 1 = _
      rw [Env.load_of_bytesAt (bs := [UInt8.ofNat (ds.getD i 0)]) (n := 1) rfl (by rw [Env.base_eq hb]; exact hby)]
      simp only [Int.ofBytes, List.foldr, UInt8.toNat_ofNat']
      rw [← BitVec.ofInt_natCast]
      congr 1
      omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.getElem_append_left hlt]
      rw [e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1] at hword
      exact hword
    · simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      have hg : (ds ++ [(env.vars 49).toNat]).getD i 0 = ds.getD i 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < ds.length by rw [h.1]; exact hlt)]
      rw [BitVec.add_zero, hbyte, e2, hg]
      simp only [byteOf, BitVec.toNat_ofNat, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_singleton]
      congr 1
      apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega
  · have hi' : i = rs.length := by omega
    subst hi'
    have heq : decide (rs.length = rs.length) = true := by simp
    refine ⟨?_, fun j hj => ?_⟩
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      have e1 : (pushE rs.length).eval env = env.vars 25 := by
        show (if (SBool.cmp .eq .W64 (.var 26) (.lit rs.length)).eval env then _ else _) = _
        rw [hc, heq]; rfl
      rwa [e1] at hword
    · simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      have e2 : (pushB rs.length).eval env = UnOp.apply .trunc .W8 (env.vars 49) := by
        show (if (SBool.cmp .eq .W64 (.var 26) (.lit rs.length)).eval env then _ else _) = _
        rw [hc, heq]; rfl
      have hg : (ds ++ [(env.vars 49).toNat]).getD rs.length 0 = (env.vars 49).toNat := by
        simp [List.getD_eq_getElem?_getD, ← h.1]
      rw [BitVec.add_zero, hbyte, e2, hg]
      simp only [byteOf, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, Nat.pow_zero,
        Nat.mul_zero, Nat.div_one, List.getElem_singleton]
      congr 1
      apply UInt8.toNat.inj
      simp only [UInt8.toNat_ofNat']
      omega

/-- **The depths after the push** of a depth at most `64`, above the top's when the stack has two
entries or more. -/
theorem depthsOk_push {ds : List Nat} {d : Nat} (h : DepthsOk ds) (hd : d ≤ 64)
    (hlt : ds.length < 2 ∨ ds.getLastD 0 < d) : DepthsOk (ds ++ [d]) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.1 y hy
    · rw [List.mem_singleton.mp hy]; exact hd
  match ds, h, hlt with
  | [], _, _ => exact List.Pairwise.nil
  | [_], _, _ => simp
  | a :: b :: t, h, hlt =>
    obtain ⟨l, t', ht⟩ : ∃ l t', b :: t = t' ++ [l] := ⟨(b :: t).getLast (by simp),
      (b :: t).dropLast, (List.dropLast_append_getLast _).symm⟩
    have hp := h.2
    rw [ht] at hp hlt ⊢
    rw [List.drop_one, List.tail_cons] at hp
    rw [List.cons_append, List.drop_one, List.tail_cons]
    have hl : l < d := by
      have e : (a :: (t' ++ [l])).getLastD 0 = l := by
        rw [← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl
      rcases hlt with hlt | hlt
      · simp at hlt
      · rwa [e] at hlt
    refine List.pairwise_append.mpr ⟨hp, List.pairwise_singleton _ _, fun y hy z hz => ?_⟩
    rw [List.mem_singleton.mp hz]
    rcases List.mem_append.mp hy with hy | hy
    · exact Nat.lt_trans ((List.pairwise_append.mp hp).2.2 y hy l (List.mem_singleton_self _)) hl
    · rw [List.mem_singleton.mp hy]; exact hl

/-- **The end**: no next run, the depth `0`, so the stack is the bottom's empty run, and the previous
run holds all the words. -/
theorem end_run {m0 : MachineData} {sizes xs : List Nat} {eager : Bool} {W R rs ds : List Nat}
    {prev d49 : Nat} {d : DataMem} (hl : Loop m0 sizes xs eager W R rs ds prev d)
    (hR : R = []) (hlast : ds.length < 2 ∨ ds.getLastD 0 < d49) (h0 : d49 = 0) (hn : 0 < xs.length) :
    rs = [1] ∧ RunOk sizes (reg m0 .rcx).toNat eager prev W := by
  obtain ⟨-, hperm, hruns, hbot, hst, -⟩ := hl
  subst hR
  have hlen := hperm.length_eq
  rw [List.append_nil] at hlen
  have h2 : rs.length < 2 := by
    rw [← hst.1]; rcases hlast with h | h
    · exact h
    · omega
  match rs, h2, hbot, hruns with
  | [], _, hbot, hruns =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hbot
    subst hbot
    have := (runsAt_one.mp hruns).1
    omega
  | [r], _, hbot, hruns =>
    simp only [List.cons_append, List.nil_append, List.head?_cons, Option.some.injEq] at hbot
    subst hbot
    obtain ⟨a, b, rfl, ha, hb⟩ := runsAt_two.mp hruns
    have : a = [] := List.eq_nil_of_length_eq_zero ha.1
    subst this
    exact ⟨rfl, hb⟩

/-- `x & 1` in a byte is zero exactly for even `x`. -/
theorem and1_eq (x : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (x.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp

/-- The limit from a bit index, `2 b`: at most `126`. -/
theorem lim_lit : ∀ b < 64, (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 (BitVec.ofNat 64 b) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 126 := by
  decide +kernel

/-- **A `quicksort`'s limit** is at most `126`. -/
theorem limS_le [Kraken.Labels] (j : Nat) (E : Env) : ((limS j).eval E).toNat % 2 ^ 32 ≤ 126 := by
  have hor : (BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1)).toNat ≠ 0 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_or, BitVec.toNat_ofNat]
    have : 1 ≤ (E.vars j).toNat ||| 1 := Nat.right_le_or
    simp only [Nat.one_mod_two_pow (by decide : 0 < 64)]
    omega
  have hne : BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1) ≠ 0 := fun h => hor (by rw [h]; rfl)
  have hlt : Nat.log2 (BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1)).toNat < 64 :=
    (Nat.log2_lt hor).mpr (BitVec.isLt _)
  have hb : (bsrS (.bin .or .W64 (.var j) (.lit 1)) (.reg .r8)).eval E =
      BitVec.ofNat 64 (Nat.log2 (BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1)).toNat) := by
    show (if CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)
      = true then _ else UnOp.apply .bsr .W64 (BinOp.apply .or .W64 (E.vars j) (BitVec.ofNat 64 1))) = _
    rw [eq_toNat]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, hor, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [bsr_toNat hne, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (BinOp.apply .xor .W32 (BinOp.apply .add .W32
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 (.var j) (.lit 1)) (.reg .r8)).eval E) (BitVec.ofNat 64 63))
    (BinOp.apply .xor .W32 ((bsrS (.bin .or .W64 (.var j) (.lit 1)) (.reg .r8)).eval E) (BitVec.ofNat 64 63)))
    (BitVec.ofNat 64 126)).toNat % 2 ^ 32 ≤ 126
  rw [hb]
  exact lim_lit _ hlt

/-- `!(b < a) && !(b = a)`: `a < b`. -/
theorem gt_iff (a b : BitVec 64) :
    (!(CmpOp.apply .ult .W64 b a) && !(CmpOp.apply .eq .W64 b a)) = decide (a.toNat < b.toNat) := by
  rw [ult_toNat, eq_toNat]
  by_cases h : a.toNat < b.toNat
  · simp only [h, decide_true]; simp; omega
  · simp only [h, decide_false]; simp; omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `ps`**: the push, then the next run's creation, the merge loop, the push again, the return
or the final `quicksort`. -/
theorem ps_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {Sq : Nat} (hSq : Sq + 816 ≤ S) (hqs : eager = false → QuicksortS Stp rt Sq 126)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) hd (Pq rt σ S m0 hd (PHd m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        (g 23).toNat < (g' 23).toNat ∧ (g' 23).toNat ≤ xs.length) ∨
      (∃ g, At2 k m0 816 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g st (rtRel σ.own)) ∨
      Stp st) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, W, N, R, rs, ds, hl, hN, hNR, h23, h26, hN49, hlast⟩ := hA.p
  obtain ⟨hv, hperm, hruns, hbot, hst, hds⟩ := id hl
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have hlen' : W.length + N.length + R.length = xs.length := by simpa [Nat.add_assoc] using hlen
  have hn4 : (g 4).toNat = xs.length := by
    rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact hpre.2.2.1
  have hn61 : xs.length < 2 ^ 61 := by have := hb.v_end; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hpos⟩ := id hpre
  have hNl : N.length = (g 33).toNat / 2 := hN.1
  have h66 : rs.length < 66 := by
    have := hA.m.bounds (.var 26) 66 (by decide)
    rw [← h26]; exact this
  have e17 := ScratchSort.base17 hA
  have hr0 : (ps.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  -- The scan past the next run.
  have hX : (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat =
      W.length + N.length := by
    rw [add_toNat] <;> rw [shr_apply_toNat _ (by decide), Nat.shiftRight_eq_div_pow, Nat.pow_one] <;> omega
  have hmeas : 0 < N.length → W.length + N.length ≤ xs.length →
      (g 23).toNat < (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat ∧
        (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat ≤ xs.length :=
    fun h1 h2 => by rw [hX, h23]; omega
  have hNp : W.length < xs.length → 0 < N.length := fun hW => by
    rcases Nat.eq_zero_or_pos N.length with h | h
    · have hR := hNR (List.eq_nil_of_length_eq_zero h)
      subst hR
      simp only [List.length_nil, Nat.add_zero] at hlen'
      omega
    · exact h
  -- Each leaf: `v` kept, the stack pushed.
  have hleaf : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {σ' : List (Nat × Sym)} {p : Nat},
      Match (ps.envAt k g st.data) Sy s.data → edgeOkF 18 σ' ps B p Sy (writable ps) = true →
      PushW Sy = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ (N ++ R)) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) (rs ++ [(g 25).toNat]) (ds ++ [(g 49).toNat]) :=
    fun hm hok hw => ⟨ScratchSort.v_leaf hb hS hA frameCut_ps rfl hm (ScratchSort.ww_of_edgeOkF hok).1 hlen hv,
      stackAt_push hm hr0 hw hst h26 h66⟩
  have hregs : ∀ {B : Cut2} {σ' : List (Nat × Sym)}, B.rs = rs0 → 0 ∉ B.ro ∧ 1 ∈ B.ro ∧ 2 ∈ B.ro ∧ 3 ∈ B.ro →
      B.born = [] → gOf σ' (ps.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 816 →
      Clo m0 c (gOf σ' (ps.envAt k g st.data)) →
      RegsOk σ S m0 B (gOf σ' (ps.envAt k g st.data)) ∧ BornApart B (gOf σ' (ps.envAt k g st.data)) :=
    fun hrs hro hbn e17' hclo' => rs0_regsOk hpre hrs hro hbn e17' hclo'
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)} {p : Nat},
      B.rs.take 4 = rs0 → B.aliases = clos → Clo m0 c (gOf σ' (ps.envAt k g st.data)) →
      gOf σ' (ps.envAt k g st.data) 9 = reg m0 .r9 → Match (ps.envAt k g st.data) Sy s.data → edgeOkF 18 σ' ps B p Sy
          (writable ps) = true →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (ps.envAt k g st.data)) s.data) =
        (B.envAt k (gOf σ' (ps.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hcl hclo' e9 hm hok => by
      rw [hcl]
      exact clos_al hpre hrs hclo' (ScratchSort.keeps_leaf hb hS hA frameCut_ps (fun r hr => by cases hr) hm
        (ScratchSort.ww_of_edgeOkF hok).1) e9
  have hbot' : ∀ y, (rs ++ [(g 25).toNat] ++ [y]).head? = some 1 := fun y => by
    rw [List.head?_append, hbot]; rfl
  have hds' := depthsOk_push hds h49 hlast
  -- The last push: no words past the next run.
  have hend : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {p : Nat} {Q : List Nat → List Nat → Prop},
      Match (ps.envAt k g st.data) Sy s.data → edgeOkF 18 σPsEnd ps B p Sy (writable ps) = true →
      PushW Sy = true → xs.length ≤ W.length + N.length → Q [] (ds ++ [(g 49).toNat]) →
      Next m0 sizes xs eager (gOf σPsEnd (ps.envAt k g st.data)) s.data.dmem Q := by
    intro Sy s B p Q hm hok hw hle hQ
    obtain ⟨hv', hst'⟩ := hleaf hm hok hw
    have hR : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hR
    refine ⟨W ++ N, [], [], rs ++ [(g 25).toNat], ds ++ [(g 49).toNat],
      ⟨by simpa using hv', by simpa using hperm, runsAt_append.mpr ⟨W, N, rfl, hruns, runsAt_one.mpr hN⟩,
        hbot' _, hst', hds'⟩, ?_, fun _ => rfl, ?_, ?_, hQ⟩
    · show RunOk sizes _ eager (BitVec.ofNat 64 1).toNat []
      exact ⟨rfl, fun _ => List.Pairwise.nil, fun h => absurd h (by decide)⟩
    · show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat = _
      rw [hX, List.length_append]
    · show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [add_toNat (by simp; omega), List.length_append, h26]; rfl
  have e17' : gOf [] (ps.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 816 := e17
  have hregX : RegsOk σ S m0 x (gOf [] (ps.envAt k g st.data)) := fun r b n hbr => by
    match r, hbr with
    | 0, hbr =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr).symm
      rw [e17']
      exact ScratchSort.frame_regionOk (by decide) (by decide)
    | r + 1, hbr => cases hbr
  have h26' : (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = rs.length + 1 := by
    rw [add_toNat (by simp; omega), h26]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPs ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σPsHd (ps.envAt k g st.data), ?_⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf σPsEnd (ps.envAt k g st.data), ?_⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ⟨gOf σPsEnd (ps.envAt k g st.data), ?_⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr (.inl ⟨gOf [] (ps.envAt k g st.data), ?_⟩)))),
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- words past the next run: its creation
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = true := hc.1
    rw [gt_iff, hX, hn4, decide_eq_true_eq] at hc1
    obtain ⟨hv', hst'⟩ := hleaf hm okPsHd wPs_push.1
    obtain ⟨hreg, hba⟩ := hregs (B := hd) (σ' := σPsHd) rfl (by decide) rfl e17 hclo
    refine ⟨ScratchSort.next_at hb hS hA frameCut_ps frameCut_hd (by decide) hm hpc okPsHd hreg hba
      (hal rfl rfl hclo (hA.fixed.regs .r9) hm okPsHd) (fun q hq => by cases hq)
      ⟨hclo, hmg, W ++ N, R, rs ++ [(g 25).toNat], ds ++ [(g 49).toNat],
        ⟨by simpa using hv', by simpa using hperm, runsAt_append.mpr ⟨W, N, rfl, hruns, runsAt_one.mpr hN⟩,
          hbot' _, hst', hds'⟩, ?_, ?_, by omega, ?_⟩, hmeas (hNp (by omega)) (by omega)⟩
    · show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)).toNat = _
      rw [hX, List.length_append]
    · show (BinOp.apply .sub .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))).toNat = _
      rw [sub_toNat (by omega), hX, hn4]; omega
    · show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat = _
      rw [h26', List.length_append]; rfl
  · -- the last push, two entries or more: the merge loop
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 2))) = true := hc.1
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = false := hc.2.1
    rw [gt_iff, hX, hn4, decide_eq_false_iff_not] at hc1
    rw [ult_toNat, h26'] at h2
    simp only [BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    have hc3 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = true :=
      hc.2.2.1
    rw [gt_iff, h23, hn4, decide_eq_true_eq] at hc3
    obtain ⟨hreg, hba⟩ := hregs (B := mh) (σ' := σPsEnd) rfl (by decide) rfl e17 hclo
    refine ⟨?_, hmeas (hNp (by omega)) (by omega)⟩
    exact ScratchSort.next_at hb hS hA frameCut_ps frameCut_mh (by decide) hm hpc okPsMh hreg hba
      (hal rfl rfl hclo (hA.fixed.regs .r9) hm okPsMh) (fun q hq => by
        simp only [mh, mcut, List.mem_singleton] at hq
        subst hq
        show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat < 67
        omega)
      ⟨hclo, hmg, (by show (BitVec.ofNat 64 0).toNat ≤ 64; decide),
          hend hm okPsMh wPs_push.2.1 (by omega) ⟨fun _ => rfl, by simp [hst.1]; omega⟩⟩
  · -- the last push, the stack one entry long: the push again
    have h2 : (!(CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 2))) = false := hc.1
    have hc1 : (!(CmpOp.apply .ult .W64 (g 4) (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (g 33)
        (BitVec.ofNat 64 1)) (g 23))) && !(CmpOp.apply .eq .W64 (g 4) (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (g 33) (BitVec.ofNat 64 1)) (g 23)))) = false := hc.2.1
    rw [gt_iff, hX, hn4, decide_eq_false_iff_not] at hc1
    rw [ult_toNat, h26'] at h2
    simp only [BitVec.toNat_ofNat, Bool.not_eq_false', decide_eq_true_eq] at h2
    have hc3 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = true :=
      hc.2.2.1
    rw [gt_iff, h23, hn4, decide_eq_true_eq] at hc3
    obtain ⟨hreg, hba⟩ := hregs (B := ps) (σ' := σPsEnd) rfl (by decide) rfl e17 hclo
    refine ⟨?_, hmeas (hNp (by omega)) (by omega)⟩
    exact ScratchSort.next_at hb hS hA frameCut_ps frameCut_ps (by decide) hm hpc okPsPs hreg hba
      (hal rfl rfl hclo (hA.fixed.regs .r9) hm okPsPs) (fun q hq => by
        simp only [ps, mcut, List.mem_singleton] at hq
        subst hq
        show (BinOp.apply .add .W64 (g 26) (BitVec.ofNat 64 1)).toNat < 66
        omega)
      ⟨hclo, hmg, (by show (BitVec.ofNat 64 0).toNat ≤ 64; decide), hend hm okPsPs wPs_push.2.2.1 (by omega)
        ⟨fun _ => rfl, .inl (by rw [List.length_append, hst.1, List.length_singleton]; omega)⟩⟩
  · -- no next run, the run sorted: the return
    have hodd : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = true := hc.1
    have hc2 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = false :=
      hc.2.1
    rw [and1_eq] at hodd
    rw [gt_iff, h23, hn4, decide_eq_false_iff_not] at hc2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hodd
    have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨-, hrun⟩ := end_run hl (by rw [hN0, hR0]; rfl) hlast (hN49 hN0) hpos
    have hWx : W = keySort sizes xs :=
      eq_keySort sizes (by simpa [hN0, hR0] using hperm) (hrun.2.1 (by omega))
    have hv' := (hleaf hm okPsX wPs_push.2.2.2.1).1
    rw [hN0, hR0, List.append_nil, List.append_nil, hWx] at hv'
    exact ScratchSort.next_at hb hS hA frameCut_ps frameCut_x (by decide) hm hpc okPsX hregX
      (fun r _ _ _ _ _ _ hr => by cases hr) (fun q hq => by cases hq) (fun q hq => by cases hq) hv'
  · -- no next run, the run unsorted: the final `quicksort`, never in the eager mode
    have heven : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc.1
    have hc2 : (!(CmpOp.apply .ult .W64 (g 4) (g 23)) && !(CmpOp.apply .eq .W64 (g 4) (g 23))) = false :=
      hc.2.1
    rw [and1_eq] at heven
    rw [gt_iff, h23, hn4, decide_eq_false_iff_not] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at heven
    have hN0 : N = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hR0 : R = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨-, hrun⟩ := end_run hl (by rw [hN0, hR0]; rfl) hlast (hN49 hN0) hpos
    obtain ⟨hWk, hlazy⟩ := hrun.2.2 heven
    subst hlazy
    obtain ⟨hslot, hrsp, hr8, hrdi, hrsi, hrdx, hrcx, hr9⟩ := wPs_call
    have hpW : W.Perm xs := by simpa [hN0, hR0] using hperm
    have hv' := ScratchSort.v_leaf hb hS hA frameCut_ps rfl hm (ScratchSort.ww_of_callOk2 okPsQX).1 hlen hv
    rw [hN0, hR0, List.append_nil, List.append_nil] at hv'
    have hrsp1 := ScratchSort.rsp_at hA frameCut_ps hm hrsp
    have he := Coarsen.usize_leaf (off := 8) hm hr0 (by decide) hslot
    rw [← hrsp1] at he
    refine Eventually.mono (qs_at hpre hS hSq (QuicksortSpec.le (hqs rfl) W.length) hA frameCut_ps frameCut_x
        (by decide) rfl rfl
      hm hrsp hpc rfl okPsQX (P := []) (Z := W) (R := []) (by simpa using hv') (by simpa using hpW) le_rfl
      (by show s.data.regs.get64 .rdi = _; rw [hm.regs .rdi _ hrdi]; exact (hA.fixed.regs .rdi).trans (by simp))
      (by show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ hrsi]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hpW.length_eq]; exact hn4)
      (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ hrdx]; exact hA.fixed.regs .rdx)
          (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ hrcx]; exact hA.fixed.regs .rcx)
      (by show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ 126; rw [hm.regs .r8 _ hr8]; exact limS_le 4 _)
          (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ hr9]; rfl)
      (by rw [show (reg m0 .r9) = g 9 from (hA.fixed.regs .r9).symm]; exact he) hWk hregX
      (fun r _ _ _ _ _ _ hr => by cases hr) (fun _ _ q hq => by cases hq)
      fun d2 hv2 _ _ => by
        rw [List.nil_append, List.append_nil, keySort_perm_eq hpW] at hv2
        exact hv2) fun s h => h.elim (fun ⟨g', h⟩ => .inr (.inr (.inr (.inl ⟨g', h⟩)))) fun h => .inr (.inr (.inr
            (.inr h)))

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
