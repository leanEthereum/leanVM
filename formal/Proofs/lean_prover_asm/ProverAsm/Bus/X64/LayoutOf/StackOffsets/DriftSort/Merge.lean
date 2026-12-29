module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Push

/-!
# `drift::sort`'s merge loop: its head

`mh_step`: from the merge loop's head (`mh`), the push (`ps`) when the top's depth (read from the
frame, `load_depth`) is below the next run's, else `mh2` with the top's index (ghost 50). `mh2_step`:
the top run (`load_top`, ghost 51) and the previous one are merged logically when both are unsorted
and fit the scratch (`runOk_logical`), back to `mh` or, one entry left, to `ps`; else a merge (`m51`)
with the top's words `X` and the previous run's `Y` (`Mrg`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure05
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ScratchSort (Hv BornApart)

set_option Elab.async false

@[expose] public section

theorem frameCut_mh2 : FrameCut mh2 := ⟨rfl, fun q hq => by simpa [mh2, mcut] using hq⟩
theorem frameCut_m51 : FrameCut m51 := ⟨rfl, fun q hq => by simpa [m51, mcut] using hq⟩
theorem frameCut_qa : FrameCut qa := ⟨rfl, fun q hq => by simpa [qa, mcut] using hq⟩
theorem frameCut_ql : FrameCut ql := ⟨rfl, fun q hq => by simpa [ql, mcut] using hq⟩
theorem frameCut_qb : FrameCut qb := ⟨rfl, fun q hq => by simpa [qb, mcut] using hq⟩
theorem frameCut_qr : FrameCut qr := ⟨rfl, fun q hq => by simpa [qr, mcut] using hq⟩
theorem frameCut_cp : FrameCut cp := ⟨rfl, fun q hq => by simpa [cp, mcut] using hq⟩

/-- **The facts at `mh2`**: the loop's state, the top's index (ghost 50) one below the stack's
length, two entries or more. -/
def PMh2 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ ∃ W N R rs ds,
    Loop m0 sizes xs eager W (N ++ R) rs ds (g 25).toNat d.dmem ∧
    RunOk sizes (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length ∧ (g 50).toNat + 1 = rs.length ∧
    2 ≤ rs.length

/-- **A merge's state**: `v` holds `W ++ X ++ Y ++ N ++ R`; `W` the runs `rs` on the stack below the
top (ghost 50 their count), the bottom one `1`, in the frame; `X` the top run's words (52 their
count), `Y` the previous run's (53), 54 their sum, 23 their end; the next run `N`; `H W X Y`. -/
def Mrg (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem)
    (H : List Nat → List Nat → List Nat → Prop) : Prop :=
  ∃ W X Y N R rs ds, UsizesAt d (reg m0 .rdi) (W ++ X ++ Y ++ N ++ R) ∧
    (W ++ X ++ Y ++ N ++ R).Perm xs ∧ RunsAt sizes (reg m0 .rcx).toNat eager rs W ∧
    rs.head? = some 1 ∧ StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds ∧
    RunOk sizes (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length + X.length + Y.length ∧
    (g 50).toNat = rs.length ∧ (g 52).toNat = X.length ∧ (g 53).toNat = Y.length ∧
    (g 54).toNat = X.length + Y.length ∧ H W X Y

/-- **A merge done**: `v` holds `W ++ Z ++ N ++ R`, `Z` sorted, the merged run's words (54 their
count); the rest as in `Mrg`. -/
def Done (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem) :
    Prop :=
  ∃ W Z N R rs ds, UsizesAt d (reg m0 .rdi) (W ++ Z ++ N ++ R) ∧ (W ++ Z ++ N ++ R).Perm xs ∧
    RunsAt sizes (reg m0 .rcx).toNat eager rs W ∧ rs.head? = some 1 ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds ∧
    RunOk sizes (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (N = [] → (g 49).toNat = 0) ∧ (g 23).toNat = W.length + Z.length ∧ (g 50).toNat = rs.length ∧
    (g 54).toNat = Z.length ∧ Z.Pairwise (KeyLe sizes)

/-- The merge's start, `v`'s word `W.length` (ghost 55). -/
abbrev StartAt (m0 : MachineData) (g : Nat → BitVec 64) (W : List Nat) : Prop :=
  g 55 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length)

/-- **The facts at `m51`**: a merge of the top run (ghost 51) and the previous one (25). -/
def PM51 [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 sizes xs eager g d.dmem fun _ X Y =>
    RunOk sizes (reg m0 .rcx).toNat eager (g 51).toNat X ∧ RunOk sizes (reg m0 .rcx).toNat eager (g 25).toNat Y

/-- **The facts at `qa`**, the `quicksort` of the unsorted left run (so the sort lazy). -/
def PQa [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ eager = false ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.length ≤ (reg m0 .rcx).toNat ∧ RunOk sizes (reg m0 .rcx).toNat eager (g 25).toNat Y ∧ StartAt m0 g W

/-- **The facts at `ql`**, the left run sorted. -/
def PQl [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.Pairwise (KeyLe sizes) ∧ RunOk sizes (reg m0 .rcx).toNat eager (g 25).toNat Y ∧ StartAt m0 g W

/-- **The facts at `qb`**, the `quicksort` of the unsorted right run (so the sort lazy). -/
def PQb [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ eager = false ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.Pairwise (KeyLe sizes) ∧ Y.length ≤ (reg m0 .rcx).toNat ∧ StartAt m0 g W

/-- **The facts at `qr`**, both runs sorted. -/
def PQr [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.Pairwise (KeyLe sizes) ∧ Y.Pairwise (KeyLe sizes) ∧ StartAt m0 g W

/-- **The facts at `cp`**, both runs sorted, the right one not empty. -/
def PCp [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 sizes xs eager g d.dmem fun W X Y =>
    X.Pairwise (KeyLe sizes) ∧ Y.Pairwise (KeyLe sizes) ∧ 0 < Y.length ∧ StartAt m0 g W

/-- The ghosts a merge's steps keep: the scan (23) and the stack's length below the top (50). -/
abbrev KeepM (g g' : Nat → BitVec 64) : Prop := g' 23 = g 23 ∧ g' 50 = g 50

/-- A merge's end at `mh`: the scan kept, the stack's length (26) the one below the merged top. -/
abbrev ToMh (g g' : Nat → BitVec 64) : Prop := g' 23 = g 23 ∧ g' 26 = g 50

theorem KeepM.trans {g g1 g2 : Nat → BitVec 64} (h1 : KeepM g g1) (h2 : KeepM g1 g2) : KeepM g g2 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem ToMh.keep {g g1 g2 : Nat → BitVec 64} (h1 : KeepM g g1) (h2 : ToMh g1 g2) : ToMh g g2 :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

/-- **A merge with one run empty** is done. -/
theorem Mrg.done {m0 : MachineData} {sizes xs : List Nat} {eager : Bool} {g : Nat → BitVec 64}
    {d : DataMem} {H : List Nat → List Nat → List Nat → Prop} (h : Mrg m0 sizes xs eager g d H)
    (hs : ∀ W X Y, H W X Y → (g 52).toNat = X.length → (g 53).toNat = Y.length →
      (X ++ Y).Pairwise (KeyLe sizes)) : Done m0 sizes xs eager g d := by
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hp, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h52, h53, h54, hH⟩ := h
  exact ⟨W, X ++ Y, N, R, rs, ds, by simpa only [List.append_assoc] using hv,
    by simpa only [List.append_assoc] using hp, hW, hhd, hst, hds, hN, hNR, hN49,
    by simp only [List.length_append]; omega, h50, by simp only [List.length_append]; omega,
    hs W X Y hH h52 h53⟩

/-- `Next` with a weaker fact about the next run and the depths. -/
theorem Next.mono {m0 : MachineData} {sizes xs : List Nat} {eager : Bool} {g : Nat → BitVec 64} {d : DataMem}
    {Q Q' : List Nat → List Nat → Prop} (h : Next m0 sizes xs eager g d Q) (hQ : ∀ N ds, Q N ds → Q' N ds) :
    Next m0 sizes xs eager g d Q' := by
  obtain ⟨W, N, R, rs, ds, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨W, N, R, rs, ds, h1, h2, h3, h4, h5, hQ N ds h6⟩

/-- A merge done has the bottom run below it. -/
theorem Done.one_le {m0 : MachineData} {sizes xs : List Nat} {eager : Bool} {g : Nat → BitVec 64}
    {d : DataMem} (h : Done m0 sizes xs eager g d) : 1 ≤ (g 50).toNat := by
  obtain ⟨-, -, -, -, rs, -, -, -, -, hhd, -, -, -, -, -, -, h50, -⟩ := h
  cases rs with
  | nil => cases hhd
  | cons _ _ => rw [h50]; simp

/-! ## The stack in the frame -/

/-- A byte the frame holds, loaded. -/
theorem load_byte [Kraken.Labels] {E : Env} {r : Nat} {b : BitVec 64} {n off v : Nat}
    (hb : E.regions[r]? = some (b, n)) (h : BytesAt E.mem0 (b + BitVec.ofNat 64 off) [UInt8.ofNat v])
    (hv : v < 256) : E.load r off 1 = BitVec.ofNat 64 v := by
  rw [Env.load_of_bytesAt (n := 1) (bs := [UInt8.ofNat v]) rfl (by rw [Env.base_eq hb]; exact h), ofBytes_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [Nat.ofBytes, Nat.mod_eq_of_lt hv]

/-- `8 i` in 64 bits, for a small index. -/
theorem mul8_toNat {x : BitVec 64} (h : x.toNat < 2 ^ 60) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- A byte compare of small values. -/
theorem ult8 {x y : BitVec 64} (hx : x.toNat < 256) (hy : y.toNat < 256) :
    CmpOp.apply .ult .W8 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

/-- The stack below its top. -/
theorem StackAt.take {d : DataMem} {b : BitVec 64} {rs ds : List Nat} (h : StackAt d b rs ds) (j : Nat) :
    StackAt d b (rs.take j) (ds.take j) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have hi' : i < rs.length := by simp at hi; omega
  have hj : i < j := by simp at hi; omega
  rw [List.getElem_take]
  obtain ⟨h1, h2⟩ := h.2 i hi'
  refine ⟨h1, ?_⟩
  rwa [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj, ← List.getD_eq_getElem?_getD]

theorem DepthsOk.take {ds : List Nat} (h : DepthsOk ds) (j : Nat) : DepthsOk (ds.take j) :=
  ⟨fun x hx => h.1 x (List.mem_of_mem_take hx), by
    rw [List.drop_take]
    exact h.2.sublist (List.take_sublist _ _)⟩

/-- **The top's depth**, `ds`'s last, below the next run's: a stack of at most `65` entries. -/
theorem DepthsOk.length_lt {ds : List Nat} {x : Nat} (h : DepthsOk ds) (h2 : 2 ≤ ds.length)
    (hx : x ≤ 64) (hl : ds.getLastD 0 < x) : ds.length < 66 := by
  have hne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast : ∀ a ∈ ds.drop 1, a ≤ ds.getLastD 0 := by
    intro a ha
    have hd1 : (ds.drop 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, ← List.getLast_drop (i := 1) hd1]
    rw [← List.dropLast_append_getLast hd1] at ha
    rcases List.mem_append.mp ha with ha | ha
    · have := List.pairwise_append.mp (by rw [List.dropLast_append_getLast hd1]; exact h.2 :
        ((ds.drop 1).dropLast ++ [(ds.drop 1).getLast hd1]).Pairwise (· < ·))
      exact Nat.le_of_lt (this.2.2 a ha _ (List.mem_singleton_self _))
    · rw [List.mem_singleton.mp ha]; exact Nat.le_refl _
  have := length_le_of_lt (lo := 0) (B := 64) (ds := ds.drop 1 ++ [x])
    (List.pairwise_append.mpr ⟨h.2, List.pairwise_singleton _ _, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; exact Nat.lt_of_le_of_lt (hlast a ha) hl⟩)
    fun a ha => ⟨Nat.zero_le _, by
      rcases List.mem_append.mp ha with ha | ha
      · exact h.1 a (List.mem_of_mem_drop ha)
      · rw [List.mem_singleton.mp ha]; exact hx⟩
  simp only [List.length_append, List.length_drop, List.length_singleton] at this
  omega

/-- **Two runs' low bits**, as the code tests them. -/
theorem bit0_or_eq (x y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W32 (UnOp.apply .trunc .W32 x) y)
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0 ∧ y.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp [BitVec.toNat_and, Nat.and_one_is_mod]
  have := Nat.testBit_or (x.toNat % 256) (y.toNat % 256) 0
  simp only [Nat.testBit_zero] at this
  rw [Bool.eq_iff_iff] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

/-- **The top run and the previous one**: the stack below the top, its runs' words `W'`; the top's
words `X`, the previous run's `Y`. -/
theorem split_top {sizes : List Nat} {kk : Nat} {eager : Bool} {W rs : List Nat} {prev i : Nat}
    (hruns : RunsAt sizes kk eager (rs ++ [prev]) W) (hhd : (rs ++ [prev]).head? = some 1)
    (hi : i + 1 = rs.length) (h1 : 1 ≤ i) :
    ∃ W' X Y, W = W' ++ X ++ Y ∧ RunsAt sizes kk eager (rs.take i) W' ∧ (rs.take i).head? = some 1 ∧
      RunOk sizes kk eager rs[i] X ∧ RunOk sizes kk eager prev Y := by
  have e0 : rs = rs.take i ++ [rs[i]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), List.take_of_length_le (by omega)]
  have e : rs ++ [prev] = rs.take i ++ [rs[i], prev] :=
    calc rs ++ [prev] = (rs.take i ++ [rs[i]]) ++ [prev] := by rw [← e0]
      _ = _ := List.append_assoc _ _ _
  rw [e] at hruns hhd
  obtain ⟨W', XY, rfl, hW', hXY⟩ := runsAt_append.mp hruns
  obtain ⟨X, Y, rfl, hX, hY⟩ := runsAt_two.mp hXY
  refine ⟨W', X, Y, (List.append_assoc _ _ _).symm, hW', ?_, hX, hY⟩
  rwa [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp; omega))] at hhd

section
variable [Kraken.Labels] {E : Env} {b : BitVec 64} {rs ds : List Nat}

/-- **The top's depth**, read from the frame at the stack's length. -/
theorem load_depth (hb : E.regions[0]? = some (b, 824)) (h : StackAt E.mem0 b rs ds) (hd : DepthsOk ds)
    {n : Nat} (hn : ds.length = n + 1) : E.load 0 (173 + (n + 1)) 1 = BitVec.ofNat 64 (ds.getLastD 0) := by
  have hi : n < rs.length := by rw [← h.1]; omega
  have hl : ds.getLastD 0 = ds.getD n 0 := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hn]
    rfl
  have hv : ds.getD n 0 ≤ 64 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact hd.1 _ (List.getElem_mem _)
  rw [hl, show 173 + (n + 1) = 174 + n by omega]
  exact load_byte hb (h.2 n hi).2 (by omega)

/-- **The top run's encoding**, read from the frame at its index (ghost 50). -/
theorem load_top (hb : E.regions[0]? = some (b, 824)) (h : StackAt E.mem0 b rs ds) {i : Nat}
    (hi : i < rs.length) (h50 : (E.vars 50).toNat = i) (h66 : i < 66) :
    topS.eval E = BitVec.ofNat 64 rs[i] := by
  show E.load 0 (240 + (BinOp.apply .mul .W64 (E.vars 50) (BitVec.ofNat 64 8)).toNat) 8 = _
  rw [mul8_toNat (by omega), h50]
  exact Coarsen.load_usize hb (h.2 i hi).1

end

/-! ## The merge loop's head -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {sizes xs : List Nat}
  {c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **From `mh`**: the push when the top's depth is below the next run's, else `mh2`. -/
theorem mh_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh2 (Pq rt σ S m0 mh2 (PMh2 m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23 ∧ g' 50 = BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1)) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, W, N, R, rs, ds, ⟨hv, hperm, hruns, hhd, hst, hds⟩, hN, hNR, h23,
    h26, hN49, h2⟩ := hA.p
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  have e17 := ScratchSort.base17 hA
  have hr0 : (mh.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by
    rw [← e17]; rfl
  have hle := hds.length_le
  have hds1 := hst.1
  obtain ⟨n, hn⟩ : ∃ n, ds.length = n + 1 := ⟨ds.length - 1, by omega⟩
  have hdep := load_depth hr0 hst hds hn
  have h26' : (g 26).toNat = n + 1 := by rw [h26, ← hds1, hn]
  -- Each edge: `v` and the stack kept, the regions `rs0`.
  have hkeep : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {σ' : List (Nat × Sym)},
      Match (mh.envAt k g st.data) Sy s.data → edgeOkF 18 σ' mh B 4 Sy (writable mh) = true →
      StackKept Sy = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W ++ (N ++ R)) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) rs ds := by
    intro Sy s B σ' hm hok hs
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    exact ⟨ScratchSort.v_leaf hb hS hA frameCut_mh rfl hm hww hlen hv, stackAt_leaf hm hr0 hs hst hds⟩
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)}, B.rs.take 4 = rs0 →
      B.aliases = clos → Match (mh.envAt k g st.data) Sy s.data →
      edgeOkF 18 σ' mh B 4 Sy (writable mh) = true → Clo m0 c (gOf σ' (mh.envAt k g st.data)) →
      (gOf σ' (mh.envAt k g st.data)) 9 = reg m0 .r9 →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (mh.envAt k g st.data)) s.data) =
        (B.envAt k (gOf σ' (mh.envAt k g st.data)) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hcl hm hok hclo' h9 => by
      rw [hcl]
      exact clos_al hpre hrs hclo' (ScratchSort.keeps_leaf hb hS hA frameCut_mh (fun r hr => by cases hr) hm
        (ScratchSort.ww_of_edgeOkF hok).1) h9
  obtain ⟨s0, s1, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMh ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf [] (mh.envAt k g st.data), ?_, gOf_none (by decide)⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨gOf σMh2 (mh.envAt k g st.data), ?_, ⟨gOf_none (by decide), rfl⟩⟩), trivial⟩
  · -- the top's depth below the next run's: the push
    have hc1 : CmpOp.apply .ult .W8 ((mh.envAt k g st.data).load 0 (173 + (g 26).toNat) 1) (g 49) = true :=
      hc.1
    have hl64 : ds.getLastD 0 ≤ 64 := by
      have hne : ds ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
      exact hds.1 _ (List.getLast_mem hne)
    rw [h26', hdep, ult8 (by rw [BitVec.toNat_ofNat]; omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), decide_eq_true_eq] at hc1
    have h66 := hds.length_lt (by omega) h49 hc1
    obtain ⟨hv', hst'⟩ := hkeep hm okMhPs s0
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := ps) (g := gOf [] (mh.envAt k g st.data)) rfl (by decide) rfl e17
      hclo
    exact ScratchSort.next_at hb hS hA frameCut_mh frameCut_ps (by decide) hm hpc okMhPs hreg hba
      (hal rfl rfl hm okMhPs hclo (hA.fixed.regs .r9)) (fun q hq => by
        simp only [ps, mcut, List.mem_singleton] at hq
        subst hq
        show (g 26).toNat < 66
        omega)
      ⟨hclo, hmg, h49, W, N, R, rs, ds, ⟨hv', hperm, hruns, hhd, hst', hds⟩, hN, hNR, h23, h26, hN49,
        .inr hc1⟩
  · -- else `mh2`, the top's index
    obtain ⟨hv', hst'⟩ := hkeep hm okMhMh2 s1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := mh2) (g := gOf σMh2 (mh.envAt k g st.data)) rfl (by decide) rfl
      e17 hclo
    have h50 : (gOf σMh2 (mh.envAt k g st.data) 50).toNat = n := by
      show (BinOp.apply .sub .W64 (g 26) (BitVec.ofNat 64 1)).toNat = n
      rw [ProverAsm.Commit.X64.sub_toNat (by simp only [BitVec.toNat_ofNat]; omega), h26']
      simp
    exact ScratchSort.next_at hb hS hA frameCut_mh frameCut_mh2 (by decide) hm hpc okMhMh2 hreg hba
      (hal rfl rfl hm okMhMh2 hclo (hA.fixed.regs .r9)) (fun q hq => by
        simp only [mh2, mcut, List.mem_singleton] at hq
        subst hq
        show (gOf σMh2 (mh.envAt k g st.data) 50).toNat < 66
        omega)
      ⟨hclo, hmg, h49, W, N, R, rs, ds, ⟨hv', hperm, hruns, hhd, hst', hds⟩, hN, hNR, hN49, h23,
        by rw [h50, ← hds1]; omega, by rw [← hds1]; omega⟩

/-- **From `mh2`**: the top run and the previous one, merged logically back to `mh` or `ps` when both
are unsorted and fit the scratch, else to a merge (`m51`). -/
theorem mh2_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) mh2 (Pq rt σ S m0 mh2 (PMh2 m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) m51 (Pq rt σ S m0 m51 (PM51 m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  obtain ⟨-, -, hn, -⟩ := id hpre
  have hend := hb.v_end
  obtain ⟨-, -, -, -, hclo, hmg, h49, W, N, R, rs, ds, ⟨hv, hperm, hruns, hhd, hst, hds⟩, hN, hNR, hN49,
    h23, h50, h2⟩ := hA.p
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  set E := mh2.envAt k g st.data with hE
  have e17 := ScratchSort.base17 hA
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by rw [← e17]; rfl
  have hle := hds.length_le
  have hds1 := hst.1
  set i := (g 50).toNat with hi
  obtain ⟨W', X, Y, rfl, hW', hhd', hX, hY⟩ := split_top hruns hhd (i := i) (by omega) (by omega)
  simp only [List.length_append] at hlen h23
  have hXl := hX.1
  have hYl := hY.1
  set l := rs[i]'(by omega) with hl
  set pv := (g 25).toNat with hpv
  have hl64 : l < 2 ^ 62 := by omega
  have hpv64 : pv < 2 ^ 62 := by omega
  have e51 : topS.eval E = BitVec.ofNat 64 l := load_top hr0 hst (by omega) rfl (by omega)
  have e25 : g 25 = BitVec.ofNat 64 pv := by rw [hpv, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eX : (shr1 topS).eval E = BitVec.ofNat 64 X.length := by
    show BinOp.apply .shr .W64 (topS.eval E) (BitVec.ofNat 64 1) = _
    rw [e51, shr_ofNat (by omega) (by decide), hXl]
    rfl
  have eY : (shr1 (.var 25)).eval E = BitVec.ofNat 64 Y.length := by
    show BinOp.apply .shr .W64 (g 25) (BitVec.ofNat 64 1) = _
    rw [e25, shr_ofNat (by omega) (by decide), hYl]
    rfl
  have esum : sumS.eval E = BitVec.ofNat 64 (X.length + Y.length) := by
    show BinOp.apply .add .W64 ((shr1 topS).eval E) ((shr1 (.var 25)).eval E) = _
    rw [eX, eY, add_ofNat]
  have toN : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hst' := hst.take i
  rw [show ds.take i = ds.take i from rfl] at hst'
  have hds' := hds.take i
  have hrsi : (rs.take i).length = i := by simp; omega
  have hdsi : (ds.take i).length = i := by simp; omega
  -- Each edge: `v` and the stack kept, the regions `rs0`.
  have hkeep : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {σ' : List (Nat × Sym)},
      Match E Sy s.data → edgeOkF 18 σ' mh2 B 4 Sy (writable mh2) = true → StackKept Sy = true →
      UsizesAt s.data.dmem (reg m0 .rdi) (W' ++ X ++ Y ++ N ++ R) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 816) (rs.take i) (ds.take i) := by
    intro Sy s B σ' hm hok hs
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    refine ⟨?_, stackAt_leaf hm hr0 hs hst' hds'⟩
    have := ScratchSort.v_leaf hb hS hA frameCut_mh2 rfl hm hww (by simp; omega) hv
    simpa only [List.append_assoc] using this
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)}, B.rs.take 4 = rs0 →
      B.aliases = clos → Match E Sy s.data →
      edgeOkF 18 σ' mh2 B 4 Sy (writable mh2) = true → Clo m0 c (gOf σ' E) →
      (gOf σ' E) 9 = reg m0 .r9 →
      ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' E) s.data) =
        (B.envAt k (gOf σ' E) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hcl hm hok hclo' h9 => by
      rw [hcl]
      exact clos_al hpre hrs hclo' (ScratchSort.keeps_leaf hb hS hA frameCut_mh2 (fun r hr => by cases hr) hm
        (ScratchSort.ww_of_edgeOkF hok).1) h9
  -- To a merge.
  have toM51 : ∀ {Sy : SState} {s : MachineState}, Match E Sy s.data → s.pc = Host.addrOf (k + m51.i) →
      edgeOkF 18 σM51 mh2 m51 4 Sy (writable mh2) = true → StackKept Sy = true →
      At2 k m0 816 (Out σ S m0) (Hv m0) m51 (Pq rt σ S m0 m51 (PM51 m0 sizes xs eager c)) (gOf σM51 E) s
          (rtRel σ.own) := by
    intro Sy s hm hpc hok hs
    obtain ⟨hv', hst''⟩ := hkeep hm hok hs
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := m51) (g := gOf σM51 E) rfl (by decide) rfl e17 hclo
    refine ScratchSort.next_at hb hS hA frameCut_mh2 frameCut_m51 (by decide) hm hpc hok hreg hba
      (hal rfl rfl hm hok hclo (hA.fixed.regs .r9)) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, W', X, Y, N, R, rs.take i, ds.take i, hv', ?_, hW', hhd', hst'', hds', hN, hNR, hN49,
        h23, hrsi.symm, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using hperm
    · show (BinOp.apply .shr .W64 (topS.eval E) (BitVec.ofNat 64 1)).toNat = _
      exact (congrArg BitVec.toNat eX).trans (toN (by omega))
    · exact (congrArg BitVec.toNat eY).trans (toN (by omega))
    · exact (congrArg BitVec.toNat esum).trans (toN (by omega))
    · show RunOk sizes _ eager (topS.eval E).toNat X
      rwa [e51, toN (by omega)]
    · exact hY
  obtain ⟨-, -, s6, s7, s8, s9, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMh2 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σM51 E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σM51 E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf (σJoin (.var 50)) E, ?_, ⟨gOf_none (by decide), rfl⟩⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr ⟨gOf (σJoin (.lit 1)) E, ?_, gOf_none (by decide)⟩)), trivial⟩
  · exact toM51 hm hpc okMh2M s6
  · exact toM51 hm hpc okMh2M1 s7
  all_goals
    have hc2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W32
        (UnOp.apply .trunc .W32 (topS.eval E)) (g 25)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = false :=
      hc.2.1
    have hc3 : (!(CmpOp.apply .ult .W64 (sumS.eval E) (g 2)) && !(CmpOp.apply .eq .W64 (sumS.eval E) (g 2))) =
      false := hc.2.2.1
    have hc1 : (!(CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1)) &&
      !(CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1))) = _ := hc.1
    rw [bit0_or_eq, e51, e25, toN (by omega), toN (by omega)] at hc2
    rw [gt_iff, esum, toN (by omega), show g 2 = reg m0 .rcx from hA.fixed.regs .rcx] at hc3
    rw [gt_iff, BitVec.toNat_ofNat] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc2 hc3 hc1
    have hfit : X.length + Y.length ≤ (reg m0 .rcx).toNat := hc3
    have hjoin := runOk_logical hX hY hc2.1 hfit
    rw [← hXl, ← hYl] at hjoin
    have e25' : (BinOp.apply .add .W64 (sumS.eval E) (sumS.eval E)).toNat = 2 * (X.length + Y.length) := by
      rw [esum, add_ofNat, toN (by omega)]
      omega
    have hruns' : RunsAt sizes (reg m0 .rcx).toNat eager (rs.take i ++ [2 * (X.length + Y.length)])
        (W' ++ (X ++ Y)) := runsAt_append.mpr ⟨W', X ++ Y, rfl, hW', runsAt_one.mpr hjoin⟩
    have hhd2 : (rs.take i ++ [2 * (X.length + Y.length)]).head? = some 1 := by
      rw [List.head?_append, hhd']; rfl
  · -- two entries or more left: back to `mh`
    obtain ⟨hv', hst''⟩ := hkeep hm okMh2Mh s8
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := mh) (g := gOf (σJoin (.var 50)) E) rfl (by decide) rfl e17 hclo
    refine ScratchSort.next_at hb hS hA frameCut_mh2 frameCut_mh (by decide) hm hpc okMh2Mh hreg hba
      (hal rfl rfl hm okMh2Mh hclo (hA.fixed.regs .r9)) (fun q hq => by
        simp only [mh, mcut, List.mem_singleton] at hq
        subst hq
        show (g 50).toNat < 67
        omega)
      ⟨hclo, hmg, h49, W' ++ (X ++ Y), N, R, rs.take i, ds.take i,
        ⟨by simpa only [List.append_assoc] using hv', by simpa only [List.append_assoc] using hperm, ?_, ?_,
          hst'', hds'⟩, hN, hNR, by show (g 23).toNat = _; simp only [List.length_append]; omega,
        by show (g 50).toNat = _; rw [hrsi], hN49, by omega⟩
    · show RunsAt sizes _ eager (rs.take i ++ [(BinOp.apply .add .W64 (sumS.eval E) (sumS.eval E)).toNat]) _
      rwa [e25']
    · show (rs.take i ++ [(BinOp.apply .add .W64 (sumS.eval E) (sumS.eval E)).toNat]).head? = _
      rwa [e25']
  · -- one entry left: the push
    obtain ⟨hv', hst''⟩ := hkeep hm okMh2Ps s9
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := ps) (g := gOf (σJoin (.lit 1)) E) rfl (by decide) rfl e17 hclo
    refine ScratchSort.next_at hb hS hA frameCut_mh2 frameCut_ps (by decide) hm hpc okMh2Ps hreg hba
      (hal rfl rfl hm okMh2Ps hclo (hA.fixed.regs .r9)) (fun q hq => by
        simp only [ps, mcut, List.mem_singleton] at hq
        subst hq
        show (BitVec.ofNat 64 1).toNat < 66
        decide)
      ⟨hclo, hmg, h49, W' ++ (X ++ Y), N, R, rs.take i, ds.take i,
        ⟨by simpa only [List.append_assoc] using hv', by simpa only [List.append_assoc] using hperm, ?_, ?_,
          hst'', hds'⟩, hN, hNR, by show (g 23).toNat = _; simp only [List.length_append]; omega,
        by show (BitVec.ofNat 64 1).toNat = _; rw [hrsi]; simp; omega, hN49, .inl (by omega)⟩
    · show RunsAt sizes _ eager (rs.take i ++ [(BinOp.apply .add .W64 (sumS.eval E) (sumS.eval E)).toNat]) _
      rwa [e25']
    · show (rs.take i ++ [(BinOp.apply .add .W64 (sumS.eval E) (sumS.eval E)).toNat]).head? = _
      rwa [e25']

/-! ## A merge's end -/

omit [Host] in
/-- A short count in 64 bits, doubled plus one. -/
theorem sorted_toNat [Kraken.Labels] {E : Env} {n : Nat} (h : (E.vars 54).toNat = n) (hn : n < 2 ^ 62) :
    ((sortedS (.var 54)).eval E).toNat = 2 * n + 1 := by
  show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 54) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, h]
  omega

/-- **The loop's state after a merge**, the merged run the previous one, the stack below the top
kept. -/
theorem done_next {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {Sy : SState} (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S)
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hbn : A.born = []) (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824))
    (hD : Done m0 sizes xs eager g st.data.dmem) (hm : Match (A.envAt k g st.data) Sy s.data)
    {r9 : Sym} {B : Cut2} (hok : edgeOkF 18 (σMerged r9) A B 4 Sy (writable A) = true)
    (hs : StackKept Sy = true) (h9 : (r9.eval (A.envAt k g st.data)).toNat = (g 50).toNat) :
    1 ≤ (g 50).toNat ∧ (g 50).toNat ≤ 66 ∧ Next m0 sizes xs eager (gOf (σMerged r9) (A.envAt k g st.data))
      s.data.dmem fun N ds => (N = [] → (g 49).toNat = 0) ∧ ds.length = (g 50).toNat := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨W, Z, N, R, rs, ds, hv, hp, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h54, hZ⟩ := hD
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hrs1 : 1 ≤ rs.length := by
    cases rs with
    | nil => cases hhd
    | cons _ _ => simp
  have hle := hds.length_le
  rw [hst.1] at hle
  obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
  have hv' := ScratchSort.v_leaf hb hS hA hcA hbn hm hww (by simp only [List.length_append]; omega) hv
  have h25 := sorted_toNat (E := A.envAt k g st.data) h54 (by omega)
  refine ⟨by omega, by omega, W ++ Z, N, R, rs, ds, ⟨by simpa only [List.append_assoc] using hv',
    by simpa only [List.append_assoc] using hp, ?_, ?_, stackAt_leaf hm hr0 hs hst hds, hds⟩, hN, hNR,
    by show (g 23).toNat = _; simp only [List.length_append]; omega, ?_, hN49, by rw [hst.1, h50]⟩
  · show RunsAt sizes _ eager (rs ++ [((sortedS (.var 54)).eval (A.envAt k g st.data)).toNat]) (W ++ Z)
    rw [h25]
    exact runsAt_append.mpr ⟨W, Z, rfl, hW, runsAt_one.mpr (runOk_sorted hZ)⟩
  · rw [List.head?_append, hhd]; rfl
  · show (r9.eval (A.envAt k g st.data)).toNat = _
    rw [h9, h50]

/-- **A merge done, one entry left**: the push. -/
theorem done_ps {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {Sy : SState} (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S)
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hbn : A.born = []) (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824))
    (hclo : Clo m0 c g) (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    (hD : Done m0 sizes xs eager g st.data.dmem) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + ps.i)) (hok : edgeOkF 18 (σMerged (.lit 1)) A ps 4 Sy (writable A) = true)
    (hs : StackKept Sy = true) (h50 : (g 50).toNat ≤ 1) :
    At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c))
      (gOf (σMerged (.lit 1)) (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  have e17 := ScratchSort.base17 hA
  have h1 := hD.one_le
  obtain ⟨-, -, hnext⟩ := done_next hpre hS hA hcA hbn hr0 hD hm hok hs (r9 := .lit 1)
    (by show (BitVec.ofNat 64 1).toNat = _; simp; omega)
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := ps) (g := gOf (σMerged (.lit 1)) (A.envAt k g st.data)) rfl
    (by decide) rfl e17 hclo
  exact ScratchSort.next_at hb hS hA hcA frameCut_ps (by decide) hm hpc hok hreg hba
    (clos_al hpre rfl hclo (ScratchSort.keeps_leaf hb hS hA hcA (fun r hr => by rw [hbn] at hr; cases hr)
      hm (ScratchSort.ww_of_edgeOkF hok).1) (hA.fixed.regs .r9))
    (fun q hq => by
      simp only [ps, mcut, List.mem_singleton] at hq
      subst hq
      show (BitVec.ofNat 64 1).toNat < 66
      decide)
    ⟨hclo, hmg, h49, hnext.mono fun _ _ h => ⟨h.1, .inl (by omega)⟩⟩

/-- **A merge done, two entries or more left**: the merge loop's head. -/
theorem done_mh {A : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {Sy : SState} (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0) (hS : 816 ≤ S)
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own)) (hcA : FrameCut A)
    (hbn : A.born = []) (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824))
    (hclo : Clo m0 c g) (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    (hD : Done m0 sizes xs eager g st.data.dmem) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + mh.i)) (hok : edgeOkF 18 (σMerged (.var 50)) A mh 4 Sy (writable A) = true)
    (hs : StackKept Sy = true) (h50 : 2 ≤ (g 50).toNat) :
    At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c))
      (gOf (σMerged (.var 50)) (A.envAt k g st.data)) s (rtRel σ.own) := by
  have hb := pre_base hpre
  have e17 := ScratchSort.base17 hA
  obtain ⟨-, h66, hnext⟩ := done_next hpre hS hA hcA hbn hr0 hD hm hok hs (r9 := .var 50) rfl
  obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := mh) (g := gOf (σMerged (.var 50)) (A.envAt k g st.data)) rfl
    (by decide) rfl e17 hclo
  exact ScratchSort.next_at hb hS hA hcA frameCut_mh (by decide) hm hpc hok hreg hba
    (clos_al hpre rfl hclo (ScratchSort.keeps_leaf hb hS hA hcA (fun r hr => by rw [hbn] at hr; cases hr)
      hm (ScratchSort.ww_of_edgeOkF hok).1) (hA.fixed.regs .r9))
    (fun q hq => by
      simp only [mh, mcut, List.mem_singleton] at hq
      subst hq
      show (g 50).toNat < 67
      omega)
    ⟨hclo, hmg, h49, hnext.mono fun _ _ h => ⟨h.1, by omega⟩⟩

/-! ## A merge's head -/

omit [Host] in
/-- `x & x` tested for zero. -/
theorem and_self_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [show BinOp.apply .and .W64 x x = x by simp [BinOp.apply, low_W64, ext_W64], eq_toNat]
  simp

omit [Host] in
/-- **The merge's start**, `v`'s word `W.length`. -/
theorem start_eval [Kraken.Labels] {E : Env} {v : BitVec 64} {w s : Nat} (h5 : E.vars 5 = v)
    (h23 : (E.vars 23).toNat = w + s) (h54 : (E.vars 54).toNat = s) (hw : 8 * (w + s) < 2 ^ 64) :
    startS.eval E = v + BitVec.ofNat 64 (8 * w) := by
  show BinOp.apply .add .W64 (E.vars 5) (BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (E.vars 23) (E.vars 54))
    (BitVec.ofNat 64 8)) = _
  rw [h5]
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_sub, h23, h54, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 2 ^ 64 - s + (w + s) = w + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64)]
  simp only [Width.bits]
  omega

/-- **From `m51`**: the `quicksort` of an unsorted run (`qa`, `qb`), the physical merge (`cp`), or,
the previous run empty, the merged run to the push or the merge loop's head. -/
theorem m51_step (hp : Placed code k) (hS : 816 ≤ S) (hpre : DriftSortPreP rt S σ eager sizes xs c sp m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 816 (Out σ S m0) (Hv m0) m51 (Pq rt σ S m0 m51 (PM51 m0 sizes xs eager c)) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) qa (Pq rt σ S m0 qa (PQa m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) qb (Pq rt σ S m0 qb (PQb m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        KeepM g g') ∨
      (∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        ToMh g g') ∨
      ∃ g', At2 k m0 816 (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 sizes xs eager c)) g' st (rtRel σ.own) ∧
        g' 23 = g 23) st := by
  have hb := pre_base hpre
  have hend := hb.v_end
  obtain ⟨-, -, hn, -⟩ := id hpre
  obtain ⟨-, -, -, -, hclo, hmg, h49, hM⟩ := hA.p
  have e17 := ScratchSort.base17 hA
  set E := m51.envAt k g st.data with hE
  have hr0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 816, 824) := by rw [← e17]; rfl
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h52, h53, h54,
    hX, hY⟩ := id hM
  have hlen := hperm.length_eq
  simp only [List.length_append] at hlen
  have hstart : startS.eval E = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length) :=
    start_eval (w := W.length) (s := X.length + Y.length) (hA.fixed.regs .rdi) (show
        (g 23).toNat = _ by rw [h23]; omega)
      (show (g 54).toNat = _ by rw [h54]) (by omega)
  -- A leaf to a merge's next cut keeps the merge's state, the start set.
  have hmrg : ∀ {Sy : SState} {s : MachineState} {B : Cut2} {H : List Nat → List Nat → List Nat → Prop},
      Match E Sy s.data → edgeOkF 18 σStart m51 B 4 Sy (writable m51) = true → StackKept Sy = true →
      H W X Y → Mrg m0 sizes xs eager (gOf σStart E) s.data.dmem H := by
    intro Sy s B H hm hok hs hH
    obtain ⟨hww, -⟩ := ScratchSort.ww_of_edgeOkF hok
    exact ⟨W, X, Y, N, R, rs, ds, ScratchSort.v_leaf hb hS hA frameCut_m51 rfl hm hww (by
      simp only [List.length_append]; omega) hv, hperm, hW, hhd, stackAt_leaf hm hr0 hs hst hds, hds, hN, hNR,
      hN49, h23, h50, h52, h53, h54, hH⟩
  have hal : ∀ {B : Cut2} {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)}, B.rs.take 4 = rs0 →
      Match E Sy s.data → edgeOkF 18 σ' m51 B 4 Sy (writable m51) = true → Clo m0 c (gOf σ' E) →
      gOf σ' E 9 = reg m0 .r9 → ∀ q ∈ clos, q.1.eval (B.envAt k (gOf σ' E) s.data) =
        (B.envAt k (gOf σ' E) s.data).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
    fun hrs hm hok hclo' h9 => clos_al hpre hrs hclo' (ScratchSort.keeps_leaf hb hS hA frameCut_m51
      (fun r hr => by cases hr) hm (ScratchSort.ww_of_edgeOkF hok).1) h9
  have e55 : (gOf σStart E) 55 = reg m0 .rdi + BitVec.ofNat 64 (8 * W.length) := hstart
  have hsorted : ∀ {r : Nat} {Z : List Nat}, RunOk sizes (reg m0 .rcx).toNat eager r Z → r % 2 ≠ 0 →
      Z.Pairwise (KeyLe sizes) := fun h h1 => h.2.1 (by omega)
  obtain ⟨-, -, -, -, -, -, s0, s1, s2, s3, s4, -⟩ := wMerge_stack
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM51 ⟨trivial, trivial, trivial, trivial, trivial,
      trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl ⟨gOf σStart E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl ⟨gOf σStart E, ?_, ⟨gOf_none (by decide), gOf_none (by decide)⟩⟩)),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl ⟨gOf σStart E, ?_, ⟨gOf_none (by decide), gOf_none
          (by decide)⟩⟩))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr (.inr ⟨gOf (σMerged (.lit 1)) E, ?_, gOf_none (by decide)⟩)))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr (.inl ⟨gOf (σMerged (.var 50)) E, ?_, ⟨gOf_none (by decide),
          rfl⟩⟩)))), trivial⟩
  · -- the left run unsorted: its `quicksort`
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 51) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true := hc.1
    rw [and1_eq, decide_eq_true_eq] at h1
    obtain ⟨hXk, hlazy⟩ := hX.2.2 h1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := qa) (g := gOf σStart E) rfl (by decide) rfl e17 hclo
    exact ScratchSort.next_at hb hS hA frameCut_m51 frameCut_qa (by decide) hm hpc okM51Qa hreg hba
      (fun q hq => hal rfl hm okM51Qa hclo (hA.fixed.regs .r9) q hq) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, hlazy, hmrg hm okM51Qa s0 ⟨hXk, hY, e55⟩⟩
  · -- the left run sorted, the right one not: its `quicksort`
    have h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true := hc.1
    have h2 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 51) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false :=
      hc.2.1
    rw [and1_eq, decide_eq_true_eq] at h1
    rw [and1_eq, decide_eq_false_iff_not] at h2
    obtain ⟨hYk, hlazy⟩ := hY.2.2 h1
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := qb) (g := gOf σStart E) rfl (by decide) rfl e17 hclo
    exact ScratchSort.next_at hb hS hA frameCut_m51 frameCut_qb (by decide) hm hpc okM51Qb hreg hba
      (fun q hq => hal rfl hm okM51Qb hclo (hA.fixed.regs .r9) q hq) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, hlazy, hmrg hm okM51Qb s1 ⟨hsorted hX h2, hYk, e55⟩⟩
  · -- both sorted, the right one not empty: the physical merge
    have h2 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false :=
      hc.2.1
    have h3 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 51) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false :=
      hc.2.2.1
    have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = true := hc.1
    rw [and1_eq, decide_eq_false_iff_not] at h2 h3
    rw [and_self_eq0, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    obtain ⟨hreg, hba⟩ := rs0_regsOk hpre (B := cp) (g := gOf σStart E) rfl (by decide) rfl e17 hclo
    exact ScratchSort.next_at hb hS hA frameCut_m51 frameCut_cp (by decide) hm hpc okM51Cp hreg hba
      (fun q hq => hal rfl hm okM51Cp hclo (hA.fixed.regs .r9) q hq) (fun q hq => by cases hq)
      ⟨hclo, hmg, h49, hmrg hm okM51Cp s2 ⟨hsorted hX h3, hsorted hY h2, by omega, e55⟩⟩
  all_goals
    have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = false :=
      hc.2.1
    have h3 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 51) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false :=
      hc.2.2.2.1
    have h1 : (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) =
      _ := hc.1
    rw [and_self_eq0, Bool.not_eq_false', decide_eq_true_eq] at h0
    rw [and1_eq, decide_eq_false_iff_not] at h3
    rw [ult_toNat, eq_toNat, BitVec.toNat_ofNat] at h1
    have hD : Done m0 sizes xs eager g st.data.dmem := hM.done fun _ X' Y' ⟨hX', _⟩ h52' h53' => by
      have hY0 : Y' = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hY0, List.append_nil]
      exact hX'.2.1 (by omega)
  · exact done_ps hpre hS hA frameCut_m51 rfl hr0 hclo hmg h49 hD hm hpc okM51Ps s3 (by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega)
  · exact done_mh hpre hS hA frameCut_m51 rfl hr0 hclo hmg h49 hD hm hpc okM51Mh s4 (by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h1; omega)

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
