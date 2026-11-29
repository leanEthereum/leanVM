module

public import X86.Pilot.DropFields

/-!
# Pilot: the drop glue of an `Option` of a struct of vectors, by a niche

`DropFields` with a niche: vector 0's capacity word at `nv`, a value no capacity takes, is `None`, and nothing is
freed. The binary tests the capacity zero first (`testq`), then the niche. The contract: `None`, nothing freed; else
`DropFields`' contract. The check (`allOk`) is `DropFields`' leaf check on each leaf with the niche's failed test
dropped and `testq`'s tests read as loads tested zero (`fixL`); the niche's exit is a leaf of its own (`nicheExit`).
For `None` only the first boundary's walk runs: its other leaves test the capacity zero or the niche failed.
-/

namespace X86.Pilot.DropNiche

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropFields

@[expose] public section

/-- A struct of vectors whose vector 0's capacity at `nv` is `None`. -/
structure Shape where
  base : DropFields.Shape
  nv : BitVec 64

/-- The same struct with no vectors: what `None` frees. -/
def none0 (sh : DropFields.Shape) : DropFields.Shape := ⟨sh.sz, sh.P, sh.saves, []⟩

/-- Vector 0's capacity offset. -/
def o0 (sh : Shape) : Nat := (sh.base.vecs.getD 0 (0, 0)).1

def nicheC (sh : Shape) : SBool := .cmp .eq .W64 (.load 0 (o0 sh) 8) (.lit sh.nv.toNat)

/-- `testq x, x` on a capacity. -/
def zeroT (o : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 o 8) (.load 0 o 8)) (.lit 0)

/-- `testq x, x` read as `x` tested zero. -/
def normC : SBool × Bool → SBool × Bool
  | (.cmp .eq .W64 (.bin .and .W64 x y) (.lit 0), b) =>
    if x == y then (.cmp .eq .W64 x (.lit 0), b) else (.cmp .eq .W64 (.bin .and .W64 x y) (.lit 0), b)
  | c => c

/-- A leaf with the niche's failed test dropped and its tests normalized. -/
def fixL (sh : Shape) (lf : Leaf) : Leaf :=
  ⟨(if decide (lf.conds.head? = some (nicheC sh, false)) then lf.conds.tail else lf.conds).map normC, lf.S, lf.stop⟩

/-- The niche's exit: the capacity nonzero, the niche hit, the return. -/
def nicheExit (sh : Shape) (bs : List Bnd) (b : Nat) (lf : Leaf) : Bool :=
  decide (lf.conds = [(nicheC sh, true), (zeroT (o0 sh), false)]) && (bget bs b).2.1 == 0 &&
  writesWithin lf.S [(1, 0, 8)] &&
  match lf.stop with
  | .ret a => a == .load 1 (sh.base.P + 8) 8 && lf.S.reg .rsp == some (.ptr 1 ((sh.base.P + 16 : Nat) : Int)) &&
    exitOk sh.base lf.S (bget bs b).2.2
  | _ => false

/-- A leaf: the niche's exit, or `DropFields`' leaf; at the first vector, its capacity tested zero or the niche
failed. -/
def leafOk (sh : Shape) (bs : List Bnd) (b jc : Nat) (lf : Leaf) : Bool :=
  nicheExit sh bs b lf ||
  (DropFields.leafOk sh.base bs b jc (fixL sh lf) &&
    ((bget bs b).2.1 != 0 || decide (lf.conds.head? = some (nicheC sh, false)) ||
      decide ((fixL sh lf).conds.head? = some (zeroAt (o0 sh), true))))

/-- **The decided check**: the niche nonzero, `DropFields`' offsets and entry, each boundary's leaves. -/
def allOk (sh : Shape) (c : List Directive) (jt : List (Nat × Nat)) (bs : List Bnd) : Bool :=
  decide (sh.nv ≠ 0) && decide (0 < sh.base.vecs.length) &&
  (sh.base.vecs.all fun p => decide (p.1 + 8 ≤ sh.base.sz) && decide (p.2 + 8 ≤ sh.base.sz)) &&
  (sh.base.saves.all fun p => decide (8 ≤ p.2) && decide (p.2 + 8 ≤ sh.base.P + 8)) && decide (0 < bs.length) &&
  (match run c jt (bs.map (·.1)) 0 (eS sh.base) with
   | some [lf] => entryOk sh.base bs lf
   | _ => false) &&
  (List.range bs.length).all fun b =>
    match run c jt (bs.map (·.1)) (bget bs b).1 (bS sh.base (bget bs b).2.2) with
    | some lv => lv.all (leafOk sh bs b (callRet lv))
    | none => false

/-! ## Reading the check -/

theorem normC_eval [Labels] (E : Env) (c : SBool × Bool) :
    (normC c).1.eval E = c.1.eval E ∧ (normC c).2 = c.2 := by
  unfold normC
  split
  · rename_i x y b
    split
    · rename_i h
      refine ⟨?_, rfl⟩
      have hx : (Sym.bin .and .W64 x y).eval E = x.eval E := by
        show BinOp.apply .and .W64 (x.eval E) (y.eval E) = _
        rw [← beq_iff_eq.mp h]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      show CmpOp.apply .eq .W64 (x.eval E) ((Sym.lit 0).eval E) =
        CmpOp.apply .eq .W64 ((Sym.bin .and .W64 x y).eval E) ((Sym.lit 0).eval E)
      rw [hx]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem condsOk_map [Labels] {E : Env} : ∀ {cs : List (SBool × Bool)}, CondsOk E cs → CondsOk E (cs.map normC)
  | [], _ => trivial
  | c :: _, h => ⟨(normC_eval E c).1.trans (h.1.trans (normC_eval E c).2.symm), condsOk_map h.2⟩

theorem condsOk_fixL [Labels] {E : Env} {sh : Shape} {lf : Leaf} (h : CondsOk E lf.conds) :
    CondsOk E (fixL sh lf).conds := by
  unfold fixL
  dsimp only
  split
  · apply condsOk_map
    cases hc : lf.conds with
    | nil => trivial
    | cons c cs => rw [hc] at h; exact h.2
  · exact condsOk_map h

theorem condsOk_head [Labels] {E : Env} {cs : List (SBool × Bool)} {c : SBool × Bool} (h : CondsOk E cs)
    (hh : cs.head? = some c) : c.1.eval E = c.2 := by
  cases cs with
  | nil => cases hh
  | cons c' cs =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact h.1

section
variable {sh : Shape} {bs : List Bnd} {b jc : Nat} {lf : Leaf}

theorem nicheExit_spec (h : nicheExit sh bs b lf = true) :
    lf.conds = [(nicheC sh, true), (zeroT (o0 sh), false)] ∧ (bget bs b).2.1 = 0 ∧
    writesWithin lf.S [(1, 0, 8)] = true ∧ ∃ a, lf.stop = .ret a ∧ a = .load 1 (sh.base.P + 8) 8 ∧
      lf.S.reg .rsp = some (.ptr 1 ((sh.base.P + 16 : Nat) : Int)) ∧ exitOk sh.base lf.S (bget bs b).2.2 = true := by
  unfold nicheExit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  cases hs : lf.stop with
  | ret a =>
    simp only [hs, Bool.and_eq_true, beq_iff_eq] at h4
    exact ⟨a, rfl, h4.1.1, h4.1.2, h4.2⟩
  | _ => simp only [hs, Bool.false_eq_true] at h4

theorem leafOk_cases (h : leafOk sh bs b jc lf = true) :
    nicheExit sh bs b lf = true ∨ (DropFields.leafOk sh.base bs b jc (fixL sh lf) = true ∧
      ((bget bs b).2.1 ≠ 0 ∨ lf.conds.head? = some (nicheC sh, false) ∨
        (fixL sh lf).conds.head? = some (zeroAt (o0 sh), true))) := by
  simp only [DropNiche.leafOk, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq,
    or_assoc] at h
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨h1, h2⟩

end

theorem callRet_of {sh : Shape} {bs : List Bnd} {b : Nat} {lv : List Leaf}
    (h : ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true) :
    ∀ lf ∈ lv, ∀ l i, lf.stop = .call l i → i = callRet lv := by
  intro lf hl l i hs
  rcases leafOk_cases (h lf hl) with hx | ⟨hx, -⟩
  · obtain ⟨-, -, -, a, ha, -⟩ := nicheExit_spec hx
    rw [hs] at ha
    cases ha
  · exact (DropFields.leafOk_call (lf := fixL sh lf) hx hs).2.1

theorem allOk_spec {sh : Shape} {c : List Directive} {jt : List (Nat × Nat)} {bs : List Bnd}
    (h : allOk sh c jt bs = true) :
    sh.nv ≠ 0 ∧ 0 < sh.base.vecs.length ∧
    (∀ p ∈ sh.base.vecs, p.1 + 8 ≤ sh.base.sz ∧ p.2 + 8 ≤ sh.base.sz) ∧
    (∀ p ∈ sh.base.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.base.P + 8) ∧ 0 < bs.length ∧
    (∃ lf, run c jt (bs.map (·.1)) 0 (eS sh.base) = some [lf] ∧ entryOk sh.base bs lf = true) ∧
    ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.1)) (bget bs b).1 (bS sh.base (bget bs b).2.2) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true := by
  simp only [DropNiche.allOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hv⟩, h1⟩, h2⟩, h0⟩, h3⟩, h4⟩ := h
  refine ⟨hn, hv, h1, h2, h0, ?_, fun b hb => ?_⟩
  · split at h3
    · rename_i lf hr; exact ⟨lf, hr, h3⟩
    · exact absurd h3 (by decide)
  · have h5 := h4 b (List.mem_range.mpr hb)
    split at h5
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h5 lf hl⟩
    · exact absurd h5 (by decide)

/-! ## The contract -/

section
variable [AllocModel]

/-- The precondition: `DropFields`' frame and `self`; unless `None`, `DropFields`' precondition. -/
def Pre (sh : Shape) (m : MachineData) : Prop :=
  DropFields.Pre (none0 sh.base) m ∧ (capAt sh.base m 0 ≠ sh.nv → DropFields.Pre sh.base m)

/-- The postcondition: `None`, nothing freed; else `DropFields`' postcondition. -/
def Post (sh : Shape) (m m' : MachineData) : Prop :=
  if capAt sh.base m 0 = sh.nv then DropFields.Post (none0 sh.base) m m' else DropFields.Post sh.base m m'

theorem eq_iff [Labels] {sh : DropFields.Shape} {m d : MachineData} (hpre : DropFields.Pre sh m) {B : Bnd}
    (hat : At sh m B d) {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ sh.sz) {v : BitVec 64} {bb : Bool}
    (h : (SBool.cmp .eq .W64 (.load 0 o 8) (.lit v.toNat)).eval (Env.ofMachine d (R sh m) (fun _ => 0) ret) = bb) :
    (bb = true ↔ wOf m o = v) := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  rw [load_self hpre hat ho] at h
  rw [← h, beq_iff_eq]
  show wOf m o = BitVec.ofNat 64 v.toNat ↔ _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The entry's walk**, for either shape: the first boundary. -/
theorem entry_go [Host] {sh : DropFields.Shape} {c : List Directive} {jt : List (Nat × Nat)} {k : Nat}
    {bs : List Bnd} (hp : Placed c k) {m : MachineData} (hpre : DropFields.Pre sh m)
    (hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8) {lf0 : Leaf}
    (hrun0 : run c jt (bs.map (·.1)) 0 (eS sh) = some [lf0]) (he0 : entryOk sh bs lf0 = true)
    {Q : MachineState → Prop}
    (main : (bget bs 0).2.1 = 0 → ∀ st : MachineState, st.pc = Host.addrOf (k + (bget bs 0).1) →
      At sh m (bget bs 0) st.data → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf k⟩ := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he0
  obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hst0⟩, h0⟩, hreg0⟩, hww0⟩, hsp0⟩, hr0⟩, hsa0⟩ := he0
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hwf : (Env.ofMachine m (R sh m) (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, trivial⟩ (by simp [R, hsF])
  have hm : Match (Env.ofMachine m (R sh m) (fun _ => 0) 0) (eS sh) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m)).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp hrun0 hwf ⟨(by simp only [hst0, Stop.RetOk]), trivial⟩ rfl hm
    ⟨fun st ⟨hm', _, hst⟩ => ?_, trivial⟩
  rw [hst0] at hst
  exact main h0 st hst (entry_at hpre hsv h0 hm' hwf hreg0 hww0 hsp0 hr0 fun p hp => (hsa0 p hp))

end

section
variable [AllocModel] {sh : Shape}

/-- **`None`**: the first boundary's walk returns, nothing freed. -/
theorem none_run [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hnv : sh.nv ≠ 0) (hv0 : 0 < sh.base.vecs.length)
    (hvo : ∀ p ∈ sh.base.vecs, p.1 + 8 ≤ sh.base.sz ∧ p.2 + 8 ≤ sh.base.sz)
    (hsv : ∀ p ∈ sh.base.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.base.P + 8) (hlen : 0 < bs.length)
    (hbs : ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.1)) (bget bs b).1 (bS sh.base (bget bs b).2.2) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true)
    {m : MachineData} (hpre : DropFields.Pre (none0 sh.base) m) (hn : capAt sh.base m 0 = sh.nv)
    (h0 : (bget bs 0).2.1 = 0) (st : MachineState) (hpc : st.pc = Host.addrOf (k + (bget bs 0).1))
    (hat : At (none0 sh.base) m (bget bs 0) st.data) :
    Eventually (step1 Host.exe) (DropFields.Ret (none0 sh.base) m) st := by
  have hB : (bget bs 0).2.1 ≤ (none0 sh.base).vecs.length := by rw [h0]; exact Nat.zero_le _
  have ho : o0 sh + 8 ≤ (none0 sh.base).sz := (hvo _ (vec_mem hv0)).1
  obtain ⟨lv, hrun, hlv⟩ := hbs 0 hlen
  obtain ⟨hwf, hm⟩ := env_ok hpre hB hat (Host.addrOf (k + callRet lv)).toBitVec
  refine walk_cases hp hrun hwf (fun lf hl => ?_) hpc hm fun lf hl st' ⟨hm', hcd, hst⟩ => ?_
  · cases hs : lf.stop with
    | call l i => simp only [Stop.RetOk, Env.ofMachine_ret]; rw [callRet_of hlv lf hl l i hs]
    | _ => simp only [Stop.RetOk]
  · rcases leafOk_cases (hlv lf hl) with hx | ⟨-, hor⟩
    · obtain ⟨-, -, hww, a, hs, ha, hsp, hex⟩ := nicheExit_spec hx
      rw [hs, ha] at hst
      exact .done _ (ret_exit hpre hsv hB hat hm' hww hsp hst hex (by rw [h0]; rfl))
    · rcases hor with h | h | h
      · exact absurd h0 h
      · exact absurd ((eq_iff hpre hat ho (condsOk_head hcd h)).mpr hn) Bool.false_ne_true
      · have he := condsOk_head (condsOk_fixL hcd) h
        have hz := (zero_iff hpre hat ho he).mp rfl
        exact absurd (hn.symm.trans hz) hnv

/-- **Not `None`**: `DropFields`' run, the niche's exit refuted. -/
theorem some_run [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {c : List Directive}
    {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hvo : ∀ p ∈ sh.base.vecs, p.1 + 8 ≤ sh.base.sz ∧ p.2 + 8 ≤ sh.base.sz)
    (hsv : ∀ p ∈ sh.base.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.base.P + 8) (hv0 : 0 < sh.base.vecs.length)
    (hbs : ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.1)) (bget bs b).1 (bS sh.base (bget bs b).2.2) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (callRet lv) lf = true)
    {m : MachineData} (hpre : DropFields.Pre sh.base m) (hn : capAt sh.base m 0 ≠ sh.nv) :
    ∀ n b, bs.length - b = n → b < bs.length → (bget bs b).2.1 ≤ sh.base.vecs.length → ∀ st : MachineState,
      st.pc = Host.addrOf (k + (bget bs b).1) → At sh.base m (bget bs b) st.data →
      Eventually (step1 Host.exe) (DropFields.Ret sh.base m) st := by
  have ho : o0 sh + 8 ≤ sh.base.sz := (hvo _ (vec_mem hv0)).1
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih b hn' hbl hvl st hpc hat
  obtain ⟨lv, hrun, hlv⟩ := hbs b hbl
  obtain ⟨hwf, hm⟩ := env_ok hpre hvl hat (Host.addrOf (k + callRet lv)).toBitVec
  refine walk_cases hp hrun hwf (fun lf hl => ?_) hpc hm fun lf hl st' ⟨hm', hcd0, hst⟩ => ?_
  · cases hs : lf.stop with
    | call l i => simp only [Stop.RetOk, Env.ofMachine_ret]; rw [callRet_of hlv lf hl l i hs]
    | _ => simp only [Stop.RetOk]
  · rcases leafOk_cases (hlv lf hl) with hx | ⟨hlok, -⟩
    · obtain ⟨hc, -⟩ := nicheExit_spec hx
      rw [hc] at hcd0
      exact absurd ((eq_iff hpre hat ho hcd0.1).mp rfl) hn
    have hcd := condsOk_fixL (sh := sh) hcd0
    have hww := (DropFields.leafOk_base hlok).2
    cases hs : lf.stop with
    | «at» j =>
      obtain ⟨hsp, hcase⟩ := DropFields.leafOk_at hlok hs
      rw [hs] at hst
      rcases hcase with ⟨hcd', hvlt, ht⟩ | ⟨-, ht⟩
      · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
        have hz := (cap_of hpre hvo hat hvlt hcd hcd').mp rfl
        refine ih (bs.length - i) (by omega) i rfl hil (by omega) st' (by rw [hij]; exact hst)
          (at_cut hpre hsv hvl hat hm' hww hsp hri ?_)
        rw [hiv, done_succ]; simp only [blk, hz, ↓reduceIte, List.append_nil]
      · obtain ⟨i, hbi, hil, hij, hiv, hri, -⟩ := tgtOk_spec ht
        exact ih (bs.length - i) (by omega) i rfl hil (by rw [hiv]; exact hvl) st' (by rw [hij]; exact hst)
          (at_cut hpre hsv hvl hat hm' hww hsp hri (by rw [hiv]))
    | call l i =>
      obtain ⟨hl', hi', hcd', hvlt, hsp, hdi, ht⟩ := DropFields.leafOk_call hlok hs
      obtain ⟨i', hbi, hil, hij, hiv, hri, hcs⟩ := tgtOk_spec ht
      have hc : capAt sh.base m (bget bs b).2.1 ≠ 0 := fun h =>
        absurd ((cap_of hpre hvo hat hvlt hcd hcd').mpr h) (by decide)
      rw [hs, hl', hi'] at hst
      exact at_call hfree hpre hsv hvo hvlt hat hm' hst hww hsp hdi hc hiv hri (hcs rfl) fun st2 hpc2 hat2 =>
        ih (bs.length - i') (by omega) i' rfl hil (by omega) st2 (by rw [hij, hi']; exact hpc2) hat2
    | ret a =>
      obtain ⟨ha, hsp, hex, hcase⟩ := DropFields.leafOk_ret hlok hs
      rw [hs, ha] at hst
      refine .done _ (ret_exit hpre hsv hvl hat hm' hww hsp hst hex ?_)
      rcases hcase with ⟨-, hv⟩ | ⟨hcd', hv⟩
      · unfold blocks; rw [hv]
      · have hz := (cap_of hpre hvo hat (by omega) hcd hcd').mp rfl
        unfold blocks; rw [← hv, done_succ]; simp only [blk, hz, ↓reduceIte, List.append_nil]
    | out l =>
      obtain ⟨hl', hcd', hv, hsp, hdi, hex⟩ := DropFields.leafOk_out hlok hs
      rw [hs, hl'] at hst
      have hc : capAt sh.base m (bget bs b).2.1 ≠ 0 := fun h =>
        absurd ((cap_of hpre hvo hat (by omega) hcd hcd').mpr h) (by decide)
      exact tail_exit hfree hpre hsv hvo hv hat hm' hww hsp hst hdi hc hex
    | stuck i => exact (DropFields.leafOk_stuck hlok hs).elim

/-- **The contract**: placed anywhere, a code whose walks pass the check frees nothing for `None`, else each owned
buffer. -/
theorem spec [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hok : allOk sh c jt bs = true) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) (Pre sh) (Post sh) := by
  intro m hpm
  obtain ⟨hpre0, hpre1⟩ := hpm
  obtain ⟨hnv, hv0, hvo, hsv, hlen, ⟨lf0, hrun0, he0⟩, hbs⟩ := allOk_spec hok
  by_cases hn : capAt sh.base m 0 = sh.nv
  · refine Eventually.mono (entry_go (sh := none0 sh.base) hp hpre0 hsv hrun0 he0 fun h0 st hpc hat =>
      none_run hp hnv hv0 hvo hsv hlen hbs hpre0 hn h0 st hpc hat) fun st h => ?_
    simp only [Post, hn, ↓reduceIte]
    exact h
  · have hpre := hpre1 hn
    refine Eventually.mono (entry_go hp hpre hsv hrun0 he0 fun h0 st hpc hat =>
      some_run hfree hp hvo hsv hv0 hbs hpre hn _ 0 rfl hlen (by omega) st hpc hat) fun st h => ?_
    simp only [Post, hn, ↓reduceIte]
    exact h

end

end

end X86.Pilot.DropNiche
