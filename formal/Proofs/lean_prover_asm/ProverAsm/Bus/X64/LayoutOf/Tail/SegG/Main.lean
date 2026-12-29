module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.Cuts
public import ProverAsm.Bus.X64.LayoutOf.Tail.SegF.Main
import ProverAsm.Bus.X64.LayoutOf.Tail.SegH.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.ChkA
import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.ChkB
import ProverAsm.Bus.X64.LayoutOf.Tail.SegG.ChkC
import ProverAsm.Bus.X64.LayoutOf.Tail.Env
import ProverAsm.Bus.X64.LayoutOf.Tail.SegJ
import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
import ProverAsm.Heavy

/-!
# `layout_of`, directives 1047 to 1234: the offsets, the sum and the pairs

- `StackTo`: what the segment needs of `stack_offsets`;
- `sum_eval`: the sum that the code computes;
- `segG`: the pairs of the columns and their offsets, in order.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.Pairs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Model.Layout
open ProverAsm.Bus.X64.LayoutOf.Body (Al8 Blk Eff blks SpecTo leafWord inRegions_one inRegions_nil
  inRegions_append inRegions_perm live_apart)
open ProverAsm.Bus.X64.LayoutOf.Fn ProverAsm.Bus.X64.LayoutOf.Tail
open ProverAsm.Bus.X64.LayoutOf.Tail.Tree (ky ky_kv ky_lt shut gOf_shut setGs usize_agr Stays)
open ProverAsm.Bus.X64.LayoutOf.Tail.Filter
open ProverAsm.Bus.X64.LayoutOf.StackOffsets
open ProverAsm.Bus.X64 (usizeAt_of_bytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the segment needs of `stack_offsets`**, on a list that is not empty: it writes only the result at RDI, and
the offsets' buffer is the one new block. -/
def StackTo [Host] (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sizes, SpecTo Stp (Kraken.label! stackOffsetsLabel)
    (fun m ↦ StackOffsetsPre rt S σ sizes m ∧ 0 < sizes.length)
    fun m m' ↦ ∃ σ2 p, Eff rt S σ σ2 (InRange (reg m .rdi) 32) [] [(p, 8 * sizes.length)] m m' ∧
      VecUsizesAt m'.dmem (reg m .rdi) p (stackOffsetsRs sizes).1 ∧ UsizeAt m'.dmem (reg m .rdi) sizes.length ∧
      UsizeAt m'.dmem (off (reg m .rdi) 24) (stackOffsetsRs sizes).2

/-- The offsets. -/
def ofOf (kap : List Nat) : List Nat := (stackOffsetsRs (szOf kap)).1

/-- The values of the ghosts 400 on, the sizes, and 700 on, the offsets. -/
def ghV (kap : List Nat) (j : Nat) : BitVec 64 :=
  if j < 700 then BitVec.ofNat 64 ((szOf kap).getD (j - 400) 0) else BitVec.ofNat 64 ((ofOf kap).getD (j - 700) 0)

/-- The columns and the offsets. -/
def IdOf (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Arr8 d (g 97) (stackedBlocksRs 210) ∧ Arr8 d (g 99) (ofOf kap)

/-- The pairs at ghost 93. -/
def PrP (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop := ∀ i < 108,
  UsizeAt d (off (g 93) (16 * i)) (kvOf kap i).1 ∧ UsizeAt d (off (g 93) (16 * i + 8)) (kvOf kap i).2

end

public section

/-! ## The values -/

section
variable {kap : List Nat}

theorem szOf_length : (szOf kap).length = 108 := by
  unfold szOf
  rw [List.length_map]
  decide +kernel

theorem ofOf_length : (ofOf kap).length = 108 := by
  have key : ∀ (o : List Nat) (acc : List Nat × Nat), (o.foldl (fun (acc : List Nat × Nat) i ↦
      (acc.1.set i acc.2, acc.2 + 2 ^ (szOf kap).getD i 0)) acc).1.length = acc.1.length := by
    intro o
    induction o with
    | nil => exact fun _ ↦ rfl
    | cons i o ih => exact fun acc ↦ (ih _).trans (List.length_set ..)
  exact (key _ _).trans (List.length_replicate.trans szOf_length)

theorem szOf_le (hk : KapOk kap) : ∀ x ∈ szOf kap, x ≤ 36 := fun x hx ↦ by
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
  by_cases h : c < kap.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hk.2 _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    exact Nat.zero_le _

theorem sum_le {l : List Nat} (h : ∀ x ∈ l, x ≤ 36) : (l.map (2 ^ ·)).sum ≤ 2 ^ 36 * l.length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ih fun x hx ↦ h x (.tail _ hx)
    have h2 : 2 ^ a ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) (h a (.head _))
    omega

end

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem dw_or (x : BitVec 64) : ((x.setWidth 32).setWidth 64) ||| ((x >>> 32) <<< 32) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem dwS_eval (x : Sym) : (dwS x).eval env = x.eval env := by
  have h32 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  unfold dwS
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, h32]
  exact dw_or _

theorem shS_eval {j : Nat} (h : (env.vars j).toNat < 64) :
    (shS j).eval env = BitVec.ofNat 64 (2 ^ (env.vars j).toNat) := by
  have h1 : (BitVec.ofNat 64 63 &&& env.vars j) = env.vars j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, Nat.and_comm, show (BitVec.ofNat 64 63).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt h
  have h2 : shiftCount .W64 (env.vars j) = (env.vars j).toNat := by
    show ((env.vars j).setWidth 8).toNat &&& (2 ^ 6 - 1) = _
    rw [BitVec.toNat_setWidth, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have h3 : (env.vars j).ult (BitVec.ofNat 64 64) = true := by
    rw [BitVec.ult, decide_eq_true_eq]
    exact h
  unfold shS
  simp only [Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, h1, h2, h3, ite_true]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl,
    Nat.one_mul]

/-- **The sum of powers of two.** -/
theorem sum_eval (s : Sym) : ∀ {l : List Nat}, ghs s = some l → (∀ j ∈ l, (env.vars j).toNat < 64) →
    s.eval env = BitVec.ofNat 64 ((l.map fun j ↦ 2 ^ (env.vars j).toNat).sum) := by
  fun_induction ghs s with
  | case1 =>
    intro l h _
    cases h
    rfl
  | case2 a b l1 l2 h1 h2 ih1 ih2 =>
    intro l h hl
    cases h
    show ext .W64 (low .W64 (a.eval env) + low .W64 (b.eval env)) = _
    rw [low_W64, low_W64, ext_W64, ih1 h2 fun j hj ↦ hl j (List.mem_append_left _ hj),
      ih2 h1 fun j hj ↦ hl j (List.mem_append_right _ hj), List.map_append, List.sum_append, BitVec.ofNat_add]
  | case3 => exact fun h ↦ nomatch h
  | case4 w o v a b e ih =>
    intro l h hl
    rw [e, dwS_eval]
    exact ih h hl
  | case5 => exact fun h ↦ nomatch h
  | case6 c o w a o' w' b j d e =>
    intro l h hl
    cases h
    rw [e, shS_eval (hl j (.head _))]
    simp
  | case7 => exact fun h ↦ nomatch h
  | case8 => exact fun h ↦ nomatch h

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb n : Nat} {σ σ0 : RtState}
  {m m0 : MachineData} {R L bl gv ob op : List Blk} {Q Q' : DataMem → Prop} {A B : Cut2} {g : Nat → BitVec 64}
  {st : MachineState} {kap : List Nat} {P : (Nat → BitVec 64) → DataMem → Prop} {z : Pm} {ns : List Nat}

/-! ## General steps -/

theorem gOf_head {j : Nat} {s : Sym} {l : List (Nat × Sym)} {env : Env} : gOf ((j, s) :: l) env j = s.eval env := by
  unfold gOf sv
  rw [List.lookup_cons, beq_self_eq_true]
  rfl

/-- The objects of a call, as the regions of a contract. -/
theorem regions_of (h : CallOk rt S σ ob gv m) : Regions σ m S ob := by
  obtain ⟨s1, s2, -⟩ := h.pre.1
  refine ⟨fun b hb ↦ ?_, h.apart⟩
  obtain ⟨h1, h2, h3⟩ := h.rgs b hb
  refine ⟨⟨h2, apart_of_disjoint h2 ?_ h1 (Nat.succ_pos _) fun q hq ↦ (h3 q hq).2.2.1⟩,
    fun i hi ↦ (h3 _ (inRange_base hi)).2.1, fun l hl i hi hx ↦ (h3 _ hx).2.2.2 l hl i hi rfl⟩
  unfold NoWrap
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le s1]
  omega

/-- A fact on the blocks `R` stays when parts of the other blocks `l` open. -/
theorem stays_open {l op' : List Blk} (H : HeldO z (l ++ R) op Q' σ m) (hQ : Stays R Q) (h : Q m.dmem)
    (hs : ∀ a, InRegions op' a → InRegions l a) {d : DataMem}
    (hd : ∀ a, InRegions (l ++ R) a → ¬ InRegions op' a → d.get? a = m.dmem.get? a) : Q d :=
  hQ _ _ (fun a ha ↦ hd a (inRegions_append.mpr (.inr ha)) fun h' ↦
    live_apart (l := l) (l' := R) H.apart H.live (hs a h') ha) h

/-- **A call by contract** that writes nothing of the caller's: the blocks `gv` go, the blocks `R` stay. -/
theorem cto_step {jt : List (Nat × Nat)} {l : Label} {args : List (Reg64 × Sym)} {dead : List (SBool × Bool)}
    {obs : MachineData → List Blk} {Pre : RtState → MachineData → Prop} (hp : Placed code k) (O : z.Ok)
    (hz : z.F = 912) (hS : Sc + 912 ≤ z.S) (hck : calCk jt nb ns A B l args [] [] [] dead = true)
    (hb : blks nb A g = []) (hd : ∀ c ∈ dead, c.1.eval (A.envAt k g st.data) ≠ c.2)
    (hspec : CTo Stp z.rt Sc l obs (fun _ ↦ []) gv Pre fun _ came _ ↦ came = [])
    (hob : ∀ m, (∀ q ∈ args, reg m q.1 = q.2.eval (A.envAt k g st.data)) → ∀ b ∈ obs m, b ∈ R)
    (hap : ∀ m, (obs m).length ≤ 1) (hPre : ∀ σ m, (∀ q ∈ args, reg m q.1 = q.2.eval (A.envAt k g st.data)) →
      Q m.dmem → Pre σ m) (hQ : Stays R Q') (hsub : ∀ d, Q d → Q' d)
    (hA : AtO z k nb [1] A (fun _ ↦ gv ++ R) (fun _ ↦ Q) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ AtO z k nb [1] B (fun _ ↦ R) (fun _ ↦ Q') g st1 ∨ Stp st1) st := by
  refine call_to hp hck hA hd fun Sy st1 hm hpc ok ck hrg ↦ ?_
  refine (AtO.callH (P' := fun came g' d ↦ came = [] ∧ g' = g ∧ Q' d) O hA hm hpc hspec ok (by rw [hz]; exact ck)
    (by rw [hz]; exact hS) .rfl (fun a h ↦ by rw [hb] at h; exact (inRegions_nil h).elim) (fun σ H hsp b hb' ↦ ?_) ?_
    (fun a ha ↦ (inRegions_nil ha).elim) (fun a ⟨_, h, _⟩ ↦ nomatch h)
    (fun σ H _ ↦ hPre σ _ hrg (H.box _ fun _ _ _ ↦ rfl)) fun σ came d2 H hq hs _ d' hd' ↦ ?_).mono
      fun st2 h ↦ h.imp_left fun ⟨came, g', hB⟩ ↦ ?_
  · have hbR := hob _ hrg b hb'
    obtain ⟨-, a1, -, -, a2, -⟩ := H.apart.2.2 _ (H.block (List.mem_append_right _ hbR))
    refine ⟨a2, a1, fun a ha ↦ ⟨.inr ⟨b, hbR, ha⟩, fun h ↦ ?_⟩⟩
    exact (O.stack_byte (O.callee_stack hsp (by rw [hz]; exact hS) h)).2.1
      (H.block_byte ⟨b, List.mem_append_right _ hbR, ha⟩).2.2.2
  · match h : obs st1.data with
    | [] => exact .nil
    | [b] => exact List.pairwise_singleton _ _
    | a :: b :: l =>
      have := hap st1.data
      rw [h, List.length_cons, List.length_cons] at this
      omega
  · have hq : came = [] := hq
    subst hq
    refine ⟨rfl, rfl, hQ _ _ (fun a ha ↦ ?_) (hsub _ (H.box _ fun _ _ _ ↦ rfl))⟩
    exact (hd' a ha (by rw [hb]; exact inRegions_nil)).trans (hs a ha)
  · obtain ⟨hw, σ1, H⟩ := hB.p
    obtain ⟨rfl, rfl, -⟩ := H.box _ fun _ _ _ ↦ rfl
    exact weak hB fun _ h ↦ h.2.2

/-! ## The offsets -/

/-- After `stack_offsets`: its blocks and its facts. -/
def Lo (bl : List Blk) (g : Nat → BitVec 64) : List Blk :=
  (g 92, 864) :: (g 99, 864) :: (g 97, 8 * (g 98).toNat) :: kapB g :: bl

def Qo (P : (Nat → BitVec 64) → DataMem → Prop) (kap : List Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  P g d ∧ KapP kap g d ∧ IdOf kap g d ∧ Arr8 d (g 92) (szOf kap)

/-- **The call of `stack_offsets`.** -/
theorem offs_step (e : TailEnv Stp rt S Sc σ0 m0 k) (hstk : StackTo Stp rt Sc) (hk : KapOk kap) (hP : Keeps 42 bl P)
    (hA : AtO (lz rt S σ0 m0) k 8 [1] c1047 (fun _ ↦ B1047 bl g) (fun _ ↦ P1047 P kap g) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', (g' 94).toNat = (stackOffsetsRs (szOf kap)).2 ∧ 108 ≤ (g' 98).toNat ∧
      AtO (lz rt S σ0 m0) k 8 [1] o1 (fun _ ↦ Lo bl g') (fun _ ↦ Qo P kap g') g' st1) ∨ Stp st1) st := by
  have hlen := szOf_length (kap := kap)
  have hle := szOf_le hk
  refine call_to e.hp ckA hA (fun _ h ↦ nomatch h) fun Sy st1 hm hpc ok ck hrg ↦ ?_
  have hrs : rsOk 912 8 c1047 = true := by
    simp only [callCk, Bool.and_eq_true] at ck
    exact ck.1.1.1.1.1.1
  have hb0 := hA.b0 (z := lz rt S σ0 m0) hrs
  have hrdi : reg st1.data .rdi = off (lz rt S σ0 m0).base 24 := by
    rw [hrg (.rdi, .ptr 0 24) (.head _)]
    show (c1047.envAt k g st.data).base 0 + BitVec.ofInt 64 24 = _
    rw [hb0]
    rfl
  have hrsi : reg st1.data .rsi = g 92 := hrg (.rsi, .var 92) (.tail _ (.head _))
  have hrdx : (reg st1.data .rdx).toNat = 108 := by
    rw [hrg (.rdx, .lit 108) (.tail _ (.tail _ (.head _)))]
    rfl
  have hlim : ∀ a, InLim (c1047.envAt k g st.data) [(0, 24, 56)] a ↔ InRange (off (lz rt S σ0 m0).base 24) 32 a :=
    fun a ↦ slot_lim e.ok hA hrs (o := 24) (n := 32) (by show 24 + 32 ≤ 912; decide) (by decide)
  have hmine : ∀ a, InRange (off (lz rt S σ0 m0).base 24) 32 a → (lz rt S σ0 m0).Mine a := fun a h ↦
    slot_mine e.ok (o := 24) (n := 32) (by show 24 + 32 ≤ 912; decide) (by decide) h
  refine Eventually.bind (p := fun st2 ↦ (∃ g', AtO (lz rt S σ0 m0) k 8 [1] o0 (Lo bl) (fun g' d ↦
    g' 101 = BitVec.ofNat 64 108 ∧ g' 102 = BitVec.ofNat 64 108 ∧ (g' 94).toNat = (stackOffsetsRs (szOf kap)).2 ∧
      108 ≤ (g' 98).toNat ∧ Qo P kap g' d) g' st2) ∨ Stp st2) ?_ fun st2 h ↦ h.elim (fun ⟨g1, hB⟩ ↦ ?_) fun h ↦
        .done _ (.inr h)
  · refine AtO.call e.ok hA hm hpc (fun σ ↦ hstk σ (szOf kap)) ok ck e.hS (rest := B1047 bl g)
      (fun a h ↦ (inRegions_nil h).elim) (fun σ H hrt hsp ↦ ?_) fun σ d2 H hsp hq ↦ ?_
    · -- the premise
      obtain ⟨-, -, -, -, -, p6, -⟩ := H.box _ fun _ _ _ ↦ rfl
      have m92 : (g 92, 864) ∈ B1047 bl g := .tail _ (.head _)
      obtain ⟨-, a1, -, -, a2, -⟩ := H.apart.2.2 _ (H.block m92)
      have hoff : ∀ a, InRange (g 92) 864 a → ¬ InRange (off (lz rt S σ0 m0).base 24) 32 a := fun a h h' ↦
        H.mine_off e.ok ⟨_, m92, h⟩ (hmine a h')
      have hap0 : Apart (off (lz rt S σ0 m0).base 24) 32 (g 92) 864 :=
        apart_of_disjoint (e.ob hsp (o := 24) (n := 32) (rest := []) (by decide) (by decide) (by decide) rfl).2.1 a1
          (by decide) (by decide) fun a h h' ↦ hoff a h' h
      have hc : CallOk rt Sc σ [(reg st1.data .rdi, 32), (reg st1.data .rsi, 864)] [] st1.data := by
        refine H.callOk e.ok hsp e.hS (rest := B1047 bl g) .rfl (fun b hb ↦ ?_) ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact e.ob hsp (o := 24) (n := 32) (by decide) (by decide) (by decide) hrdi
          · rw [hrsi]
            refine ⟨a2, a1, fun a ha ↦ ⟨.inr ⟨_, m92, ha⟩, fun h ↦ ?_⟩⟩
            exact (e.ok.stack_byte (e.ok.callee_stack hsp e.hS h)).2.1 (H.block_byte ⟨_, m92, ha⟩).2.2.2
        · refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩
          obtain rfl := List.mem_singleton.mp hb
          rw [hrdi, hrsi]
          exact hap0
      refine ⟨⟨hrt, fun i hi ↦ ((hc.rgs _ (.head _)).2.2 _ (inRange_base hi)).1, ⟨?_, fun i hi ↦ ?_⟩, ?_, ?_, ?_,
        ?_, ?_, ?_, H.df⟩, by rw [hlen]; decide⟩
      · rw [hlen, hrsi]
        exact a1
      · rw [hrsi]
        exact p6 i hi
      · rw [hlen]
        exact hrdx
      · exact fun s hs ↦ Nat.lt_of_le_of_lt (hle s hs) (by decide)
      · have := sum_le hle
        rw [hlen] at this
        exact Nat.lt_of_le_of_lt this (by decide)
      · rw [hlen]
        decide
      · rw [hlen]
        exact regions_of hc
      · rw [hlen]
        refine ImageRead.poolsAt (H.image e.ok e.img hsp e.hS (fun a h ↦ ?_) (fun a h ↦ (inRegions_nil h).elim)
          fun a h ↦ ?_) hrt.1 hrt.2.2.2.2.1 fun b hb ↦ ⟨(hc.rgs b hb).2.1, (hc.rgs b hb).1⟩
        · obtain ⟨b, hb, h⟩ := h
          obtain rfl := List.mem_singleton.mp hb
          exact ⟨_, .head _, h⟩
        · obtain ⟨b, hb, h⟩ := h
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · rw [hrdi] at h
            exact .inl (hmine a h)
          · rw [hrsi] at h
            exact .inr ⟨_, m92, h⟩
    · -- the result
      obtain ⟨σ2, p, E, ⟨⟨cap, -, hv2, hv4, -⟩, -, hv3⟩, hc1, hc2⟩ := hq
      rw [hrdi] at E hv2 hv4 hc1 hc2
      rw [hlen] at E hc1
      set g' := gC [] [] reO (c1047.envAt k g st.data) d2 with hg'
      have hgo : ∀ j, j ≠ 94 → j ≠ 99 → j ≠ 101 → j ≠ 102 → g' j = g j := fun j h1 h2 h3 h4 ↦ by
        have : reO.find? (fun q ↦ q.2.2 == j) = none := by
          rw [List.find?_eq_none]
          intro q hq
          simp only [reO, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp only [beq_iff_eq] <;> omega
        rw [hg']
        unfold Cfg.gC
        rw [List.find?_nil]
        simp only [this]
        rfl
      have h101 : g' 101 = BitVec.ofNat 64 108 := by
        show word d2.dmem ((c1047.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
        rw [hb0]
        exact ProverAsm.Bus.X64.word_of_usizeAt hc1
      have h99 : g' 99 = p := by
        show word d2.dmem ((c1047.envAt k g st.data).base 0 + BitVec.ofNat 64 32) = _
        rw [hb0]
        rw [ProverAsm.Bus.X64.LayoutOf.Body.off_off] at hv2
        rw [ProverAsm.Bus.X64.word_of_usizeAt hv2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have h102 : g' 102 = BitVec.ofNat 64 108 := by
        show word d2.dmem ((c1047.envAt k g st.data).base 0 + BitVec.ofNat 64 40) = _
        rw [hb0]
        rw [ProverAsm.Bus.X64.LayoutOf.Body.off_off,
          show (stackOffsetsRs (szOf kap)).1.length = 108 from ofOf_length] at hv4
        exact ProverAsm.Bus.X64.word_of_usizeAt hv4
      have h94 : (g' 94).toNat = (stackOffsetsRs (szOf kap)).2 := by
        show (word d2.dmem ((c1047.envAt k g st.data).base 0 + BitVec.ofNat 64 48)).toNat = _
        rw [hb0]
        rw [ProverAsm.Bus.X64.LayoutOf.Body.off_off] at hc2
        rw [ProverAsm.Bus.X64.word_of_usizeAt hc2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc2.1]
      have hL : Lo bl g' = (g 92, 864) :: (p, 864) :: (g 97, 8 * (g 98).toNat) :: kapB g :: bl := by
        unfold Lo kapB
        rw [h99, hgo 92, hgo 97, hgo 98, hgo 90, hgo 91] <;> decide
      obtain ⟨p1, p2, p3, -, p5, p6, -⟩ := H.box _ fun _ _ _ ↦ rfl
      refine ⟨σ2, [], [(p, 864)], ⟨E.frame.mono (fun a h ↦ h.imp_right (hlim a).mpr) fun _ h ↦ h, E.saved, E.df, E.hole,
        E.live, E.new⟩, .rfl, ?_, fun hs d' hd' ↦ ⟨h101, h102, h94, by rw [hgo 98] <;> first | exact p5 | decide, ?_⟩⟩
      · rw [hL]
        exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
      rw [hL] at hd'
      have hag : Agr (B1047 bl g) st1.data.dmem d' := fun a ha ↦ by
        refine (hd' a ?_ inRegions_nil).trans (hs a ha fun h ↦ H.mine_off e.ok ha (hmine a ((hlim a).mp h)))
        obtain ⟨b, hb, h⟩ := ha
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨_, .tail _ (.tail _ (.head _)), h⟩
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨_, .head _, h⟩
        · exact ⟨b, .tail _ (.tail _ (.tail _ hb)), h⟩
      have hap : Agr [(p, 864)] d2.dmem d' := fun a ⟨b, hb, h⟩ ↦ by
        obtain rfl := List.mem_singleton.mp hb
        exact hd' a ⟨_, .tail _ (.head _), h⟩ inRegions_nil
      refine ⟨hP g g' _ _ (fun j h1 h2 ↦ hgo j (by omega) (by omega) (by omega) (by omega)) (hag.sub fun b hb ↦
        .tail _ (.tail _ (.tail _ hb))) p1, ?_, ⟨?_, ?_⟩, ?_⟩
      · unfold KapP
        rw [hgo 90 (by decide) (by decide) (by decide) (by decide),
          hgo 91 (by decide) (by decide) (by decide) (by decide)]
        exact kapP_agr p2 hk.1 (.tail _ (.tail _ (.head _))) hag
      · rw [hgo 97 (by decide) (by decide) (by decide) (by decide)]
        exact arr8_agr p3 (.head _) (by
          rw [show (stackedBlocksRs 210).length = 108 by decide +kernel]
          omega) hag
      · rw [h99]
        exact arr8_agr hv3 (.head _) (by rw [ofOf_length]) hap
      · rw [hgo 92 (by decide) (by decide) (by decide) (by decide)]
        exact arr8_agr p6 (.tail _ (.head _)) (by rw [hlen]) hag
  · obtain ⟨-, σ1, H1⟩ := hB.p
    obtain ⟨h101, h102, h94, h98, -⟩ := H1.box _ fun _ _ _ ↦ rfl
    refine .done _ (.inl ⟨g1, h94, h98, weak (A := o1) (P := fun d ↦ _) (AtO.reword hB.cst o1.words fun w hw ↦ ?_)
      fun _ h ↦ h.2.2.2.2⟩)
    have h := List.all_eq_true.mp ckO1 w hw
    rw [Bool.or_eq_true, decide_eq_true_eq] at h
    refine h.imp List.contains_iff_mem.mp fun h ↦ ?_
    have key : ∀ (o j : Nat), sp o (.var j) ∈ o0.words → g1 j = BitVec.ofNat 64 108 →
        UsizeAt st2.data.dmem (off ((o0.envAt k g1 st2.data).base 0) (o + 8)) (BitVec.ofNat 64 108).toNat :=
      fun o j hm hj ↦ usizeAt_of_bytes fun x hx ↦ by
        have := hB.m.known (sp o (.var j)) hm x hx
        rw [show (sp o (.var j)).v.eval (o0.envAt k g1 st2.data) = _ from hj] at this
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this
    rcases h with rfl | rfl
    · exact ⟨rfl, key 16 101 (List.contains_iff_mem.mp ckK1) h101⟩
    · exact ⟨rfl, key 32 102 (List.contains_iff_mem.mp ckK2) h102⟩

/-! ## The segment -/

/-- **1047 to 1234.** -/
theorem segG (e : TailEnv Stp rt S Sc σ0 m0 k) (hstk : StackTo Stp rt Sc) (hmal : MallocSpec rt Sc)
    (hfree : FreeSpec rt Sc) (hsort : SortedTo Stp rt Sc) : SegG Stp rt S σ0 m0 k := by
  intro kap bl P hk hP g st hA
  have hlen := szOf_length (kap := kap)
  have hleo := ofOf_length (kap := kap)
  have hle := szOf_le hk
  have hidl : (stackedBlocksRs 210).length = 108 := by decide +kernel
  have A : AtO (lz rt S σ0 m0) k 8 [1] c1047 (fun _ ↦ B1047 bl g) (fun _ ↦ P1047 P kap g) g st := by
    obtain ⟨hw, σ1, H1⟩ := hA.p
    exact ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hw, σ1, H1⟩
  refine Eventually.bind (offs_step e hstk hk hP A) fun st1 h ↦ h.elim (fun ⟨g1, h94, h98, h1⟩ ↦ ?_) fun h ↦
    .done _ (.inr h)
  -- the constants, and the values of the sizes and the offsets
  obtain ⟨g2, hg2, hg2', h2⟩ := e.toCs (cs := cs) (ret := 1172) (regs := rgA) (ws := wsB) h1 rfl (consts_fixed ckC)
    (by decide) rb0
  have h3 : AtO (lz rt S σ0 m0) k 10 [1] s1 (fun _ ↦ Lo bl g1) (fun _ ↦ Qo P kap g1) g2 st1 := consts e ckCw h2
  obtain ⟨g3, h4, hv, hv'⟩ := setGs (f := ghV kap) h3 (by decide +kernel)
    ((List.range 108).map (400 + ·) ++ (List.range 108).map (700 + ·)) fun j hj ↦ by
      have hrs : s1.rs.all (fun p : Nat × Nat ↦ decide (p.1 < 400)) = true := by decide +kernel
      rcases List.mem_append.mp hj with hj | hj <;> obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj <;>
        have h := List.all_eq_true.mp ckG c hc <;> rw [Bool.and_eq_true] at h <;>
        refine ⟨by omega, fun p hp h' ↦ ?_, ?_⟩
      · have := of_decide_eq_true (List.all_eq_true.mp hrs p hp)
        omega
      · exact h.1
      · have := of_decide_eq_true (List.all_eq_true.mp hrs p hp)
        omega
      · exact h.2
  have hge : ∀ j, 40 ≤ j → j < 400 → g3 j = g1 j := fun j h1 h2 ↦ by
    rw [hv' j fun h ↦ by
      rcases List.mem_append.mp h with h | h <;> obtain ⟨c, -, rfl⟩ := List.mem_map.mp h <;> omega]
    by_cases h : j < 90
    · exact hg2 j h1 h
    · exact hg2' j (by omega)
  obtain ⟨-, σ4, H4⟩ := h4.p
  obtain ⟨u1, u2, ⟨u3, u4⟩, u5⟩ := H4.box _ fun _ _ _ ↦ rfl
  have hsz : ∀ i < 108, (g3 (400 + i)).toNat = (szOf kap).getD i 0 := fun i hi ↦ by
    rw [hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
    unfold ghV
    rw [ite_eq_left (by omega), Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Nat.lt_of_le_of_lt (hle _ (List.getElem_mem _)) (by decide)
  have hof : ∀ i < 108, (g3 (700 + i)).toNat = (ofOf kap).getD i 0 := fun i hi ↦ by
    rw [hv _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
    unfold ghV
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt ?_
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (u4 i (by omega)).1
  -- the sizes open
  have hR : Stays (kapB g1 :: bl) fun d ↦ P g1 d ∧ KapP kap g1 d := fun d d' hd h ↦
    ⟨hP g1 g1 d d' (fun _ _ _ ↦ rfl) (hd.sub fun _ hb ↦ .tail _ hb) h.1, kapP_agr h.2 hk.1 (.head _) hd⟩
  have hR2 : Stays ((g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) :: kapB g1 :: bl)
      fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ IdOf kap g1 d := fun d d' hd h ↦
    ⟨hR _ _ (hd.sub fun _ hb ↦ .tail _ (.tail _ hb)) h.1,
      arr8_agr h.2.1 (.tail _ (.head _)) (by rw [hidl]; omega) hd, arr8_agr h.2.2 (.head _) (by rw [hleo]) hd⟩
  obtain ⟨ok, ck⟩ := bAnd ckO
  have h5 : AtO (lz rt S σ0 m0) k 10 [1] s2 (fun _ ↦ Lo bl g1)
      (fun _ d ↦ (P g1 d ∧ KapP kap g1 d) ∧ IdOf kap g1 d) g3 st1 := by
    refine AtO.edge (B := s2) (σs := []) (bl' := fun _ ↦ Lo bl g1)
      (P' := fun _ d ↦ (P g1 d ∧ KapP kap g1 d) ∧ IdOf kap g1 d) e.ok h4 h4.m h4.pc (edgeOk2_of_edgeOkF ok) ck
      fun σ H ↦ ?_
    show HeldO _ _ [(g3 92, 864)] _ σ _
    rw [hge 92 (by decide) (by decide)]
    obtain ⟨-, a1, -, -, a2, -⟩ := H.apart.2.2 _ (H.block (.head _))
    refine H.move .rfl ⟨fun b hb ↦ ?_, List.pairwise_singleton _ _⟩ fun d hd ↦ ?_
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨a2, a1, fun a ha ↦ ⟨_, .head _, ha⟩⟩
    · exact stays_open (l := [(g1 92, 864)]) H hR2 ⟨⟨u1, u2⟩, u3, u4⟩ (fun _ h ↦ h) hd
  have r10 : ∀ d, (s2.envAt k g3 d).base 10 = g1 92 := fun d ↦
    (Env.base_eq (env := s2.envAt k g3 d) (n := 864) rfl).trans (hge 92 (by decide) (by decide))
  have h6 : AtO (lz rt S σ0 m0) k 10 [1] s3 (fun _ ↦ Lo bl g1)
      (fun _ d ↦ (P g1 d ∧ KapP kap g1 d) ∧ IdOf kap g1 d) g3 st1 :=
    AtO.learn h5 (sp 120 (.ptr 10 0) :: siW) fun w hw ↦ by
      rcases List.mem_cons.mp hw with rfl | hw
      · refine ⟨rfl, ?_⟩
        show UsizeAt _ (off ((s2.envAt k g3 st1.data).base 0) 128) ((s2.envAt k g3 st1.data).base 10 +
          BitVec.ofInt 64 0).toNat
        rw [r10, show g1 92 + BitVec.ofInt 64 0 = g1 92 from BitVec.add_zero _, ← hge 92 (by decide) (by decide)]
        refine usizeAt_of_bytes fun x hx ↦ ?_
        have := h4.m.known (sp 120 (.var 92)) (List.contains_iff_mem.mp ckK) x hx
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
        have hi := List.mem_range.mp hi
        refine ⟨rfl, ?_⟩
        show UsizeAt _ (off ((s2.envAt k g3 st1.data).base 10) (8 * i)) (g3 (400 + i)).toNat
        rw [r10, hsz i hi, List.getD_eq_getElem _ _ (by omega)]
        exact u5 i (by omega)
  -- the sum
  have hgs : ∀ j, j ≠ 95 → gOf sgS (s3.envAt k g3 st1.data) j = g3 j := fun j hj ↦ by
    have he : gOf (shut [(92, 10)]) (s3.envAt k g3 st1.data) = g3 := gOf_shut ckZs
    refine Eq.trans ?_ (congrFun he j)
    unfold gOf sv sgS
    rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hj]
  have h95 : (gOf sgS (s3.envAt k g3 st1.data) 95).toNat = ((szOf kap).map (2 ^ ·)).sum := by
    have hc := ckSm
    unfold sumCk at hc
    split at hc
    swap
    · cases hc
    rename_i l hl
    have hl2 := of_decide_eq_true hc
    unfold sgS
    rw [gOf_head]
    have hvar : ∀ j ∈ l, ((s3.envAt k g3 st1.data).vars j).toNat < 64 := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hl2.mem_iff.mp hj)
      have hi := List.mem_range.mp hi
      show (g3 (400 + i)).toNat < 64
      rw [hsz i hi, List.getD_eq_getElem _ _ (by omega)]
      exact Nat.lt_of_le_of_lt (hle _ (List.getElem_mem _)) (by decide)
    rw [sum_eval sumE hl hvar, (hl2.map _).sum_eq, List.map_map]
    have he : (List.range 108).map ((fun j ↦ 2 ^ ((s3.envAt k g3 st1.data).vars j).toNat) ∘ (400 + ·)) =
        (szOf kap).map (2 ^ ·) := by
      refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hlen]) fun i h1 h2 ↦ ?_
      rw [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      show 2 ^ (g3 (400 + i)).toNat = _
      rw [hsz i h1, List.getD_eq_getElem _ _ (by omega)]
    rw [he, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (sum_le hle) ?_)
    rw [hlen]
    decide
  refine Eventually.bind (one_step (B := s4) (L' := (g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) :: (g1 92, 864) ::
    kapB g1 :: bl) (Q' := fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ IdOf kap g1 d) e.hp e.ok rfl ckS h6
      fun Sy st2 _ _ σ H ↦ ?_) fun st2 h7 ↦ ?_
  · refine H.move (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _)) opIn_nil fun d hd ↦ ?_
    refine H.box d fun a ⟨b, hb, h⟩ _ ↦ hd a ?_ inRegions_nil
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, .tail _ (.tail _ (.head _)), h⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, .head _, h⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, .tail _ (.head _), h⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ hb)), h⟩
  set g4 := gOf sgS (s3.envAt k g3 st1.data) with hg4
  -- the block of the pairs
  refine Eventually.bind (mal_step (B := p0) (C := p1) (j := 93) (sz := 1728) e.hp e.ok rfl e.hS e.stop hmal ckM ckN
    (by decide) (by decide) (fun g ↦ rfl) h7) fun st3 h ↦
      h.elim (fun ⟨g5, hg5, _, hal, h8⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have hg : ∀ j, 40 ≤ j → j < 400 → j ≠ 93 → j ≠ 95 → g5 j = g1 j := fun j h1 h2 h3 h4 ↦ by
    rw [hg5 j h3, hgs j h4, hge j h1 h2]
  have hof5 : ∀ i < 108, (g5 (700 + i)).toNat = (ofOf kap).getD i 0 := fun i hi ↦ by
    rw [hg5 _ (by omega), hgs _ (by omega), hof i hi]
  obtain ⟨-, σ8, H8⟩ := h8.p
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := H8.box _ fun _ _ _ ↦ rfl
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  obtain ⟨ok, ck⟩ := bAnd ckP
  have h9 : AtO (lz rt S σ0 m0) k 10 [1] p2 (fun _ ↦ (g5 93, 1728) :: (g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) ::
      (g1 92, 864) :: kapB g1 :: bl) (fun _ d ↦ P g1 d ∧ KapP kap g1 d) g5 st3 := by
    refine AtO.edge (B := p2) (σs := []) (bl' := fun _ ↦ (g5 93, 1728) :: (g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) ::
      (g1 92, 864) :: kapB g1 :: bl) (P' := fun _ d ↦ P g1 d ∧ KapP kap g1 d) e.ok h8 h8.m h8.pc
      (edgeOk2_of_edgeOkF ok) ck fun σ H ↦ ?_
    show HeldO _ _ [(g5 97, 864), (g5 99, 864), (g5 93, 1728)] _ σ _
    rw [hg 97 (by decide) (by decide) (by decide) (by decide), hg 99 (by decide) (by decide) (by decide) (by decide)]
    refine H.move .rfl (opIn_of (rest := (lz rt S σ0 m0).r0) (ps := [(2, 0, 864), (1, 0, 864), (0, 0, 1728)]) H.apart
      H.live (fun q hq ↦ ?_) (by decide) ?_) fun d hd ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, rfl, by show 0 + 864 ≤ 8 * _; omega, by decide⟩
      · exact ⟨_, rfl, Nat.le_refl _, by decide⟩
      · exact ⟨_, rfl, Nat.le_refl _, by decide⟩
    · show _ = [(off (g1 97) 0, 864), (off (g1 99) 0, 864), (off (g5 93) 0, 1728)]
      rw [hz, hz, hz]
    · refine stays_open (l := [(g5 93, 1728), (g1 99, 864), (g1 97, 8 * (g1 98).toNat), (g1 92, 864)]) H hR ⟨q1, q2⟩
        (fun a ⟨q, hq, hqa⟩ ↦ ?_) hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨_, .tail _ (.tail _ (.head _)), Nat.lt_of_lt_of_le hqa (by show 864 ≤ 8 * _; omega)⟩
      · exact ⟨_, .tail _ (.head _), hqa⟩
      · exact ⟨_, .head _, hqa⟩
  have r10 : ∀ d, (p2.envAt k g5 d).base 10 = g1 97 := fun d ↦
    (Env.base_eq (env := p2.envAt k g5 d) (n := 864) rfl).trans (hg 97 (by decide) (by decide) (by decide) (by decide))
  have r11 : ∀ d, (p2.envAt k g5 d).base 11 = g1 99 := fun d ↦
    (Env.base_eq (env := p2.envAt k g5 d) (n := 864) rfl).trans (hg 99 (by decide) (by decide) (by decide) (by decide))
  have r12 : ∀ d, (p2.envAt k g5 d).base 12 = g5 93 := fun d ↦ Env.base_eq (env := p2.envAt k g5 d) (n := 1728) rfl
  have hky : ∀ i < 108, (stackedBlocksRs 210).getD i 0 = ky i := fun i hi ↦ ky_kv (kap := kap) hi
  have h10 : AtO (lz rt S σ0 m0) k 10 [1] p3 (fun _ ↦ (g5 93, 1728) :: (g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) ::
      (g1 92, 864) :: kapB g1 :: bl) (fun _ d ↦ P g1 d ∧ KapP kap g1 d) g5 st3 :=
    AtO.learn h9 (sp 176 (.ptr 12 0) :: ioW) fun w hw ↦ by
      rcases List.mem_cons.mp hw with rfl | hw
      · refine ⟨rfl, ?_⟩
        show UsizeAt _ (off ((p2.envAt k g5 st3.data).base 0) 184) ((p2.envAt k g5 st3.data).base 12 +
          BitVec.ofInt 64 0).toNat
        rw [r12, show g5 93 + BitVec.ofInt 64 0 = g5 93 from BitVec.add_zero _]
        refine usizeAt_of_bytes fun x hx ↦ ?_
        have := h8.m.known (sp 176 (.var 93)) (List.contains_iff_mem.mp ckKp) x hx
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact this
      · obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
        have hi := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> refine ⟨rfl, ?_⟩
        · show UsizeAt _ (off ((p2.envAt k g5 st3.data).base 10) (8 * i)) (BitVec.ofNat 64 (ky i)).toNat
          have := q3 i (by omega)
          rw [← List.getD_eq_getElem _ 0, hky i hi] at this
          rw [r10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt i hi)]
          exact this
        · show UsizeAt _ (off ((p2.envAt k g5 st3.data).base 11) (8 * i)) (g5 (700 + i)).toNat
          rw [r11, hof5 i hi, List.getD_eq_getElem _ _ (by omega)]
          exact q4 i (by omega)
  have hs : gOf (shut [(97, 10), (99, 11), (93, 12)]) (p3.envAt k g5 st3.data) = g5 := gOf_shut ckZ
  have hR3 : Stays ((g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl)
      fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ PrP kap g5 d := fun d d' hd h ↦
    ⟨hR _ _ (hd.sub fun _ hb ↦ .tail _ (.tail _ hb)) h.1, fun i hi ↦
      ⟨usize_agr (h.2 i hi).1 (.head _) (by omega) hd, usize_agr (h.2 i hi).2 (.head _) (by omega) hd⟩⟩
  -- the pairs
  refine Eventually.bind (walk_to (B := p4) (L' := (g1 97, 8 * (g1 98).toNat) :: (g1 99, 864) :: (g5 93, 1728) ::
    (g1 92, 864) :: kapB g1 :: bl) (Q' := fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ PrP kap g5 d) e.hp e.ok rfl ckW h10
      fun Sy st4 hm hf σ H ↦ ?_) fun st4 h11 ↦ ?_
  · have hpm : ((g1 97, 8 * (g1 98).toNat) :: (g1 99, 864) :: (g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl).Perm
        ((g5 93, 1728) :: (g1 99, 864) :: (g1 97, 8 * (g1 98).toNat) :: (g1 92, 864) :: kapB g1 :: bl) :=
      (List.Perm.swap _ _ _).trans (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
    refine H.move hpm opIn_nil fun d hd ↦ ?_
    have hd : Agr ((g1 97, 8 * (g1 98).toNat) :: (g1 99, 864) :: (g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl)
        st4.data.dmem d := fun a ha ↦ hd a ha inRegions_nil
    refine ⟨H.box d fun a ha _ ↦ hd a ((inRegions_perm hpm).mpr ha), ?_⟩
    have key : ∀ w ∈ prW, w.r = 12 → w.n = 8 → w.off + 8 ≤ 1728 →
        UsizeAt d (off (g5 93) w.off) (w.v.eval (p3.envAt k g5 st3.data)).toNat := fun w hw h1 h2 h3 ↦ by
      have h := List.all_eq_true.mp hf w hw
      obtain ⟨r, o, n, v⟩ := w
      simp only at h1 h2 h3
      subst h1 h2
      refine usize_agr ?_ (.tail _ (.tail _ (.head _))) h3 hd
      have hr : (p3.regions g5)[12]? = some (g5 93, 1728) := rfl
      rcases (Bool.or_eq_true ..).mp h with h | h
      · exact leafWord (st := st3) hm (wordOk_of_wordOkF rfl h) hr
      · have := leafWord (st := st3) (v := dwS v) hm (wordOk_of_wordOkF rfl h) hr
        rwa [dwS_eval] at this
    intro i hi
    have hin : ∀ w, w ∈ ([⟨12, 16 * i, 8, .lit (ky i)⟩, ⟨12, 16 * i + 8, 8, .var (700 + i)⟩] : List Write) → w ∈ prW :=
      fun w hw ↦ List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hw⟩
    have k1 := key _ (hin _ (.head _)) rfl rfl (by show 16 * i + 8 ≤ 1728; omega)
    have k2 := key _ (hin _ (.tail _ (.head _))) rfl rfl (by show 16 * i + 8 + 8 ≤ 1728; omega)
    rw [show ((Sym.lit (ky i)).eval (p3.envAt k g5 st3.data)).toNat = ky i by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ky_lt i hi)], ← ky_kv (kap := kap) hi] at k1
    rw [show ((Sym.var (700 + i)).eval (p3.envAt k g5 st3.data)).toNat = _ from hof5 i hi] at k2
    exact ⟨k1, k2⟩
  rw [hs] at h11
  -- the two calls of `free`
  have hstay : Stays ((g1 99, 864) :: (g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl)
      fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ PrP kap g5 d := fun d d' hd ↦ hR3 d d' (hd.sub fun _ hb ↦ .tail _ hb)
  refine Eventually.bind (cto_step (B := f1) (gv := [(g1 97, 8 * (g1 98).toNat)]) e.hp e.ok rfl e.hS ckF1 rfl
    (fun c hc ↦ ?_) (freeTo hfree _ _) (fun _ _ _ h ↦ nomatch h) (fun _ ↦ Nat.zero_le _)
    (fun _ m h _ ↦ (h (.rdi, .var 97) (.head _)).trans (hg 97 (by decide) (by decide) (by decide) (by decide)))
    hstay (fun _ h ↦ h) h11) fun st5 h ↦ h.elim (fun h12 ↦ ?_) fun h ↦ .done _ (.inr h)
  · obtain rfl := List.mem_singleton.mp hc
    intro h
    have h : (low .W64 (g5 98) == low .W64 (BitVec.ofNat 64 0)) = true := h
    rw [low_W64, low_W64, beq_iff_eq, hg 98 (by decide) (by decide) (by decide) (by decide)] at h
    rw [h] at h98
    exact absurd h98 (by decide)
  refine Eventually.bind (cto_step (B := f2) (gv := [(g1 99, 864)]) e.hp e.ok rfl e.hS ckF2 rfl
    (fun _ h ↦ nomatch h) (freeTo hfree _ _) (fun _ _ _ h ↦ nomatch h) (fun _ ↦ Nat.zero_le _)
    (fun _ m h _ ↦ (h (.rdi, .var 99) (.head _)).trans (hg 99 (by decide) (by decide) (by decide) (by decide)))
    hR3 (fun _ h ↦ h) h12) fun st6 h ↦ h.elim (fun h13 ↦ ?_) fun h ↦ .done _ (.inr h)
  -- the sort
  refine Eventually.bind (cto_step (B := f3) (gv := []) e.hp e.ok rfl e.hS ckF3 rfl (fun _ h ↦ nomatch h)
    (hsort (stackedBlocksRs 210)) (fun m h b hb ↦ ?_) (fun _ ↦ Nat.le_refl 1) (fun _ m h hd ↦ ?_) hR3 (fun _ h ↦ h) h13)
    fun st7 h ↦ h.elim (fun h14 ↦ ?_) fun h ↦ .done _ (.inr h)
  · obtain rfl := List.mem_singleton.mp hb
    show (reg m .rdi, 1728) ∈ _
    rw [show reg m .rdi = g5 93 from h (.rdi, .var 93) (.head _)]
    exact .head _
  · have h1 : reg m .rdi = g5 93 := h (.rdi, .var 93) (.head _)
    refine ⟨by rw [show reg m .rsi = _ from h (.rsi, .lit 108) (.tail _ (.head _))]; rfl, hidl,
      List.pairwise_lt_range.filter _, fun i hi ↦ ?_⟩
    have := (hd.2 i (by omega)).1
    rw [h1, ← List.getD_eq_getElem _ 0]
    exact this
  refine Eventually.bind (one_step (B := f4) (L' := (g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl)
    (Q' := fun d ↦ (P g1 d ∧ KapP kap g1 d) ∧ PrP kap g5 d) e.hp e.ok rfl ckF4 h14
      fun Sy st8 _ _ σ H ↦ H) fun st8 h15 ↦ ?_
  obtain ⟨g6, k1, k2, h16⟩ := e.toCs (cs := []) (ret := 1238)
    (regs := [(.r13, .lit 108), (.r14, .lit 1728), (.rbp, .var 97)]) (ws := ws1234) h15 rfl
    (fun _ h ↦ nomatch h) (by decide) rb1
  have hg6 : ∀ j, 40 ≤ j → j < 400 → j ≠ 93 → j ≠ 95 → g6 j = g1 j := fun j h1 h2 h3 h4 ↦ by
    by_cases h : j < 90
    · exact (k1 j h1 h).trans (hg j h1 h2 h3 h4)
    · exact (k2 j (by omega)).trans (hg j h1 h2 h3 h4)
  have h93 : g6 93 = g5 93 := k2 93 (by decide)
  refine .done _ (.inl ⟨g6, ?_⟩)
  have hL : (g5 93, 1728) :: (g1 92, 864) :: kapB g1 :: bl = B1234 bl g6 := by
    unfold B1234 kapB
    rw [h93, hg6 92, hg6 90, hg6 91] <;> decide
  refine AtO.named (weak h16 fun d h ↦ ?_) hL
  obtain ⟨⟨r1, r2⟩, r3⟩ := h
  refine ⟨hP g1 g6 d d (fun j h1 h2 ↦ hg6 j (by omega) (by omega) (by omega) (by omega)) (fun _ _ ↦ rfl) r1, ?_,
    ⟨?_, ?_⟩, by rw [h93]; exact hal, fun i hi ↦ by rw [h93]; exact r3 i hi⟩
  · unfold KapP
    rw [hg6 90 (by decide) (by decide) (by decide) (by decide), hg6 91 (by decide) (by decide) (by decide) (by decide)]
    exact r2
  · rw [hg6 94 (by decide) (by decide) (by decide) (by decide)]
    exact h94
  · rw [k2 95 (by decide)]
    show (g5 95).toNat = _
    rw [hg5 95 (by decide)]
    exact h95

end

#guard_axioms segG

end ProverAsm.Bus.X64.LayoutOf.Tail.Pairs
