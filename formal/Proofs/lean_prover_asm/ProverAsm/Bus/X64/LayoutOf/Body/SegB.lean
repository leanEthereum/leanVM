module

public import ProverAsm.Bus.X64.LayoutOf.Body.GhostsB
import ProverAsm.Heavy

/-!
# `layout_of`'s body: the framework's blocks

`frame_run`: from the first block's coordinates (directive 90) to the tables' slices (directive 305). `push` and `pull`
hold `frameworkPush` and `frameworkPull`, each in a buffer of four `Block`s. The run ends early only at a stop of a
callee.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Runtime ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.FieldE (mul64 square64 kOf)
open ProverX64V3Clmul.Field.Inv (sqT mulT eval_sqT eval_mulT sqP_eq)
open ProverAsm.Model.Layout (Coord Block frameworkPush frameworkPull bytecodeBlock)

set_option Elab.async false

@[expose] public section

/-- The framework's blocks in memory: `push` in the buffer at ghost 44, `pull` in the one at ghost 47, each of capacity
4; their heap blocks are `hp` and `hq`. -/
structure Fw (rows : Vector Nat 6) (lb lm : Nat) (hp hq : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop where
  taus : Taus rows g
  cp : (g 43).toNat = 4
  cq : (g 46).toNat = 4
  ap : Al8 (g 44)
  aq : Al8 (g 47)
  push : BlksAt d (g 44) (frameworkPush lb lm) hp
  pull : BlksAt d (g 47) (frameworkPull lb lm) hq

/-- The heap blocks of `push`'s blocks. -/
def hbP (g : Nat → BitVec 64) : List Blk := [(g 41, 96), (g 48, 192), (g 81, 32 * (g 80).toNat)]

/-- The heap blocks of `pull`'s blocks. -/
def hbQ (g : Nat → BitVec 64) : List Blk := [(g 45, 96), (g 76, 192), (g 86, 32 * (g 85).toNat)]

/-- The five words that a `bytecode_block` left, its ghosts from `j` on. -/
def Bw (lb j : Nat) (g : Nat → BitVec 64) : Prop :=
  16 ≤ (g j).toNat ∧ 32 * (g j).toNat < 2 ^ 63 ∧ Al8 (g (j + 1)) ∧ (g (j + 2)).toNat = 16 ∧ (g (j + 3)).toNat = lb ∧
    (g (j + 4)).toNat = 2 ^ lb

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6} {m0 : MachineData}
  {Stp : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem AtB.reg0 {nb : Nat} {A : Cut2} {bx : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) :
    (A.regions g)[0]? = some (base m0, fsz + 8) := by
  simp only [rsOk, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨-, -⟩, h0⟩, -⟩, -⟩, -⟩ := hr
  rw [Cut.regions_get, h0, ← hA.base0]
  rfl

/-- A word of the frame at a leaf. -/
theorem AtB.slotW {nb : Nat} {A : Cut2} {bx : (Nat → BitVec 64) → List Blk} {P : (Nat → BitVec 64) → DataMem → Prop}
    (hA : AtB k nb rt S σ0 m0 A bx P g st) (hr : rsOk nb A = true) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {ws : List Write}
    (hw : ws.all (wordOk [] [] A.toCut A.toCut Sy) = true) {o n : Nat} (hmem : (⟨0, o, 8, .lit n⟩ : Write) ∈ ws)
    (hn : n < 2 ^ 64) : UsizeAt st'.data.dmem (off (base m0) o) n := by
  have := leafWord (st := st) hm (List.all_eq_true.mp hw _ hmem) (hA.reg0 hr)
  rwa [show ((Sym.lit n).eval (A.envAt k g st.data)).toNat = n from Nat.mod_eq_of_lt hn] at this

theorem Ctx.lbE (C : Ctx rt S σ0 lb lm rows m0) {nb : Nat} {A : Cut2} {bx : (Nat → BitVec 64) → List Blk}
    {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AtB k nb rt S σ0 m0 A bx P g st) :
    (g 4).toNat = lb ∧ lb ≤ 31 ∧ (g 3).toNat = lm ∧ lm ≤ 32 :=
  ⟨(congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans C.pre.1.2.2.1, C.pre.1.2.2.2.2.2.2.1,
    (congrArg BitVec.toNat (hA.fixed.regs .rdx)).trans C.pre.1.2.2.2.1, C.pre.1.2.2.2.2.2.2.2.1⟩

/-- The capacity test `cmpq $n; jne`, which a capacity of 4 passes. -/
theorem cap_dead {env : Env} {j n : Nat} (h4 : (env.vars j).toNat = 4) (hn : n < 4)
    (h : (SBool.not (.cmp .eq .W64 (.var j) (.lit n))).eval env = false) : False := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at h
  rw [h, BitVec.toNat_ofNat] at h4
  omega

/-- The first push's `grow_one`. -/
theorem step090 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hgr : GrowTo Stp rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 a90 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Al8 (g 41) ∧ Taus rows g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 c103 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [44, 41] [(43, 4)] g) g st) ∨ Stp st) st := by
  have hr : rsOk 13 a90 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v090 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨σ, H⟩ := hA.p
  obtain ⟨h41, hT⟩ := H.box _ fun _ _ ↦ rfl
  have hG : Gh rows [41] [] g := ⟨hT, List.forall_mem_singleton.mpr h41, fun _ h ↦ nomatch h⟩
  refine (AtB.grow (B := b103) (σs := []) (H := 136) (jc := 43) (jp := 44) (c := 0) (q := BitVec.ofNat 64 8)
    (bxr := [(g 42, 48)]) (bx' := fun g ↦ [(g 44, 160), (g 42, 48)])
        (P' := fun g _ ↦ Gh rows [44, 41] [(43, 4)] g) C hA hm
    hpc hgr hSr ok90 ck90 r90 (by decide) (by decide) (by decide) (hA.slotW hr hm wd90 (by decide) (by decide))
    (hA.slotW hr hm wd90 (by decide) (by decide)) (by decide) .rfl (fun g' hg ↦ ?_) (fun g' hg b hb ↦ ?_)
    fun g' d hg _ hcap _ hal _ _ ↦ ?_).mono fun st2 h ↦ h.imp_left fun ⟨g', hB⟩ ↦
      ⟨_, AtB.recut (B := c103) (σs := []) C hB rfl okR103 ckR103 fun σ H ↦ H.move ?_ fun _ _ ↦ H.box _ fun _ _ ↦ rfl⟩
  · show ([(g' 44, 160), (g' 42, 48)] ++ [(g' 41, 96)]).Perm ((g' 44, 160) :: [(g 42, 48)] ++ [(g 41, 96)])
    rw [hg 42 rfl (by decide) (by decide), hg 41 rfl (by decide) (by decide)]
  · show b ∈ [(g' 44, 160), (g' 42, 48)]
    rw [hg 42 rfl (by decide) (by decide)]
    exact hb
  · refine Gh.al (Gh.wd (hG.congr fun j hj ↦ hg j rfl ?_ ?_) hcap) hal <;> rintro rfl <;> revert hj <;> decide
  · show ([(g' 42, 48)] ++ [(g' 41, 96), (g' 44, 160)]).Perm ([(g' 44, 160), (g' 42, 48)] ++ [(g' 41, 96)])
    exact (List.perm_append_comm (l₁ := [(g' 42, 48), (g' 41, 96)]) (l₂ := [(g' 44, 160)]))

/-- The first pull's `malloc`, and its test. -/
theorem step103 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hst : ∀ st, AllocStop st → Stp st)
    (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 c103 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Gh rows [44, 41] [(43, 4)] g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 b115 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g) g st) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v103 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine Eventually.bind (AtB.alloc (B := b113) (j := 45) (bx' := fun g ↦ [(g 42, 48)])
    (P' := fun g _ ↦ AlM 45 g ∧ Gh rows [44, 41] [(43, 4)] g) C hA hm hpc hmal hSr ok103 ck103 r103 (by decide)
        (by decide)
    (fun _ ↦ .rfl) (fun _ _ h ↦ h) fun d2 d hal hG ↦ ⟨hal, hG.congr fun j hj ↦ ?_⟩) fun st ⟨g, hA⟩ ↦ ?_
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl) | rfl <;> rfl
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v113 ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inr (hst _ (allocStop_of hm hpc (.inl rfl)))),
      fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨_, AtB.edge (B := b115) (σs := []) C hA hm hpc ok113 ck113 fun σ H ↦ ?_⟩),
          trivial⟩
  have hne : g 45 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 45) hc.1).mp h)
  obtain ⟨h1, h2⟩ := H.box _ fun _ _ ↦ rfl
  refine H.move ?_ fun _ _ ↦ h2.al (h1 hne)
  show ([(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96)]).Perm
      (mal (g 45) 96 ++ [(g 42, 48)] ++ [(g 41, 96), (g 44, 160)])
  rw [mal_ne hne]
  exact List.perm_append_comm (l₁ := [(g 42, 48), (g 41, 96), (g 44, 160)]) (l₂ := [(g 45, 96)])

/-- **The loop of `g_pow`.** -/
theorem loop154 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (e : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState},
    AtB k 13 rt S σ0 m0 b154 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g ∧ Lp lb e g) g st →
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 b169 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g ∧ Pw lb g) g st) st := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro g st hA
  obtain ⟨σ, H⟩ := hA.p
  obtain ⟨hG, h50, he0, hpw⟩ := H.box _ fun _ _ ↦ rfl
  have hhalf : (halfE.eval (b154.envAt k g st.data)).toNat = e / 2 := by
    show (TernOp.apply .shrd .W64 (g 50) (BitVec.ofNat 64 0) (BitVec.ofNat 64 1)).toNat = _
    rw [half_eval, half_toNat, h50]
  have c1 : ∀ {b}, (SBool.cmp .eq .W64 halfE (.lit 0)).eval (b154.envAt k g st.data) = b → (e / 2 = 0 ↔ b = true) :=
    fun {b} h ↦ by
      have h' : CmpOp.apply .eq .W64 (halfE.eval (b154.envAt k g st.data)) (BitVec.ofNat 64 0) = b := h
      rw [zero_test, hhalf] at h'
      rw [← h', decide_eq_true_eq]
  have c2 : ∀ {b}, (SBool.cmp .eq .W8 (.bin .and .W8 (.var 50) (.lit 1)) (.lit 0)).eval (b154.envAt k g st.data) = b →
      (e % 2 = 0 ↔ b = true) := fun {b} h ↦ by
    have h' : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 50) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b := h
    rw [odd_test, h50] at h'
    rw [← h', decide_eq_true_eq]
  have hsq : (sqT (.var 52)).eval (b154.envAt k g st.data) = square64 (g 52) := (eval_sqT _ _).trans (sqP_eq _)
  have hmu : (mulT (.var 51) (.var 52)).eval (b154.envAt k g st.data) = mul64 (g 51) (g 52) := eval_mulT _ _ _
  have hlt : e / 2 < e := by omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v154 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, AtB.edge (B := b169) (σs := []) C hA hm hpc ok154a ck154a fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG, ?_⟩⟩,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ih _ hlt (AtB.edge (B := b154) (σs := _) C hA hm hpc ok154b ck154b fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG.congr fun j hj ↦ ?_, hhalf, fun h ↦ Bool.noConfusion ((c1 hc.1).mp h), ?_⟩),
      fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, AtB.edge (B := b169) (σs := _) C hA hm hpc ok154c ck154c fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG.congr fun j hj ↦ ?_, ?_⟩⟩,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ih _ hlt (AtB.edge (B := b154) (σs := _) C hA hm hpc ok154d ck154d fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG.congr fun j hj ↦ ?_, hhalf, fun h ↦ Bool.noConfusion ((c1 hc.1).mp h), ?_⟩), trivial⟩
  · have h1 := (c1 hc.1).mpr rfl
    have h2 := (c2 hc.2.1).mpr rfl
    omega
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl <;> rfl
  · show kOf (g 51) * kOf ((sqT (.var 52)).eval (b154.envAt k g st.data)) ^ (e / 2) = _
    rw [hsq, pow_even ((c2 hc.2.1).mpr rfl), hpw]
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl <;> rfl
  · show kOf ((mulT (.var 51) (.var 52)).eval (b154.envAt k g st.data)) = _
    have h1 := (c1 hc.1).mpr rfl
    have h2 : e = 1 := by omega
    rw [h2, pow_one] at hpw
    rw [hmu, ProverAsm.FieldE.kOf_mul64, hpw]
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl <;> rfl
  · show kOf ((mulT (.var 51) (.var 52)).eval (b154.envAt k g st.data)) *
      kOf ((sqT (.var 52)).eval (b154.envAt k g st.data)) ^ (e / 2) = _
    have h2 : e % 2 = 1 := by
      have := mt (c2 hc.2.1).mp Bool.false_ne_true
      omega
    rw [hsq, hmu, pow_odd h2, hpw]

/-- `g^(2^log_bytecode - 1)`. -/
theorem step115 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0)
    (hA : AtB k 13 rt S σ0 m0 b115 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtB k 13 rt S σ0 m0 b169 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g ∧ Pw lb g) g st) st := by
  obtain ⟨h4, hlb, -, -⟩ := C.lbE hA
  obtain ⟨σ, H⟩ := hA.p
  have hG := H.box _ fun _ _ ↦ rfl
  have ht : ∀ {b}, (SBool.cmp .eq .W32 (.bin .and .W32 (.var 4) (.lit 31)) (.lit 0)).eval (b115.envAt k g st.data) = b →
      (lb = 0 ↔ b = true) := fun {b} h ↦ by
    have h' : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (g 4) (BitVec.ofNat 64 31)) (BitVec.ofNat 64 0) = b := h
    rw [skip_test (by omega), h4] at h'
    rw [← h', decide_eq_true_eq]
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v115 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ ⟨_, AtB.edge (B := b169) (σs := _) C hA hm hpc ok115z ck115z fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG.congr fun j hj ↦ ?_, ?_⟩⟩,
      fun st1 ⟨hm, hc, hpc⟩ ↦ loop154 hp C (2 ^ lb - 1)
          (AtB.edge (B := b154) (σs := _) C hA hm hpc ok115n ck115n fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨hG.congr fun j hj ↦ ?_, ?_, ?_, ?_⟩), trivial⟩
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl <;> rfl
  · have h0 := (ht hc.1).mpr rfl
    subst h0
    exact (pow_zero _).symm
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl) | rfl <;> rfl
  · refine (exp_eval (x := g 4) (by omega)).trans ?_
    rw [h4]
  · have h0 : lb ≠ 0 := fun h ↦ Bool.noConfusion ((ht hc.1).mp h)
    have : 2 ^ 1 ≤ 2 ^ lb := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact one_mul _

/-- The first pull's `grow_one`. -/
theorem step169 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hgr : GrowTo Stp rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 b169 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ Gh rows [45, 44, 41] [(43, 4)] g ∧ Pw lb g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 c183 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [47, 45, 44, 41] [(46, 4), (43, 4)] g ∧ Pw lb g) g st) ∨ Stp st) st := by
  have hr : rsOk 13 b169 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v169 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨σ, H⟩ := hA.p
  obtain ⟨hG, hw⟩ := H.box _ fun _ _ ↦ rfl
  refine (AtB.grow (B := b183) (σs := []) (H := 160) (jc := 46) (jp := 47) (c := 0) (q := BitVec.ofNat 64 8)
    (bxr := [(g 42, 48)]) (bx' := fun g ↦ [(g 47, 160), (g 42, 48)])
    (P' := fun g _ ↦ Gh rows [47, 45, 44, 41] [(46, 4), (43, 4)] g ∧ Pw lb g) C hA hm
    hpc hgr hSr ok169 ck169 r169 (by decide) (by decide) (by decide) (hA.slotW hr hm wd169 (by decide) (by decide))
    (hA.slotW hr hm wd169 (by decide) (by decide)) (by decide) .rfl (fun g' hg ↦ ?_) (fun g' hg b hb ↦ ?_)
    fun g' d hg _ hcap _ hal _ _ ↦ ⟨?_, ?_⟩).mono fun st2 h ↦ h.imp_left fun ⟨g', hB⟩ ↦
      ⟨_, AtB.recut (B := c183) (σs := []) C hB rfl okR183 ckR183 fun σ H ↦ H.move ?_ fun _ _ ↦ H.box _ fun _ _ ↦ rfl⟩
  · show ([(g' 47, 160), (g' 42, 48)] ++ [(g' 41, 96), (g' 44, 160), (g' 45, 96)]).Perm
      ((g' 47, 160) :: [(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96)])
    rw [hg 42 rfl (by decide) (by decide), hg 41 rfl (by decide) (by decide), hg 44 rfl (by decide) (by decide),
      hg 45 rfl (by decide) (by decide)]
  · show b ∈ [(g' 47, 160), (g' 42, 48)]
    rw [hg 42 rfl (by decide) (by decide)]
    exact hb
  · refine Gh.al (Gh.wd (hG.congr fun j hj ↦ hg j rfl ?_ ?_) hcap) hal <;> rintro rfl <;> revert hj <;> decide
  · unfold Pw
    rw [hg 51 rfl (by decide) (by decide)]
    exact hw
  · show ([(g' 42, 48)] ++ [(g' 41, 96), (g' 44, 160), (g' 45, 96), (g' 47, 160)]).Perm
      ([(g' 47, 160), (g' 42, 48)] ++ [(g' 41, 96), (g' 44, 160), (g' 45, 96)])
    exact List.perm_append_comm (l₁ := [(g' 42, 48), (g' 41, 96), (g' 44, 160), (g' 45, 96)]) (l₂ := [(g' 47, 160)])

/-- The memory's push: its `malloc`, the test, its words. -/
theorem step183 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hst : ∀ st, AllocStop st → Stp st)
    (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 c183 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [47, 45, 44, 41] [(46, 4), (43, 4)] g ∧ Pw lb g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 b219 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧ Pw lb g) g st) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v183 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine Eventually.bind (AtB.alloc (B := b193) (j := 48) (bx' := fun g ↦ [(g 42, 48)])
    (P' := fun g _ ↦ AlM 48 g ∧ Gh rows [47, 45, 44, 41] [(46, 4), (43, 4)] g ∧
        Pw lb g) C hA hm hpc hmal hSr ok183 ck183
    r183 (by decide) (by decide) (fun _ ↦ .rfl) (fun _ _ h ↦ h) fun d2 d hal hG ↦ ⟨hal, hG.1.congr fun j hj ↦ ?_, hG.2⟩)
    fun st ⟨g, hA⟩ ↦ ?_
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl) | rfl | rfl <;> rfl
  refine Eventually.bind (p := fun st ↦ Stp st ∨ ∃ g, AtB k 13 rt S σ0 m0 b195 (fun g ↦ [(g 42, 48)])
    (fun g _ ↦ Gh rows [48, 47, 45, 44, 41] [(46, 4), (43, 4)] g ∧ Pw lb g) g st) ?_ fun st h ↦
      h.elim (fun h ↦ .done _ (.inr h)) fun ⟨g, hA⟩ ↦ ?_
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v193 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl (hst _ (allocStop_of hm hpc (.inl rfl)))),
        fun st1 ⟨hm, hc, hpc⟩ ↦ .done _
            (.inr ⟨_, AtB.edge (B := b195) (σs := []) C hA hm hpc ok193 ck193 fun σ H ↦ ?_⟩),
        trivial⟩
    have hne : g 48 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 48) hc.1).mp h)
    obtain ⟨h1, h2, h3⟩ := H.box _ fun _ _ ↦ rfl
    refine H.move ?_ fun _ _ ↦ ⟨h2.al (h1 hne), h3⟩
    show ([(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192)]).Perm
      (mal (g 48) 192 ++ [(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160)])
    rw [mal_ne hne]
    exact List.perm_append_comm (l₁ := [(g 42, 48), (g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160)])
      (l₂ := [(g 48, 192)])
  obtain ⟨-, -, h3, hlm⟩ := C.lbE hA
  obtain ⟨σ, H⟩ := hA.p
  obtain ⟨hG, hw⟩ := H.box _ fun _ _ ↦ rfl
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v195 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, AtB.edge (B := b219) (σs := _) C hA hm hpc ok195 ck195 fun σ H ↦
        H.move .rfl fun _ _ ↦ ⟨(hG.congr fun j hj ↦ ?_).wd ?_, hw⟩⟩),
      fun st1 ⟨hm, hc, hpc⟩ ↦ (cap_dead (env := b195.envAt k g st.data) (hG.2.2 (43, 4) (by decide))
          (by decide) hc.1).elim,
      trivial⟩
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl) | rfl | rfl <;> rfl
  · refine (shl_eval (x := g 3) (by omega)).trans ?_
    rw [h3]

/-- The memory's pull: its `malloc`, the test, its words. -/
theorem step219 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hst : ∀ st, AllocStop st → Stp st)
    (hmal : MallocSpec rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 b219 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧ Pw lb g) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 b258 (fun g ↦ [(g 42, 48)])
      (fun g _ ↦ Gh rows [76, 48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧ Pw lb g) g st) ∨ Stp st) st := by
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v219 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine Eventually.bind (AtB.alloc (B := b234) (j := 76) (bx' := fun g ↦ [(g 42, 48)])
    (P' := fun g _ ↦ AlM 76 g ∧ Gh rows [48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧
        Pw lb g) C hA hm hpc hmal
    hSr ok219 ck219 r219 (by decide) (by decide) (fun _ ↦ .rfl) (fun _ _ h ↦ h) fun d2 d hal hG ↦
      ⟨hal, hG.1.congr fun j hj ↦ ?_, hG.2⟩) fun st ⟨g, hA⟩ ↦ ?_
  · simp only [ghJ, List.mem_append, List.mem_cons, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hj
    rcases hj with ((rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> rfl
  refine Eventually.bind (p := fun st ↦ Stp st ∨ ∃ g, AtB k 13 rt S σ0 m0 b236 (fun g ↦ [(g 42, 48)])
    (fun g _ ↦ Gh rows [76, 48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧ Pw lb g) g st) ?_ fun st h ↦
      h.elim (fun h ↦ .done _ (.inr h)) fun ⟨g, hA⟩ ↦ ?_
  · refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v234 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl (hst _ (allocStop_of hm hpc (.inl rfl)))),
        fun st1 ⟨hm, hc, hpc⟩ ↦ .done _
            (.inr ⟨_, AtB.edge (B := b236) (σs := []) C hA hm hpc ok234 ck234 fun σ H ↦ ?_⟩),
        trivial⟩
    have hne : g 76 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 76) hc.1).mp h)
    obtain ⟨h1, h2, h3⟩ := H.box _ fun _ _ ↦ rfl
    refine H.move ?_ fun _ _ ↦ ⟨h2.al (h1 hne), h3⟩
    show ([(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192), (g 76, 192)]).Perm
      (mal (g 76) 192 ++ [(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192)])
    rw [mal_ne hne]
    exact List.perm_append_comm (l₁ := [(g 42, 48), (g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192)])
      (l₂ := [(g 76, 192)])
  obtain ⟨σ, H⟩ := hA.p
  have hG := H.box _ fun _ _ ↦ rfl
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v236 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, AtB.edge (B := b258) (σs := []) C hA hm hpc ok236 ck236 fun σ H ↦
        H.move .rfl fun _ _ ↦ hG⟩),
      fun st1 ⟨hm, hc, hpc⟩ ↦ (cap_dead (env := b236.envAt k g st.data) (hG.1.2.2 (46, 4) (by simp)) (by decide)
        hc.1).elim, trivial⟩

end

@[expose] public section

/-- The ghosts at the calls of `bytecode_block`. -/
abbrev GhB (rows : Vector Nat 6) (lb lm : Nat) (g : Nat → BitVec 64) : Prop :=
  Gh rows [76, 48, 47, 45, 44, 41] [(49, 2 ^ lm), (46, 4), (43, 4)] g ∧ Pw lb g

/-- The bytecode's push, from the closure. -/
def BcP (lb : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
    Bw lb 80 g ∧ LCoordsAt d (g 81) (bytecodeBlock lb (.const 1)).coords

/-- The bytecode's pull, from the closure. -/
def BcQ (lb : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Bw lb 85 g ∧ LCoordsAt d (g 86) (bytecodeBlock lb (.col LeanVM.Protocol.Verifier.bytecodeFinalCounters)).coords

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr lb lm : Nat} {σ0 : RtState} {rows : Vector Nat 6} {m0 : MachineData}
  {Stp : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- Coordinates in a closed block, in a memory that agrees on it. -/
theorem coords_keep {d d' : DataMem} {q : BitVec 64} {cs : List Coord} {n : Nat} (h : LCoordsAt d q cs)
    (hf : cs.all flatC = true) (hn : 32 * cs.length ≤ n) (hd : ∀ a, InRange q n a → d'.get? a = d.get? a) :
    LCoordsAt d' q cs :=
  (coords_move cs h (fun i hi ↦ hd _ (inRange_base (by omega))) fun x hx ↦ by
    rw [coordsBlocks_flat hf] at hx
    exact absurd hx inRegions_nil).1

/-- The bytecode's push. -/
theorem step258 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hbc : BcTo Stp rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 b258 (fun g ↦ [(g 42, 48)]) (fun g _ ↦ GhB rows lb lm g) g st) :
    Eventually (step1 Host.exe) (fun st ↦
        (∃ g, AtB k 13 rt S σ0 m0 b281 (fun g ↦ [(g 81, 32 * (g 80).toNat), (g 42, 48)])
      (fun g d ↦ GhB rows lb lm g ∧ BcP lb g d) g st) ∨ Stp st) st := by
  have hr : rsOk 13 b258 = true := by decide +kernel
  obtain ⟨h4, hlb, -, -⟩ := C.lbE hA
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v258 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨σ, H⟩ := hA.p
  obtain ⟨hG, hw⟩ := H.box _ fun _ _ ↦ rfl
  have hc0 := hA.slotW hr hm wd258 (o := 248) (n := 0) (by decide) (by decide)
  have hc1 := hA.slotW hr hm wd258 (o := 256) (n := 1) (by decide) (by decide)
  refine Eventually.bind (AtB.bcBlock (B := b276) (σs := []) (H := 24) (K := 248) (jc := 80) (jq := 81) (jn := 82)
      (jk := 83)
    (jr := 84) (bx' := fun g ↦ [(g 81, 32 * (g 80).toNat), (g 42, 48)])
        (P' := fun g d ↦ GhB rows lb lm g ∧ BcP lb g d) C hA hm
    hpc hbc hSr ok258 ck258 r258a r258b (by decide) (by decide) (by decide)
    ((congrArg BitVec.toNat (hm.regs .rsi _ r258c)).trans h4) (by decide) (fun g' hg ↦ ?_) (fun g' hg b hb ↦ ?_)
    fun g' d hg _ e0 e1 e2 e3 e4 e5 hco _ ↦ ⟨⟨hG.congr fun j hj ↦ hg j rfl ?_, ?_⟩, ⟨e0, e1, e2, e3, e4, e5⟩,
      bytecodeCoords hco ?_⟩) fun st h ↦ h.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  · show ([(g' 81, 32 * (g' 80).toNat), (g' 42, 48)] ++
        [(g' 41, 96), (g' 44, 160), (g' 45, 96), (g' 47, 160), (g' 48, 192),
      (g' 76, 192)]).Perm ((g' 81, 32 * (g' 80).toNat) :: [(g 42, 48)] ++ [(g 41, 96), (g 44, 160), (g 45, 96),
        (g 47, 160), (g 48, 192), (g 76, 192)])
    rw [hg 42 rfl (by decide), hg 41 rfl (by decide), hg 44 rfl (by decide), hg 45 rfl (by decide), hg 47 rfl
        (by decide),
      hg 48 rfl (by decide), hg 76 rfl (by decide)]
  · show b ∈ [(g' 81, 32 * (g' 80).toNat), (g' 42, 48)]
    rw [hg 42 rfl (by decide)]
    exact hb
  · intro h
    revert hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [ghJ]
  · unfold Pw
    rw [hg 51 rfl (by decide)]
    exact hw
  · refine constAt (n := 1) ?_ ?_ (by decide +kernel)
    · have := cnt_word (o := 0) hco.2.2.2.1 (by decide) (by rw [off_off]; exact hc0)
      rwa [off_off] at this
    · exact cnt_word (o := 8) hco.2.2.2.1 (by decide) (by rw [off_off]; exact hc1)
  obtain ⟨σ, H⟩ := hA.p
  have hG := (H.box _ fun _ _ ↦ rfl).1.1
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v276 ⟨trivial, rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl ⟨_, AtB.edge (B := b281) (σs := []) C hA hm hpc ok276 ck276 fun σ H ↦ H⟩),
      fun st1 ⟨hm, hc, hpc⟩ ↦ (cap_dead (env := b276.envAt k g st.data) (hG.2.2 (43, 4) (by simp)) (by decide)
        hc.1).elim, trivial⟩

/-- The bytecode's pull. -/
theorem step281 (hp : Placed code k) (C : Ctx rt S σ0 lb lm rows m0) (hbc : BcTo Stp rt Sr) (hSr : Sr + fsz ≤ S)
    (hA : AtB k 13 rt S σ0 m0 b281 (fun g ↦ [(g 81, 32 * (g 80).toNat), (g 42, 48)])
      (fun g d ↦ GhB rows lb lm g ∧ BcP lb g d) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtB k 13 rt S σ0 m0 b294
      (fun g ↦ [(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat), (g 42, 48)])
      (fun g d ↦ GhB rows lb lm g ∧ BcP lb g d ∧ BcQ lb g d) g st) ∨ Stp st) st := by
  have hr : rsOk 13 b281 = true := by decide +kernel
  obtain ⟨h4, hlb, -, -⟩ := C.lbE hA
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTable code) v281 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨σ, H⟩ := hA.p
  have H1 := hA.leaf C hr (by decide +kernel : limB6.all (limOk 13 b281) = true) ww281 hm H
  obtain ⟨⟨hG, hw⟩, hP⟩ := H1.box _ fun _ _ ↦ rfl
  have hc0 := hA.slotW hr hm wd281 (o := 248) (n := 1) (by decide) (by decide)
  have hc1 := hA.slotW hr hm wd281 (o := 256) (n := 4) (by decide) (by decide)
  refine AtB.bcBlock (B := b294) (σs := []) (H := 24) (K := 248) (jc := 85) (jq := 86) (jn := 87) (jk := 88)
    (jr := 89) (bx' := fun g ↦ [(g 86, 32 * (g 85).toNat), (g 81, 32 * (g 80).toNat), (g 42, 48)])
    (P' := fun g d ↦ GhB rows lb lm g ∧ BcP lb g d ∧ BcQ lb g d) C hA hm
    hpc hbc hSr ok281 ck281 r281a r281b (by decide) (by decide) (by decide)
    ((congrArg BitVec.toNat (hm.regs .rsi _ r281c)).trans h4) (by decide) (fun g' hg ↦ ?_) (fun g' hg b hb ↦ ?_)
    fun g' d hg _ e0 e1 e2 e3 e4 e5 hco hd ↦ ⟨⟨hG.congr fun j hj ↦ hg j rfl ?_, ?_⟩, ?_, ⟨e0, e1, e2, e3, e4, e5⟩,
      bytecodeCoords hco ?_⟩
  · show ([(g' 86, 32 * (g' 85).toNat), (g' 81, 32 * (g' 80).toNat), (g' 42, 48)] ++ [(g' 41, 96), (g' 44, 160),
      (g' 45, 96), (g' 47, 160), (g' 48, 192), (g' 76, 192)]).Perm ((g' 86, 32 * (g' 85).toNat) ::
        [(g 81, 32 * (g 80).toNat), (g 42, 48)] ++
            [(g 41, 96), (g 44, 160), (g 45, 96), (g 47, 160), (g 48, 192), (g 76, 192)])
    rw [hg 42 rfl (by decide), hg 41 rfl (by decide), hg 44 rfl (by decide), hg 45 rfl (by decide), hg 47 rfl
        (by decide),
      hg 48 rfl (by decide), hg 76 rfl (by decide), hg 81 rfl (by decide), hg 80 rfl (by decide)]
  · show b ∈ [(g' 86, 32 * (g' 85).toNat), (g' 81, 32 * (g' 80).toNat), (g' 42, 48)]
    rw [hg 42 rfl (by decide), hg 81 rfl (by decide), hg 80 rfl (by decide)]
    exact hb
  · intro h
    revert hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [ghJ]
  · unfold Pw
    rw [hg 51 rfl (by decide)]
    exact hw
  · obtain ⟨hb, hco'⟩ := hP
    unfold BcP Bw
    rw [hg 81 rfl (by decide), hg 80 rfl (by decide), hg 82 rfl (by decide), hg 83 rfl (by decide), hg 84 rfl
        (by decide)]
    exact ⟨hb, coords_keep hco' rfl (Nat.mul_le_mul_left 32 hb.1) fun a ha ↦ hd a ⟨_, List.mem_cons_self, ha⟩⟩
  · refine colAt (n := 4) ?_ ?_
    · have := cnt_word (o := 0) hco.2.2.2.1 (by decide) (by rw [off_off]; exact hc0)
      rwa [off_off] at this
    · exact cnt_word (o := 8) hco.2.2.2.1 (by decide) (by rw [off_off]; exact hc1)

end

end ProverAsm.Bus.X64.LayoutOf.Body
