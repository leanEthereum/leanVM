module

public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.Count
public import ProverAsm.Bus.X64.LayoutTables.MemoryIfAny.W2
public import ProverAsm.Bus.X64.LayoutTables.Limb.Kit

/-!
# `Flushes::memory_if_any`: the loop over the flags

A flag: `prod(flag, count, 1)` (`cL_step`), `prod(flag, count, 0)` built inline (`p1_step` to `n3_step`), the two
additions (`n4_step`, `s1_step`), then the next flag or `q` (`s2_step`). `loop`: from the loop's head before any flag to
`q`, with the whole counter.
-/

namespace ProverAsm.Bus.X64.LayoutTables.MemoryIfAny

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Memory
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt)
open ProverX64V3Clmul.Verifier.FlushesMemoryIfAny

set_option Elab.async false

@[expose] public section

/-- The loop's ghosts once flag `i` (`f`) is loaded. -/
def FG (m0 : MachineData) (n i f : Nat) (g : Nat → BitVec 64) : Prop := LG m0 n i g ∧ g 30 = BitVec.ofNat 64 f

/-- The loop's ghosts once the key `[min, max]` of the flag and `count` is written. -/
def KG (m0 : MachineData) (n i f : Nat) (g : Nat → BitVec 64) : Prop :=
  LG m0 n i g ∧ (g 55).toNat = min f (reg m0 .r8).toNat ∧ (g 56).toNat = max f (reg m0 .r8).toNat

theorem minS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((minS x y).eval env).toNat = min (x.eval env).toNat (y.eval env).toNat := by
  show (if (CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [Limb.ult_apply]
  by_cases h1 : a.toNat < b.toNat <;> simp [h1] <;> omega

theorem maxS_toNat [Kraken.Labels] (env : Env) (x y : Sym) :
    ((maxS x y).eval env).toNat = max (x.eval env).toNat (y.eval env).toNat := by
  show (if (!(CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) && !(CmpOp.apply .eq .W64 (x.eval env) (y.eval env)))
    = true then x.eval env else y.eval env).toNat = _
  generalize x.eval env = a
  generalize y.eval env = b
  rw [Limb.ult_apply, eq64]
  by_cases h2 : a = b
  · subst h2; simp
  · have h3 : a.toNat ≠ b.toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
    by_cases h1 : a.toNat < b.toNat <;> simp [h1, h2] <;> omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {bP bL : Buf} {lP lL : Nat} {fl : List Nat}
  {fA : FormRs} {tA : Option Node} {vs : Vector FormRs 3} {tv : List (Option Node)} {m0 : MachineData}

/-- **`prod(flag, count, 1)`**, from the loop's head before flag `i` to `p1`: a record at the frame's 104. -/
theorem cL_step (hp : Placed code k) (hprod : ProdSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i : Nat} (hi : i < fl.length)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 cL (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i)
      (rF hzI [(24, cnt (reg m0 .r8).toNat fl i)]) [] g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 p1
      (fun g d => Held rt σ0 m0 912 (FG m0 fl.length i fl[i]) (rF hzI [(24, cnt (reg m0 .r8).toNat fl i),
        (104, prod fl[i] (reg m0 .r8).toNat 1)]) [] g d ∧ Occ 912 m0 24 d) g' st') st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  obtain ⟨areas, hcs⟩ := constsI h
  have hLG : LG m0 fl.length i g := hA.p.1.2.1
  have hstd := regsL h hS hA hi hLG
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCL ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := cL_regs
  obtain ⟨hF, hX⟩ := leaf_mv (F := 912) (N := 7) hC hA hA.p.1 hstd (blkIn_none (by decide) rfl) hm
    (callOk2_within cL_call) (by decide) (fun _ => 24) (by simpa using cL_moved) (by simp) (by simp)
  obtain ⟨hw, hlt⟩ := flag_word h hi
  have hld : (Sym.load 6 0 8).eval (cL.envAt k g st.data) = BitVec.ofNat 64 fl[i] := by
    show (cL.envAt k g st.data).load 6 0 8 = _
    rw [addr_load hC (pA := g 25) (n := 8) (by rw [hLG.1]; exact flag_lab h hi) hA (by decide) (ra := 6) rfl
      (by decide), off, BitVec.add_zero, hLG.1, hw]
  exact mv_prod (hz := hzI) (A := cL) (B := p1) (N := 7) (p := 6) (o := 104) (e := 1) hprod hC hSr h.1.2.2.1
    (by decide) hcs (by decide) (by decide) rfl rfl hA hstd (fun _ => blkIn_none (by decide) rfl) hm hpc hF
    (List.mem_singleton_self _) (cnt_ne _ fl i) (hX (List.mem_singleton_self _) hA.p.2) (by omega) (by omega)
    (by decide) cL_call (by decide) (by decide +kernel) hr1 hr2
    (by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr3, hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt])
    (congrArg BitVec.toNat ((hm.regs .rdx _ hr4).trans (hA.fixed.regs .r8)))
    (by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr5]; rfl) (by simp)
    fun d2 hg => ⟨⟨hg.1, hg.2⟩, hld⟩

/-- The records of a flag's cuts up to the second product. -/
abbrev fsP (m0 : MachineData) (fl : List Nat) (i f : Nat) : List (Nat × FormRs) :=
  [(24, cnt (reg m0 .r8).toNat fl i), (104, prod f (reg m0 .r8).toNat 1)]

/-- **`malloc(16)`**, from `p1` to `p2`: the key's buffer null or a new block. -/
theorem p1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i f : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 912 S σ0 m0 p1 (fun g d => Held rt σ0 m0 912 (FG m0 fl.length i f)
      (rF hzI (fsP m0 fl i f)) [] g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 p2
      (fun g d => HMal rt σ0 m0 912 (FG m0 fl.length i f) (rF hzI (fsP m0 fl i f)) [] 52 16 g d ∧ Occ 912 m0 24 d)
        g' st') st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := p1_regs
  exact mv_mal (hz := hzI) (padF := fun _ => []) (A := p1) (B := p2) (N := 6) (p := 6) hmal (ctxI h hS) hSr
    (by decide) rfl rfl (fs := fsP m0 fl i f) (List.mem_cons_self ..) hA (regsI h hS hA (by decide))
    (fun _ _ => blkIn_none (by decide) rfl) hm hpc p1_call (by decide) (by decide) hr1 hr2 (by decide) (by decide)
    (by simpa using p1_moved) (by simp) (fun _ => rfl) (fun _ => rfl) fun _ hg => hg

/-- **The key's buffer**, from `p2` to `n2`: a null block stops at `handle_alloc_error`; a block is region 6. -/
theorem p2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 p2 (fun g d => HMal rt σ0 m0 912 (FG m0 fl.length i f) (rF hzI (fsP m0 fl i f)) [] 52 16
      g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 n2
      (fun g d => Held rt σ0 m0 912 (FG m0 fl.length i f) (rF hzI (fsP m0 fl i f)) [(g 52, 16)] g d ∧
        Occ 912 m0 24 d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 52 ≠ 0 := fun h0 => by
    have := (zero_test (.var 52) hc.1).mpr h0
    cases this
  have hB := mv_blk (A := p2) (B := n2) (N := 6) (ctxI h hS) rfl (by decide) rfl (by decide) (by decide) hA
    (regsI h hS hA (by decide)) hnz (blkIn_none (by decide) rfl) hm hpc p2_edge p2_within (by decide) nofun
  exact ⟨_, hB.reP hB.p⟩

/-- **The key `[min, max]` and `malloc(544)`**, from `n2` to `p3`: the leaf null or a new block. -/
theorem n2_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i f : Nat} (hf : f < 2 ^ 64) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k 912 S σ0 m0 n2 (fun g d => Held rt σ0 m0 912 (FG m0 fl.length i f)
      (rF hzI (fsP m0 fl i f)) [(g 52, 16)] g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 p3
      (fun g d => HMal rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f)) [(g 52, 16)] 53 544 g d ∧
        Occ 912 m0 24 d) g' st') st := by
  have hS : 912 ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wN2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2⟩ := n2_regs
  have h8 : (Sym.var 8).eval (n2.envAt k g st.data) = reg m0 .r8 := hA.fixed.regs .r8
  have h30 : ((Sym.var 30).eval (n2.envAt k g st.data)).toNat = f := by
    show (g 30).toNat = _
    rw [hA.p.1.2.1.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]
  exact mv_mal (hz := hzI) (padF := fun g => [(g 52, 16)]) (A := n2) (B := p3) (N := 6) (p := 7) hmal (ctxI h hS) hSr
    (by decide) rfl rfl (fs := fsP m0 fl i f) (List.mem_cons_self ..) hA (regsI h hS hA (by decide))
    (fun _ hL => mk_blkIn (rs0 := rs0) (bl := [(52, 16)]) rfl rfl (by decide) (by decide) hL) hm hpc n2_call
    (by decide) (by decide) hr1 hr2 (by decide) (by decide) (by simpa using n2_moved) (by simp) (fun _ => rfl)
    (fun _ => rfl) fun d2 hg => ⟨hg.1, by
      show ((minS (.var 8) (.var 30)).eval (n2.envAt k g st.data)).toNat = _
      rw [minS_toNat, h8, h30, Nat.min_comm], by
      show ((maxS (.var 8) (.var 30)).eval (n2.envAt k g st.data)).toNat = _
      rw [maxS_toNat, h8, h30, Nat.max_comm]⟩

/-- **The leaf**, from `p3` to `n3`: a null block stops at `handle_alloc_error`; a block is region 7. -/
theorem p3_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 p3 (fun g d => HMal rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f))
      [(g 52, 16)] 53 544 g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 n3
      (fun g d => Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f)) [(g 52, 16), (g 53, 544)] g d ∧
        Occ 912 m0 24 d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wP3 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), trivial⟩
  have hnz : g 53 ≠ 0 := fun h0 => by
    have := (zero_test (.var 53) hc.1).mpr h0
    cases this
  have hB := mv_blk (A := p3) (B := n3) (N := 6) (pad := [(g 52, 16)]) (ctxI h hS) rfl (by decide) rfl (by decide)
    (by decide) (hA.reP hA.p) (regsI h hS hA (by decide)) hnz
    (mk_blkIn (rs0 := rs0) (bl := [(52, 16)]) rfl rfl (by decide) (by decide) fun x hx => hx) hm hpc p3_edge p3_within
    (by decide) (alignI h hS (c := n3) (g := gOf [] (p3.envAt k g st.data)) (show g 17 = _ from base17 hA) rfl
      (o := 296) (by omega))
  exact ⟨_, hB.reP hB.p⟩

/-- The records after the second product. -/
abbrev fsN (m0 : MachineData) (fl : List Nat) (i f : Nat) : List (Nat × FormRs) :=
  [(168, prod f (reg m0 .r8).toNat 0), (56, cnt (reg m0 .r8).toNat fl i), (80, prod f (reg m0 .r8).toNat 1)]

theorem n3_blk {g : Nat → BitVec 64} : BlkIn 6 n3 g [(g 52, 16), (g 53, 544)] :=
  mk_blkIn (rs0 := rs0) (bl := [(52, 16), (53, 544)]) rfl rfl (by decide) (by decide) fun x hx => hx

omit [Host] in
theorem n3_wo : WriteOk 6 [] n3 [(0, 0, 912), (7, 0, 544)] = true := by decide

omit [Host] in
theorem n3_std : Std n3 = true := by decide

/-- Where the leaf from `n3` moves the records. -/
def ρN (o : Nat) : Nat := if o = 24 then 56 else 80

omit [Host] in
theorem n3_mv0 : movedRe n3 wN3.S0 24 56 = true ∧ movedRe n3 wN3.S0 104 80 = true := by
  rw [← Bool.and_eq_true]; exact n3_moved

omit [Host] in
theorem n3_mv {a b : FormRs} : (([(24, a), (104, b)].map Prod.fst).all fun o => movedRe n3 wN3.S0 o (ρN o)) = true := by
  simp only [List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact n3_mv0

omit [Host] in
theorem n3_cv : (n3.dirty ++ [(0, 0, 912), (7, 0, 544)]).all
    (Tables.coveredP [(31, .ptr 7 0)] [] n3 n4 6) = true := by decide +kernel

/-- **The records moved** by the leaf from `n3`: the counter to 56, the first product to 80. -/
theorem n3_moves (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 n3 (fun g d => Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f))
      [(g 52, 16), (g 53, 544)] g d ∧ Occ 912 m0 24 d) g st) {d1 : MachineData}
    (hm : Match (n3.envAt k g st.data) wN3.S0 d1) :
    Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI [(56, cnt (reg m0 .r8).toNat fl i),
      (80, prod f (reg m0 .r8).toNat 1)]) [(g 52, 16), (g 53, 544)] g d1 ∧ Occ 912 m0 56 d1 := by
  obtain ⟨hF, hX⟩ := leaf_mv (F := 912) (N := 6) (ctxI h hS) hA hA.p.1 (regsI h hS hA n3_std) n3_blk hm
    (edgeOk2_within n3_edge) n3_wo ρN n3_mv (by simp [ρN]) (by simp [ρN])
  have hm0 : (24, cnt (reg m0 .r8).toNat fl i) ∈ fsP m0 fl i f := List.mem_cons_self ..
  have h2 : Occ 912 m0 (ρN 24) d1 := hX hm0 hA.p.2
  exact ⟨hF, h2⟩

/-- **The second product a record**, in the leaf from `n3`. -/
theorem n3_form (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 n3 (fun g d => Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f))
      [(g 52, 16), (g 53, 544)] g d ∧ Occ 912 m0 24 d) g st) {d1 : MachineData}
    (hm : Match (n3.envAt k g st.data) wN3.S0 d1) :
    Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsN m0 fl i f)) [] g d1 := by
  have hF2 := inline_at (F := 912) (N := 6) (hz := hzI) hA (regsI h hS hA n3_std) hm (n3_moves h hS hA hm).1
    (od := 168) (rk := 6) (rl := 7) (n := 2) (pad0 := []) (by omega) (by decide) rfl rfl (by decide) (by decide)
    (by simp) (ks := [.var 55, .var 56]) rfl n3_inline n3_len
    (by simpa using List.Perm.swap (g 53, 544) (g 52, 16) [])
  obtain ⟨-, h55, h56⟩ : KG m0 fl.length i f g := hA.p.1.2.1
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (n3.envAt k g st.data)).toNat) =
      [min f (reg m0 .r8).toNat, max f (reg m0 .r8).toNat] := by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [h55, h56]
  rw [hks, Limb.term_prod] at hF2
  simp only [List.cons_append, List.nil_append] at hF2
  have hF3 := rot hF2
  simp only [List.cons_append, List.nil_append] at hF3
  exact rot hF3

omit [Host] in
theorem n4_bd : n4.bounds = [] := rfl

/-- What the leaf from `n3` leaves for `n4`. -/
theorem n3_held (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 n3 (fun g d => Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f))
      [(g 52, 16), (g 53, 544)] g d ∧ Occ 912 m0 24 d) g st) {d1 : MachineData}
    (hm : Match (n3.envAt k g st.data) wN3.S0 d1) {g' : Nat → BitVec 64} (h1 : g' 25 = g 25) (h2 : g' 29 = g 29) :
    Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI (fsN m0 fl i f)) [] g' d1 ∧ Occ 912 m0 56 d1 := by
  have hF := n3_form h hS hA hm
  obtain ⟨⟨h3, h4⟩, -⟩ : KG m0 fl.length i f g := hF.2.1
  exact ⟨⟨hF.1, ⟨h1.trans h3, h2.trans h4⟩, hF.2.2⟩, (n3_moves h hS hA hm).2⟩

/-- **`prod(flag, count, 0)` a record**, from `n3` to `n4`: at the frame's 168; the counter moved to 56, the first
product to 80. -/
theorem n3_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 n3 (fun g d => Held rt σ0 m0 912 (KG m0 fl.length i f) (rF hzI (fsP m0 fl i f))
      [(g 52, 16), (g 53, 544)] g d ∧ Occ 912 m0 24 d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtF k 912 S σ0 m0 n4
      (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI (fsN m0 fl i f)) [] g d ∧ Occ 912 m0 56 d) g' st')
        st := by
  have hh := fun d1 hm => n3_held h hS hA (d1 := d1) hm (g' := gOf [(31, .ptr 7 0)] (n3.envAt k g st.data)) rfl rfl
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p.1
  have hbl : BlkIn 6 n3 g ([(g 52, 16), (g 53, 544)] ++ s.blocks (rF hzI (fsP m0 fl i f))) :=
    Arith.blkIn_mono n3_blk fun x hx => List.mem_append_left _ hx
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wN3 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hB := held_edge (N := 6) (p := 6) (B := n4)
    (P := fun g d => Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI (fsN m0 fl i f)) [] g d ∧ Occ 912 m0 56 d)
    (by decide) rfl hA hnb hbl hm hpc n3_edge n3_cv
    (fun q hq => by rw [n4_bd] at hq; cases hq) (hh _ hm)
  exact .done _ ⟨_, hB⟩

/-- **The first `add`**, from `n4` to `s1`: the counter and `prod(flag, count, 1)`, at the frame's 248. -/
theorem n4_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i f : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 n4 (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i)
      (rF hzI (fsN m0 fl i f)) [] g d ∧ Occ 912 m0 56 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 s1
      (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI [(168, prod f (reg m0 .r8).toNat 0),
        (248, (cnt (reg m0 .r8).toNat fl i).add (prod f (reg m0 .r8).toNat 1))]) [] g d ∧ Occ 912 m0 248 d) g' st')
        st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  obtain ⟨areas, hcs⟩ := constsI h
  have hstd := regsI h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wN4 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := n4_regs
  obtain ⟨hF, hX⟩ := leaf_mv (F := 912) (N := 6) hC hA hA.p.1 hstd (blkIn_none (by decide) rfl) hm
    (callOk2_within n4_call) (by decide) id (by simpa [and_assoc] using n4_moved) (by simp) (fun _ _ h => h)
  rw [map_id_fs] at hF
  have hoc : Occ 912 m0 56 st1.data :=
    hX (f0 := cnt (reg m0 .r8).toNat fl i) (by simp) hA.p.2
  exact mv_add (hz := hzI) (A := n4) (B := s1) (N := 6) (p := 6) (od := 248) (os := 56) (ox := 80)
    (rest := [(168, prod f (reg m0 .r8).toNat 0)]) hadd hC hSr h.1.2.2.1 (by decide) hcs (by decide) (by decide) rfl
    (cnt_sorted _ fl i) (Placed.add_ne_nil_left (cnt_ne _ fl i) _) (by decide) hA hstd
    (fun _ => blkIn_none (by decide) rfl) hm hpc hF (fun t ht => Placed.RecOK.occ hoc ht) (by decide) (by decide)
    n4_call (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 (by simp)
    (fun d2 => alignI h hS (c := s1) (g := gC [] [] [] (n4.envAt k g st.data) d2) (show g 17 = _ from base17 hA) rfl
      (o := 56) (by omega))

/-- **The second `add`**, from `s1` to `s2`: `prod(flag, count, 0)` added; the counter after flag `i` at 248. -/
theorem s1_step (hp : Placed code k) (hadd : FormAddSpec rt Sr) (hSr : formAddStack Sr + 912 ≤ S)
    (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) {i : Nat} (hi : i < fl.length) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtF k 912 S σ0 m0 s1 (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i)
      (rF hzI [(168, prod fl[i] (reg m0 .r8).toNat 0),
        (248, (cnt (reg m0 .r8).toNat fl i).add (prod fl[i] (reg m0 .r8).toNat 1))]) [] g d ∧ Occ 912 m0 248 d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 s2
      (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i) (rF hzI [(248, cnt (reg m0 .r8).toNat fl (i + 1))]) [] g d ∧
        Occ 912 m0 248 d) g' st') st := by
  have hS : 912 ≤ S := by omega
  have hC := ctxI h hS
  obtain ⟨areas, hcs⟩ := constsI h
  have hstd := regsI h hS hA (by decide)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := s1_regs
  have hmv := s1_moved
  rw [Bool.and_eq_true] at hmv
  obtain ⟨hF, hX⟩ := leaf_mv (F := 912) (N := 6) hC hA hA.p.1 hstd (blkIn_none (by decide) rfl) hm
    (callOk2_within s1_call) (by decide) (fun o => if o = 248 then 56 else 80) (by simpa using ⟨hmv.2, hmv.1⟩)
    (by simp) (by simp)
  have hoc : Occ 912 m0 56 st1.data := hX (o := 248)
    (f0 := (cnt (reg m0 .r8).toNat fl i).add (prod fl[i] (reg m0 .r8).toNat 1)) (by simp) hA.p.2
  have := mv_add (hz := hzI) (A := s1) (B := s2) (N := 6) (p := 6) (od := 248) (os := 56) (ox := 80)
    (rest := []) hadd hC hSr h.1.2.2.1 (by decide) hcs (by decide) (by decide) rfl
    (FormRs.add_sorted (cnt_sorted _ fl i) _)
    (Placed.add_ne_nil_left (Placed.add_ne_nil_left (cnt_ne _ fl i) _) _) (by decide) hA hstd
    (fun _ => blkIn_none (by decide) rfl) hm hpc (rot hF) (fun t ht => Placed.RecOK.occ hoc ht) (by decide) (by decide)
    s1_call (by decide) (by decide +kernel) hr1 hr2 hr3 hr4 nofun (fun _ _ hq => nomatch hq)
  rw [cnt_succ _ hi]
  exact this

/-- **After flag `i`**, from `s2`: after the last to `q`, the counter at the frame's 272; else to the loop's head. -/
theorem s2_step (hp : Placed code k) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (hS : 912 ≤ S)
    {i : Nat} (hi : i < fl.length) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k 912 S σ0 m0 s2 (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i)
      (rF hzI [(248, cnt (reg m0 .r8).toNat fl (i + 1))]) [] g d ∧ Occ 912 m0 248 d) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtF k 912 S σ0 m0 q (fun g d => Held rt σ0 m0 912 (fun _ => True)
        (rF hzI [(272, cnt (reg m0 .r8).toNat fl fl.length)]) [] g d ∧ Occ 912 m0 272 d) g' st') ∨
      (i + 1 < fl.length ∧ ∃ g', AtF k 912 S σ0 m0 cL (fun g d => Held rt σ0 m0 912 (LG m0 fl.length (i + 1))
        (rF hzI [(24, cnt (reg m0 .r8).toNat fl (i + 1))]) [] g d ∧ Occ 912 m0 24 d) g' st')) st := by
  have hC := ctxI h hS
  obtain ⟨-, hl34, -⟩ := flags_len h
  obtain ⟨h25, h29⟩ : LG m0 fl.length i g := hA.p.1.2.1
  have hsub : (Sym.bin .sub .W64 (.var 29) (.lit 1)).eval (s2.envAt k g st.data) =
      BitVec.ofNat 64 (fl.length - (i + 1)) := by
    show BinOp.apply .sub .W64 (g 29) (BitVec.ofNat 64 1) = _
    rw [h29]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have htest : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0)).eval
      (s2.envAt k g st.data) = b → b = decide (i + 1 = fl.length) := fun {b} hb => by
    have := eq_test _ _ hb
    rw [hsub] at this
    cases b
    · symm
      rw [decide_eq_false_iff_not]
      intro he
      have h0 := this.mpr (by rw [he, Nat.sub_self])
      cases h0
    · symm
      rw [decide_eq_true_eq]
      have h0 := congrArg BitVec.toNat (this.mp rfl)
      simp only [BitVec.toNat_ofNat] at h0
      omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ?_), fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_), trivial⟩
  · have hc1 : (!(SBool.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0)).eval (s2.envAt k g st.data)) =
      true := hc.1
    have hne := htest (Bool.not_eq_true' _ ▸ hc1)
    have hlt : i + 1 < fl.length := by
      have : ¬i + 1 = fl.length := by simpa using hne.symm
      omega
    refine ⟨hlt, _, to_head h hS (A := s2) (by decide) (by decide) rfl hlt (o := 248) hA hm hpc s2_loop (by decide)
      (by decide) s2_lmoved (by omega) ⟨?_, hsub⟩⟩
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 25) = _
    rw [h25, show 8 * (i + 1) = 8 * i + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm (_ + _)]
    simp [BinOp.apply, low, ext]
  · have hc1 : (!(SBool.cmp .eq .W64 (.bin .sub .W64 (.var 29) (.lit 1)) (.lit 0)).eval (s2.envAt k g st.data)) =
      false := hc.1
    have he := htest (Bool.not_eq_false' _ ▸ hc1)
    have he : i + 1 = fl.length := by simpa using he.symm
    have := mv_edge (F := 912) (N := 6) (A := s2) (B := q) (p := 6) hC (by decide) rfl rfl (hz := hzI)
      (List.mem_singleton_self _) hA (regsI h hS hA (by decide)) (blkIn_none (by decide) rfl) hm hpc s2_q
      (edgeOk2_within s2_q) (by decide) (by decide +kernel) (fun _ => 272) (by simpa using s2_qmoved) (by simp)
      (by simp) (Q := fun _ => True) fun _ => trivial
    rw [← he]
    exact ⟨_, this⟩

/-- **The loop**, from its head before flag `i` to `q`: the whole counter at the frame's 272. -/
theorem loop (hp : Placed code k) (hmal : MallocSpec rt Sr) (hprod : ProdSpec rt Sr) (hadd : FormAddSpec rt Sr)
    (hSr : formAddStack Sr + 912 ≤ S) (h : MemoryIfAnyPre rt S H σ0 bP bL lP lL fl fA tA vs tv m0) (n : Nat) :
    ∀ i, i < fl.length → fl.length - i = n → ∀ g st,
      AtF k 912 S σ0 m0 cL (fun g d => Held rt σ0 m0 912 (LG m0 fl.length i)
        (rF hzI [(24, cnt (reg m0 .r8).toNat fl i)]) [] g d ∧ Occ 912 m0 24 d) g st →
      Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtF k 912 S σ0 m0 q
        (fun g d => Held rt σ0 m0 912 (fun _ => True) (rF hzI [(272, cnt (reg m0 .r8).toNat fl fl.length)]) [] g d ∧
          Occ 912 m0 272 d) g' st') st := by
  have hS : 912 ≤ S := by omega
  have hSr' : Sr + 912 ≤ S := by unfold formAddStack at hSr; omega
  induction n with
  | zero => intro i hi hn; omega
  | succ n ih =>
    intro i hi hn g st hA
    refine Eventually.bind (cL_step hp hprod hSr' h hi hA) fun st h1 => ?_
    obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.bind (p1_step hp hmal hSr' h hA) fun st ⟨g, hA⟩ => ?_
    refine Eventually.bind (p2_step hp h hS hA) fun st h1 => ?_
    obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.bind (n2_step hp hmal hSr' h (flag_word h hi).2 hA) fun st ⟨g, hA⟩ => ?_
    refine Eventually.bind (p3_step hp h hS hA) fun st h1 => ?_
    obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.bind (n3_step hp h hS hA) fun st ⟨g, hA⟩ => ?_
    refine Eventually.bind (n4_step hp hadd hSr h hA) fun st h1 => ?_
    obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.bind (s1_step hp hadd hSr h hi hA) fun st h1 => ?_
    obtain h1 | ⟨g, hA⟩ := h1
    · exact .done _ (.inl h1)
    refine Eventually.bind (s2_step hp h hS hi hA) fun st h1 => ?_
    rcases h1 with h1 | ⟨hlt, g, hA⟩
    · exact .done _ (.inr h1)
    · exact ih (i + 1) hlt (by omega) g st hA

end

end

end ProverAsm.Bus.X64.LayoutTables.MemoryIfAny
