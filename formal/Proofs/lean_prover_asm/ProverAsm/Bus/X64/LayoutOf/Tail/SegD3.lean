module

public import ProverAsm.Bus.X64.LayoutOf.Tail.SegD2
public import ProverAsm.Bus.X64.LayoutOf.Tail.Extend.Run
import ProverAsm.Heavy

/-!
# `layout_of`, directives 503 to 515: a table's read-count columns, and room for their blocks

`step503`: the call of `count_columns` through the vtable, whose slot 32 and whose slice are read-only regions of the
cuts. `step504`: `count` grows when it has no room.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutLayoutOf
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.RawVec (coreReserveSym ReservePreFor)
open ProverAsm.Runtime.X64.Reserve (newCap)
open ProverAsm.Bus.X64.LayoutOf.CountColumns (CountColumnsSpec)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 vblk leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Tail.Extend (ResCapTo)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The slice's address, a ghost. -/
def SlG [Kraken.Labels] (t : Nat) (g : Nat → BitVec 64) : Prop := g 111 = addrOf (ccT t).2.1

/-- The registers of the cut with the slot. -/
def rg503 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .ptr 9 (-32)), (.rbp, .ptr 2 0), (.r12, .ptr 0 512)]
def rgS4 (t : Nat) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .ptr 8 0), (.rdx, .lit (nT t)), (.rbp, .ptr 2 0),
  (.r12, .ptr 0 512)]

theorem po503 : ∀ t < 6, plusOk (c503 t) 9 [(110, 8)] rg503 ((c503 t).words ++ [⟨9, 0, 8, .label (ccT t).1⟩]) bdA [] =
    true ∧ (c503 t).words.all (fun w ↦ decide (w.r < 9) && lowSym 9 w.v) = true := by decide +kernel
theorem po504 : ∀ t < 6, plusOk (c504 t) 8 [(111, 8 * nT t)] (rgS4 t) (c504 t).words bdA [] = true ∧
    (c504 t).words.all (fun w ↦ decide (w.r < 8) && lowSym 8 w.v) = true := by decide +kernel
theorem rb504 : ∀ t < 6, rebOk (v504 t) [] bdA rg504 (ws504 t) = true := by decide +kernel
theorem s504_eq (t : Nat) : plusC (c504 t) [(111, 8 * nT t)] 567 (rgS4 t) (c504 t).words bdA [] = s504 t := rfl
theorem slice_len : ∀ t < 6, (usizes (colsT t)).length = 8 * nT t := by decide +kernel

end

public section

variable {rows : Vector Nat 6} {lb lm n n' t : Nat} {q : BitVec 64} {g0 g g' : Nat → BitVec 64}
  {hP hQ hC hR bl : List Blk} {d d' : DataMem}

theorem ccT_len : ∀ t < 6, (ccT t).2.2 = nT t := fun _ _ ↦ rfl

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k nb : Nat} {σ0 : RtState} {m0 : MachineData}
  {st st' : MachineState}

/-- The two aligned slots, in every environment with the frame at region 0. -/
theorem bd_ok (e : TailEnv Stp rt S Sc σ0 m0 k) {env : Env} (h : env.base 0 = (lz rt S σ0 m0).base) :
    ∀ q ∈ bdA, (q.1.eval env).toNat < q.2 := by
  obtain ⟨h1, h2, h3⟩ := e.base_al
  have h4 := (rspOf m0).isLt
  intro q hq
  simp only [bdA, List.mem_cons, List.not_mem_nil, or_false] at hq
  have key : ∀ o, o % 16 = 8 → o ≤ 912 → (off (lz rt S σ0 m0).base o).toNat % 2 ^ 4 = 0 := fun o ho ho' ↦ by
    rw [show off (lz rt S σ0 m0).base o = (lz rt S σ0 m0).base + BitVec.ofNat 64 o from rfl,
      NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hq with rfl | rfl
  · exact align_ok (e := 4) h (by decide) (key 248 (by decide) (by decide))
  · exact align_ok (e := 4) h (by decide) (key 488 (by decide) (by decide))

/-- The new region of `plusC`. -/
theorem plus_new {A : Cut2} {j n ret : Nat} {regs : List (Reg64 × Sym)} {ws : List Write} {bd : List (Sym × Nat)}
    {al : List (Sym × Nat × Int)} {d : MachineData} :
    ((plusC A [(j, n)] ret regs ws bd al).envAt k g d).base A.rs.length = g j := by
  refine Env.base_eq (n := n) ?_
  show ((plusC A [(j, n)] ret regs ws bd al).regions g)[A.rs.length]? = _
  rw [Cut.regions_get]
  show ((A.rs ++ [(j, n)])[A.rs.length]?).map _ = _
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- A register that stays. -/
theorem plus_reg {A : Cut2} {ex : List (Nat × Nat)} {ret : Nat} {regs : List (Reg64 × Sym)} {ws : List Write}
    {bd : List (Sym × Nat)} {al : List (Sym × Nat × Int)} {z : Pm} {wr : List Nat} {bA : (Nat → BitVec 64) → List Blk}
    {P : (Nat → BitVec 64) → DataMem → Prop} (hA : AtO z k nb wr A bA P g st) {r : Reg64} {v : Sym}
    (hr : A.S.reg r = some v) (hv : lowSym A.rs.length v = true) :
    reg st.data r = v.eval ((plusC A ex ret regs ws bd al).envAt k g st.data) :=
  (hA.m.regs r v hr).trans (plus_eval hv).symm

/-- **The call of `count_columns`.** -/
theorem step503 (e : TailEnv Stp rt S Sc σ0 m0 k) (hcc : CountColumnsSpec) (ht : t < 6)
    (hg : g 110 = off (addrOf (vtT t)) 32)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (c503 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q (t + 1) t g0 hP hQ hC hR) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k 9 [1] (s504 t)
      (fun _ ↦ tblB q hP hQ hC hR ++ bl) (fun g d ↦ TblP rows lb lm q (t + 1) t g0 hP hQ hC hR g d ∧ SlG t g) g' st1) ∨
        Stp st1) st := by
  obtain ⟨-, σh, Hh⟩ := hA.p
  have hfs := mem_fixed_slot (vt_image t ht)
  simp only at hfs
  have hrs : (c503 t).rs.length = 9 := rfl
  -- the slot as a region
  have hV : AtO (lz rt S σ0 m0) k (9 + 1) [1] (v503 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (TblP rows lb lm q (t + 1) t g0 hP hQ hC hR) g st := by
    have h0 : ((plusC (c503 t) [(110, 8)] 504 rg503 ((c503 t).words ++ [⟨9, 0, 8, .label (ccT t).1⟩]) bdA []).envAt
        k g st.data).base 0 = (lz rt S σ0 m0).base := (plus_base (Nat.succ_pos _)).trans (hA.b0 (by
      have : ∀ t < 6, rsOk 912 9 (c503 t) = true := by decide +kernel
      exact this t ht))
    have h9 : ((plusC (c503 t) [(110, 8)] 504 rg503 ((c503 t).words ++ [⟨9, 0, 8, .label (ccT t).1⟩]) bdA []).envAt
        k g st.data).base 9 = off (addrOf (vtT t)) 32 := plus_new.trans hg
    refine e.recut (ret := 504) (regs := rg503) hA rfl (po503 t ht).1 (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun w hw ↦ ?_)
      (bd_ok e h0) fun _ h ↦ nomatch h
    · obtain rfl := List.mem_singleton.mp hx
      show NoWrap (g 110) 8 ∧ ∀ a, InRange (g 110) 8 a → _
      rw [hg]
      exact ⟨e.img.noWrap hfs, fun a ha ↦ (e.img_same Hh hfs ha).2⟩
    · simp only [rg503, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact plus_reg hA rfl rfl
      · refine (hA.m.regs .rax (.label (vtT t)) rfl).trans ?_
        show addrOf (vtT t) = _ + BitVec.ofInt 64 (-32)
        rw [h9]
        show addrOf (vtT t) = addrOf (vtT t) + BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32)
        rw [BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0 by decide]
        exact (BitVec.add_zero _).symm
      · exact plus_reg hA rfl rfl
      · exact plus_reg hA rfl rfl
    · rcases List.mem_append.mp hw with hw | hw
      · have := List.all_eq_true.mp (po503 t ht).2 w hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact .inl ⟨hw, this.1, this.2⟩
      · obtain rfl := List.mem_singleton.mp hw
        refine .inr ⟨rfl, ?_⟩
        simp only [h9]
        have hs := ProverAsm.Bus.X64.usizeAt_of_wordAt (e.img.file.slot _ (vt_image t ht)) (BitVec.isLt _)
        rw [show off (off (addrOf (vtT t)) 32) 0 = off (addrOf (vtT t)) 32 from BitVec.add_zero _]
        exact ProverAsm.Bus.X64.UsizeAt.of_eq hs fun i hi ↦ (e.img_same Hh hfs (inRange_base hi)).1
  -- the call
  have hk := bAnd (kD t ht)
  refine Eventually.bind (p := fun st1 ↦ (∃ came g', AtO (lz rt S σ0 m0) k 10 [1] (v504 t)
    (fun _ ↦ came ++ (tblB q hP hQ hC hR ++ bl)) (fun G d ↦ came = [] ∧
      TblP rows lb lm q (t + 1) t g0 hP hQ hC hR G d ∧ SlG t G ∧ (G 112).toNat = nT t) g' st1) ∨ Stp st1) ?_
        fun st1 h1 ↦ ?_
  · refine At2.walk e.hp hV (cuts := []) (jt := J) (shape1 (shD t ht)) ⟨rfl, trivial⟩ ⟨fun st1 hh ↦ ?_, trivial⟩
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine AtO.callH (B := v504 t) (P' := fun came G d ↦ came = [] ∧ TblP rows lb lm q (t + 1) t g0 hP hQ hC hR G d ∧
      SlG t G ∧ (G 112).toNat = nT t) e.ok hV hm hpc (countTo hcc (cc_mem t ht)) hk.1 hk.2 e.hS (gv := []) .rfl
      (fun a h ↦ (inRegions_nil h).elim) (fun _ _ _ _ hb ↦ nomatch hb) .nil (fun a ha ↦ (inRegions_nil ha).elim)
      (fun a ⟨_, h, _⟩ ↦ nomatch h) (fun _ _ _ ↦ trivial) fun σ came d2 H ⟨h1, h2, h3⟩ hs _ d' hd' ↦ ⟨h1, ?_,
          show _ = _ from h2, h3⟩
    refine (H.box _ fun _ _ _ ↦ rfl).move (fun j hj ↦ ?_) fun y hy ↦ ?_
    · have : ∀ j ∈ tblG, j ≠ 111 ∧ j ≠ 112 := by decide
      obtain ⟨n1, n2⟩ := this j hj
      unfold gC
      rw [List.find?_cons_of_neg (by simp; omega), List.find?_cons_of_neg (by simp; omega), List.find?_nil,
        List.find?_nil]
      rfl
    · have hy' : InRegions (tblB q hP hQ hC hR ++ bl) y := inRegions_append.mpr (.inl hy)
      exact (hd' y (inRegions_append.mpr (.inr hy')) fun h ↦ (inRegions_nil h).elim).trans (hs y hy')
  rcases h1 with ⟨came, g1, hB⟩ | h
  swap
  · exact .done _ (.inr h)
  obtain ⟨rfl, -, hsl, hlen⟩ := hB.facts
  refine .done _ (.inl ?_)
  -- back to the plain cut, then the slice as a region
  obtain ⟨g2, kg, kh, hD⟩ := e.toCs (cs := []) (ret := 567) (regs := rg504) (ws := ws504 t) hB rfl
    (fun _ h ↦ nomatch h) (by decide) (rb504 t ht)
  replace hD : AtO (lz rt S σ0 m0) k 8 [1] (c504 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl) _ g2 st1 := hD
  have g111 : g2 111 = addrOf (ccT t).2.1 := (kh 111 (by decide)).trans hsl
  have hft : (addrOf (ccT t).2.1, 8 * nT t) ∈ layoutImage.fixed := by
    rw [← slice_len t ht]
    exact mem_fixed_table (cnt_image t ht).1
  obtain ⟨-, σ2, H2⟩ := hB.p
  have h0 : ((plusC (c504 t) [(111, 8 * nT t)] 567 (rgS4 t) (c504 t).words bdA []).envAt k g2 st1.data).base 0 =
      (lz rt S σ0 m0).base := (plus_base (Nat.succ_pos _)).trans (hD.b0 (by
    have : ∀ t < 6, rsOk 912 8 (c504 t) = true := by decide +kernel
    exact this t ht))
  have h8 : ((plusC (c504 t) [(111, 8 * nT t)] 567 (rgS4 t) (c504 t).words bdA []).envAt k g2 st1.data).base 8 =
      g2 111 := plus_new
  have hE := e.recut (ret := 567) (regs := rgS4 t) (ex := [(111, 8 * nT t)]) (ws := (c504 t).words) (bd := bdA)
    (al := []) hD rfl (po504 t ht).1 (fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      show NoWrap (g2 111) (8 * nT t) ∧ ∀ a, InRange (g2 111) (8 * nT t) a → _
      rw [g111]
      exact ⟨e.img.noWrap hft, fun a ha ↦ (e.img_same H2 hft ha).2⟩) (fun x hx ↦ by
      simp only [rgS4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact plus_reg hD rfl rfl
      · refine (hD.m.regs .rax (.var 111) rfl).trans ?_
        show g2 111 = _ + BitVec.ofInt 64 0
        rw [h8]
        exact (BitVec.add_zero _).symm
      · refine (hD.m.regs .rdx (.var 112) rfl).trans (BitVec.eq_of_toNat_eq ?_)
        show (g2 112).toNat = (BitVec.ofNat 64 (nT t)).toNat
        rw [kh 112 (by decide), hlen, ofNat_toNat']
        have : ∀ t < 6, nT t < 2 ^ 64 := by decide
        exact this t ht
      · exact plus_reg hD rfl rfl
      · exact plus_reg hD rfl rfl) (fun w hw ↦ by
      have := List.all_eq_true.mp (po504 t ht).2 w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact .inl ⟨hw, this.1, this.2⟩) (bd_ok e h0) fun _ h ↦ nomatch h
  rw [s504_eq] at hE
  refine ⟨g2, weak hE fun d ⟨_, hd, _⟩ ↦ ⟨hd.move (fun j hj ↦ ?_) fun _ _ ↦ rfl, g111⟩⟩
  have : ∀ j ∈ tblG, 40 ≤ j := by decide
  by_cases h : j < 90
  · exact kg j (this j hj) h
  · exact kh j (by omega)

/-- The test for room in `count`. -/
theorem room_test {env : Env} {b : Bool} (h : (cRoom t).eval env = b) (ht : t < 6)
    (hle : (env.vars 51).toNat ≤ (env.vars 49).toNat) :
    (env.vars 49).toNat - (env.vars 51).toNat < nT t ↔ b = true := by
  have hn : nT t < 2 ^ 64 := by
    have : ∀ t < 6, nT t < 2 ^ 64 := by decide
    exact this t ht
  rw [← h]
  have e1 : (env.vars 49 - env.vars 51).toNat = (env.vars 49).toNat - (env.vars 51).toNat := BitVec.toNat_sub_of_le hle
  have e2 : (BitVec.ofNat 64 (nT t)).toNat = nT t := ofNat_toNat' hn
  simp only [cRoom, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, Bool.and_eq_true,
      Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, BitVec.ult_eq_decide, decide_eq_false_iff_not, e1, e2]
  constructor
  · intro h
    exact ⟨by omega, fun h' ↦ by
      have := congrArg BitVec.toNat h'
      rw [e1, e2] at this
      omega⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 (BitVec.eq_of_toNat_eq (by rw [e1, e2]; omega))

/-- The words of `count`'s header at the call. -/
@[expose] def cW : List Write := [⟨0, 336, 8, .var 49⟩, ⟨0, 344, 8, .var 50⟩]
theorem wd504 : ∀ t < 6, cW.all (wordOk [] [] (s504 t).toCut (s504 t).toCut (leafS (rE t) 0)) = true := by
  decide +kernel
theorem rs504 : ∀ t < 6, rsOk 912 9 (s504 t) = true := by decide +kernel
theorem wE (ht : t < 6) : run code J [515] (s504 t).i (s504 t).S = some [⟨[(cRoom t, true)], leafS (rE t) 0,
    .call resLabelD 567⟩, ⟨[(cRoom t, false)], leafS (rE t) 1, .at 515⟩] := shape2 (shE t ht)
theorem res_label : resLabelD = coreReserveSym := by decide +kernel

/-- With `m` places free in `count`. -/
@[expose] def TblR (rows : Vector Nat 6) (lb lm : Nat) (q : BitVec 64) (t : Nat) (g0 : Nat → BitVec 64)
    (hP hQ hC hR : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  TblP rows lb lm q (t + 1) t g0 hP hQ hC hR g d ∧ SlG t g ∧ (accD rows lb lm t).2.2.length + nT t ≤ (g 49).toNat

/-- **The growth of `count`.** -/
theorem grow504 (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ResCapTo Stp rt Sc 40) (ht : t < 6) {h1 : List Blk}
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s504 t)
      (fun _ ↦ tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl)
      (fun g' d ↦ g' = g ∧ TblP rows lb lm q (t + 1) t g0 hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR g d ∧
        ArrAt BlkAt 40 d (g 50) (accD rows lb lm t).2.2 h1) g st)
    (hm : Match ((s504 t).envAt k g st.data) (leafS (rE t) 0) st'.data)
    (hpc : Stop.Ok ((s504 t).envAt k g st.data) k st' (.call coreReserveSym (s567 t).i))
    (hlt : (g 49).toNat - (g 51).toNat < nT t) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ g', AtO (lz rt S σ0 m0) k 9 [1] (s567 t)
      (fun g' ↦ (g' 50, 40 * (g' 49).toNat) :: (hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl)) (fun g' d ↦
        (∀ j, j ≠ 49 → j ≠ 50 → g' j = g j) ∧ (accD rows lb lm t).2.2.length + nT t ≤ (g' 49).toNat ∧
        (g' 49).toNat ≤ blkCap ∧ Al8 (g' 50) ∧ ArrAt BlkAt 40 d (g' 50) (accD rows lb lm t).2.2 h1 ∧
        ∀ y, InRegions (hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl) y → d.get? y = st.data.dmem.get? y) g' st1) ∨
          Stp st1) st' := by
  obtain ⟨-, hF, -⟩ := hA.facts
  obtain ⟨hc1, ⟨⟨hh1, hh2, hh3, hh4⟩, -⟩, hc3⟩ := hF.count
  replace hc3 : (g 51).toNat = (accD rows lb lm t).2.2.length := hc3
  have hroom := (accD_room (rows := rows) (lb := lb) (lm := lm) ht).2.2
  have hcl : (colsT t).length = nT t := (cnt_image t ht).2.1
  rw [hcl] at hroom
  have hr := rs504 t ht
  have hb0 := hA.b0 hr
  have hR0 : ((s504 t).regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 hr
  have hk := bAnd (kE0 t ht)
  have r : ∀ {x : Reg64 × Sym}, x ∈ [(Reg64.rdi, Sym.ptr 0 336), (.rsi, .var 51), (.rdx, .lit (nT t)), (.rcx, .lit 8),
      (.r8, .lit 40)] → reg st'.data x.1 = x.2.eval ((s504 t).envAt k g st.data) := fun h ↦
    hm.regs _ _ (regs_get (gE t ht) h)
  have hrdi : reg st'.data .rdi = off (lz rt S σ0 m0).base 336 :=
    reg_ptr hm 336 (regs_get (gE t ht) (q := (.rdi, .ptr 0 336)) (by simp)) hb0
  have hrsi : (reg st'.data .rsi).toNat = (accD rows lb lm t).2.2.length := by
    rw [r (x := (.rsi, .var 51)) (by simp)]
    exact hc3
  have hrdx : (reg st'.data .rdx).toNat = nT t := by
    rw [r (x := (.rdx, .lit (nT t))) (by simp)]
    exact ofNat_toNat' (by omega)
  have hrcx : (reg st'.data .rcx).toNat = 8 := by rw [r (x := (.rcx, .lit 8)) (by simp)]; rfl
  have hr8 : (reg st'.data .r8).toNat = 40 := by rw [r (x := (.r8, .lit 40)) (by simp)]; rfl
  have hw1 : UsizeAt st'.data.dmem (off (lz rt S σ0 m0).base 336) (g 49).toNat :=
    leafWord (st := st) (r := 0) (o := 336) (v := .var 49) hm (List.all_eq_true.mp (wd504 t ht) _ (by simp [cW])) hR0
  have hw2 : UsizeAt st'.data.dmem (off (off (lz rt S σ0 m0).base 336) 8) (g 50).toNat := by
    rw [off_off]
    exact leafWord (st := st) (r := 0) (o := 344) (v := .var 50) hm (List.all_eq_true.mp (wd504 t ht) _ (by simp [cW]))
      hR0
  have hnum := slot_num e.ok (o := 336) (n := 16) (by show 336 + 16 ≤ 912; decide) (Nat.succ_pos 15)
  have hmine : ∀ x, InRange (off (lz rt S σ0 m0).base 336) 16 x → (lz rt S σ0 m0).Mine x := fun x hx ↦
    e.mine (o := 336) (n := 16) (by decide) (by decide) hx
  have hcap : (BitVec.ofNat 64 (g 49).toNat).toNat = (g 49).toNat := ofNat_toNat' (g 49).isLt
  have hnc : newCap (accD rows lb lm t).2.2.length (nT t) (g 49).toNat 40 ≤ 1024 ∧
      (accD rows lb lm t).2.2.length + nT t ≤ newCap (accD rows lb lm t).2.2.length (nT t) (g 49).toNat 40 := by
    unfold newCap
    simp only [show ¬ (40 = 1) by decide, ite_false]
    omega
  have hbl : (tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl).Perm (vblk (g 50) 40 (g 49).toNat ++
      (hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl)) := by
    show (tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl).Perm (bufB (g 50) 40 (g 49).toNat ++ _)
    exact List.perm_iff_count.mpr fun y ↦ by simp only [tblB, List.count_append]; omega
  refine AtO.grown (B := s567 t) (n := 40) (keep := (accD rows lb lm t).2.2.length) (c := (g 49).toNat) (r := 0)
    (o := 336) (jc := 49) (jp := 50) (q := g 50) (a := off (lz rt S σ0 m0).base 336)
    (rest := hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl)
    (Pc := fun c ↦ (accD rows lb lm t).2.2.length + nT t ≤ c ∧
      c ≤ newCap (accD rows lb lm t).2.2.length (nT t) (BitVec.ofNat 64 (g 49).toNat).toNat 40)
    (bl' := fun g' ↦ (g' 50, 40 * (g' 49).toNat) :: (hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl))
    (Pre := fun σ' m' ↦ (ReservePreFor 40 8 true rt Sc σ' ⟨BitVec.ofNat 64 (g 49).toNat, g 50⟩ m' ∧
      (reg m' .rsi).toNat + (reg m' .rdx).toNat < 2 ^ 64 ∧
      40 * newCap (reg m' .rsi).toNat (reg m' .rdx).toNat (BitVec.ofNat 64 (g 49).toNat).toNat 40 + 8 ≤ 2 ^ 63) ∧
        (reg m' .rsi).toNat = (accD rows lb lm t).2.2.length ∧ (reg m' .rdx).toNat = nT t)
    e.ok hA hm hpc (fun σ' m' hpre ↦ ?_) hk.1 hk.2 e.hS (by decide) hrdi (congrArg (· + BitVec.ofNat 64 336) hb0)
    (fun x ↦ e.lim (o := 336) (n := 16) hA hr (by decide) (by decide)) (g 49).isLt (fun c h ↦ by
      have : 0 < nT t := by omega
      omega) hmine hbl (fun x hx ↦ (inRegions_nil hx).elim) (fun σ' H hrt hsp ↦ ?_) (fun d2 ↦ rfl)
      fun d2 d hcp hsz hal hby hrs ↦ ?_
  · refine (hres σ' _ m' hpre.1).mono fun st2 hs ↦ hs.imp_left fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, ?_⟩
    simp only [hpre.2.1, hpre.2.2] at a3
    exact a3
  · obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre e.ok hsp e.hS (by show 8 ≤ 912; decide) (c := (g 49).toNat) (n := 40)
      (a := off (lz rt S σ0 m0).base 336) hnum.1 (fun x hx ↦ ⟨hmine x hx, (e.ok.slot_off hsp e.hS (o := 336) (n := 16)
        (by decide) (by show 336 + 16 ≤ 912; decide) (by decide)).2 x hx |>.2⟩) hw1 hw2 fun b hb ↦
        hbl.mem_iff.mpr (List.mem_append_left _ hb)
    refine ⟨⟨⟨H.df, hrt, by rw [hrdi]; exact p1, by rw [hrsi, hcap]; exact hh1, p2, fun _ ↦ ⟨hrcx, hr8⟩, ?_, ?_, ?_⟩,
      ?_, ?_⟩, hrsi, hrdx⟩
    · rw [hrdi]
      exact p3
    · rw [hrdi]
      exact p4
    · rw [hrdi]
      exact p5
    · omega
    · rw [hrsi, hrdx, hcap]
      omega
  · obtain ⟨-, σ1, H⟩ := hA.p
    have hlm : limF.all (limOk 912 9 [1] (s504 t)) = true := by
      have : ∀ t < 6, limF.all (limOk 912 9 [1] (s504 t)) = true := by decide +kernel
      exact this t ht
    have hH := hA.leaf e.ok hr hlm (by
      have := hk.1
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2) hm H
    have hall : ∀ y, InRegions (tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl) y →
        st'.data.dmem.get? y = st.data.dmem.get? y := fun y hy ↦ by
      obtain ⟨-, σ2, H2⟩ := hA.snap.p
      have hH2 := hA.snap.leaf e.ok hr hlm (by
        have := hk.1
        simp only [callOk2, Bool.and_eq_true] at this
        exact this.1.1.1.1.2) hm H2
      exact (hH2.box _ fun _ _ _ ↦ rfl).2 y hy fun h ↦ (inRegions_nil h).elim
    obtain ⟨-, -, D1⟩ := hH.box _ fun _ _ _ ↦ rfl
    rw [hcap] at hcp
    refine ⟨fun j h1 h2 ↦ ?_, hcp.1, hcp.2.trans hnc.1, hal, D1.move blkE_movable (fun i hi ↦ ?_) (fun a ha ↦
      hrs a ?_ inRegions_nil), fun y hy ↦ (hrs y hy inRegions_nil).trans (hall y
        ((inRegions_perm hbl).mpr (inRegions_append.mpr (.inr hy))))⟩
    · unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp; omega), List.find?_cons_of_neg (by simp; omega),
          List.find?_nil]
      rfl
    · refine (hby i hi (fun _ hx ↦ nomatch hx) ?_).trans ?_
      · have := hcp.1
        omega
      · have hin : InRegions (tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl) (g 50 + BitVec.ofNat 64 i) :=
          (inRegions_perm hbl).mpr (inRegions_append.mpr (.inl ⟨_, mem_bufB (by omega), inRange_base (by
            show i < 40 * (g 49).toNat
            omega)⟩))
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hH.block_byte hin).1
        rw [hv]
        rfl
    · obtain ⟨b, hb, hx⟩ := ha
      exact ⟨b, by simp only [List.mem_append, hb, true_or, or_true], hx⟩

/-- **504 to 515**: `count` has room for the table's blocks. -/
theorem step504 (e : TailEnv Stp rt S Sc σ0 m0 k) (hres : ResCapTo Stp rt Sc 40) (ht : t < 6)
    (hA : AtO (lz rt S σ0 m0) k 9 [1] (s504 t) (fun _ ↦ tblB q hP hQ hC hR ++ bl)
      (fun g d ↦ TblP rows lb lm q (t + 1) t g0 hP hQ hC hR g d ∧ SlG t g) g st) :
    Eventually (step1 Host.exe) (fun st1 ↦ (∃ hC' g', AtO (lz rt S σ0 m0) k 9 [1] (s515 t)
      (fun _ ↦ tblB q hP hQ hC' hR ++ bl) (TblR rows lb lm q t g0 hP hQ hC' hR) g' st1) ∨ Stp st1) st := by
  obtain ⟨hF, hsl⟩ := hA.facts
  obtain ⟨hc1, ⟨⟨hh1, hh2, hh3, hh4⟩, h1, rfl, harr⟩, hc3⟩ := hF.count
  replace hc3 : (g 51).toNat = (accD rows lb lm t).2.2.length := hc3
  have hle : (((s504 t).envAt k g st.data).vars 51).toNat ≤ (((s504 t).envAt k g st.data).vars 49).toNat := by
    show (g 51).toNat ≤ (g 49).toNat
    rw [hc3]
    exact hh1
  refine At2.walk e.hp hA (cuts := [515]) (jt := J) (wE ht) ⟨rfl, trivial, trivial⟩ ⟨fun st1 hh ↦ ?_, fun st1 hh ↦ ?_,
    trivial⟩
  · have hlt := (room_test hh.2.1.1 ht hle).mpr rfl
    obtain ⟨hm, hpc⟩ := holds_get hh
    rw [res_label] at hpc
    have hA' : AtO (lz rt S σ0 m0) k 9 [1] (s504 t) (fun _ ↦ tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR ++ bl)
        (fun g' d ↦ g' = g ∧ TblP rows lb lm q (t + 1) t g0 hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR g d ∧
          ArrAt BlkAt 40 d (g 50) (accD rows lb lm t).2.2 h1) g st := by
      refine weak hA.snap fun d ⟨h2, h3⟩ ↦ ⟨h2, ?_⟩
      have hag : Agr (tblB q hP hQ (h1 ++ bufB (g 50) 40 (g 49).toNat) hR) st.data.dmem d := fun y hy ↦
        h3 y (inRegions_append.mpr (.inl hy)) fun h ↦ (inRegions_nil h).elim
      refine ⟨hF.move (fun _ _ ↦ rfl) hag, ?_⟩
      have hb : BufAt BlkAt 40 st.data.dmem (g 49).toNat (g 50) (accD rows lb lm t).2.2 (h1 ++ bufB (g 50) 40
        (g 49).toNat) := ⟨⟨hh1, hh2, hh3, hh4⟩, h1, rfl, harr⟩
      obtain ⟨-, h1', he, harr'⟩ := hb.move blkE_movable fun y hy ↦ hag y (by
        obtain ⟨b, hb, hx⟩ := hy
        exact ⟨b, by simp only [tblB, List.mem_append] at hb ⊢; tauto, hx⟩)
      rw [List.append_cancel_right he]
      exact harr'
    refine Eventually.bind (grow504 e hres ht hA' hm hpc hlt) fun st2 h ↦ ?_
    rcases h with ⟨g1, hB⟩ | h
    swap
    · exact .done _ (.inr h)
    have hB := hB.cst
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := hB.facts
    obtain ⟨-, σ2, H2⟩ := hB.p
    have hnz : 0 < (g1 49).toNat := by
      have : ∀ t < 6, 0 < nT t := by decide
      have := this t ht
      omega
    obtain ⟨-, -, hne, -⟩ := H2.apart.2.2 _ (H2.block (b := (g1 50, 40 * (g1 49).toNat)) List.mem_cons_self)
    have hone : bufB (g1 50) 40 (g1 49).toNat = [(g1 50, 40 * (g1 49).toNat)] := ite_eq_right (by omega)
    have hpm : (tblB q hP hQ (h1 ++ bufB (g1 50) 40 (g1 49).toNat) hR ++ bl).Perm ((g1 50, 40 * (g1 49).toNat) ::
        (hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] ++ bl)) := by
      rw [hone]
      exact List.perm_iff_count.mpr fun y ↦ by
        simp only [tblB, List.count_append, List.count_cons, List.count_nil]; omega
    refine At2.walk e.hp hB (cuts := [515]) (jt := J) (shape1 (shF t ht)) ⟨trivial, trivial⟩ ⟨fun st3 hh ↦ ?_, trivial⟩
    obtain ⟨hm3, hpc3⟩ := holds_get hh
    refine .done _ (.inl ⟨h1 ++ bufB (g1 50) 40 (g1 49).toNat, _, edgeN (B := s515 t) (op' := []) e.ok rfl hB hm3 hpc3
      (kF t ht) hpm rfl fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    rw [gOf_nil]
    have hB1 := H.box d fun y hy _ ↦ hd y ((inRegions_perm hpm).mpr hy) fun h ↦ (inRegions_nil h).elim
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hB1
    show TblR rows lb lm q t g0 hP hQ _ hR g1 d
    have hcnt : VgB 49 (accD rows lb lm t).2.2 (h1 ++ bufB (g1 50) 40 (g1 49).toNat) g1 d := by
      refine ⟨w3, ⟨⟨by omega, ?_, hne, w4⟩, h1, rfl, w5⟩, (congrArg BitVec.toNat (w1 51 (by decide) (by decide))).trans
        hc3⟩
      exact Nat.lt_of_le_of_lt w3 (by decide)
    have ho : ∀ {l : List Blk}, l ⊆ hP ++ hQ ++ h1 ++ hR ++ [(q, 288)] → Agr l st.data.dmem d := fun hl y ⟨b, hb, hy⟩ ↦
      w6 y (inRegions_append.mpr (.inl ⟨b, hl hb, hy⟩))
    have gg : ∀ j ∈ tblG, j ≠ 49 → j ≠ 50 → g1 j = g j := fun j _ ↦ w1 j
    refine ⟨⟨kd_move hF.kd fun j hj ↦ ?_, hF.push.move (gg 43 (by decide) (by decide) (by decide)) (gg 44 (by decide)
      (by decide) (by decide)) (gg 45 (by decide) (by decide) (by decide)) (ho fun b hb ↦ ?_), hF.pull.move (gg 46
      (by decide) (by decide) (by decide)) (gg 47 (by decide) (by decide) (by decide)) (gg 48 (by decide) (by decide)
      (by decide)) (ho fun b hb ↦ ?_), hcnt, ?_, (gg 94 (by decide) (by decide) (by decide)).trans hF.g94, (gg 95
      (by decide) (by decide) (by decide)).trans hF.g95, (gg 93 (by decide) (by decide) (by decide)).trans hF.g93⟩,
      (w1 111 (by decide) (by decide)).trans hsl, w2⟩
    · have : ∀ j ∈ [42, 70, 71, 72, 73, 74, 75], j ≠ 49 ∧ j ≠ 50 := by decide
      exact w1 j (this j hj).1 (this j hj).2
    · simp only [List.mem_append, hb, true_or]
    · simp only [List.mem_append, hb, true_or, or_true]
    · rw [w1 94 (by decide) (by decide)]
      refine hF.prs.move pairE_movable (fun i hi ↦ ho (l := [(q, 288)]) (fun b hb ↦ List.mem_append_right _ hb) _
        (inRegions_one.mpr ?_)) (ho fun b hb ↦ by simp only [List.mem_append, hb, true_or, or_true])
      rw [List.length_drop, prs_len] at hi
      show InRange q 288 (off (g 94) i)
      rw [hF.g94, off_off]
      exact inRange_base (by omega)
  · have hge : ¬ (g 49).toNat - (g 51).toNat < nT t := fun h ↦ Bool.noConfusion ((room_test hh.2.1.1 ht hle).mp h)
    obtain ⟨hm, hpc⟩ := holds_get hh
    refine .done _ (.inl ⟨h1 ++ bufB (g 50) 40 (g 49).toNat, _, edgeN (B := s515 t) (op' := []) e.ok rfl hA hm hpc
      (kE1 t ht) .rfl rfl fun σ H ↦ ⟨opIn_nil, fun d hd ↦ ?_⟩⟩)
    obtain ⟨w1, w2⟩ := H.box d fun y hy _ ↦ hd y hy fun h ↦ (inRegions_nil h).elim
    rw [gOf_nil]
    exact ⟨w1, w2, show (accD rows lb lm t).2.2.length + nT t ≤ (g 49).toNat by omega⟩

end

#guard_axioms step503
#guard_axioms grow504
#guard_axioms step504

end ProverAsm.Bus.X64.LayoutOf.Tail
