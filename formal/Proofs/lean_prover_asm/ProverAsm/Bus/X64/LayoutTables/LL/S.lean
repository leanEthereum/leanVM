module

public import ProverAsm.Bus.X64.LayoutTables.LL.Exit

/-!
# `layout_limb`: the sum's runs

From the array (`cR`) to the return, for each of the three arrays: the `add`s (`l_first`, `l_next`), the drop glue
of the emptied array (`l_glue`) and the return with the sum (`exit_rec`, `sum_copy`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.LL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverX64V3Clmul.Verifier.LayoutLayoutLimb

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa Si : Nat} {σ0 : RtState} {e o miss : Option Nat} {m0 : MachineData}
  {P : (Nat → BitVec 64) → Prop}

/-- **The return with the sum**, from `cG [true, true, false]`. -/
theorem g110_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {f : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cG [true, true, false])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 f m0) st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG110 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hb0 := (std_cut h (ctx h hS) hA (by decide) h22).regsOk.frame' (k := k) (d := st.data)
  exact exit_rec h hS (c := cG [true, true, false]) (by decide) (od := 216) (by decide)
      (by decide) hA h22 hm hpc g110_exit
    (by decide) g110_un
    (sum_copy (by decide) hA hm hb0 g110_un g110_res (by decide))

/-- **The drop glue**, from the last `cS` of `[true, true, false]` to `cG`. -/
theorem s110_glue {Si : Nat} (hp : Placed code k) (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S)
    (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {f : FormRs} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 2 [true, true, false] 268)
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (cG [true, true, false])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS110_2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_glue hid hSi h72 h hP (A := cS 2 [true, true, false] 268) (B := cG [true, true, false]) (by decide)
      (by decide) rfl rfl rfl
    (by decide) (fs := [(216, f)]) (by simp) hA hm hpc s110_2_call (by decide +kernel) (by decide +kernel)
    s110_2_regs.1 s110_2_regs.2 s110_2_it (by decide) (by simp [s110_2_mv])

/-- **The return with the sum**, from `cG [true, true, true]`. -/
theorem g111_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {f : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cG [true, true, true])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 f m0) st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG111 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hb0 := (std_cut h (ctx h hS) hA (by decide) h22).regsOk.frame' (k := k) (d := st.data)
  exact exit_rec h hS (c := cG [true, true, true]) (by decide) (od := 216) (by decide)
      (by decide) hA h22 hm hpc g111_exit
    (by decide) g111_un
    (sum_copy (by decide) hA hm hb0 g111_un g111_res (by decide))

/-- **The drop glue**, from the last `cS` of `[true, true, true]` to `cG`. -/
theorem s111_glue {Si : Nat} (hp : Placed code k) (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S)
    (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {f : FormRs} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 3 [true, true, true] 268)
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (cG [true, true, true])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS111_3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_glue hid hSi h72 h hP (A := cS 3 [true, true, true] 268) (B := cG [true, true, true]) (by decide)
      (by decide) rfl rfl rfl
    (by decide) (fs := [(216, f)]) (by simp) hA hm hpc s111_3_call (by decide +kernel) (by decide +kernel)
    s111_3_regs.1 s111_3_regs.2 s111_3_it (by decide) (by simp [s111_3_mv])

/-- **The return with the sum**, from `cG [false, false, true]`. -/
theorem g001_step (hp : Placed code k) (h : LayoutLimbPre rt S σ0 e o miss m0) (hS : 544 ≤ S) {f : FormRs}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cG [false, false, true])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 f m0) st := by
  have h22 := hA.p.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wG001 ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ?_, trivial⟩
  have hb0 := (std_cut h (ctx h hS) hA (by decide) h22).regsOk.frame' (k := k) (d := st.data)
  exact exit_rec h hS (c := cG [false, false, true]) (by decide) (od := 216) (by decide)
      (by decide) hA h22 hm hpc g001_exit
    (by decide) g001_un
    (sum_copy (by decide) hA hm hb0 g001_un g001_res (by decide))

/-- **The drop glue**, from the last `cS` of `[false, false, true]` to `cG`. -/
theorem s001_glue {Si : Nat} (hp : Placed code k) (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S)
    (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {f : FormRs} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 3 [false, false, true] 268)
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtLL k S σ0 m0 (cG [false, false, true])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(216, f)] hzS) [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS001_3 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_glue hid hSi h72 h hP (A := cS 3 [false, false, true] 268) (B := cG [false, false, true]) (by decide)
      (by decide) rfl rfl rfl
    (by decide) (fs := [(216, f)]) (by simp) hA hm hpc s001_3_call (by decide +kernel) (by decide +kernel)
    s001_3_regs.1 s001_3_regs.2 s001_3_it (by decide) (by simp [s001_3_mv])

/-- **The first `add`**, from `cR [true, true, false]`. -/
theorem r110_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F F2 : FormRs} (hl : F.terms.length ≤ 1)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [true, true, false])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((64, F) :: [(96, F2)]) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 1 [true, true, false] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([(96, F2)] ++ [(216, ({} : FormRs).add F)]) hzS)
          [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wR110 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_first hadd hSa h hP (A := cR [true, true, false]) (B := cS 1 [true, true, false] 255) (by decide) (by decide)
      (by decide) rfl rfl
    (by decide) (by simp) (by simp) (by omega) hA (blkIn_short (by decide) rfl) hm hpc r110_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r110_regs.1 r110_regs.2 r110_mv (by simp [r110_un])

/-- **The first `add`**, from `cR [true, true, true]`. -/
theorem r111_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F F2 F3 : FormRs} (hl : F.terms.length ≤ 1)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [true, true, true])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((64, F) :: [(96, F2), (128, F3)]) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 1 [true, true, true] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([(96, F2), (128, F3)] ++ [(216, ({} : FormRs).add F)]) hzS)
          [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wR111 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_first hadd hSa h hP (A := cR [true, true, true]) (B := cS 1 [true, true, true] 255) (by decide) (by decide)
      (by decide) rfl rfl
    (by decide) (by simp) (by simp) (by omega) hA (blkIn_short (by decide) rfl) hm hpc r111_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r111_regs.1 r111_regs.2 r111_mv (by simp [r111_un])

/-- **The first `add`**, from `cR [false, false, true]`. -/
theorem r001_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F : FormRs} (hl : F.terms.length ≤ 1)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [false, false, true])
        (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((128, F) :: []) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 3 [false, false, true] 268)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([] ++ [(216, ({} : FormRs).add F)]) hzS) [] g d) g' st') st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wR001 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_first hadd hSa h hP (A := cR [false, false, true]) (B := cS 3 [false, false, true] 268) (by decide)
      (by decide) (by decide) rfl rfl
    (by decide) (by simp) (by simp) (by omega) hA (blkIn_short (by decide) rfl) hm hpc r001_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r001_regs.1 r001_regs.2 r001_mv rfl

/-- **The `add` of element 1**, from `cS 1 [true, true, false] 255`. -/
theorem s110_1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F f : FormRs} {rest : List (Nat × FormRs)}
    (hrest : rest = []) (hfs : f.Sorted) (hl : (f.add F).terms.length ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 1 [true, true, false] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((96, F) :: (rest ++ [(216, f)])) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 2 [true, true, false] 268)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, f.add F)]) hzS) [] g d) g' st') st := by
  subst hrest
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS110_1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_next hadd hSa h hP (A := cS 1 [true, true, false] 255) (B := cS 2 [true, true, false] 268) (by decide)
      (by decide) (by decide) rfl rfl
    (by decide) (by simp) (by simp) hfs hl hA (blkIn_short (by decide) rfl) hm hpc s110_1_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s110_1_regs s110_1_mv.2 s110_1_mv.1 rfl

/-- **The `add` of element 1**, from `cS 1 [true, true, true] 255`. -/
theorem s111_1_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F f F3 : FormRs} {rest : List (Nat × FormRs)}
    (hrest : rest = [(128, F3)]) (hfs : f.Sorted) (hl : (f.add F).terms.length ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 1 [true, true, true] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((96, F) :: (rest ++ [(216, f)])) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 2 [true, true, true] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, f.add F)]) hzS) [] g d) g' st') st := by
  subst hrest
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS111_1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_next hadd hSa h hP (A := cS 1 [true, true, true] 255) (B := cS 2 [true, true, true] 255) (by decide)
      (by decide) (by decide) rfl rfl
    (by decide) (by simp) (by simp) hfs hl hA (blkIn_short (by decide) rfl) hm hpc s111_1_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s111_1_regs s111_1_mv.2 s111_1_mv.1
        (by simp [s111_1_un])

/-- **The `add` of element 2**, from `cS 2 [true, true, true] 255`. -/
theorem s111_2_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (h : LayoutLimbPre rt S σ0 e o miss m0) (hP : PK P) {F f : FormRs} {rest : List (Nat × FormRs)}
    (hrest : rest = []) (hfs : f.Sorted) (hl : (f.add F).terms.length ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cS 2 [true, true, true] 255)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ((128, F) :: (rest ++ [(216, f)])) hzS) [] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtLL k S σ0 m0 (cS 3 [true, true, true] 268)
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL (rest ++ [(216, f.add F)]) hzS) [] g d) g' st') st := by
  subst hrest
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wS111_2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  exact l_next hadd hSa h hP (A := cS 2 [true, true, true] 255) (B := cS 3 [true, true, true] 268) (by decide)
      (by decide) (by decide) rfl rfl
    (by decide) (by simp) (by simp) hfs hl hA (blkIn_short (by decide) rfl) hm hpc s111_2_call
    (by decide +kernel) (by decide +kernel) (by decide +kernel) s111_2_regs s111_2_mv.2 s111_2_mv.1 rfl

omit [Host] in
theorem len1 {f F : FormRs} {n : Nat} (hf : f.terms.length ≤ n) (hF : F.terms.length ≤ 1) :
    (f.add F).terms.length ≤ n + 1 := (Tables.FormRs.add_length_le _ _).trans (by omega)

/-- The sum's records from the array's records, of height `0` at 160 and 216. -/
theorem held_hzS {Q : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)} {g : Nat → BitVec 64} {d : MachineData}
    (hF : Held rt σ0 m0 544 Q (rL fs) [] g d) (hfs : ∀ q ∈ fs, q.1 + 24 ≤ 160) :
    Held rt σ0 m0 544 Q (rL fs hzS) [] g d :=
  Held.setHz hF fun o ho => .inr ⟨fun q hq he => by
    have := hfs q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> omega, fun q hq => by simp at hq⟩

/-- **The sum `[1, 1, 0]`**, from the array to the return. -/
theorem run110 (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {F1 F2 : FormRs} (hl1 : F1.terms.length ≤ 1) (hl2 : F2.terms.length ≤ 1) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [true, true, false])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(64, F1), (96, F2)]) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 ((({} : FormRs).add F1).add F2) m0) st := by
  have hS : 544 ≤ S := by omega
  have hA0 := hA.withP (held_hzS hA.p (by simp))
  refine Eventually.bind (r110_step hp hadd hSa h hP hl1 hA0) fun st1 hx => ?_
  rcases hx with hx | ⟨g1, hA1⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s110_1_step hp hadd hSa h hP (rest := []) rfl
    (FormRs.add_sorted FormRs.empty_sorted _) (len1 (len1 (n := 0) (by simp) hl1) hl2 |>.trans (by omega)) hA1)
    fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s110_glue hp hid hSi h72 h hP hA2) fun st3 hx => ?_
  obtain ⟨g3, hA3⟩ := hx
  exact g110_step hp h hS hA3

/-- **The sum `[1, 1, 1]`**, from the array to the return. -/
theorem run111 (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {F1 F2 F3 : FormRs} (hl1 : F1.terms.length ≤ 1) (hl2 : F2.terms.length ≤ 1)
    (hl3 : F3.terms.length ≤ 1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [true, true, true])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL [(64, F1), (96, F2), (128, F3)]) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (((({} : FormRs).add F1).add F2).add F3) m0) st := by
  have hS : 544 ≤ S := by omega
  have hA0 := hA.withP (held_hzS hA.p (by simp))
  refine Eventually.bind (r111_step hp hadd hSa h hP hl1 hA0) fun st1 hx => ?_
  rcases hx with hx | ⟨g1, hA1⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s111_1_step hp hadd hSa h hP (rest := [(128, F3)]) rfl
    (FormRs.add_sorted FormRs.empty_sorted _) (len1 (len1 (n := 0) (by simp) hl1) hl2 |>.trans (by omega)) hA1)
    fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s111_2_step hp hadd hSa h hP (rest := []) rfl
    (FormRs.add_sorted (FormRs.add_sorted FormRs.empty_sorted _) _)
    (len1 (len1 (len1 (n := 0) (by simp) hl1) hl2) hl3 |>.trans (by omega)) hA2) fun st3 hx => ?_
  rcases hx with hx | ⟨g3, hA3⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s111_glue hp hid hSi h72 h hP hA3) fun st4 hx => ?_
  obtain ⟨g4, hA4⟩ := hx
  exact g111_step hp h hS hA4

/-- **The sum `[0, 0, 1]`**, from the array to the return. -/
theorem run001 (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 544 ≤ S)
    (hid : IntoIterDropEmptySpec Si) (hSi : Si + 544 ≤ S) (h72 : 72 ≤ Si) (h : LayoutLimbPre rt S σ0 e o miss m0)
    (hP : PK P) {F3 : FormRs} (hl3 : F3.terms.length ≤ 1) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtLL k S σ0 m0 (cR [false, false, true])
      (fun g d => Held rt σ0 m0 544 (PL m0 P) (rL ([] ++ [(128, F3)])) [] g d) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 (({} : FormRs).add F3) m0) st := by
  have hS : 544 ≤ S := by omega
  have hA0 := hA.withP (held_hzS hA.p (by simp))
  refine Eventually.bind (r001_step hp hadd hSa h hP hl3 hA0) fun st1 hx => ?_
  rcases hx with hx | ⟨g1, hA1⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (s001_glue hp hid hSi h72 h hP hA1) fun st2 hx => ?_
  obtain ⟨g2, hA2⟩ := hx
  exact g001_step hp h hS hA2

end

end

end ProverAsm.Bus.X64.LayoutTables.LL
