module

public import ProverAsm.Bus.X64.LayoutOf.Fn.BcCuts
public import ProverAsm.Bus.X64.LayoutOf.Fn.Vec
public import ProverAsm.Bus.X64.LayoutOf.Body.Blocks
import ProverAsm.Heavy

/-!
# `bytecode_block`

`bcTo`: the closure's contract (`BcTo`), from `malloc`'s and `do_reserve_and_handle`'s: it writes the `Block` of the
separator, the index, the count and the bytecode's columns 3 to 15. It stops only where its callees stop, or at a failed
allocation.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Fn.Bc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Witness.LayoutOfClosure2
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.RawVec
open ProverAsm.Bus.X64.LayoutOf.Body
    (Blk Eff blks SpecTo BcTo vblk vblk_ne Al8 mal mal_ne null_test allocStop_of leafWord
  inRegions_append inRegions_one inRegions_nil Same off_off)
open ProverAsm.Bus.X64.LayoutOf.Bytecode (BlockPre BlockPost BlockCoordsAt blockLabel)
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

set_option Elab.async false

@[expose] public section

/-- The call. -/
def pm (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Pm :=
    ⟨rt, S, 64, σ, m, [(reg m .rdi, 40)], [], σ.live⟩

/-- The first 96 bytes at `q`: the separator, the index, the count. -/
def Hd (cnt : List UInt8) (q : BitVec 64) (d : DataMem) : Prop :=
  UsizeAt d q 0 ∧ UsizeAt d (off q 8) 4 ∧ UsizeAt d (off q 32) 4 ∧ BytesAt d (off q 64) cnt

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr lb : Nat} {σ : RtState} {cnt : List UInt8} {m : MachineData}
  {Stp : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem pm_ok (h : BlockPre rt S σ lb cnt m) (hS : 64 ≤ S) : (pm rt S σ m).Ok ∧
    ObjOk (pm rt S σ m) [(.rdi, 40), (.rdx, 32)] [1] := by
  obtain ⟨hrt, -, -, -, -, -, hm1, hm2, ⟨hr, hap⟩, hdf⟩ := h
  have h0 := hrt.1.1
  have h1 := hrt.1.2.1
  have hb : ∀ {a n}, OffStack m S a n ∧ (∀ i < n, ¬ σ.own (off a i)) ∧ GotApart a n → Mapped m.dmem a n →
      NoWrap a n ∧ ∀ x, InRange a n x → (m.dmem.get? x).isSome ∧ ¬ (pm rt S σ m).Src x ∧ ¬ scratchRet m S x ∧
        ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ x := fun {a n} ⟨⟨hnw, hoff⟩, ho, hg⟩ hm ↦ by
    refine ⟨hnw, fun x hx ↦ ?_⟩
    have hx' := hx
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    refine ⟨hm i hi, ?_, fun hs ↦ ?_, fun l hl j hj he ↦ hg l hl j hj (he ▸ hx')⟩
    · rintro (h | h | ⟨_, h, _⟩)
      · exact ho i hi h
      · exact not_isNone_of_isSome (hm i hi) h
      · exact nomatch h
    · have hw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
        unfold NoWrap
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h0]
        omega
      exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (a, n)) (b' := (rspOf m - BitVec.ofNat 64 S, S + 8))
        hnw hw hoff hx' hs
  have a1 := hb (hr _ List.mem_cons_self) hm1
  have a2 := hb (hr _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) hm2
  refine ⟨⟨hrt, hS, hdf, .rfl, fun a ha ↦ a1.2 a (inRegions_one.mp ha), fun a h ↦ (inRegions_nil h).elim⟩,
    ⟨fun b hb' ↦ ?_, hap, fun r hr' ↦ ?_⟩⟩
  · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl
    · exact ⟨Nat.succ_pos 39, a1.1, a1.2⟩
    · exact ⟨Nat.succ_pos 31, a2.1, a2.2⟩
  · rw [List.mem_singleton] at hr'
    subst hr'
    exact ⟨0, _, rfl, rfl, List.mem_singleton_self _⟩

/-- To the call of `malloc`. -/
theorem stepE (hp : Placed code k) (h : BlockPre rt S σ lb cnt m) (hmal : MallocSpec rt Sr) (hS : Sr + 64 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, AtO (pm rt S σ m) k 4 [1] c10 (fun g ↦ mal (g 19) 96)
      (fun g _ ↦ g 19 ≠ 0 → Al8 (g 19)) g st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨C, hob⟩ := pm_ok h (by omega)
  have hA := AtO.start (k := k) (syms := ["malloc"]) (ret := 10) (ro := [2]) (P := fun _ _ ↦ True) C hob
    (by decide) (cs := []) (bd := []) (by simp [CstOk]) (by simp) (by show 8 ≤ 64; decide)
    fun _ _ ↦ trivial
  refine At2.walk hp hA (cuts := [12, 26]) (jt := jumpTable code) wE ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine AtO.alloc (B := c10) (j := 19) (sz := 96) C hA hm hpc hmal hS okE ckE ?_ (by decide) (fun d2 ↦ ?_)
    fun _ _ hal _ ↦ hal
  · rw [show reg st1.data .rdi = _ from hm.regs .rdi _ rE]
    rfl
  · exact (List.append_nil _).symm

/-- The three coordinates written, to the call of `do_reserve_and_handle`. -/
theorem step10 (hp : Placed code k) (h : BlockPre rt S σ lb cnt m) (hst : ∀ st, AllocStop st → Stp st) (hS : 64 ≤ S)
    (hA : AtO (pm rt S σ m) k 4 [1] c10 (fun g ↦ mal (g 19) 96) (fun g _ ↦ g 19 ≠ 0 → Al8 (g 19)) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtO (pm rt S σ m) k 4 [1] c26 (fun g ↦ [(g 19, 96)])
      (fun g d ↦ Al8 (g 19) ∧ Hd cnt (g 19) d) g st) ∨ Stp st) st := by
  obtain ⟨C, hob⟩ := pm_ok h hS
  refine Eventually.bind (p := fun st ↦ Stp st ∨ ∃ g, AtO (pm rt S σ m) k 4 [1] c12 (fun g ↦ [(g 19, 96)])
    (fun g _ ↦ Al8 (g 19)) g st) ?_ fun st h' ↦ h'.elim (fun h ↦ .done _ (.inr h)) fun ⟨g, hA⟩ ↦ ?_
  · refine At2.walk hp hA (cuts := [12, 26]) (jt := jumpTable code) w10 ⟨rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (.inl (hst _ (allocStop_of hm hpc (.inl rfl)))),
        fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr ⟨_, AtO.edge (B := c12) (σs := []) C hA hm hpc ok10 ck10 fun σ' H ↦ ?_⟩),
        trivial⟩
    have hne : g 19 ≠ 0 := fun h ↦ Bool.noConfusion ((null_test (.var 19) hc.1).mp h)
    have hbl : mal (g 19) 96 = [(g 19, 96)] := mal_ne hne
    refine H.move (by show [(g 19, 96)].Perm _; rw [hbl]) ?_ fun _ hd ↦ H.box _ (fun _ _ _ ↦ rfl) hne
    have hl := H.live
    rw [hbl] at hl
    refine opIn_of (bl := [(g 19, 96)]) (ps := [(0, 0, 96)]) H.apart hl (fun q hq ↦ ?_) (List.pairwise_singleton _ _) ?_
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨_, rfl, Nat.le_refl 96, Nat.succ_pos 95⟩
    · show [(g 19, 96)] = [(off (g 19) 0, 96)]
      rw [off]
      simp
  refine At2.walk hp hA (cuts := [26]) (jt := jumpTable code) w12 ⟨trivial, trivial⟩
      ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ (.inl ⟨_, AtO.edge (B := c26) (σs := [(19, .ptr 4 0)]) C hA hm hpc ok12 ck12 fun σ' H ↦ ?_⟩)
  obtain ⟨-, σ1, H0⟩ := hA.p
  have hal := H0.box _ fun _ _ _ ↦ rfl
  have hb4 : (c12.regions g)[4]? = some (g 19, 96) := rfl
  have he : gOf [(19, .ptr 4 0)] (c12.envAt k g st.data) 19 = g 19 := by
    show (c12.envAt k g st.data).base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := c12.envAt k g st.data) hb4]
    exact BitVec.add_zero _
  have W : ∀ o v, (⟨4, o, 8, v⟩ : Write) ∈ ws3 → UsizeAt st1.data.dmem (off (g 19) o)
      (v.eval (c12.envAt k g st.data)).toNat := fun o v h ↦ by
    have hc := List.all_eq_true.mp wd12 _ h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ProverAsm.Bus.X64.usizeAt_of_bytes (ProverAsm.Bus.X64.word_at (env := c12.envAt k g st.data) hm hb4 hc.1.2
      fun t ht ↦ ?_)
    have := List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)
    rwa [beq_iff_eq] at this
  -- the count, unchanged since the entry
  have hcnt : BytesAt st.data.dmem (reg m .rdx) cnt := fun i hi ↦ by
    have hl : cnt.length = 32 := h.2.2.2.2.1
    have hx : InRange (reg m .rdx) 32 (reg m .rdx + BitVec.ofNat 64 i) := inRange_base (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := (hob.each (reg m .rdx, 32) (List.mem_cons_of_mem _ (List.mem_singleton_self _))).2.2 _ hx
    refine (H0.same h2 ?_).trans (h.2.2.2.2.2.1 i hi)
    rintro (hs | hs)
    · exact h3 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch hs)
    · obtain ⟨⟨hn1, -⟩, -⟩ := h.2.2.2.2.2.2.2.2.1.1 _ List.mem_cons_self
      obtain ⟨⟨hn2, -⟩, -⟩ := h.2.2.2.2.2.2.2.2.1.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      exact ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte (b := (reg m .rdi, 40)) (b' := (reg m .rdx, 32)) hn1 hn2
        ((List.pairwise_cons.mp h.2.2.2.2.2.2.2.2.1.2).1 _ (List.mem_singleton_self _)) (inRegions_one.mp hs) hx
  refine H.move (by show [(gOf _ _ 19, 96)].Perm [(g 19, 96)]; rw [he]) opIn_nil fun d hd ↦ ?_
  have hd' : Same st1.data.dmem d (g 19) (g 19) 96 := fun i hi ↦ hd _ (by
    show InRegions [(gOf _ _ 19, 96)] _
    rw [he]
    exact ⟨_, List.mem_singleton_self _, inRange_base hi⟩) inRegions_nil
  show Al8 (gOf _ _ 19) ∧ Hd cnt (gOf _ _ 19) d
  rw [he]
  have h0 := W 0 (.lit 0) (by decide)
  rw [show off (g 19) 0 = g 19 from BitVec.add_zero _] at h0
  refine ⟨hal, hd'.usize (by decide) h0, (hd'.shift (o := 8) (m := 8) (by decide)).usize (by decide)
    (W 8 (.lit 4) (by decide)), (hd'.shift (o := 32) (m := 8) (by decide)).usize (by decide)
        (W 32 (.lit 4) (by decide)),
    (hd'.shift (o := 64) (m := 32) (by decide)).bytes (fun i hi ↦ ?_) h.2.2.2.2.1.le⟩
  have hi32 : i < 32 := by rw [← h.2.2.2.2.1]; exact hi
  have hj : i / 8 < 4 := by omega
  have hw := ProverAsm.Bus.X64.bytes_of_usizeAt (W (64 + 8 * (i / 8)) (.load 2 (8 * (i / 8)) 8) (by
    have hj' : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
    rcases hj' with h | h | h | h <;> rw [h] <;> decide)) (i % 8) (by omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 64 + 8 * (i / 8) + i % 8 = 64 + i by omega, BitVec.ofNat_add,
    ← BitVec.add_assoc] at hw
  rw [off, hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show some (Sym.byteOf ((c12.envAt k g st.data).load 2 (8 * (i / 8)) 8) (i % 8)) = _
  rw [byteOf_load (by omega) (by decide), Env.base_eq (env := c12.envAt k g st.data) (b := g 3) (n := 32) rfl,
    show g 3 = reg m .rdx from hA.fixed.regs .rdx, show 8 * (i / 8) + i % 8 = i by omega]
  show some ((st.data.dmem.get? _).getD 0) = _
  rw [hcnt i hi]
  rfl

/-- The call of `do_reserve_and_handle`. -/
theorem step26 (hp : Placed code k) (h : BlockPre rt S σ lb cnt m) (hres : ResTo Stp rt Sr 32) (hS : Sr + 64 ≤ S)
    (hA : AtO (pm rt S σ m) k 4 [1] c26 (fun g ↦ [(g 19, 96)]) (fun g d ↦ Al8 (g 19) ∧ Hd cnt (g 19) d) g st) :
    Eventually (step1 Host.exe) (fun st ↦ (∃ g, AtO (pm rt S σ m) k 4 [1] c27 (fun g ↦ [(g 21, 32 * (g 20).toNat)])
      (fun g d ↦ 16 ≤ (g 20).toNat ∧ 32 * (g 20).toNat < 2 ^ 63 ∧ Al8 (g 21) ∧ Hd cnt (g 21) d) g st) ∨ Stp st) st := by
  obtain ⟨C, hob⟩ := pm_ok h (by omega)
  obtain ⟨s1, s2, s3, s4⟩ := C.stack
  have s4' : (pm rt S σ m).base.toNat = (rspOf m).toNat - 64 := s4
  have s1' : S ≤ (rspOf m).toNat := s1
  have s2' : (rspOf m).toNat + 8 ≤ 2 ^ 64 := s2
  have hr : rsOk 64 4 c26 = true := by decide +kernel
  have hb0 : (c26.regions g)[0]? = some ((pm rt S σ m).base, 72) := hA.reg0 hr
  refine At2.walk hp hA (cuts := [12]) (jt := jumpTable code) w26 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := rg26
  have ebase : (c26.envAt k g st.data).base 0 = (pm rt S σ m).base := Env.base_eq (env := c26.envAt k g st.data) hb0
  have hrdi : reg st1.data .rdi = off (pm rt S σ m).base 16 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ r1]
    show (c26.envAt k g st.data).base 0 + BitVec.ofInt 64 16 = _
    rw [ebase]
    rfl
  have hrsi : (reg st1.data .rsi).toNat = 3 := by rw [show reg st1.data .rsi = _ from hm.regs .rsi _ r2]; rfl
  have hrdx : (reg st1.data .rdx).toNat = 13 := by rw [show reg st1.data .rdx = _ from hm.regs .rdx _ r3]; rfl
  have hrcx : (reg st1.data .rcx).toNat = 8 := by rw [show reg st1.data .rcx = _ from hm.regs .rcx _ r4]; rfl
  have hr8 : (reg st1.data .r8).toNat = 32 := by rw [show reg st1.data .r8 = _ from hm.regs .r8 _ r5]; rfl
  have ha : (off (pm rt S σ m).base 16).toNat = (rspOf m).toNat - 48 := by
    rw [off, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hnw : NoWrap (off (pm rt S σ m).base 16) 16 := by unfold NoWrap; omega
  have hin : ∀ x : BitVec 64, InRange (off (pm rt S σ m).base 16) 16 x ↔
      (rspOf m).toNat - 48 ≤ x.toNat ∧ x.toNat < (rspOf m).toNat - 32 := fun x ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by omega), ha]
    omega
  have hmine : ∀ x, InRange (off (pm rt S σ m).base 16) 16 x → (pm rt S σ m).Mine x := fun x hx ↦ by
    have := (hin x).mp hx
    refine .inl ((NativeRustcX64.Sym.inRange_iff ?_).mpr ?_)
    · show (pm rt S σ m).base.toNat + 64 ≤ _
      omega
    · show (pm rt S σ m).base.toNat ≤ _ ∧ _ < (pm rt S σ m).base.toNat + 64
      omega
  have hw3 : UsizeAt st1.data.dmem (off (pm rt S σ m).base 16) 3 :=
    leafWord (st := st) (v := .lit 3) hm (List.all_eq_true.mp wd26 _ (by decide)) hb0
  have hwq : UsizeAt st1.data.dmem (off (off (pm rt S σ m).base 16) 8) (g 19).toNat := by
    rw [off_off]
    exact leafWord (st := st) (v := .var 19) hm (List.all_eq_true.mp wd26 _ (by decide)) hb0
  refine AtO.grown (B := c27) (n := 32) (keep := 3) (c := 3) (r := 0) (o := 16) (jc := 20) (jp := 21) (q := g 19)
    (a := off (pm rt S σ m).base 16) (rest := []) (Pc := fun c ↦ 16 ≤ c)
    (Pre := fun σ' m' ↦ (ReservePreFor 32 8 true rt Sr σ' ⟨BitVec.ofNat 64 3, g 19⟩ m' ∧
      (reg m' .rsi).toNat + (reg m' .rdx).toNat < 2 ^ 64 ∧
      32 * ProverAsm.Runtime.X64.Reserve.newCap (reg m' .rsi).toNat (reg m' .rdx).toNat
          (BitVec.ofNat 64 3).toNat 32 + 8 ≤
        2 ^ 63) ∧ (reg m' .rsi).toNat = 3 ∧ (reg m' .rdx).toNat = 13)
    C hA hm hpc (fun σ' m' hpre ↦ ?_) ok26 ck26 hS (by decide) hrdi (by rw [ebase]) (fun x ↦ ?_) (by decide)
    (fun x hx ↦ by omega) hmine .rfl (fun x hx ↦ (inRegions_nil hx).elim) (fun σ' H hrt hsp ↦ ?_) (fun d2 ↦ rfl)
    fun d2 d hcap hsz hal hcp _ ↦ ⟨hcap, hsz, hal, ?_⟩
  · refine (hres σ' _ m' hpre.1).mono fun st2 hs ↦ hs.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, ?_⟩
    unfold ReservePostFor at h3
    rw [hpre.2.1, hpre.2.2] at h3
    exact h3
  · constructor
    · rintro ⟨x', hx', b, sz, hb, h1, h2⟩
      rw [List.mem_singleton] at hx'
      subst hx'
      rw [show (c26.envAt k g st.data).regions[0]? = _ from hb0] at hb
      cases hb
      simp only at h1 h2
      exact (hin x).mpr (by omega)
    · intro hx
      have := (hin x).mp hx
      exact ⟨_, List.mem_singleton_self _, _, _, hb0, by simp only; omega, by simp only; omega⟩
  · have hoff : ∀ x, InRange (off (pm rt S σ m).base 16) 16 x → ¬ scratchRet st1.data Sr x := fun x hx hs ↦ by
      have := (hin x).mp hx
      have hle : Sr ≤ (rspOf st1.data).toNat := by rw [hsp, s4']; omega
      have := (ProverX64V3Clmul.KeccakGkr.scratchRet_iff hle (by rw [hsp, s4']; omega)).mp hs
      rw [hsp, s4'] at this
      omega
    obtain ⟨p1, p2, p3, p4, p5⟩ := H.rawPre C hsp hS (Nat.le_add_left 8 56) (c := 3) (n := 32) hnw
      (fun x hx ↦ ⟨hmine x hx, hoff x hx⟩) hw3 hwq fun b hb ↦ hb
    refine ⟨⟨⟨H.df, hrt, by rw [hrdi]; exact p1, by rw [hrsi]; exact Nat.le_refl 3, p2, fun _ ↦ ⟨hrcx, hr8⟩, ?_, ?_,
        ?_⟩,
      ?_, ?_⟩, hrsi, hrdx⟩
    · rw [hrdi]
      exact p3
    · rw [hrdi]
      exact p4
    · rw [hrdi]
      exact p5
    · omega
    · rw [hrsi, hrdx]
      decide
  · obtain ⟨σ1, H⟩ := hA.p.2
    have hH := hA.leaf C hr (lim := [(0, 0, 64)]) lm26 (by
      have := ok26
      simp only [callOk2, Bool.and_eq_true] at this
      exact this.1.1.1.1.2) hm H
    obtain ⟨-, h0, h1, h2, h3⟩ := hH.box _ fun _ _ _ ↦ rfl
    have hsame : Same st1.data.dmem d (g 19) _ 96 := fun i hi ↦ by
      refine (hcp i (by omega) (fun _ hx ↦ nomatch hx) (by omega)).trans ?_
      have hb := (hH.block_byte (a := g 19 + BitVec.ofNat 64 i) ⟨_, List.mem_singleton_self _, inRange_base hi⟩).1
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hb
      rw [hv]
      rfl
    exact ⟨hsame.usize (by decide) h0, (hsame.shift (o := 8) (m := 8) (by decide)).usize (by decide) h1,
      (hsame.shift (o := 32) (m := 8) (by decide)).usize (by decide) h2,
      (hsame.shift (o := 64) (m := 32) (by decide)).bytes h3 h.2.2.2.2.1.le⟩

/-- The other coordinates, the `Block`, and the return. -/
theorem step27 (hp : Placed code k) (h : BlockPre rt S σ lb cnt m) (hS : 64 ≤ S)
    (hA : AtO (pm rt S σ m) k 4 [1] c27 (fun g ↦ [(g 21, 32 * (g 20).toNat)])
      (fun g d ↦ 16 ≤ (g 20).toNat ∧ 32 * (g 20).toNat < 2 ^ 63 ∧ Al8 (g 21) ∧ Hd cnt (g 21) d) g st) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      BlockPost rt S σ lb cnt m st.data) st := by
  obtain ⟨C, hob⟩ := pm_ok h hS
  obtain ⟨σ1, H1⟩ := hA.p.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H1.box _ fun _ _ _ ↦ rfl
  have hB : AtO (pm rt S σ m) k 4 [1] d27 (fun g ↦ [(g 21, 32 * (g 20).toNat)]) (fun _ _ ↦ True) g st := by
    refine AtO.edge (B := d27) (σs := []) C hA hA.m hA.pc ok27 ck27 fun σ' H ↦ H.move .rfl ?_ fun _ _ ↦ trivial
    refine opIn_of (bl := [(g 21, 32 * (g 20).toNat)]) (ps := [(0, 0, 512)]) H.apart H.live (fun q hq ↦ ?_)
      (List.pairwise_singleton _ _) ?_
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨_, rfl, by simp only; omega, by decide⟩
    · show [(g 21, 512)] = [(off (g 21) 0, 512)]
      rw [off]
      simp
  refine At2.walk hp hB (cuts := [12, 26]) (jt := jumpTable code) w27 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨a1, a2, σ2, E, H⟩ := AtO.ret C hB hm hpc ckR
  refine ⟨a1, a2, σ2, (g 20).toNat, g 21, ?_⟩
  have hb1 : (d27.regions g)[1]? = some (reg m .rdi, 40) := by
    show some (g 5, 40) = _
    rw [show g 5 = reg m .rdi from hA.fixed.regs .rdi]
  have hb4 : (d27.regions g)[4]? = some (g 21, 512) := rfl
  have W1 : ∀ o v, (⟨1, o, 8, v⟩ : Write) ∈ wsP ++ wsB → UsizeAt st1.data.dmem (off (reg m .rdi) o)
      (v.eval (d27.envAt k g st.data)).toNat := fun o v h ↦ leafWord (st := st) hm (List.all_eq_true.mp wd27 _ h) hb1
  have W4 : ∀ o v, (⟨4, o, 8, v⟩ : Write) ∈ wsP ++ wsB → UsizeAt st1.data.dmem (off (g 21) o)
      (v.eval (d27.envAt k g st.data)).toNat := fun o v h ↦ leafWord (st := st) hm (List.all_eq_true.mp wd27 _ h) hb4
  have hlive := H.block (b := (g 21, 32 * (g 20).toNat)) (List.mem_singleton_self _)
  obtain ⟨g1, g2, g3, -, -, g6⟩ := H.apart.2.2 _ hlive
  -- the first 96 bytes are not written
  have hsame : Same st.data.dmem st1.data.dmem (g 21) (g 21) 96 := fun i hi ↦ by
    have hw : writesWithin w27.S0 lR = true := by
      have := ckR
      simp only [retCk, exitOk, Bool.and_eq_true] at this
      exact this.1.1.2
    refine hm.sameOutside_within hB.wf hw _ ?_
    have hblk : InRange (g 21) (32 * (g 20).toNat) (g 21 + BitVec.ofNat 64 i) := inRange_base (by omega)
    have hsrc := (H1.block_byte ⟨_, List.mem_singleton_self _, hblk⟩).2.2.2
    rintro ⟨q, hq, b, sz, hb, l1, l2⟩
    simp only [lR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (d27.envAt k g st.data).regions[0]? = _ from hB.reg0 rs27] at hb
      cases hb
      refine (C.mine (.inl ?_)).2.1 hsrc
      have hs := C.stack
      refine (NativeRustcX64.Sym.inRange_iff ?_).mpr ⟨by simp only at l1; omega, by simp only at l2; exact l2⟩
      have h8 : (pm rt S σ m).F = 64 := rfl
      omega
    · rw [show (d27.envAt k g st.data).regions[1]? = _ from hb1] at hb
      cases hb
      refine (C.mine (.inr (inRegions_one.mpr ?_))).2.1 hsrc
      refine (NativeRustcX64.Sym.inRange_iff ?_).mpr ⟨by simp only at l1; omega, by simp only at l2; exact l2⟩
      exact (hob.each _ List.mem_cons_self).2.1
    · rw [show (d27.envAt k g st.data).regions[4]? = _ from hb4] at hb
      cases hb
      simp only at l1
      rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by simp only at g6; omega)] at l1
      omega
  have hlb : (g 4).toNat = lb := (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans h.2.2.1
  have hp4 : (Sym.ptr 4 0).eval (d27.envAt k g st.data) = g 21 := by
    show (d27.envAt k g st.data).base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := d27.envAt k g st.data) hb4]
    exact BitVec.add_zero _
  have hz : ∀ a : BitVec 64, off a 0 = a := BitVec.add_zero
  have hcap := W1 0 (.var 20) (by simp [wsB])
  rw [hz] at hcap
  have hptr := W1 8 (.ptr 4 0) (by simp [wsB])
  rw [hp4] at hptr
  have hka := W1 24 (.var 4) (by simp [wsB])
  rw [show (Sym.var 4).eval (d27.envAt k g st.data) = g 4 from rfl, hlb] at hka
  have hro := W1 32 (.bin .shl .W64 (.lit 1) (.var 4)) (by simp [wsB])
  have hsh : ((Sym.bin .shl .W64 (.lit 1) (.var 4)).eval (d27.envAt k g st.data)).toNat = 2 ^ lb := by
    show (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (g 4)).toNat = _
    have key : ∀ l : Fin 64, (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 l.val)).toNat = 2 ^ l.val := by
      decide +kernel
    have hx : BitVec.ofNat 64 lb = g 4 := by rw [← hlb, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [← hx]
    exact key ⟨lb, h.2.2.2.1⟩
  rw [hsh] at hro
  have hfr := E.frame
  refine ⟨⟨⟨E.saved, fun p hp hm ↦ hfr.1 p (fun h ↦ hp (h.imp_right fun h ↦ (inRegions_nil h).elim)) hm⟩, hfr.2.1,
      hfr.2.2.1,
    hfr.2.2.2.1.mono fun a ha ↦ ?_, fun a ha ↦ ?_, hfr.2.2.2.2.2⟩, fun a ha ↦ ?_, E.hole, E.df, ?_, ⟨g1, g2, fun i hi ↦
      ⟨?_, (H.block_byte ⟨_, List.mem_singleton_self _, inRange_base hi⟩).2.1, fun hs ↦ ?_⟩⟩, hcap, hptr,
    W1 16 (.lit 16) (by simp [wsB]), h1, h2, g3, h3, hka, hro, hsame.usize (by decide) h4,
    (hsame.shift (o := 8) (m := 8) (by decide)).usize (by decide) h5,
    (hsame.shift (o := 32) (m := 8) (by decide)).usize (by decide) h6,
    (hsame.shift (o := 64) (m := 32) (by decide)).bytes h7 h.2.2.2.2.1.le, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rcases ha with ha | (ha | ha) | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl (inRegions_one.mp ha)))
    · exact (inRegions_nil ha).elim
    · exact .inr (.inr (.inr ha))
  · rcases hfr.2.2.2.2.1 a ha with ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact (inRegions_nil ha).elim
  · rcases hfr.2.2.2.2.1 a ha with ha | ha | ha
    · exact .inl ha
    · exact .inr ha
    · exact (inRegions_nil ha).elim
  · obtain ⟨r0, e1, e2⟩ := E.live
    exact e2.trans (.cons _ e1.symm)
  · rcases (H.block_byte ⟨_, List.mem_singleton_self _, inRange_base hi⟩).2.2.2 with ha | ha | ha
    · exact .inl ha
    · exact .inr (.inl ha)
    · exact (inRegions_nil ha).elim
  · exact (C.stack_byte hs).2.1 (H.block_byte ⟨_, List.mem_singleton_self _, inRange_base hi⟩).2.2.2
  · have := W4 (96 + 32 * s) (.lit 5)
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, by simp⟩))
    exact this
  · have := W4 (104 + 32 * s) (.lit (3 + s))
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs, by simp⟩))
    rwa [show ((Sym.lit (3 + s)).eval (d27.envAt k g st.data)).toNat = 3 + s from Nat.mod_eq_of_lt (by omega)] at this

/-- **`bytecode_block`'s contract.** -/
theorem bcTo (hp : Placed code k) (hst : ∀ st, AllocStop st → Stp st) (hmal : MallocSpec rt Sr)
    (hres : ResTo Stp rt Sr 32) (hS : Sr + 64 ≤ S) : BcTo Stp rt S := by
  intro σ lb cnt m h
  rw [show Kraken.label! blockLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (stepE hp h hmal hS) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bind (step10 hp h hst (by omega) hA) fun st h' ↦ h'.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  refine Eventually.bind (step26 hp h hres hS hA) fun st h' ↦ h'.elim (fun ⟨g, hA⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  exact (step27 hp h (by omega) hA).mono fun _ h ↦ .inl h

end

#guard_axioms bcTo

end ProverAsm.Bus.X64.LayoutOf.Fn.Bc
