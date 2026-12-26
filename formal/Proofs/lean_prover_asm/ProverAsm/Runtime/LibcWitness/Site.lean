module

public import ProverAsm.Runtime.LibcWitness.PairJob
public import ProverAsm.Runtime.Late
public import ProverAsm.Runtime.Hole

/-!
# The witness's dispatch site

`siteCode`, the site of the witness host, from its opening store on. `site_open`: it meets `QuietOpen`, the call of `drain` seen from `view`.
`site_wait`: after `drain` it meets `QuietWait`: it closes the present count of `Pool::entry` with `lock xadd` and loads `Pool::exited` until
the counts are equal. It has no `slot` and no `priv`: it keeps its pointers in callee-saved registers.
-/

@[expose] public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

/-- The address of the site's instruction `i`. -/
abbrev sa (i : Nat) : Int64 := Host.addrOf (siteAt + i)

theorem site_at {i : Nat} {d : Directive} (hi : i < 16) (h : siteCode[i]? = some d) : host.prog[siteAt + i]? = some d :=
  (host_site.1 i hi).trans h

theorem site_drain : sa 8 ≠ Kraken.label! drainLabel := by
  obtain ⟨i, h1, h2⟩ := Option.map_eq_some_iff.1 host_site.2.2.2
  rw [label_eq_addrOf h1]
  exact fun h ↦ of_decide_eq_true h2 h.symm

/-- The loop's label is at the load after it. -/
theorem sa11 : sa 11 = sa 12 := (host_site.2.1 11 (by decide)).trans (Eq.trans (by decide) (host_site.2.1 12 (by decide)).symm)

/-- Two places of the site. -/
theorem sa_ne {i j : Nat} (hi : i < 16) (hj : j < 16)
    (h : Int64.ofNat (0x600000 + 4 * (i - if 11 < i then 1 else 0)) ≠ Int64.ofNat (0x600000 + 4 * (j - if 11 < j then 1 else 0))) : sa i ≠ sa j := by
  unfold sa
  rw [host_site.2.1 i hi, host_site.2.1 j hj]
  exact h

theorem s_128 : (128 : Int64).toBitVec = 128#64 := by decide
theorem s_256 : (256 : Int64).toBitVec = 256#64 := by decide
theorem s_384 : (384 : Int64).toBitVec = 384#64 := by decide

/-- A word at a byte of its range does not depend on the memory below it. -/
theorem put_in {d d' : DataMem} {a v q : BitVec 64} (h : InRange a 8 q) : (put d a v).get? q = (put d' a v).get? q := by
  unfold put
  rw [get?_storeInt_in _ (by decide) h, get?_storeInt_in _ (by decide) h]

theorem exeAt {k : Nat} {d : Directive} (h : host.prog[k]? = some d) : Host.exe.program[k]? = some { directive := d, size := Host.layout.size k } := by
  rw [Host.exe_getElem?, h]; rfl

theorem step_mono {Rd Wr Rd' Wr' : BitVec 64 → Prop} {P Q : MachineState → Prop} {s : MachineState} (hr : ∀ q, Rd q → Rd' q) (hw : ∀ q, Wr q → Wr' q)
    (hp : ∀ s, P s → Q s) (h : step1In Host.exe Rd Wr s P) : step1In Host.exe Rd' Wr' s Q := allIn_mono hr hw hp _ h

/-- An instruction has a size. -/
theorem host_size (k : Nat) (i : Instr) (h : host.prog[k]? = some (.instr i)) : 0 < Host.layout.size k := by
  unfold Kraken.Layout.size
  rw [show Host.prog[k]? = _ from h]
  exact Host.layout.instrSize_pos k

/-- **The sequential view of the call of `drain`**: the site's state `o` at its opening store, after the store and the call. -/
def view (o : MachineData) : MachineData :=
  { o with regs := o.regs.set64 .rsp (rspOf o - 8#64), dmem := put (put o.dmem (reg o .rbx + 256#64) 0#64) (rspOf o - 8#64) (sa 9).toBitVec }

/-- The site between its opening store and `drain`. -/
structure SiteJ (p : BitVec 64) (m : MachineData) (st : MachineState) : Prop where
  df : st.data.df = false
  rdi : reg st.data .rdi = p
  sv : ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g
  map : Mapped st.data.dmem (rspOf m) 8
  gen : ∀ q, InRange p 8 q → st.data.dmem.get? q = m.dmem.get? q
  at_ : (st.pc = sa 8 ∧ rspOf st.data = rspOf m + 8#64) ∨
    (st.pc = Kraken.label! drainLabel ∧ rspOf st.data = rspOf m ∧ ∀ q, InRange (rspOf m) 8 q → st.data.dmem.get? q = m.dmem.get? q)

/-- One instruction, the call of `drain`, is left. -/
def siteμ (st : MachineState) : Nat := if st.pc = sa 8 then 1 else 0

/-- `Pool::entry` is closed with the count in RAX. -/
def Shut (p : BitVec 64) (s : MachineData) : Prop :=
  (reg s .rax).toNat < entryClosed ∧ WordAt s.dmem (p + BitVec.ofNat 64 poolEntry) 8 (entryClosed + (reg s .rax).toNat)

/-- The site while it waits. -/
structure SiteI (p : BitVec 64) (m : MachineData) (st : MachineState) : Prop where
  df : st.data.df = false
  rsp : rspOf st.data = rspOf m + 8#64
  sv : ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g
  map : ∀ q, Counts p q → (st.data.dmem.get? q).isSome
  at_ : ((st.pc = sa 9 ∨ st.pc = sa 10 ∧ reg st.data .rax = 0x8000000000000000#64) ∧
      ∃ k < entryClosed, WordAt st.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 k) ∨
    (Shut p st.data ∧ (st.pc = sa 12 ∨ (st.pc = sa 13 ∧ (reg st.data .rcx = reg st.data .rax → Waited p (reg st.data .rax).toNat st.data.dmem)) ∨
      (st.pc = sa 14 ∧ (st.data.status.zf = true → Waited p (reg st.data .rax).toNat st.data.dmem)))) ∨
    (st.pc = sa 15 ∧ ∃ j, Waited p j st.data.dmem)

theorem word8 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v = (BitVec.ofNat 64 v).toNat := by
  have : v < 2 ^ 64 := by rw [← h.2]; exact wordOf_lt_pow _ _ 8
  rw [BitVec.toNat_ofNat]; omega

section
variable {p : BitVec 64} (hp : p.toNat + 640 ≤ 2 ^ 64)
include hp

/-- **The site meets `QuietOpen`**, from its opening store `o`. -/
theorem site_open {rt : Runtime} {S T : Nat} {wp : BitVec 64} {σ : RtState} {o : MachineData} (hT : 0 < T) (hrbx : reg o .rbx = p) (hrdi : reg o .rdi = p)
    (hrcx : reg o .rcx = 0#64) (hdf : o.df = false) (hsp : S + 136 ≤ (rspOf o).toNat) (hm : Mapped o.dmem (rspOf o - 8#64) 8)
    (hcl : ∃ v, entryClosed ≤ v ∧ WordAt o.dmem (p + BitVec.ofNat 64 poolEntry) 8 v)
    (hs : ∀ q, InRange (rspOf o - 8#64) 8 q → ¬ InRange p poolBytes q ∧ ¬ InRange wp (workerBytes * T) q)
    (hw : ∀ q, InRange wp (workerBytes * T) q → ¬ InRange p poolBytes q) (hwn : NoWrap wp (workerBytes * T)) :
    QuietOpen Host.exe rt S T wp σ (fun _ ↦ False) (fun _ ↦ False) ⟨o, sa 7⟩ (view o) (SiteJ p (view o)) siteμ := by
  have hrsp : rspOf (view o) = rspOf o - 8#64 := rfl
  have hrdi' : reg (view o) .rdi = p := hrdi
  have hlt := (rspOf o).isLt
  have hen : ∀ q, InRange (p + 256#64) 8 q → InRange p poolBytes q := fun q h ↦ by unfold InRange poolBytes at *; bv_omega
  have hge : ∀ q, InRange p 8 q → InRange p poolBytes q := fun q h ↦ by unfold InRange poolBytes at *; omega
  have hret : ∀ q, InRange (rspOf o - 8#64) 8 q → scratchRet (view o) (S + drainFrame) q := fun q h ↦ by
    unfold scratchRet drainFrame; rw [hrsp]; unfold InRange at *; bv_omega
  -- The view changes the open word and the return address.
  have hv : ∀ q, ¬ InRange (p + 256#64) 8 q → ¬ InRange (rspOf o - 8#64) 8 q → (view o).dmem.get? q = o.dmem.get? q := fun q h1 h2 ↦
    (put_out h2).trans (put_out (by rw [hrbx]; exact h1))
  have harr : ∀ {i j n : Nat}, i < T → j + n ≤ workerBytes → ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i + j)) n q →
      InRange wp (workerBytes * T) q := fun {i j n} hi hj q hq ↦ by
    have hle : workerBytes * i + workerBytes ≤ workerBytes * T := by
      have := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      rwa [Nat.mul_succ] at this
    unfold NoWrap at hwn
    have := wp.isLt
    have hb : workerBytes = 24 := rfl
    by_cases hn : n = 0
    · subst hn; exact absurd hq (Nat.not_lt_zero _)
    have e := toNat_add_ofNat wp (workerBytes * i + j) (by omega)
    rw [inRange_iff (by rw [e]; omega), e] at hq
    rw [inRange_iff (by omega)]
    omega
  have hgen : ∀ q, InRange p 8 q → (view o).dmem.get? q = o.dmem.get? q := fun q h ↦
    hv q (fun h' ↦ by unfold InRange at h h'; bv_omega) fun h' ↦ (hs q h').1 (hge q h)
  refine ⟨by rw [hrdi']; exact hcl, ?_, fun q _ h2 _ h3 _ ↦ hv q (by rw [hrdi'] at h3; exact h3) fun h ↦ h2 (hret q h), fun q h ↦ ?_, fun i h0 hi ↦ ?_,
    fun st d hJ ho ↦ ?_, fun st hJ ↦ ?_, fun st hJ hpc _ _ ↦ ?_⟩
  · -- The opening store.
    rw [hrdi']
    obtain ⟨v, -, hcl⟩ := hcl
    refine store_step (site_at (i := 7) (by decide) rfl) (a := p + 256#64) (disp_addr (v := p) hrbx (by rw [s_256])) hcl.1
      (by unfold NoWrap; bv_omega) (fun q h ↦ h) ?_
    have e : ({ o with dmem := put o.dmem (p + 256#64) (o.regs.get64 .rcx) } : MachineData) = { o with dmem := put o.dmem (p + 256#64) 0#64 } := by
      rw [show o.regs.get64 .rcx = 0#64 from hrcx]
    rw [e]
    refine ⟨put_word o.dmem (p + 256#64) 0#64, hdf, hrdi, fun g hg ↦ ?_, fun i hi ↦ put_kept _ _ _ _ (hm i hi), fun q hq ↦ ?_, .inl ⟨rfl, ?_⟩⟩
    · cases g <;> first | rfl | (exact absurd hg (by decide))
    · exact (put_out fun h' ↦ by unfold InRange at hq h'; bv_omega).trans (hgen q hq).symm
    · show rspOf o = rspOf o - 8#64 + 8#64
      bv_omega
  · by_cases h1 : InRange (p + 256#64) 8 q
    · obtain ⟨v, -, hcl⟩ := hcl
      exact Mapped.isSome_of_inRange hcl.1 h1
    · by_cases h2 : InRange (rspOf o - 8#64) 8 q
      · exact Mapped.isSome_of_inRange hm h2
      · rwa [← hv q h1 h2]
  · have hq : ∀ {j n : Nat}, j + n ≤ workerBytes → ∀ q, InRange (wp + BitVec.ofNat 64 (workerBytes * i + j)) n q → (view o).dmem.get? q = o.dmem.get? q :=
      fun hj q hq ↦ hv q (fun h ↦ hw q (harr hi hj q hq) (hen q h)) fun h ↦ (hs q h).2 (harr hi hj q hq)
    have e1 : ∀ {v : Nat}, WordAt (view o).dmem (onceAddr wp i) 4 v ↔ WordAt o.dmem (onceAddr wp i) 4 v := fun {v} ↦
      ⟨fun h ↦ h.of_agree fun k hk ↦ (hq (j := workerOnce) (n := 4) (by decide) _ (inRange_ofNat hk (by decide))).symm,
        fun h ↦ h.of_agree fun k hk ↦ hq (j := workerOnce) (n := 4) (by decide) _ (inRange_ofNat hk (by decide))⟩
    have e2 : threadOf (view o).dmem wp i = threadOf o.dmem wp i := by
      unfold threadOf
      exact congrArg _ (wordOf_congr fun k hk ↦ hq (j := workerThread) (n := 8) (by decide) _ (inRange_ofNat hk (by decide)))
    exact ⟨fun h ↦ ⟨e1.1 h, e2.symm⟩, fun h h' ↦ absurd (e1.2 h') h⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJ
    have hk : ∀ q, InRange (rspOf o - 8#64) 8 q → d.get? q = st.data.dmem.get? q := fun q hq ↦ ho.1 q (.inr (.inr (.inl (hret q hq))))
    refine ⟨⟨h1, h2, h3, fun i hi ↦ ?_, fun q hq ↦ (ho.1 q (.inr (.inr (.inr (.inl (by rw [hrdi']; exact hq)))))).trans (h5 q hq), ?_⟩, Nat.le_refl _⟩
    · exact (hk _ (inRange_ofNat hi (by decide))).symm ▸ h4 i hi
    · exact h6.imp_right fun ⟨a, b, c⟩ ↦ ⟨a, b, fun q hq ↦ (hk q hq).trans (c q hq)⟩
  · obtain ⟨h1, h2, h3, h4, h5, ⟨a, b⟩ | ⟨a, b, c⟩⟩ := hJ
    rotate_left
    · exact .inl ⟨a, b, h2.trans hrdi'.symm⟩
    -- The call of `drain`.
    refine .inr (.inl ⟨(onceAddr wp 0, 4), ⟨0, hT, .inr (.inl rfl)⟩, ?_⟩)
    obtain ⟨s, pc⟩ := st
    dsimp only at a b h1 h2 h3 h4 h5
    subst a
    have hb : rspOf s - 8#64 = rspOf (view o) := by rw [b]; bv_omega
    refine call_at (site_at (i := 8) (by decide) rfl) hb h4 (by unfold NoWrap; rw [hrsp]; bv_omega) (fun q h ↦ .inr h) ⟨⟨h1, h2, fun g hg ↦ ?_, fun i hi ↦
      put_kept _ _ _ _ (h4 i hi), fun q hq ↦ (put_out fun h ↦ (hs q h).1 (hge q hq)).trans (h5 q hq), .inr ⟨rfl, rfl, fun q hq ↦ put_in hq⟩⟩, ?_⟩
    · refine Eq.trans ?_ (h3 g hg)
      cases g <;> first | rfl | (exact absurd hg (by decide))
    · unfold siteμ
      rw [ite_eq_left rfl, ite_eq_right site_drain.symm]
      exact Nat.one_pos
  · obtain ⟨h1, -, -, -, h5, ⟨a, -⟩ | ⟨-, -, c⟩⟩ := hJ
    · exact absurd (a.symm.trans hpc) site_drain
    · refine ⟨h1, fun q hq ↦ ?_⟩
      rcases hq with hq | hq | hq
      · exact hq.elim
      · exact c q hq
      · exact h5 q (by rw [hrdi'] at hq; exact hq)

/-- **The site meets `QuietWait`** after the call seen from `m`. -/
theorem site_wait {m : MachineData} (hrbx : reg m .rbx = p) (hr12 : reg m .r12 = 0x8000000000000000#64) (hret : retOf m = sa 9) :
    QuietWait Host.exe p (fun _ ↦ False) m (SiteJ p m) (sa 15) (SiteI p m) := by
  have eE : p + BitVec.ofNat 64 poolEntry = p + 256#64 := rfl
  have eX : p + BitVec.ofNat 64 poolExited = p + 384#64 := rfl
  have wE : NoWrap (p + 256#64) 8 := by unfold NoWrap; bv_omega
  have wX : NoWrap (p + 384#64) 8 := by unfold NoWrap; bv_omega
  have hC : entryClosed = 2 ^ 63 := rfl
  -- The four instructions of the loop and before it, each with any footprint that holds its accesses.
  have s9 : ∀ {s : MachineData} {Rd Wr : BitVec 64 → Prop}, SiteI p m ⟨s, sa 9⟩ → (∃ k < entryClosed, WordAt s.dmem (p + BitVec.ofNat 64 poolEntry) 8 k) →
      step1In Host.exe Rd Wr ⟨s, sa 9⟩ fun st' ↦ SiteI p m st' ∧ st'.pc = sa 10 ∧ st'.data.dmem = s.dmem := fun {s Rd Wr} hI hk ↦ by
    refine lea_step (site_at (i := 9) (by decide) rfl) (v := 0x8000000000000000#64)
      (disp_addr (v := 0x8000000000000000#64) ((hI.sv .r12 (by decide)).trans hr12) (by rw [s_0, BitVec.add_zero])) ⟨⟨hI.df, hI.rsp, fun g hg ↦ ?_, hI.map, .inl ⟨.inr ⟨rfl, rfl⟩, hk⟩⟩, rfl, rfl⟩
    refine Eq.trans ?_ (hI.sv g hg)
    cases g <;> first | rfl | (exact absurd hg (by decide))
  have s10 : ∀ {s : MachineData} {Rd Wr : BitVec 64 → Prop} {k : Nat}, SiteI p m ⟨s, sa 10⟩ → reg s .rax = 0x8000000000000000#64 → k < entryClosed →
      WordAt s.dmem (p + BitVec.ofNat 64 poolEntry) 8 k → (∀ q, InRange (p + 256#64) 8 q → Rd q ∧ Wr q) →
      step1In Host.exe Rd Wr ⟨s, sa 10⟩ fun st' ↦ SiteI p m st' ∧ st'.pc = sa 12 ∧ (reg st'.data .rax).toNat = k ∧
        st'.data.dmem = put s.dmem (p + 256#64) (BitVec.ofNat 64 k + 0x8000000000000000#64) := fun {s Rd Wr k} hI hx hk hw hr ↦ by
    have hkn := word8 hw
    refine xadd_step (site_at (i := 10) (by decide) rfl) (a := p + 256#64) (v := BitVec.ofNat 64 k)
      (disp_addr (v := p) ((hI.sv .rbx (by decide)).trans hrbx) (by rw [s_256])) (hkn ▸ hw) wE hr fun fl ↦ ?_
    rw [show s.regs.get64 .rax = 0x8000000000000000#64 from hx, show Host.addrOf (siteAt + 10 + 1) = sa 12 from sa11]
    refine ⟨⟨hI.df, hI.rsp, fun g hg ↦ ?_, fun q hq ↦ put_kept _ _ _ _ (hI.map q hq), .inr (.inl ⟨⟨?_, ?_⟩, .inl rfl⟩)⟩, rfl, hkn.symm, rfl⟩
    · refine Eq.trans ?_ (hI.sv g hg)
      cases g <;> first | rfl | (exact absurd hg (by decide))
    · show (BitVec.ofNat 64 k).toNat < _
      omega
    · have := put_word s.dmem (p + 256#64) (BitVec.ofNat 64 k + 0x8000000000000000#64)
      have e : (BitVec.ofNat 64 k + 0x8000000000000000#64).toNat = entryClosed + (BitVec.ofNat 64 k).toNat := by
        rw [BitVec.toNat_add, ← hkn]; simp only [BitVec.toNat_ofNat]; omega
      rwa [e] at this
  have s12 : ∀ {s : MachineData} {Rd Wr : BitVec 64 → Prop} {j : Nat}, SiteI p m ⟨s, sa 12⟩ → Shut p s → WordAt s.dmem (p + BitVec.ofNat 64 poolExited) 8 j →
      (∀ q, InRange (p + 384#64) 8 q → Rd q) →
      step1In Host.exe Rd Wr ⟨s, sa 12⟩ fun st' ↦ SiteI p m st' ∧ st'.pc = sa 13 ∧ st'.data.dmem = s.dmem ∧ Shut p st'.data ∧
        ((reg s .rax).toNat = j → reg st'.data .rcx = reg st'.data .rax) := fun {s Rd Wr j} hI hS hw hr ↦ by
    have hjn := word8 hw
    refine load_step (site_at (i := 12) (by decide) rfl) (a := p + 384#64) (v := BitVec.ofNat 64 j)
      (disp_addr (v := p) ((hI.sv .rbx (by decide)).trans hrbx) (by rw [s_384])) (hjn ▸ hw) wX hr ⟨⟨hI.df, hI.rsp, fun g hg ↦ ?_, hI.map,
        .inr (.inl ⟨hS, .inr (.inl ⟨rfl, fun h ↦ ?_⟩)⟩)⟩, rfl, rfl, hS, fun h ↦ ?_⟩
    · refine Eq.trans ?_ (hI.sv g hg)
      cases g <;> first | rfl | (exact absurd hg (by decide))
    · have h : BitVec.ofNat 64 j = reg s .rax := h
      refine ⟨hS.2, ?_⟩
      show WordAt s.dmem _ 8 (reg s .rax).toNat
      rw [← h, ← hjn]; exact hw
    · show BitVec.ofNat 64 j = reg s .rax
      rw [← h]; simp
  have s13 : ∀ {s : MachineData} {Rd Wr : BitVec 64 → Prop}, SiteI p m ⟨s, sa 13⟩ → Shut p s →
      (reg s .rcx = reg s .rax → Waited p (reg s .rax).toNat s.dmem) →
      step1In Host.exe Rd Wr ⟨s, sa 13⟩ fun st' ↦ SiteI p m st' ∧ st'.pc = sa 14 ∧ st'.data.dmem = s.dmem ∧ Shut p st'.data ∧
        (reg s .rcx = reg s .rax → st'.data.status.zf = true) := fun {s Rd Wr} hI hS hw ↦
    cmp_step (site_at (i := 13) (by decide) rfl) fun fl hz ↦ ⟨⟨hI.df, hI.rsp, hI.sv, hI.map,
      .inr (.inl ⟨hS, .inr (.inr ⟨rfl, fun h ↦ hw (hz.1 h).symm⟩)⟩)⟩, rfl, rfl, hS, fun h ↦ hz.2 h.symm⟩
  have s14 : ∀ {s : MachineData} {Rd Wr : BitVec 64 → Prop}, SiteI p m ⟨s, sa 14⟩ → Shut p s →
      (s.status.zf = true → Waited p (reg s .rax).toNat s.dmem) →
      step1In Host.exe Rd Wr ⟨s, sa 14⟩ fun st' ↦ SiteI p m st' ∧ st'.data = s ∧ ((s.status.zf = true ∧ st'.pc = sa 15) ∨ (¬ s.status.zf = true ∧ st'.pc = sa 12)) :=
    fun {s Rd Wr} hI hS hw ↦ jne_step (site_at (i := 14) (by decide) rfl) (by
      rw [label_eq_addrOf host_site.2.2.1, show Host.addrOf (siteAt + 11) = sa 12 from sa11]
      by_cases hz : s.status.zf = true
      · rw [ite_eq_left hz]
        exact ⟨⟨hI.df, hI.rsp, hI.sv, hI.map, .inr (.inr ⟨rfl, _, hw hz⟩)⟩, rfl, .inl ⟨hz, rfl⟩⟩
      · rw [ite_eq_right hz]
        exact ⟨⟨hI.df, hI.rsp, hI.sv, hI.map, .inr (.inl ⟨hS, .inl rfl⟩)⟩, rfl, .inr ⟨hz, rfl⟩⟩)
  refine ⟨fun st₀ st hJ _ _ _ hpc hsp hsv hdf _ hm hk ↦ ⟨hdf, hsp, fun g hg ↦ (hsv g hg).trans (hJ.sv g hg), hm, .inl ⟨.inl (hpc.trans hret), hk⟩⟩,
    fun st d hI ⟨_, o2, o3, o4⟩ ↦ ?_, fun st hI ↦ ?_, fun st hI ha ↦ ?_⟩
  · -- What the other threads do.
    refine ⟨hI.df, hI.rsp, hI.sv, o2, ?_⟩
    rcases hI.at_ with ⟨h1, k, hk, hw⟩ | ⟨hS, h1⟩ | ⟨h1, j, hw⟩
    · obtain ⟨k', hk', hw'⟩ := (o3 k hw).1 hk
      exact .inl ⟨h1, k', hk', hw'⟩
    · refine .inr (.inl ⟨⟨hS.1, (o3 _ hS.2).2 (Nat.le_add_right _ _)⟩, ?_⟩)
      exact h1.imp_right (Or.imp (fun ⟨a, b⟩ ↦ ⟨a, fun h ↦ o4 _ (b h)⟩) fun ⟨a, b⟩ ↦ ⟨a, fun h ↦ o4 _ (b h)⟩)
    · exact .inr (.inr ⟨h1, j, o4 j hw⟩)
  · -- Each instruction reads and writes only the counts.
    obtain ⟨s, pc⟩ := st
    have mono : ∀ {Rd Wr : BitVec 64 → Prop} {Q : MachineState → Prop}, step1In Host.exe Rd Wr ⟨s, pc⟩ (fun st' ↦ SiteI p m st' ∧ Q st') →
        step1In Host.exe Rd Wr ⟨s, pc⟩ (SiteI p m) := fun h ↦ step_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h.1) h
    rcases id hI.at_ with ⟨h1 | ⟨h1, hx⟩, k, hk, hw⟩ | ⟨hS, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, hw⟩ <;> dsimp only at h1 <;> subst h1
    · exact .inr (.inl (mono (s9 hI ⟨k, hk, hw⟩)))
    · refine .inr (.inr ⟨⟨_, _, _, exeAt (site_at (i := 10) (by decide) rfl), host_size _ _ (site_at (i := 10) (by decide) rfl), rfl, _, List.mem_cons_self, rfl,
        disp_addr (v := p) ((hI.sv .rbx (by decide)).trans hrbx) (by rw [s_256]; rfl) _⟩, ?_⟩)
      refine step_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun st' h ↦ ⟨h.1, fun v hv ↦ ?_⟩) (s10 hI hx hk hw fun q hq ↦ ⟨.inl hq, hq⟩)
      obtain rfl := WordAt.eq hw hv
      obtain ⟨-, -, -, e⟩ := h
      refine .inr ⟨hk, ?_⟩
      have := put_word s.dmem (p + 256#64) (BitVec.ofNat 64 k + 0x8000000000000000#64)
      rw [e]
      have e : (BitVec.ofNat 64 k + 0x8000000000000000#64).toNat = entryClosed + k := by
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      rwa [e] at this
    · have hmX : Mapped s.dmem (p + BitVec.ofNat 64 poolExited) 8 := fun i hi ↦ hI.map _ (.inr (inRange_ofNat hi (by decide)))
      refine .inr (.inr ⟨⟨_, _, _, exeAt (site_at (i := 12) (by decide) rfl), host_size _ _ (site_at (i := 12) (by decide) rfl), rfl, _,
        List.mem_cons_of_mem _ List.mem_cons_self, rfl, disp_addr (v := p) ((hI.sv .rbx (by decide)).trans hrbx) (by rw [s_384]; rfl) _⟩, ?_⟩)
      refine step_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun st' h ↦ ⟨h.1, fun v hv ↦ .inl ?_⟩)
        (s12 hI hS ⟨hmX, rfl⟩ fun q hq ↦ .inr hq)
      rw [h.2.2.1]; exact hv
    · exact .inr (.inl (mono (s13 hI hS h2)))
    · exact .inr (.inl (mono (s14 hI hS h2)))
    · exact .inl ⟨rfl, hw⟩
  · -- When all workers have left, the loop ends.
    obtain ⟨s, pc⟩ := st
    have go : ∀ {s : MachineData} {pc pc' : Int64} {Q : MachineState → Prop}, step1In Host.exe (fun _ ↦ True) (fun _ ↦ True) ⟨s, pc⟩ (fun st' ↦ SiteI p m st' ∧ st'.pc = pc' ∧ Q st') →
        (∀ s', SiteI p m ⟨s', pc'⟩ → Q ⟨s', pc'⟩ → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s', pc'⟩) →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, pc⟩ := fun h k ↦
      .step _ _ (allIn_all h) fun ⟨s', pc'⟩ ⟨h1, h2, h3⟩ ↦ by dsimp only at h2; subst h2; exact k s' h1 h3
    have r14 : ∀ s, SiteI p m ⟨s, sa 14⟩ → Shut p s → Waited p (reg s .rax).toNat s.dmem → s.status.zf = true →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, sa 14⟩ := fun s hI hS hw hz ↦
      .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (s14 hI hS fun _ ↦ hw)) fun st' ⟨_, e, h⟩ ↦
        .done _ ⟨h.elim (·.2) fun h ↦ absurd hz h.1, _, by rw [e]; exact hw⟩
    have r13 : ∀ s, SiteI p m ⟨s, sa 13⟩ → Shut p s → WordAt s.dmem (p + BitVec.ofNat 64 poolExited) 8 (reg s .rax).toNat → reg s .rcx = reg s .rax →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, sa 13⟩ := fun s hI hS hw hc ↦ by
      refine .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (step_mono (fun _ h ↦ h) (fun _ h ↦ h)
        (Q := fun st' ↦ SiteI p m st' ∧ st'.pc = sa 14 ∧ st'.data.dmem = s.dmem ∧ Shut p st'.data ∧ st'.data.status.zf = true ∧ reg st'.data .rax = reg s .rax)
        (fun _ h ↦ h) ?_)) fun ⟨s', pc'⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_
      · exact cmp_step (site_at (i := 13) (by decide) rfl) fun fl hz ↦ ⟨⟨hI.df, hI.rsp, hI.sv, hI.map,
          .inr (.inl ⟨hS, .inr (.inr ⟨rfl, fun _ ↦ ⟨hS.2, hw⟩⟩)⟩)⟩, rfl, rfl, hS, hz.2 hc.symm, rfl⟩
      · dsimp only at h2 h3 h4 h5 h6
        subst h2
        exact r14 s' h1 h4 ⟨h4.2, by rw [h3, h6]; exact hw⟩ h5
    have r12 : ∀ s, SiteI p m ⟨s, sa 12⟩ → Shut p s → WordAt s.dmem (p + BitVec.ofNat 64 poolExited) 8 (reg s .rax).toNat →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, sa 12⟩ := fun s hI hS hw ↦ by
      refine .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (step_mono (fun _ h ↦ h) (fun _ h ↦ h)
        (Q := fun st' ↦ SiteI p m st' ∧ st'.pc = sa 13 ∧ st'.data.dmem = s.dmem ∧ Shut p st'.data ∧ reg st'.data .rcx = reg st'.data .rax ∧ reg st'.data .rax = reg s .rax)
        (fun _ h ↦ h) ?_)) fun ⟨s', pc'⟩ ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ?_
      · refine load_step (site_at (i := 12) (by decide) rfl) (a := p + 384#64) (v := reg s .rax)
          (disp_addr (v := p) ((hI.sv .rbx (by decide)).trans hrbx) (by rw [s_384])) hw wX (fun _ _ ↦ trivial)
          ⟨⟨hI.df, hI.rsp, fun g hg ↦ ?_, hI.map, .inr (.inl ⟨hS, .inr (.inl ⟨rfl, fun _ ↦ ⟨hS.2, hw⟩⟩)⟩)⟩, rfl, rfl, hS, rfl, rfl⟩
        refine Eq.trans ?_ (hI.sv g hg)
        cases g <;> first | rfl | (exact absurd hg (by decide))
      · dsimp only at h2 h3 h4 h5 h6
        subst h2
        exact r13 s' h1 h4 (by rw [h3, h6]; exact hw) h5
    -- What `Pool::exited` holds, when `Pool::entry` is closed.
    have hx : ∀ {s : MachineData}, Shut p s → AllLeft p s.dmem → WordAt s.dmem (p + BitVec.ofNat 64 poolExited) 8 (reg s .rax).toNat := fun {s} hS ⟨j, hj, h1, h2⟩ ↦ by
      rcases h2 with h2 | h2
      · have := WordAt.eq h2 hS.2; omega
      · have := WordAt.eq h2 hS.2
        rwa [show (reg s .rax).toNat = j by omega]
    have r10 : ∀ s, SiteI p m ⟨s, sa 10⟩ → reg s .rax = 0x8000000000000000#64 → (∃ k < entryClosed, WordAt s.dmem (p + BitVec.ofNat 64 poolEntry) 8 k) →
        AllLeft p s.dmem → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, sa 10⟩ := fun s hI hx ⟨k, hk, hw⟩ ⟨j, hj, h1, h2⟩ ↦ by
      refine go (s10 hI hx hk hw fun _ _ ↦ ⟨trivial, trivial⟩) fun s' hI' ⟨h3, h4⟩ ↦ ?_
      have hjk : j = k := by
        rcases h2 with h2 | h2
        · exact WordAt.eq h2 hw
        · have := WordAt.eq h2 hw; omega
      subst hjk
      dsimp only at h3 h4
      have hS' : Shut p s' := by
        refine ⟨by omega, ?_⟩
        have := put_word s.dmem (p + 256#64) (BitVec.ofNat 64 j + 0x8000000000000000#64)
        have e : (BitVec.ofNat 64 j + 0x8000000000000000#64).toNat = entryClosed + (reg s' .rax).toNat := by
          rw [h3, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
        rw [h4]; rwa [e] at this
      refine r12 s' hI' hS' ?_
      rw [h3, h4]
      exact h1.of_agree fun i hi ↦ put_out fun h ↦ by
        have h' : InRange (p + 384#64) 8 (p + BitVec.ofNat 64 poolExited + BitVec.ofNat 64 i) := inRange_ofNat hi (by decide)
        unfold InRange at h h'; bv_omega
    have last : ∀ s, SiteI p m ⟨s, sa 14⟩ → Shut p s → AllLeft p s.dmem →
        Eventually (step1 Host.exe) (fun st' ↦ st'.pc = sa 15 ∧ ∃ j, Waited p j st'.data.dmem) ⟨s, sa 14⟩ := fun s hI hS ha ↦ by
      have hw := hx hS ha
      refine .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (s14 hI hS fun _ ↦ ⟨hS.2, hw⟩)) fun ⟨s', pc'⟩ ⟨h1, h2, h3⟩ ↦ ?_
      dsimp only at h2 h3
      subst h2
      rcases h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .done _ ⟨rfl, _, hS.2, hw⟩
      · exact r12 s' h1 hS hw
    rcases id hI.at_ with ⟨h1 | ⟨h1, hx'⟩, hk⟩ | ⟨hS, h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨h1, hw⟩ <;> dsimp only at h1 <;> subst h1
    · refine .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (s9 hI hk)) fun ⟨s', pc'⟩ ⟨h1, h2, h3⟩ ↦ ?_
      dsimp only at h2 h3
      subst h2
      rcases h1.at_ with ⟨h | ⟨-, h⟩, -⟩ | ⟨-, h | ⟨h, -⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
      · exact absurd h (sa_ne (by decide) (by decide) (by decide))
      · exact r10 s' h1 h (by rw [h3]; exact hk) (by rw [h3]; exact ha)
      all_goals exact absurd h (sa_ne (by decide) (by decide) (by decide))
    · exact r10 s hI hx' hk ha
    · exact r12 s hI hS (hx hS ha)
    · have hw := hx hS ha
      by_cases hc : reg s .rcx = reg s .rax
      · exact r13 s hI hS hw hc
      · refine .step _ _ (allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) (step_mono (fun _ h ↦ h) (fun _ h ↦ h)
          (Q := fun st' ↦ SiteI p m st' ∧ st'.pc = sa 14 ∧ st'.data.dmem = s.dmem ∧ Shut p st'.data) (fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) (s13 hI hS h2)))
          fun ⟨s', pc'⟩ ⟨h1, h3, h4, h5⟩ ↦ ?_
        dsimp only at h3 h4 h5
        subst h3
        exact last s' h1 h5 (by rw [h4]; exact ha)
    · exact last s hI hS ha
    · exact .done _ ⟨rfl, hw⟩
end

end ProverAsm.Runtime.LibcWitness

end
