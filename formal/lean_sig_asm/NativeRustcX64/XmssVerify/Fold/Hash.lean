module

public import NativeRustcX64.Code.Common.Finalize.Names
public import NativeRustcX64.Code.Common.Memcpy.Names
public import NativeRustcX64.Code.Common.Update.Names

public import NativeRustcX64.XmssVerify.Fold.Head

/-!
# The fold's level: the node's hash (x86-64)

From `b63` (`AtHead`): hasher A (`1776`) updated with `P` (`b63`) and the node's address (`b64`),
copied to hasher B (`280`, `b65`), updated with the children (`b66`), finalized to `1776` (`b67`):
the hash of `Run.nodeIn` there at `b68` (`hash`, to `AtTest`). Each block only sets a call's
arguments, then calls (`hashCall`); a call changing scratch keeps the frame, the inputs and the
level's registers (`base_of_call`). A hasher in the frame: `HasherAt`.
-/

namespace NativeRustcX64.XmssVerifyProof.Fold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Xmss.XmssVerify LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A hasher that has absorbed `x` at the frame's byte `a`. -/
def HasherAt (r : Run) (m : MachineData) (a : Nat) (x : List UInt8) : Prop :=
  ∃ h, BytesAt m.dmem (r.off a) h ∧ Keccak.HasherHolds h x

/-- **At the loop's test `b68`**: the frame, the inputs, the level's registers, the hash of the
node's input from `cur` at `1776`. -/
def AtTest (r : Run) (z : Nat) (cur : List UInt8) (m : MachineData) : Prop :=
  z < 32 ∧ r.Frame m ∧ r.Inputs m ∧ Regs r z m ∧
    BytesAt m.dmem (r.off 1776) (Keccak.hashBytes (r.nodeIn cur z))

end

public section

theorem length_pp (r : Run) : r.pp.length = 16 := by
  show (r.pkB.drop 16).length = 16
  rw [List.length_drop, r.hpk]

/-- `P` in the frame, at `96`. -/
theorem bytes_pp {r : Run} {m : MachineData} (hI : r.Inputs m) : BytesAt m.dmem (r.off 96) r.pp := by
  have := BytesAt.slice hI.1 16 16
  rwa [Run.off_add, List.take_of_length_le (by rw [List.length_drop, r.hpk])] at this

/-- Mapped bytes are what `bytesOf` reads. -/
theorem bytesAt_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    BytesAt d a (bytesOf d a n) := by
  intro i hi
  simp only [bytesOf, List.length_map, List.length_range] at hi
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [hv]
  rfl

theorem HasherAt.holds {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) x := by
  obtain ⟨b, hb, hh⟩ := h
  rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb]
  exact hh

theorem HasherAt.holds_some {r : Run} {m : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x) : ∃ y, Keccak.HasherHolds (bytesOf m.dmem (r.off a) 344) y :=
  ⟨x, h.holds⟩

theorem HasherAt.keep {r : Run} {m m' : MachineData} {a : Nat} {x : List UInt8}
    (h : HasherAt r m a x)
    (k : ∀ bs : List UInt8, bs.length = 344 → BytesAt m.dmem (r.off a) bs →
      BytesAt m'.dmem (r.off a) bs) : HasherAt r m' a x := by
  obtain ⟨b, hb, hh⟩ := h
  exact ⟨b, k b (Keccak.length_of_holds hh) hb, hh⟩

section
variable [Labels] {r : Run}

/-- **A call changing scratch** (`112 .. 2812`) keeps the frame, the inputs and the level's
registers. -/
theorem base_of_call (hpre : r.Pre) {z : Nat} {m₁ m₂ : MachineData} (hc : r.AtCall m₁)
    (hI : r.Inputs m₁) (g : Regs r z m₁) (hS : Saved m₁ m₂) (hsp : rspOf m₂ = rspOf m₁ + 8#64)
    {a n N : Nat} (ha : 112 ≤ a) (han : a + n ≤ 2812) (hN : N ≤ finalizeStack)
    (hout : SameOutside m₁.dmem m₂.dmem (r.CallOut m₁ a n N)) :
    r.Frame m₂ ∧ r.Inputs m₂ ∧ Regs r z m₂ :=
  ⟨r.frame_of_call hpre hc hS hsp (by omega) hN hout,
    ⟨r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [r.hpk]; decide) (by rw [r.hpk]; omega)
      hI.1,
    r.bytesAt_of_call hpre hc (by omega) hN hout (by rw [length_sigMem]; decide)
      (by rw [length_sigMem]; omega) hI.2⟩,
    Regs.of_saved hS g⟩

/-- A hasher after a call changing the `n` bytes at `a`, that `update` filled. -/
theorem hasherAt_of_update (hpre : r.Pre) {m₁ m₂ : MachineData} (hF : r.Frame m₂) {a : Nat}
    (ha : a + 344 ≤ 4776) {x : List UInt8} (h : HasherAt r m₁ a x) {b n : Nat} {bs : List UInt8}
    (hb : BytesAt m₁.dmem (r.off b) bs) (hl : bs.length = n)
    (hup : ∀ x, Keccak.HasherHolds (bytesOf m₁.dmem (r.off a) 344) x →
      Keccak.HasherHolds (bytesOf m₂.dmem (r.off a) 344) (x ++ bytesOf m₁.dmem (r.off b) n)) :
    HasherAt r m₂ a (x ++ bs) := by
  have := hup x h.holds
  rw [← hl, bytesOf_of_bytesAt hb] at this
  exact ⟨_, bytesAt_bytesOf (r.frame_mapped hpre hF.2.2.2 ha).1, this⟩

end

variable [Host] {r : Run}

/-- **A block setting a call's arguments, then the call**: the block runs from the frame's state
with the level's registers (`hashS`) and writes only the return address; at the call, the frame's
bytes, the inputs and the level's registers kept; the callee's contract to its return at `j'`. -/
theorem hashCall (hp : Placed code r.k) (hpre : r.Pre) {ds : List Directive} {j j' : Nat}
    (hb : ds.IsInfixAt code j) (hj : j + ds.length = j') {S' : SState} {l : Label}
    (hx : exec ds hashS = some (S', .call l)) (hmem : S'.mem = [⟨1, 8, 8, .retAddr⟩])
    {z : Nat} {m : MachineData} (hF : r.Frame m) (hI : r.Inputs m) (g : Regs r z m)
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Labels.label l) P Q) {R : MachineState → Prop}
    (h : ∀ m₁, Match (r.env m (fun _ ↦ 0) (r.pc j').toBitVec) S' m₁ → r.AtCall m₁ →
      r.Inputs m₁ → Regs r z m₁ →
      (∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 → BytesAt m.dmem (r.off o) bs →
        BytesAt m₁.dmem (r.off o) bs) →
      P m₁ ∧ ∀ m₂, rspOf m₂ = rspOf m₁ + 8#64 → Q m₁ m₂ →
        Eventually (step1 Host.exe) R ⟨m₂, r.pc j'⟩)
    (hrsp : S'.reg .rsp = some (.ptr 0 (-8)) := by rfl)
    (h1 : S'.reg .rbx = some (.reg .rbx) := by rfl) (h2 : S'.reg .r13 = some (.reg .r13) := by rfl)
    (h3 : S'.reg .r14 = some (.reg .r14) := by rfl) (h4 : S'.reg .r12 = some (.ptr 0 1776) := by rfl)
    (h5 : S'.reg .r15 = some (.ptr 0 280) := by rfl) (h6 : S'.reg .rbp = some (.ptr 0 96) := by rfl) :
    Eventually (step1 Host.exe) R ⟨m, r.pc j⟩ := by
  subst hj
  have hwf := r.frame_wf hpre hF.2.2.2 (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec
  have hm0 : Match (r.env m (fun _ ↦ 0) (r.pc (j + ds.length)).toBitVec) hashS m :=
    r.match_frame hpre hF
      (show AllOf _ [(Reg64.r12, Sym.ptr 0 1776), (.r15, .ptr 0 280), (.rbp, .ptr 0 96)] from
        ⟨known_ptr g.2.2.2.1, known_ptr g.2.2.2.2.1, known_ptr g.2.2.2.2.2, trivial⟩)
      trivial trivial trivial
  refine blk r hp hb (by rintro rfl; cases hx) hx hwf (fun _ _ ↦ rfl) hm0 fun st hm hpc ↦ ?_
  have hc := Run.AtCall.of_match r hpre hF hm hwf hrsp (by simp [Run.frameWrites, hmem])
  have keep : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 4776 → BytesAt m.dmem (r.off o) bs →
      BytesAt st.data.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_kept hpre hm hwf ho hb (by simp [Run.noWriteIn, hmem])
  have hI1 : r.Inputs st.data :=
    ⟨keep (by rw [r.hpk]; decide) hI.1, keep (by rw [length_sigMem]; decide) hI.2⟩
  have g1 : Regs r z st.data :=
    ⟨regIs_reg hm h1 g.1, regIs_reg hm h2 g.2.1, regIs_reg hm h3 g.2.2.1, regIs_ptr hm h4,
      regIs_ptr hm h5, regIs_ptr hm h6⟩
  obtain ⟨hP, k⟩ := h st.data hm hc hI1 g1 keep
  exact call_then hpc hspec hP fun st' hpc' hsp hq ↦ pc_at hpc' (k st'.data hsp hq)

/-- **`b63` to `b67`**: the node's hash, from `b63` to the loop's test `b68`. -/
theorem hash (hp : Placed code r.k) (hc : Callees) (hpre : r.Pre) {z : Nat} {cur : List UInt8}
    {m : MachineData} (h : AtHead r z cur m) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = r.pc b68Offset ∧ AtTest r z cur st.data)
      ⟨m, r.pc b63Offset⟩ := by
  obtain ⟨hz, hcl, hF, hI, g, hA0, hadr, hch⟩ := h
  have hlA : (NativeRustc.Xmss.address (r.nodeTw z)).length = 16 := by
    rw [address_node]; simp [length_u32Bytes]
  have hlC : (r.children cur z).length = 32 := length_children r hz hcl
  -- `b63`: hasher A absorbs `P`
  refine hashCall hp hpre b63_in_code b63_next run_b63 rfl hF hI g hc.2.2.1
    fun m₁ hm hc₁ hI₁ g₁ k₁ ↦ ?_
  have r0 : Run.RegIs m₁ .rdi (r.off 1776) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₁ .rsi (r.off 96) := regIs_ptr hm rfl
  have r2 : (reg m₁ .rdx).toNat = 16 := toNat_of_lit hm rfl (by decide)
  have hA₁ : HasherAt r m₁ 1776 [] := ⟨List.replicate 344 0, k₁ (by rw [List.length_replicate]; decide) hA0, Keccak.holds_new⟩
  refine ⟨r.update_pre hpre hc₁ r0 r1 r2 (by decide) (by decide) (by decide) hA₁.holds_some,
    fun m₂ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₂, hI₂, g₂⟩ := base_of_call hpre hc₁ hI₁ g₁ hS hsp (by decide) (by decide)
    (by decide) hout
  have hA₂ : HasherAt r m₂ 1776 r.pp := by
    simpa using hasherAt_of_update hpre hF₂ (by decide) hA₁ (bytes_pp hI₁) (length_pp r) hup
  have kc₂ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1776 → BytesAt m.dmem (r.off o) bs →
      BytesAt m₂.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₁ (by decide) (by decide) hout (by omega) (by omega)
      (k₁ (by omega) hb)
  -- `b64`: hasher A absorbs the node's address
  refine hashCall hp hpre b64_in_code b64_next run_b64 rfl hF₂ hI₂ g₂ hc.2.2.1
    fun m₃ hm hc₃ hI₃ g₃ k₃ ↦ ?_
  have r0 : Run.RegIs m₃ .rdi (r.off 1776) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₃ .rsi (r.off 1680) := regIs_ptr hm rfl
  have r2 : (reg m₃ .rdx).toNat = 16 := toNat_of_lit hm rfl (by decide)
  have hA₃ := hA₂.keep fun bs hl hb ↦ k₃ (by rw [hl]; decide) hb
  have hadr₃ := k₃ (by rw [hlA]; decide) (kc₂ (by rw [hlA]; decide) hadr)
  refine ⟨r.update_pre hpre hc₃ r0 r1 r2 (by decide) (by decide) (by decide) hA₃.holds_some,
    fun m₄ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₄, hI₄, g₄⟩ := base_of_call hpre hc₃ hI₃ g₃ hS hsp (by decide) (by decide)
    (by decide) hout
  have hA₄ := hasherAt_of_update hpre hF₄ (by decide) hA₃ hadr₃ hlA hup
  have kc₄ : ∀ {o : Nat} {bs : List UInt8}, o + bs.length ≤ 1776 → BytesAt m₂.dmem (r.off o) bs →
      BytesAt m₄.dmem (r.off o) bs := fun ho hb ↦
    r.bytesAt_of_call hpre hc₃ (by decide) (by decide) hout (by omega) (by omega)
      (k₃ (by omega) hb)
  -- `b65`: hasher A copied to hasher B
  refine hashCall hp hpre b65_in_code b65_next run_b65 rfl hF₄ hI₄ g₄ hc.1
    fun m₅ hm hc₅ hI₅ g₅ k₅ ↦ ?_
  have r0 : Run.RegIs m₅ .rdi (r.off 280) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₅ .rsi (r.off 1776) := regIs_ptr hm rfl
  have r2 : (reg m₅ .rdx).toNat = 344 := toNat_of_lit hm rfl (by decide)
  have hA₅ := hA₄.keep fun bs hl hb ↦ k₅ (by rw [hl]; decide) hb
  refine ⟨r.memcpy_pre hpre hc₅ r0 r1 r2 (by decide) (by decide) (by decide),
    fun m₆ hsp hq ↦ ?_⟩
  obtain ⟨hcp, hout, hS⟩ := r.memcpy_out r0 r1 r2 hq
  obtain ⟨hF₆, hI₆, g₆⟩ := base_of_call hpre hc₅ hI₅ g₅ hS hsp (by decide) (by decide)
    (by decide) hout
  have hB₆ : HasherAt r m₆ 280 (r.pp ++ NativeRustc.Xmss.address (r.nodeTw z)) := by
    obtain ⟨b, hb, hh⟩ := hA₅
    rw [← Keccak.length_of_holds hh, bytesOf_of_bytesAt hb] at hcp
    exact ⟨b, hcp, hh⟩
  have kc₆ : ∀ {o : Nat} {bs : List UInt8}, 624 ≤ o → o + bs.length ≤ 1776 →
      BytesAt m₄.dmem (r.off o) bs → BytesAt m₆.dmem (r.off o) bs := fun ho ho' hb ↦
    r.bytesAt_of_call hpre hc₅ (by decide) (by decide) hout (by omega) (by omega)
      (k₅ (by omega) hb)
  have hch₆ := kc₆ (by decide) (by rw [hlC]; decide)
    (kc₄ (by rw [hlC]; decide) (kc₂ (by rw [hlC]; decide) hch))
  -- `b66`: hasher B absorbs the children
  refine hashCall hp hpre b66_in_code b66_next run_b66 rfl hF₆ hI₆ g₆ hc.2.2.1
    fun m₇ hm hc₇ hI₇ g₇ k₇ ↦ ?_
  have r0 : Run.RegIs m₇ .rdi (r.off 280) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₇ .rsi (r.off 1336) := regIs_ptr hm rfl
  have r2 : (reg m₇ .rdx).toNat = 32 := toNat_of_lit hm rfl (by decide)
  have hB₇ := hB₆.keep fun bs hl hb ↦ k₇ (by rw [hl]; decide) hb
  have hch₇ := k₇ (by rw [hlC]; decide) hch₆
  refine ⟨r.update_pre hpre hc₇ r0 r1 r2 (by decide) (by decide) (by decide) hB₇.holds_some,
    fun m₈ hsp hq ↦ ?_⟩
  obtain ⟨hup, hout, hS⟩ := r.update_out r0 r1 r2 hq
  obtain ⟨hF₈, hI₈, g₈⟩ := base_of_call hpre hc₇ hI₇ g₇ hS hsp (by decide) (by decide)
    (by decide) hout
  have hB₈ := hasherAt_of_update hpre hF₈ (by decide) hB₇ hch₇ hlC hup
  -- `b67`: hasher B finalized to `1776`
  refine hashCall hp hpre b67_in_code b67_next run_b67 rfl hF₈ hI₈ g₈ hc.2.2.2.1
    fun m₉ hm hc₉ hI₉ g₉ k₉ ↦ ?_
  have r0 : Run.RegIs m₉ .rdi (r.off 1776) := regIs_ptr hm rfl
  have r1 : Run.RegIs m₉ .rsi (r.off 280) := regIs_ptr hm rfl
  have hB₉ := hB₈.keep fun bs hl hb ↦ k₉ (by rw [hl]; decide) hb
  refine ⟨r.finalize_pre hpre hc₉ r0 r1 (by decide) (by decide) (by decide) hB₉.holds_some,
    fun m₁₀ hsp hq ↦ ?_⟩
  obtain ⟨hfin, hout, hS⟩ := r.finalize_out r0 r1 hq
  obtain ⟨hF₁₀, hI₁₀, g₁₀⟩ := base_of_call hpre hc₉ hI₉ g₉ hS hsp (by decide) (by decide)
    (by decide) hout
  rw [Keccak.finalize_eq hB₉.holds] at hfin
  exact .done _ ⟨rfl, hz, hF₁₀, hI₁₀, g₁₀, hfin⟩

end

end NativeRustcX64.XmssVerifyProof.Fold
