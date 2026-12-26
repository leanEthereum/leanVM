module

public import ProverAsm.Runtime.OpenQuiet

/-!
# The sequential view of `drain`'s call, from the opening

`QuietOpen` speaks of `m`, the state in which the site would call `drain` if no other thread had done anything. `Ctx.view` builds it from the site's state at the opening: `Pool::entry` is 0,
the generation is one more, the window's own slots and the callee-saved registers have the values of the certificate, and the return address is in place. So the contract's clauses on `o` and
`m` (`same`, `mapped`, `woken`) hold for every site by construction (`Ctx.view_same`, `.view_mapped`, `.view_woken`), and `View` too (`Ctx.view_ok`).
-/

namespace ProverAsm.Runtime.Open

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The `n` bytes at `a` set to `v`'s. -/
def put (d : DataMem) (a v : BitVec 64) : Nat → DataMem
  | 0 => d
  | n + 1 => (put d a v n).insert (a + BitVec.ofNat 64 n) (byteOf v n)

variable [Kraken.Labels]

/-- The certificate's values, at the opening. -/
def Ctx.slotV (K : Ctx) (fin : Vals) (o : Nat) : BitVec 64 := ((fin.slots.lookup o).getD (.lit 0)).eval (K.E 0 1#64)
def Ctx.regV (K : Ctx) (fin : Vals) (r : Reg64) : BitVec 64 := ((fin.regs.lookup r).getD (.lit 0)).eval (K.E 0 1#64)

def Ctx.slotsMem (K : Ctx) (fin : Vals) (d : DataMem) (l : List Nat) : DataMem := l.foldr (fun o d ↦ put d (K.F + BitVec.ofNat 64 o) (K.slotV fin o) 8) d

def Ctx.viewMem (K : Ctx) (fin : Vals) (ret : Int64) (d : DataMem) : DataMem :=
  put (put (put (K.slotsMem fin d K.C.wr) (K.p + BitVec.ofNat 64 256) 0#64 8) K.p (K.g0 + 1#64) 8) (K.F - 8#64) ret.toBitVec 8

def Ctx.viewRegs (K : Ctx) (fin : Vals) (R : Reg64s) : Reg64s :=
  callee.foldl (fun R r ↦ R.set64 r (K.regV fin r)) ((R.set64 .rdi K.p).set64 .rsp (K.F - 8#64))

/-- **The view of `drain`'s call** that returns to `ret`, from the site's state `d` at the opening. -/
def Ctx.view (K : Ctx) (fin : Vals) (ret : Int64) (d : MachineData) : MachineData :=
  { d with regs := K.viewRegs fin d.regs, dmem := K.viewMem fin ret d.dmem }

/-- The certificate has a fixed value for each slot that the window writes and each callee-saved register. -/
def Vals.fixed (fin : Vals) (C : Cert) : Bool :=
  C.wr.all (fun o ↦ (fin.slots.lookup o).any (pureS [4, 5, 7])) && callee.all fun r ↦ (fin.regs.lookup r).any (pureS [4, 5, 7])

/-- The site with this view. -/
abbrev Ctx.seen (K : Ctx) (fin : Vals) (ret : Int64) (d : MachineData) : Ctx := { K with m := K.view fin ret d }

end

public section

theorem put_get {a v q : BitVec 64} (d : DataMem) : ∀ {n : Nat}, n ≤ 2 ^ 64 →
    (put d a v n).get? q = if (q - a).toNat < n then some (byteOf v (q - a).toNat) else d.get? q
  | 0, _ => by simp [put]
  | n + 1, hn => by
    have ih := put_get (a := a) (v := v) (q := q) d (n := n) (by omega)
    unfold put
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert] at ih ⊢
    have hto : (a + BitVec.ofNat 64 n - a).toNat = n := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases he : a + BitVec.ofNat 64 n = q
    · subst he
      simp only [beq_self_eq_true, ite_true, hto, Nat.lt_succ_self]
    · have hne : (q - a).toNat ≠ n := fun h ↦ he (by rw [← h]; exact at_off a q)
      have hiff : (q - a).toNat < n + 1 ↔ (q - a).toNat < n := by omega
      simp only [beq_iff_eq, he, ite_false, hiff]
      exact ih

theorem put_in {d : DataMem} {a v q : BitVec 64} (h : InRange a 8 q) : (put d a v 8).get? q = some (byteOf v (q - a).toNat) := by
  rw [put_get d (by decide)]
  exact ite_eq_left h

theorem put_off {d : DataMem} {a v q : BitVec 64} (h : ¬ InRange a 8 q) : (put d a v 8).get? q = d.get? q := by
  rw [put_get d (by decide)]
  exact ite_eq_right h

theorem put_bytes {d : DataMem} {a v : BitVec 64} : Bytes (put d a v 8) a 8 v := fun i hi ↦ by
  rw [put_in (inRange_at hi (by decide)), BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

variable [Kraken.Labels] {K : Ctx} {fin : Vals} {ret : Int64}

theorem slotsMem_off {q : BitVec 64} (d : DataMem) : ∀ {l : List Nat}, (∀ o ∈ l, ¬ InRange (K.F + BitVec.ofNat 64 o) 8 q) →
    (K.slotsMem fin d l).get? q = d.get? q
  | [], _ => rfl
  | o :: l, h => by
    show (put (K.slotsMem fin d l) _ _ 8).get? q = _
    rw [put_off (h o List.mem_cons_self), slotsMem_off d fun o ho ↦ h o (List.mem_cons_of_mem _ ho)]

theorem slotsMem_at (d : DataMem) {o : Nat} : ∀ {l : List Nat}, (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ q, InRange (K.F + BitVec.ofNat 64 a) 8 q → ¬ InRange (K.F + BitVec.ofNat 64 b) 8 q) →
    o ∈ l → Bytes (K.slotsMem fin d l) (K.F + BitVec.ofNat 64 o) 8 (K.slotV fin o)
  | [], _, h => by cases h
  | a :: l, hs, h => by
    show Bytes (put (K.slotsMem fin d l) _ _ 8) _ 8 _
    by_cases he : o = a
    · subst he
      exact put_bytes
    · have ho : o ∈ l := (List.mem_cons.1 h).resolve_left he
      refine (slotsMem_at d (fun a ha b hb ↦ hs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) ho).congr fun i hi ↦ ?_
      exact put_off (hs o h a List.mem_cons_self he _ (inRange_at hi (by decide)))

omit [Kraken.Labels] in
theorem put_kept {d : DataMem} {a v q : BitVec 64} (h : (d.get? q).isSome) : ((put d a v 8).get? q).isSome := by
  by_cases hq : InRange a 8 q
  · rw [put_in hq]; rfl
  · rw [put_off hq]; exact h

/-- What is data memory at the opening is so in the view. -/
theorem view_kept {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : ((K.viewMem fin ret d).get? q).isSome := by
  have hs : ((K.slotsMem fin d K.C.wr).get? q).isSome := by
    induction K.C.wr with
    | nil => exact h
    | cons o l ih => exact put_kept ih
  exact put_kept (put_kept (put_kept hs))

/-- The bytes that the view changes. -/
@[expose] def Ctx.Seen (K : Ctx) (q : BitVec 64) : Prop :=
  (∃ o ∈ K.C.wr, InRange (K.F + BitVec.ofNat 64 o) 8 q) ∨ InRange (K.p + BitVec.ofNat 64 256) 8 q ∨ InRange K.p 8 q ∨ InRange (K.F - 8#64) 8 q

/-- Elsewhere the view's memory is the opening's. -/
theorem viewMem_off {d : DataMem} {q : BitVec 64} (h : ¬ K.Seen q) : (K.viewMem fin ret d).get? q = d.get? q := by
  unfold Ctx.viewMem
  rw [put_off fun h' ↦ h (.inr (.inr (.inr h'))), put_off fun h' ↦ h (.inr (.inr (.inl h'))), put_off fun h' ↦ h (.inr (.inl h')),
    slotsMem_off d fun o ho h' ↦ h (.inl ⟨o, ho, h'⟩)]

theorem ctx_ok (hK : K.Ok) {d : MachineData} : (K.seen fin ret d).Ok :=
  ⟨hK.two, hK.arr, hK.pool, hK.recd, hK.got, hK.stk, hK.own, hK.sep, hK.excl⟩

theorem seen_zone (hK : K.Ok) {q : BitVec 64} (h : K.Seen q) : K.In .own q ∨ K.In .pool q ∨ K.In .stk q := by
  have hp : ∀ {o}, o + 8 ≤ poolBytes → InRange (K.p + BitVec.ofNat 64 o) 8 q → K.In .pool q := fun ho hq ↦ by
    show InRange K.p poolBytes q
    unfold InRange poolBytes at *
    bv_omega
  rcases h with ⟨o, ho, h⟩ | h | h | h
  · exact .inl ⟨o, List.mem_append_right _ ho, h⟩
  · exact .inr (.inl (hp (by decide) h))
  · exact .inr (.inl (hp (o := 0) (by decide) (by rwa [show K.p + BitVec.ofNat 64 0 = K.p from BitVec.add_zero _])))
  · exact .inr (.inr (slot_stk hK h))

/-- What is data memory in the view is so at the opening, and the other way round. -/
theorem view_mapped (hK : K.Ok) {d : DataMem} (hm : Mem K d) (q : BitVec 64) : ((K.viewMem fin ret d).get? q).isSome = (d.get? q).isSome := by
  by_cases h : K.Seen q
  · have h1 : (d.get? q).isSome = true := by
      rcases seen_zone hK h with h | h | h <;> exact hm.map _ q h
    rw [h1]
    unfold Ctx.viewMem
    by_cases a1 : InRange (K.F - 8#64) 8 q
    · rw [put_in a1]; rfl
    rw [put_off a1]
    by_cases a2 : InRange K.p 8 q
    · rw [put_in a2]; rfl
    rw [put_off a2]
    by_cases a3 : InRange (K.p + BitVec.ofNat 64 256) 8 q
    · rw [put_in a3]; rfl
    rw [put_off a3]
    clear h a1 a2 a3
    induction K.C.wr with
    | nil => exact h1
    | cons o l ih =>
      show ((put (K.slotsMem fin d l) _ _ 8).get? q).isSome = true
      by_cases a : InRange (K.F + BitVec.ofNat 64 o) 8 q
      · rw [put_in a]; rfl
      · rw [put_off a]; exact ih
  · rw [viewMem_off h]

/-- The clause `same`. -/
theorem view_same (hK : K.Ok) {d : DataMem} {q : BitVec 64} (h1 : ¬ ∃ o ∈ K.C.wr, InRange (K.F + BitVec.ofNat 64 o) 8 q) (h2 : ¬ K.In .stk q) (h3 : ¬ InRange K.p 8 q)
    (h4 : ¬ InRange (K.p + BitVec.ofNat 64 256) 8 q) : (K.viewMem fin ret d).get? q = d.get? q :=
  viewMem_off fun h ↦ h.elim h1 fun h ↦ h.elim h4 fun h ↦ h.elim h3 fun h ↦ h2 (slot_stk hK h)

/-- The clause `woken`: the entries of the workers' array are the same. -/
theorem view_woken (hK : K.Ok) {d : DataMem} : Woken K.T K.wp K.thr (K.viewMem fin ret d) d := by
  have hT : 24 * K.T ≤ 2 ^ 64 := by have := hK.arr; omega
  have harr : ∀ q, K.In .arr q → (K.viewMem fin ret d).get? q = d.get? q := fun q hq ↦ viewMem_off fun h ↦ by
    rcases seen_zone hK h with h | h | h <;> exact absurd (hK.excl _ _ q hq h) nofun
  have hw : ∀ i < K.T, threadOf (K.viewMem fin ret d) K.wp i = threadOf d K.wp i := fun i hi ↦ by
    unfold threadOf
    congr 1
    refine wordOf_congr fun j hj ↦ harr _ ?_
    show InRange K.wp (24 * K.T) _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_at (by unfold workerBytes; omega) hT
  intro i _ hi
  have ho : WordAt d (onceAddr K.wp i) 4 0 ↔ WordAt (K.viewMem fin ret d) (onceAddr K.wp i) 4 0 :=
    ⟨MemS.once_congr hi hT harr, MemS.once_congr hi hT fun q hq ↦ (harr q hq).symm⟩
  exact ⟨fun h ↦ ⟨ho.2 h, (hw i hi).symm⟩, fun h h' ↦ absurd (ho.1 h') h⟩

theorem viewRegs_get (R : Reg64s) : (K.viewRegs fin R).get64 .rdi = K.p ∧ (K.viewRegs fin R).get64 .rsp = K.F - 8#64 ∧
    ∀ r ∈ callee, (K.viewRegs fin R).get64 r = K.regV fin r := by
  unfold Ctx.viewRegs callee
  simp only [List.foldl_cons, List.foldl_nil]
  refine ⟨?_, ?_, fun r hr ↦ ?_⟩
  · repeat rw [get64_set64_ne _ _ (by decide)]
    exact get64_set64_self _ _ _
  · repeat rw [get64_set64_ne _ _ (by decide)]
    exact get64_set64_self _ _ _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact get64_set64_self _ _ _
      | (repeat rw [get64_set64_ne _ _ (by decide)]
         exact get64_set64_self _ _ _)

theorem view_df {d : MachineData} : (K.view fin ret d).df = d.df := rfl

/-- The return address in the view. -/
theorem view_ret {d : MachineData} : retOf (K.view fin ret d) = ret := by
  have hsp : rspOf (K.view fin ret d) = K.F - 8#64 := (viewRegs_get d.regs).2.1
  exact ret_eq (st := ⟨K.view fin ret d, 0⟩) hsp fun i hi ↦ put_bytes i hi

/-- `Pool::entry` is 0 in the view. -/
theorem view_entry (hK : K.Ok) {d : DataMem} : Bytes (K.viewMem fin ret d) (K.p + BitVec.ofNat 64 256) 8 0#64 := by
  have hpool := hK.pool
  unfold Ctx.viewMem
  intro i hi
  have hq := inRange_at (a := K.p + BitVec.ofNat 64 256) hi (by decide)
  have hz : K.In .pool (K.p + BitVec.ofNat 64 256 + BitVec.ofNat 64 i) := by
    show InRange K.p poolBytes _
    unfold InRange poolBytes at *
    bv_omega
  have hg : ¬ InRange K.p 8 (K.p + BitVec.ofNat 64 256 + BitVec.ofNat 64 i) := fun h ↦ by
    unfold InRange at h
    unfold poolBytes at hpool
    bv_omega
  rw [put_off fun h ↦ absurd (hK.excl _ _ _ hz (slot_stk hK h)) nofun, put_off hg]
  exact put_bytes i hi

theorem eval_seen {d : MachineData} {t : Nat} {w : BitVec 64} {x : Sym} (h : pureS [] x = true) : x.eval ((K.seen fin ret d).E t w) = x.eval (K.E t w) :=
  pureS_eval (vs := []) (E := (K.seen fin ret d).E t w) (E' := K.E t w) (fun _ _ ↦ rfl) x h

/-- **The view holds what the certificate says.** -/
theorem view_ok (hK : K.Ok) {d : MachineData} (hf : fin.fixed K.C = true) : View (K.seen fin ret d) fin ret := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hf
  have hz : ∀ {z z' q}, K.In z q → K.In z' q → z ≠ z' → False := fun a b c ↦ c (hK.excl _ _ _ a b)
  have hpool := hK.pool
  have pz : ∀ {q}, InRange K.p 8 q → K.In .pool q := fun hq ↦ by
    show InRange K.p poolBytes _
    unfold InRange poolBytes at *
    omega
  have ez : ∀ {q}, InRange (K.p + BitVec.ofNat 64 256) 8 q → K.In .pool q := fun hq ↦ by
    show InRange K.p poolBytes _
    unfold InRange poolBytes at *
    bv_omega
  refine ⟨?_, put_bytes, fun r hr v hv ↦ ?_, fun o ho v hv ↦ ?_⟩
  · show Bytes (K.viewMem fin ret d.dmem) K.p 8 (K.g0 + 1#64)
    unfold Ctx.viewMem
    exact put_bytes.congr fun i hi ↦ put_off fun h ↦ hz (pz (inRange_at hi (by decide))) (slot_stk hK h) nofun
  · have hp := List.all_eq_true.mp h2 r hr
    rw [hv] at hp
    refine ⟨hp, ((viewRegs_get d.regs).2.2 r hr).trans ?_⟩
    rw [eval_seen (pureS_nil hp)]
    unfold Ctx.regV
    rw [hv]
    rfl
  · have hp := List.all_eq_true.mp h1 o ho
    rw [hv] at hp
    refine ⟨hp, ?_⟩
    rw [eval_seen (pureS_nil hp)]
    have hown : ∀ {q}, InRange (K.F + BitVec.ofNat 64 o) 8 q → K.In .own q := fun hq ↦ ⟨o, List.mem_append_right _ ho, hq⟩
    have hb := slotsMem_at (K := K) (fin := fin) d.dmem (l := K.C.wr) (fun a ha b hb hab q hqa hqb ↦ ?_) ho
    · have e : K.slotV fin o = v.eval (K.E 0 1#64) := by unfold Ctx.slotV; rw [hv]; rfl
      rw [e] at hb
      refine hb.congr fun i hi ↦ ?_
      have hq := inRange_at (a := K.F + BitVec.ofNat 64 o) hi (by decide)
      show (K.viewMem fin ret d.dmem).get? _ = _
      unfold Ctx.viewMem
      rw [put_off fun h ↦ hz (hown hq) (slot_stk hK h) nofun, put_off fun h ↦ hz (hown hq) (pz h) nofun, put_off fun h ↦ hz (hown hq) (ez h) nofun]
    · have ha := List.mem_append_right K.C.rd ha
      have hb := List.mem_append_right K.C.rd hb
      have n1 := hK.own a ha
      have n2 := hK.own b hb
      have := hK.sep a ha b hb hab
      rw [inRange_iff (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)] at hqa hqb
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hqa hqb
      omega

end

section
variable [Host] {K : Ctx} {f : List Directive} {k : Nat} {fin : Vals} {hd : St} {M : Nat}

/-- **`QuietOpen` for the view of the call, from the check**: what a site gives is its state at the opening. -/
public theorem quietOpen_view (hf : Quiet.Frag f k) (hK : K.Ok) {rt : Runtime} {S i : Nat} {s : St} {σ : RtState} {slot priv : BitVec 64 → Prop} {o : MachineState}
    (hc : check K.C fin f hd M i s = true) (hfix : fin.fixed K.C = true) (hpc : o.pc = Host.addrOf (k + i)) (hs : Sat K 0 1#64 s o.data)
    (hthr : K.thr = σ.thr) (hN : K.N = S + drainFrame) (hbud : rt.budget ≤ S + drainFrame) (hal : K.p.toNat % 128 = 0)
    (hslot : ∀ q, (∃ o ∈ K.C.rd, InRange (K.F + BitVec.ofNat 64 o) 8 q) → slot q) (hpriv : ∀ q, priv q ↔ ∃ o ∈ K.C.wr, InRange (K.F + BitVec.ofNat 64 o) 8 q)
    (shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (K.p + BitVec.ofNat 64 poolEntry) 8 v) :
    QuietOpen Host.exe rt S K.T K.wp σ slot priv o (K.view fin (Host.addrOf (k + K.C.call + 1)) o.data)
      (fun st ↦ ∃ r, Pos (K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data) fin f k hd M r st)
      (bound (K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data) fin f k hd M) := by
  have hr := viewRegs_get (K := K) (fin := fin) o.data.regs
  have hK' := ctx_ok (fin := fin) (ret := Host.addrOf (k + K.C.call + 1)) (d := o.data) hK
  have hs' : Sat (K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data) 0 1#64 s o.data := by
    refine ⟨⟨fun x hx ↦ ⟨(hs.regs.regs x hx).1, ?_⟩, fun c hc ↦ ⟨(hs.regs.zf c hc).1, ?_⟩⟩, ⟨fun x hx ↦ ?_, ⟨hs.mem.gen.1, ?_⟩, ⟨hs.mem.mem.wp, hs.mem.mem.len, hs.mem.mem.got,
      hs.mem.mem.map, hs.mem.mem.hdl⟩, hs.mem.started, hs.mem.cut, hs.mem.w32, hs.mem.w0⟩, hs.df⟩
    · rw [eval_seen (hs.regs.regs x hx).1]; exact (hs.regs.regs x hx).2
    · rw [show c.eval ((K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data).E 0 1#64) = c.eval (K.E 0 1#64) from
        pureB_eval (vs := []) (E := (K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data).E 0 1#64) (E' := K.E 0 1#64) (fun _ _ ↦ rfl) c (hs.regs.zf c hc).1]
      exact (hs.regs.zf c hc).2
    · obtain ⟨a, b, c⟩ := hs.mem.slots x hx
      exact ⟨a, b, by rw [eval_seen (pureS_nil a)]; exact c⟩
    · rw [eval_seen (pureS_nil hs.mem.gen.1)]; exact hs.mem.gen.2
  have hp : reg (K.view fin (Host.addrOf (k + K.C.call + 1)) o.data) .rdi = K.p := hr.1
  have hsp : rspOf (K.view fin (Host.addrOf (k + K.C.call + 1)) o.data) = K.F - 8#64 := hr.2.1
  refine quietOpen_of (K := K.seen fin (Host.addrOf (k + K.C.call + 1)) o.data) hf hK' hc hpc hs' rfl hp hsp hthr hN hbud (view_ok hK hfix) (by rw [hp]; exact hal) hslot hpriv
    (by rw [hp]; exact shut) (fun q h1 h2 h3 h4 _ ↦ ?_) (fun q h ↦ ?_) (hthr ▸ view_woken hK)
  · rw [hp] at h3 h4
    refine view_same hK (fun h ↦ h1 ((hpriv q).2 h)) (fun h ↦ h2 ?_) h3 h4
    show InRange (rspOf (K.view fin (Host.addrOf (k + K.C.call + 1)) o.data) - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q
    rw [hsp, ← hN]
    exact h
  · have h : ((K.viewMem fin (Host.addrOf (k + K.C.call + 1)) o.data.dmem).get? q).isSome = true := h
    rwa [view_mapped hK hs.mem.mem q] at h

end

end ProverAsm.Runtime.Open
