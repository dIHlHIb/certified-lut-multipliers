import Claims

/-! Author dIHlHIb. AI-made, no human review.
Each node gives two rows that force a new distinguishing pin. -/
namespace Products.Sites

abbrev Row := BitVec 4 × BitVec 3
def val (w : Wire) (r : Row) := w r.1 r.2

def Fits (A : List Wire) (u v : Wire) : Prop :=
  ∃ s ∈ A, (∀ r, val s r = 0 → val u r = val v r) ∧
    ∃ bs : List Wire, bs.length ≤ 5 ∧ (∀ w ∈ bs, w ∈ A) ∧
    ∀ r t, (∀ w ∈ bs, val w r = val w t) →
      val u r = val u t ∧ (val s r = val s t → val v r = val v t)

theorem Fits.mono {A B u v} (h : Fits A u v) (sub : ∀ w ∈ A, w ∈ B) : Fits B u v := by
  obtain ⟨s,hs,e,bs,n,m,ok⟩ := h
  exact ⟨s, sub s hs, e, bs,n, fun w hw => sub w (m w hw),ok⟩

/-- Read the probes in order. Each pair of rows either has already
been distinguished, or forces one new wire among the five common pins.
We branch on every available wire that separates them. -/
abbrev Probe := Row × Row

def clash (u v s : Wire) (q : Probe) : Bool :=
  val u q.1 != val u q.2 ||
  (val s q.1 == val s q.2 && val v q.1 != val v q.2)

def diff (q : Probe) (w : Wire) : Bool := val w q.1 != val w q.2

def block (A : List Wire) (u v s : Wire) : List Probe → List Wire → Nat → Bool
  | [], _, _ => false
  | q::qs, used, n =>
    if clash u v s q && !(used.any (diff q)) then
      match n with
      | 0 => true
      | k+1 => A.all fun w => !(diff q w) || block A u v s qs (w::used) k
    else block A u v s qs used n

structure Cut where
  low : List Row
  tests : List Probe

def reject (A : List Wire) (u v : Wire) (c : Cut) : Bool :=
  A.all fun s =>
    c.low.any (fun r => val s r == 0 && val u r != val v r) ||
    block A u v s c.tests [] 5

theorem block_sound {A u v s qs used n} (h : block A u v s qs used n = true)
    (bs : List Wire) (len : bs.length ≤ n) (sub : ∀ w ∈ bs, w ∈ A)
    (ok : ∀ r t, (∀ w ∈ used ++ bs, val w r = val w t) →
      val u r = val u t ∧ (val s r = val s t → val v r = val v t)) : False := by
  classical
  induction qs generalizing used n bs with
  | nil => contradiction
  | cons q qs ih =>
    rw [block.eq_def] at h
    dsimp only at h
    split at h
    next cond =>
      obtain ⟨bad,old⟩ := Bool.and_eq_true_iff.mp cond
      have force : ∃ w ∈ bs, diff q w = true := by
        apply Classical.byContradiction; intro hn
        have eq : ∀ w ∈ used ++ bs, val w q.1 = val w q.2 := by
          intro w hw
          apply Classical.byContradiction; intro ne
          have d : diff q w = true := by simp [diff, ne]
          rcases List.mem_append.mp hw with m|m
          · have t := List.any_eq_true.mpr (show ∃ w ∈ used, diff q w = true from ⟨w,m,d⟩)
            simp [t] at old
          · exact hn ⟨w,m,d⟩
        have e := ok q.1 q.2 eq
        by_cases es : val s q.1 = val s q.2
        · simp [clash,e.1,es,e.2 es] at bad
        · simp [clash,e.1,es] at bad
      obtain ⟨w,m,d⟩ := force
      have pos := List.length_pos_of_mem m
      cases n with
      | zero => omega
      | succ k =>
        have step := List.all_eq_true.mp h w (sub w m)
        simp only [d,Bool.not_true,Bool.false_or] at step
        apply ih step (bs.erase w)
        · rw [List.length_erase_of_mem m]; omega
        · exact fun z hz => sub z (List.mem_of_mem_erase hz)
        · intro r t e
          apply ok
          intro z hz
          apply e
          rcases List.mem_append.mp hz with hz|hz
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ hz)
          · by_cases eq : z = w
            · subst z; exact List.mem_append_left _ List.mem_cons_self
            · exact List.mem_append_right _ ((List.mem_erase_of_ne eq).mpr hz)
    next => exact ih h bs len sub ok

theorem reject_sound {A u v c} (h : reject A u v c = true) : ¬ Fits A u v := by
  rintro ⟨s,hs,e,bs,n,m,ok⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h s hs) with low|b
  · obtain ⟨r,_,hr⟩ := List.any_eq_true.mp low
    have z : val s r = 0 := by simpa using (Bool.and_eq_true_iff.mp hr).1
    simp [e r z] at hr
  · exact block_sound b bs n m ok

end Products.Sites
