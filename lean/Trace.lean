import PinProof

/-! Author dIHlHIb. AI-made, no human review.
Expose two timed wires per site, in forward execution order. -/
namespace Products.Sites

abbrev Timed := Wire × Nat
def early (P : List Timed) (d : Nat) : List Wire :=
  (P.filter fun x => x.2 < d).map Prod.fst

theorem mem_early {P d w} : w ∈ early P d ↔ ∃ n < d, (w,n) ∈ P := by
  simp only [early,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w,n⟩,⟨m,h⟩,rfl⟩; exact ⟨n,h,m⟩
  · rintro ⟨n,h,m⟩; exact ⟨(w,n),⟨m,h⟩,rfl⟩

def start : List Timed := inputs.map fun w => (w,0)
def Good (P : List Timed) (u v : Timed) : Prop :=
  0 < u.2 ∧ u.2 ≤ v.2 ∧
  (∀ d, u.2 ≤ d → Fits (early P d) u.1 u.1) ∧
  (∀ d, v.2 ≤ d → Fits (early P d) u.1 v.1)

inductive Run : List Timed → Nat → List Timed → Prop
  | nil : Run P 0 []
  | step : Good P u v → Run (P ++ [u,v]) n R → Run P (n+1) (u::v::R)

theorem Run.snoc {P n R u v} (r : Run P n R) (g : Good (P ++ R) u v) :
    Run P (n+1) (R ++ [u,v]) := by
  induction r with
  | nil => rw [List.append_nil] at g; exact .step g .nil
  | step h _ ih => exact .step h (ih (by simpa using g))

def timed (ss : List Site) := (pool ss).zip (depths ss)
theorem sameLen (ss) : (pool ss).length = (depths ss).length := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp only [pool,next,depths,List.length_append,ih,List.length_cons,List.length_nil]

theorem timedPin (ss i) : (pin (pool ss) i, (depths ss).getD i 0) ∈ timed ss := by
  have aux (w : List Wire) (d : List Nat) (j : Nat) (e : w.length = d.length) :
      (w.getD j (fun _ _ => 0), d.getD j 0) ∈ w.zip d ∨
      (w.getD j (fun _ _ => 0), d.getD j 0) = ((fun _ _ => 0),0) := by
    induction w generalizing d j with
    | nil => cases d <;> simp_all [List.getD]
    | cons x xs ih =>
      cases d with
      | nil => simp at e
      | cons y ys =>
        cases j with
        | zero => exact Or.inl List.mem_cons_self
        | succ j =>
          rcases ih ys j (by simpa using e) with h|h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
  rcases aux (pool ss) (depths ss) i (sameLen ss) with h|h
  · exact h
  · unfold pin; rw [h]; clear h
    induction ss with
    | nil => exact List.mem_cons_self
    | cons s ss ih =>
      unfold timed; rw [pool,depths]; unfold next
      dsimp only
      rw [List.zip_append (sameLen ss)]
      exact List.mem_append_left _ ih

def common (s : Site) := [s.i0,s.i1,s.i2,s.i3,s.i4]
def height (ss : List Site) (s : Site) :=
  (common s).foldl (fun a i => max a ((depths ss).getD i 0)) 0
def out (ss : List Site) (s : Site) (i : Nat) : Wire :=
  fun x y => lut s.init (pin (pool ss) s.i0 x y) (pin (pool ss) s.i1 x y)
    (pin (pool ss) s.i2 x y) (pin (pool ss) s.i3 x y) (pin (pool ss) s.i4 x y)
    (pin (pool ss) i x y)

theorem soundPins (ss s i d) (a : height ss s < d)
    (b : (depths ss).getD i 0 < d) :
    Fits (early (timed ss) d) (out ss s 0) (out ss s i) := by
  let w := pin (pool ss)
  have z : w 0 = fun _ _ => 0 := by
    have front (ss : List Site) : ∃ t, pool ss = inputs ++ t := by
      induction ss with
      | nil => exact ⟨[],rfl⟩
      | cons s ss ih =>
        obtain ⟨t,h⟩ := ih
        unfold pool next; rw [h,List.append_assoc]; exact ⟨_,rfl⟩
    obtain ⟨t,h⟩ := front ss
    unfold w; rw [h]; rfl
  have usePin (j) (h : (depths ss).getD j 0 < d) : w j ∈ early (timed ss) d :=
    mem_early.mpr ⟨_,h,timedPin ss j⟩
  refine ⟨w i,usePin i b,?_,(common s).map w,by simp [common],?_,?_⟩
  · intro r e
    unfold val out; change w i r.1 r.2 = 0 at e
    unfold w at e z; rw [e,z]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    apply usePin
    simp only [height,common,List.foldl_cons,List.foldl_nil,Nat.max_lt] at a
    simp only [common,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> omega
  · intro r t e
    have eq (j) (m : j ∈ common s) : w j r.1 r.2 = w j t.1 t.2 :=
      e (w j) (List.mem_map.mpr ⟨j,m,rfl⟩)
    unfold w at eq z
    unfold val out
    rw [eq s.i0 (by simp [common]),eq s.i1 (by simp [common]),eq s.i2 (by simp [common]),
        eq s.i3 (by simp [common]),eq s.i4 (by simp [common]),z]
    exact ⟨rfl,fun h => by unfold w at h; rw [h]⟩

theorem execute (ss) : ∃ R, timed ss = start ++ R ∧ Run start ss.length R := by
  induction ss with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons s ss ih =>
    obtain ⟨R,e,run⟩ := ih
    let a := height ss s
    let b := max a ((depths ss).getD s.i5 0)
    let u := (out ss s 0,a+1)
    let v := (out ss s s.i5,b+1)
    refine ⟨R ++ [u,v],?_,run.snoc ?_⟩
    · rw [← List.append_assoc,← e]
      unfold timed; rw [pool,depths]; unfold next
      dsimp only; rw [List.zip_append (sameLen ss)]; rfl
    · rw [← e]
      have zero : (depths ss).getD 0 0 = 0 := by
        have front (ss : List Site) : ∃ t, depths ss = List.replicate 9 0 ++ t := by
          induction ss with
          | nil => exact ⟨[],rfl⟩
          | cons s ss ih =>
            obtain ⟨t,h⟩ := ih
            rw [depths,h]; dsimp only; rw [List.append_assoc]; exact ⟨_,rfl⟩
        obtain ⟨t,h⟩ := front ss; rw [h]; rfl
      unfold u v b a; simp only [Good]
      exact ⟨by omega,by omega,fun d h => soundPins ss s 0 d h (by omega),
        fun d h => soundPins ss s s.i5 d (by omega) (by omega)⟩
end Products.Sites
