import Tiles

/-! A dual-output site model for the selected sums. Author dIHlHIb.
AI-assisted work without human review. -/
namespace Products.Sites
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

abbrev Wire := BitVec 4 → BitVec 3 → BitVec 1
def inputs : List Wire :=
  [fun _ _ => 0, fun _ _ => 1, fun x _ => x.extractLsb' 0 1,
   fun x _ => x.extractLsb' 1 1, fun x _ => x.extractLsb' 2 1,
   fun x _ => x.extractLsb' 3 1, fun _ y => y.extractLsb' 0 1,
   fun _ y => y.extractLsb' 1 1, fun _ y => y.extractLsb' 2 1]

structure Site where
  init : BitVec 64
  i0 : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  i4 : Nat
  i5 : Nat

/-- Out-of-range addresses just mean a wire tied low. -/
def pin (w : List Wire) (i : Nat) := w.getD i (fun _ _ => 0)

def next (w : List Wire) (s : Site) : List Wire :=
  let output := fun (i : Nat) x y => lut s.init (pin w s.i0 x y)
    (pin w s.i1 x y) (pin w s.i2 x y) (pin w s.i3 x y)
    (pin w s.i4 x y) (pin w i x y)
  w ++ [output 0, output s.i5]

/-- Sites in reverse topological order. -/
def pool : List Site → List Wire
  | [] => inputs
  | s::ss => next (pool ss) s

theorem count (ss : List Site) : (pool ss).length = 9 + 2*ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [pool,next,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem available (ss : List Site) : ∀ w ∈ inputs, w ∈ pool ss := by
  induction ss with
  | nil => exact fun _ h => h
  | cons s ss ih => exact fun _ h => List.mem_append_left _ (ih _ h)

theorem connected (ss : List Site) (i : Nat) : pin (pool ss) i ∈ pool ss := by
  unfold pin List.getD
  cases h : (pool ss)[i]? with
  | none => exact available ss _ List.mem_cons_self
  | some w => exact List.mem_of_getElem? h

structure Ports where
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat

def pack (a b c d e f : BitVec 1) : BitVec 8 :=
  (f ++ e ++ d ++ c ++ b ++ a).zeroExtend 8

def Computes (a b c : BitVec 4) (ss : List Site) (p : Ports) : Prop :=
  ∀ x y, let bit := fun i => pin (pool ss) i x y
         pack (bit p.p0) (bit p.p1) (bit p.p2) (bit p.p3) (bit p.p4) (bit p.p5) =
           selected a b c x y

def outputs (a b c : BitVec 4) : List Wire :=
  [0,1,2,3,4,5].map fun i x y => (selected a b c x y).extractLsb' i 1

private theorem unpack : ∀ a b c d e f : BitVec 1,
    let v := pack a b c d e f
    v.extractLsb' 0 1 = a ∧ v.extractLsb' 1 1 = b ∧ v.extractLsb' 2 1 = c ∧
    v.extractLsb' 3 1 = d ∧ v.extractLsb' 4 1 = e ∧ v.extractLsb' 5 1 = f := by
  decide +kernel

theorem required {a b c ss p} (ok : Computes a b c ss p) :
    ∀ w ∈ outputs a b c, w ∈ pool ss := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  have bits (x : BitVec 4) (y : BitVec 3) := unpack (pin (pool ss) p.p0 x y)
    (pin (pool ss) p.p1 x y) (pin (pool ss) p.p2 x y) (pin (pool ss) p.p3 x y)
    (pin (pool ss) p.p4 x y) (pin (pool ss) p.p5 x y)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · have h : (fun x y => (selected a b c x y).extractLsb' 0 1) = pin (pool ss) p.p0 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).1
    exact h.symm ▸ connected ss p.p0
  · have h : (fun x y => (selected a b c x y).extractLsb' 1 1) = pin (pool ss) p.p1 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).2.1
    exact h.symm ▸ connected ss p.p1
  · have h : (fun x y => (selected a b c x y).extractLsb' 2 1) = pin (pool ss) p.p2 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).2.2.1
    exact h.symm ▸ connected ss p.p2
  · have h : (fun x y => (selected a b c x y).extractLsb' 3 1) = pin (pool ss) p.p3 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).2.2.2.1
    exact h.symm ▸ connected ss p.p3
  · have h : (fun x y => (selected a b c x y).extractLsb' 4 1) = pin (pool ss) p.p4 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).2.2.2.2.1
    exact h.symm ▸ connected ss p.p4
  · have h : (fun x y => (selected a b c x y).extractLsb' 5 1) = pin (pool ss) p.p5 := by
      funext x y
      rw [← ok x y]
      exact (bits x y).2.2.2.2.2
    exact h.symm ▸ connected ss p.p5
private theorem enough {α : Type} [DecidableEq α] {l : List α} (nd : l.Nodup)
    (r : List α) (sub : ∀ x ∈ l, x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have mem := sub x List.mem_cons_self
    have h := ih tail (r.erase x) fun y hy => by
      have ne : y ≠ x := fun e => fresh (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem mem] at h
    have pos := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

def signature (probes : List (BitVec 4 × BitVec 3)) (w : Wire) :=
  probes.map fun z => w z.1 z.2

def Distinct (a b c : BitVec 4) (probes : List (BitVec 4 × BitVec 3)) :=
  ((inputs ++ outputs a b c).map (signature probes)).Nodup

theorem lower {a b c probes} (d : Distinct a b c probes) {ss p}
    (ok : Computes a b c ss p) : 3 ≤ ss.length := by
  have h := enough d ((pool ss).map (signature probes)) fun y hy => by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨w, (List.mem_append.mp hw).elim (available ss w) (required ok w), rfl⟩
  rw [List.length_map,List.length_map,count] at h
  change 15 ≤ 9 + 2*ss.length at h
  omega

/-- Structural depth follows every connected pin. O5 ignores I5. -/
def depths : List Site → List Nat
  | [] => List.replicate 9 0
  | s::ss =>
    let d := depths ss
    let atPin := fun i => d.getD i 0
    let base := [s.i0,s.i1,s.i2,s.i3,s.i4].foldl (fun acc i => max acc (atPin i)) 0
    d ++ [base+1, max base (atPin s.i5)+1]

def levels (ss : List Site) (p : Ports) : Nat :=
  [p.p0,p.p1,p.p2,p.p3,p.p4,p.p5].foldl
    (fun acc i => max acc ((depths ss).getD i 0)) 0

/-- Minimum site count and depth of the displayed witness. -/
def MinimumThree (a b c : BitVec 4) (depth : Nat) :=
  (∃ ss p, Computes a b c ss p ∧ ss.length = 3 ∧ levels ss p = depth) ∧
    ∀ ss p, Computes a b c ss p → 3 ≤ ss.length

#print axioms lower
end Products.Sites
