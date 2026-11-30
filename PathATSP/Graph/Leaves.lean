import PathATSP.Graph.Walks
import PathATSP.Reduction.Single

section

namespace PathATSP.Graph
open Metric

def seed {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (r : List V) (a : V) :=
  match request alg (induced g r) vs all r a with
  | some w => fresh [a] w
  | none => []

theorem seed_closed {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (M : Nat) (key : V→Nat) (r : List V) (a : V) (ha : a∈r)
    (members : ∀v,v∈r ↔ key v=key a)
    (finite : ∀x∈r,∀y∈r,distance (restricted g key) vs M x y<M)
    (xs : List V) (vis : ∀v,v∈a::xs ↔ v∈r) :
    Oracle.HamOn r a (seed alg g vs all r a) ∧
    f.den * route (distance (restricted g key) vs M) a (seed alg g vs all r a) a ≤
      f.num * route (distance (restricted g key) vs M) a xs a := by
  let d := metric (restricted g key) vs all M
  have inside : a::(xs++[a]) ⊆ r := by
    intro v h
    rcases List.mem_append.mp (show v∈(a::xs)++[a] from h) with hm | hm
    · exact (vis v).mp hm
    · exact List.mem_singleton.mp hm ▸ ha
  obtain ⟨w,_,legal,fin,seen,cost⟩ := concatenate_spec (restricted g key) vs all M a (xs++[a])
    (steps_inside r a _ finite inside)
  have parts := (restricted_legal_iff g key a w).mp legal
  have used : a::w ⊆ r := by
    intro v h
    rcases List.mem_cons.mp h with rfl | h
    · exact ha
    · exact (members v).mpr (parts.2 v h)
  have cmp : Tour (induced g r) r a w :=
    ⟨induce_legal _ _ _ _ parts.1 used,by simpa [Local.last_append,Local.last] using fin,
      fun v => ⟨fun h => used h,fun h => seen (List.mem_append_left [a] ((vis v).mpr h))⟩⟩
  obtain ⟨z,hit,valid,cheap⟩ := request_spec alg (induced g r) vs all r a w cmp
  have sound := uninduce_legal g r a z valid.1
  have restrictedSound := (restricted_legal_iff g key a z).mpr
    ⟨sound,fun v hv => (members v).mp ((valid.2.2 v).mp (List.mem_cons_of_mem _ hv))⟩
  have endCost : route d.dist a z a ≤ z.length := by
    conv => lhs; arg 4; rw [← valid.2.1]
    rw [route_last]; exact arc_cost _ vs all M a z restrictedSound
  have price := Nat.le_trans (shortcut_cost d a a (fresh_sublist [a] z)) endCost
  rw [seed,hit]
  refine ⟨⟨by simp [fresh_nodup,mem_fresh],?_⟩,?_⟩
  · intro v; rw [← valid.2.2 v]; by_cases eq : v=a <;> simp [mem_fresh,eq]
  · rw [route_eq_edgeSum _ a a xs,←cost]
    exact Nat.le_trans (Nat.mul_le_mul_left _ price) cheap

theorem seed_length {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V) (vs : List V)
    (all : ∀v,v∈vs) (r : List V) (a : V) : (seed alg g vs all r a).length ≤ r.length := by
  unfold seed
  split
  next w h =>
    have hw := request_valid _ _ _ _ _ _ _ h
    exact nodup_length _ _ (fresh_nodup _ _) (fun x hx => (hw.2.2 x).mp
      (List.mem_cons_of_mem _ ((mem_fresh _ _ x).mp hx).1))
  next => simp

theorem metric_mono [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (k : V→Nat) (x y : V) : distance g vs M x y ≤ distance (restricted g k) vs M x y := by
  by_cases h : distance (restricted g k) vs M x y<M
  · obtain ⟨w,_,leg,fin,len⟩ := expand _ vs all M x y h
    rw [←len,←fin]
    exact distance_le_length g vs all M x w ((restricted_legal_iff _ _ _ _).mp leg).1
  · have le : distance g vs M x y ≤ M := by unfold distance; split <;> simp [Nat.min_le_left]
    omega

theorem internal_arc [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (pos : 0<M) (k : V→Nat) (x y : V) (arc : g.arc x y=true) (same : k x=k y) :
    distance (restricted g k) vs M x y ≤ distance g vs M x y := by
  have unit := restricted_dominates g vs all M k x y same arc
  by_cases h : distance g vs M x y=0
  · obtain ⟨w,_,_,fin,len⟩ := expand g vs all M x y (by omega)
    have empty : w=[] := List.length_eq_zero_iff.mp (len.trans h)
    rw [empty] at fin
    change x=y at fin
    subst y
    exact Nat.le_of_eq ((metric (restricted g k) vs all M).self x |>.trans h.symm)
  · change distance (restricted g k) vs M x y ≤ 1 at unit
    omega

end PathATSP.Graph

end

namespace PathATSP.Graph
open Metric Partition BlockBridge Compiler DP

private theorem prefix_legal (g : Digraph V) (p : V→Bool) (a : V) (xs : List V)
    (leg : Legal g a xs) : Legal g a (xs.takeWhile p) := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih =>
    cases h : p b
    · simp [List.takeWhile_cons,h,Legal]
    · simpa [List.takeWhile_cons,h,Legal] using And.intro leg.1 (ih b leg.2)

private theorem blocks_legal (g : Digraph V) (p : V→Bool) (prev : Bool) (a : V)
    (xs : List V) (leg : Legal g a xs) : legalFamily g (blocksFrom p prev (a::xs)) := by
  induction xs generalizing a prev with
  | nil =>
    simp only [blocksFrom]; split <;> simp [legalFamily,List.takeWhile,Legal]
  | cons b bs ih =>
    have next := ih (p a) b leg.2
    change legalFamily g (if _ then _ :: blocksFrom p (p a) (b::bs) else blocksFrom p (p a) (b::bs))
    split
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact prefix_legal g p a (b::bs) leg
      · exact next q h
    · exact next

theorem internal_domination [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (pos : 0<M) (k : V→Nat) (P : List (Trace V)) (ok : legalFamily g P) :
    InternalDomination (metric g vs all M) (metric (Graph.restricted g k) vs all M) k P := by
  intro u hu same
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hu
  have edge (x : V) (xs : List V) (leg : Legal g x xs) (mem : u∈Budget.walkUses (distance g vs M) x xs) :
      distance (Graph.restricted g k) vs M u.src u.dst ≤ u.cost := by
    induction xs generalizing x with
    | nil => contradiction
    | cons y ys ih =>
      rcases List.mem_cons.mp mem with eq | ht
      · subst u; exact internal_arc g vs all M pos k x y leg.1 same
      · exact ih y leg.2 ht
  exact edge _ _ (ok p hp) hm

theorem block_tally [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (pos : 0<M) (k : V→Nat) (i : Nat) (P : List (Trace V)) (ok : legalFamily g P) :
    let ps := BlockBridge.restricted (verticesOf k i) P
    tally (Walk.cost (distance (Graph.restricted g k) vs M)) ps ≤
      tally (Walk.cost (distance g vs M)) ps := by
  let S := verticesOf k i
  let d := distance g vs M
  let dL := distance (Graph.restricted g k) vs M
  have edge (x : V) (xs : List V) (leg : Legal g x xs) (same : ∀v∈x::xs,k v=i) :
      edgeSum dL x xs ≤ edgeSum d x xs := by
    induction xs generalizing x with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
      have hs : k x=k y := (same x List.mem_cons_self).trans (same y (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      exact Nat.add_le_add (internal_arc g vs all M pos k x y leg.1 hs)
        (ih y leg.2 (fun z hz => same z (List.mem_cons_of_mem _ hz)))
  have one (p : Walk V) (hp : p∈BlockBridge.restricted S P) : p.cost dL ≤ p.cost d := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨w,hw,hq⟩ := List.mem_flatMap.mp hq
    have leg := blocks_legal g S false w.first w.tail (ok w hw) q hq
    simp only [Walk.cost,liftTrace,lift_cost]
    exact edge q.first q.tail leg (fun v hv => of_decide_eq_true
      ((blocks_support S w v).mp ⟨q,hq,hv⟩).1)
  have sums (ps : Paths V) (le : ∀p∈ps,p.cost dL ≤ p.cost d) :
      tally (Walk.cost dL) ps ≤ tally (Walk.cost d) ps := by
    induction ps with
    | nil => exact Nat.le_refl _
    | cons p ps ih => exact Nat.add_le_add (le p List.mem_cons_self) (ih (fun w hw => le w (List.mem_cons_of_mem _ hw)))
  exact sums _ one

theorem family_cost [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (P : List (Trace V)) (ok : legalFamily g P) :
    Local.familyCost (metric g vs all M) P ≤ uses P := by
  induction P with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    exact Nat.add_le_add (arc_cost g vs all M q.first q.tail (ok q List.mem_cons_self))
      (ih (fun w hw => ok w (List.mem_cons_of_mem _ hw)))

private theorem term_le_sum (xs : List Nat) (f : Nat→Nat) (i : Nat) (mem : i∈xs) : f i≤Height.sumOn xs f := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem diam_le_error (d : DirectedMetric V) (key : V→Nat) (G : Geometry d key)
    (P : List (Trace V)) (cov : ∀v,∃w∈P,v∈w.first::w.tail) (x : V) :
    G.diam (key x) ≤ ErrorSum d P G := by
  let S := verticesOf key (key x)
  obtain ⟨p,hp,mx⟩ := cov x
  obtain ⟨q,hq,_⟩ := (blocks_support S p x).mpr ⟨by simp [S,verticesOf],mx⟩
  have member : liftTrace q ∈ BlockBridge.restricted S P :=
    List.mem_map.mpr ⟨q,List.mem_flatMap.mpr ⟨p,hp,hq⟩,rfl⟩
  have n := List.length_pos_of_mem member
  rw [restricted_length] at n
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ n)
    (term_le_sum G.keys (fun k => familyFragments (verticesOf key k) P*G.diam k) _ (G.covers x))

end PathATSP.Graph
