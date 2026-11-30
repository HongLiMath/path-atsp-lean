import PathATSP.Graph.ArtificialPath

section

namespace PathATSP.Graph
open Metric

theorem request_valid {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (r : List V) (a : V) (xs : List V)
    (hit : request alg g vs all r a = some xs) : Tour g r a xs := by
  unfold request at hit
  split at hit
  · split at hit
    · cases hit; exact alg.valid _ _ _ _ _
    · contradiction
  · contradiction

theorem trial_valid {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (m : Nat) (Q : List (Trace V))
    (hit : trial alg g vs all s t m = some Q) :
    legalFamily g Q ∧ ∀v,v∈visited Q := by
  unfold trial at hit
  cases h : request alg (augmented g s t m) (augVertices vs m) (aug_all vs all m)
    (augVertices vs m) (Sum.inl s) with
  | none => simp [h] at hit
  | some z =>
    simp [h] at hit
    subst Q
    have valid := request_valid _ _ _ _ _ _ _ h
    exact ⟨(split_spec g s t m (.inl s) z valid.1).1,fun v => split_visits _ _ _ _ _ _ valid.1 v
      ((valid.2.2 _).mpr (aug_all vs all m _))⟩

/-- Each parameter m represents an artificial path of length m+2. -/
def artificialPathParameters (n : Nat) :=
  (Reference.guesses (n^2)).map fun b => min b (n^2)-2

theorem length_artificialPathParameters (n : Nat) : (artificialPathParameters n).length=(n^2).log2+2 := by
  simp [artificialPathParameters,Reference.guess_count]

theorem artificialPathParameter_le (n m : Nat) (h : m∈artificialPathParameters n) : m≤n^2 := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)

def guesses {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) :=
  ((artificialPathParameters vs.length).filterMap (trial alg g vs all s t)).filter
    fun Q => decide (Q.length ≤ 2*f.num+1)

def reference {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) := DP.cheapest uses (guesses alg g vs all s t)

theorem reference_spec {f : Factor} (alg : Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s ≠ t) (xs : List V) (legal : Legal g s xs)
    (finish : Local.last s xs=t) (cover : ∀v,v∈s::xs) (size : xs.length≤vs.length^2) :
    ∃ Q, reference alg g vs all s t = some Q ∧ legalFamily g Q ∧ (∀v,v∈visited Q) ∧
      Q.length ≤ 2*f.num+1 ∧ f.den*uses Q ≤ 3*f.num*xs.length := by
  have pos : 0<xs.length := by
    cases xs with
    | nil => exact False.elim (st finish)
    | cons => simp
  obtain ⟨b,hb,lb,ub⟩ := Reference.good_guess xs.length (vs.length^2) pos size
  let m := min b (vs.length^2)-2
  have fit : m∈artificialPathParameters vs.length := List.mem_map.mpr ⟨b,hb,rfl⟩
  obtain ⟨cand,hit,_,_,cap,price⟩ := trial_good alg g vs all s t xs legal finish cover m
    (by dsimp [m]; omega) (by dsimp [m]; omega)
  let opts := guesses alg g vs all s t
  have hm : cand∈opts := List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨m,fit,hit⟩,decide_eq_true cap⟩
  obtain ⟨Q,hq,cheap⟩ := (DP.cheapest_spec uses opts).2 _ hm
  obtain ⟨raw,cap₂⟩ := List.mem_filter.mp ((DP.cheapest_spec uses opts).1 _ hq)
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp raw
  obtain ⟨ok,cov⟩ := trial_valid _ _ _ _ _ _ _ _ hk
  exact ⟨Q,hq,ok,cov,of_decide_eq_true cap₂,Nat.le_trans (Nat.mul_le_mul_left _ cheap) price⟩

end PathATSP.Graph

end

namespace PathATSP.Graph
open Metric

def Steps (R : V → V → Prop) (a : V) : List V → Prop
  | [] => True
  | b::xs => R a b ∧ Steps R b xs

theorem steps_inside {R : V → V → Prop} (r : List V) (a : V) (xs : List V)
    (pairs : ∀ x ∈ r, ∀ y ∈ r, R x y) (inside : a::xs ⊆ r) : Steps R a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons y ys ih => exact ⟨pairs _ (inside List.mem_cons_self) _
      (inside (List.mem_cons_of_mem _ List.mem_cons_self)),ih y (fun _ h => inside (List.mem_cons_of_mem _ h))⟩

def concatenate [DecidableEq V] (tab : Table V) (a : V) : List V → Option (List V)
  | [] => some []
  | b::bs => do return (← read tab a b) ++ (← concatenate tab b bs)

theorem last_in (a : V) (xs : List V) : Local.last a xs ∈ a::xs := by
  induction xs generalizing a with
  | nil => exact List.mem_cons_self
  | cons y ys ih => exact List.mem_cons_of_mem _ (ih y)

theorem concatenate_spec [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (a : V) (xs : List V) (finite : Steps (fun x y => distance g vs M x y<M) a xs) :
    ∃ w, concatenate (shortest g vs) a xs = some w ∧ Legal g a w ∧
      Local.last a w = Local.last a xs ∧ a::xs ⊆ a::w ∧ w.length=edgeSum (distance g vs M) a xs := by
  induction xs generalizing a with
  | nil => exact ⟨[],rfl,trivial,rfl,fun _ h => h,rfl⟩
  | cons b bs ih =>
    obtain ⟨p,hp,lp,ep,np⟩ := expand g vs all M a b finite.1
    obtain ⟨q,hq,lq,eq,cq,nq⟩ := ih b finite.2
    refine ⟨p++q,by simp [concatenate,hp,hq],(legal_append _ _ _ _).mpr ⟨lp,ep.symm ▸ lq⟩,
      by rw [Local.last_append,ep]; exact eq,?_,by simp [np,nq,edgeSum]⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp (cq h) with rfl | hm
      · have hb := last_in a p
        rw [ep] at hb
        exact List.mem_append_left q hb
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hm)

theorem short_from_reach [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (x y : V) (h : Reach g x y) : distance g vs M x y ≤ vs.length := by
  obtain ⟨w,hw,fin⟩ := h
  obtain ⟨p,hp,_⟩ := best g vs all x y w hw fin
  have size := ((shortest_spec g vs all vs.length x y).1 p hp).2.2
  exact Nat.le_trans (show distance g vs M x y ≤ p.length by simp [distance,hp,Nat.min_le_right]) size

theorem reaches_sublist (g : Digraph V) (a : V) (xs ys : List V) (leg : Legal g a xs)
    (sub : ys.Sublist xs) : Steps (Reach g) a (ys++[Local.last a xs]) := by
  induction sub generalizing a with
  | slnil => exact ⟨.refl _ _,trivial⟩
  | @cons is js b rest ih =>
    have step : Reach g a b := ⟨[b],⟨leg.1,trivial⟩,rfl⟩
    have tail := ih b leg.2
    cases is with
    | nil => exact ⟨step.trans tail.1,trivial⟩
    | cons c cs => exact ⟨step.trans tail.1,tail.2⟩
  | @cons₂ is js b rest ih => exact ⟨⟨[b],⟨leg.1,trivial⟩,rfl⟩,ih b leg.2⟩

theorem edge_bound (R : V→V→Prop) (d : V→V→Nat) (n : Nat) (bound : ∀ x y, R x y → d x y ≤ n)
    (a : V) (xs : List V) (h : Steps R a xs) :
    edgeSum d a xs ≤ xs.length*n ∧ Steps (fun x y => d x y ≤ n) a xs := by
  induction xs generalizing a with
  | nil => simp [edgeSum,Steps]
  | cons b bs ih =>
    obtain ⟨cost,rest⟩ := ih b h.2
    simp only [edgeSum,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact ⟨by have := bound a b h.1; omega,bound a b h.1,rest⟩

theorem steps_mono {R S : V→V→Prop} (f : ∀x y,R x y → S x y) (a : V) (xs : List V)
    (p : Steps R a xs) : Steps S a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons b bs ih => exact ⟨f _ _ p.1,ih b p.2⟩

theorem arc_cost [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs) (M : Nat)
    (a : V) (xs : List V) (legal : Legal g a xs) : edgeSum (distance g vs M) a xs ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [edgeSum]
  | cons b bs ih =>
    have h : distance g vs M a b ≤ 1 := distance_le_length g vs all M a [b] ⟨legal.1,trivial⟩
    have t := ih b legal.2
    simp only [edgeSum,List.length_cons]; omega

theorem route_last (d : DirectedMetric V) (x : V) (xs : List V) :
    route d.dist x xs (Local.last x xs) = edgeSum d.dist x xs := by
  induction xs generalizing x with
  | nil => simp [Local.last,route,edgeSum,d.self]
  | cons b bs ih => simp [route,Local.last,edgeSum,ih]

theorem short_competitor_product_bound [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (large : vs.length<M) (s t : V) (st : s≠t) (xs : List V)
    (leg : Legal g s xs) (fin : Local.last s xs=t) (cov : ∀v,v∈s::xs) :
    ∃ w, Legal g s w ∧ Local.last s w=t ∧ (∀v,v∈s::w) ∧
      w.length ≤ xs.length ∧ w.length ≤ (vs.length+1)*(vs.length-1) := by
  let d := metric g vs all M
  let ys := fresh [s,t] xs
  obtain ⟨nd,cover,price⟩ := shortcut_hamiltonian d s t st xs (fun v => List.mem_append_left [t] (cov v))
  have size := nodup_length _ vs nd (fun v _ => all v)
  change (s::(ys++[t])).length ≤ vs.length at size
  have reaches := reaches_sublist g s xs ys leg (fresh_sublist [s,t] xs)
  rw [fin] at reaches
  have steps := edge_bound (Reach g) d.dist vs.length (short_from_reach g vs all M) s (ys++[t]) reaches
  obtain ⟨w,_,hw,ew,cw,nw⟩ := concatenate_spec g vs all M s (ys++[t])
    (steps_mono (fun _ _ cost => Nat.lt_of_le_of_lt cost large) _ _ steps.2)
  have original : route d.dist s xs t ≤ xs.length := by
    rw [← fin,route_last]; exact arc_cost g vs all M s xs leg
  refine ⟨w,hw,by simpa [Local.last_append,Local.last] using ew,fun v => cw (cover v),?_,?_⟩
  · rw [nw]; change edgeSum d.dist s (ys ++ [t]) ≤ _; rw [← route_eq_edgeSum]; exact Nat.le_trans price original
  · rw [nw,Nat.mul_comm (vs.length+1)]
    have parts : (ys++[t]).length ≤ vs.length-1 := by
      simp only [List.length_cons] at size; omega
    exact Nat.le_trans steps.1 (Nat.mul_le_mul parts (Nat.le_succ _))

theorem succ_mul_pred_le_sq (n : Nat) : (n+1)*(n-1) ≤ n^2 := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.add_sub_cancel,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem short_competitor [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (M : Nat) (large : vs.length<M) (s t : V) (st : s≠t) (xs : List V)
    (leg : Legal g s xs) (fin : Local.last s xs=t) (cov : ∀v,v∈s::xs) :
    ∃ w, Legal g s w ∧ Local.last s w=t ∧ (∀v,v∈s::w) ∧
      w.length ≤ xs.length ∧ w.length ≤ vs.length^2 := by
  obtain ⟨w,h,endW,cv,short,sz⟩ := short_competitor_product_bound g vs all M large s t st xs leg fin cov
  exact ⟨w,h,endW,cv,short,Nat.le_trans sz (succ_mul_pred_le_sq _)⟩

end PathATSP.Graph
