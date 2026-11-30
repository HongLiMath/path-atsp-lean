import PathATSP.Reduction.MultiReference

section

/-! Appendix A.1. Compute a tour with the capped distances cτ, select a
break in its cyclic order, and split it into paths. The retained edges have
their original costs, and each deleted edge with original cost at least τ
has capped cost τ. -/
set_option autoImplicit false
namespace PathATSP.CappedReference
open Metric Local Initialization
variable {V : Type}

def capped (d : DirectedMetric V) (τ : Nat) : DirectedMetric V where
  dist x y := min (d.dist x y) τ
  self x := by simp [d.self]
  triangle x y z := by have t := d.triangle x y z; omega

def split (d : DirectedMetric V) (τ : Nat) : V → List V → Chunks V
  | _, [] => ⟨[],[]⟩
  | x, y::ys =>
    let r := split d τ y ys
    if τ ≤ d.dist x y then ⟨[], r.family y⟩ else ⟨y::r.firstTail,r.other⟩

theorem split_order (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    ((split d τ a xs).family a).flatMap nodes = a::xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have h := ih b
    simp only [Chunks.family,List.flatMap_cons,nodes,List.cons_append] at h
    simp only [split]
    split <;> simp only [Chunks.family,List.flatMap_cons,nodes,List.cons_append,List.nil_append]
    all_goals rw [List.cons.injEq] at h; simp [h.2]

theorem split_cost (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    let r := split d τ a xs
    familyCost d (r.family a) + τ*r.other.length = edgeSum (capped d τ).dist a xs := by
  induction xs generalizing a with
  | nil => simp [split,Chunks.family,familyCost,cost,edgeSum]
  | cons b bs ih =>
    let r := split d τ b bs
    have h : edgeSum d.dist b r.firstTail + familyCost d r.other + τ*r.other.length =
      edgeSum (capped d τ).dist b bs := ih b
    by_cases cut : τ ≤ d.dist a b
    · simp only [split,if_pos cut,Chunks.family,familyCost,List.map_cons,List.sum_cons,cost,
        edgeSum,List.length_cons,Nat.mul_add,Nat.mul_one,capped,Nat.min_eq_right cut]
      change 0+(edgeSum d.dist b r.firstTail+familyCost d r.other)+(τ*r.other.length+τ) =
        τ+edgeSum (capped d τ).dist b bs
      omega
    · simp only [split,if_neg cut,Chunks.family,familyCost,List.map_cons,List.sum_cons,cost,
        edgeSum,capped,Nat.min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge cut))]
      change d.dist a b+edgeSum d.dist b r.firstTail+familyCost d r.other+τ*r.other.length =
        d.dist a b+edgeSum (capped d τ).dist b bs
      omega

theorem split_zero (d : DirectedMetric V) (τ : Nat)
    (light : ∀ x y, d.dist x y < τ → d.dist x y=0) (a : V) (xs : List V) :
    familyCost d ((split d τ a xs).family a)=0 := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have h := ih b
    simp only [Chunks.family,familyCost,List.map_cons,List.sum_cons,cost] at h
    simp only [split]; split
    · simpa only [Chunks.family,familyCost,List.map_cons,List.sum_cons,cost,edgeSum,Nat.zero_add] using h
    · rename_i hlt
      simpa only [Chunks.family,familyCost,List.map_cons,List.sum_cons,cost,edgeSum,
        light _ _ (Nat.lt_of_not_ge hlt),Nat.zero_add] using h

/-- The first expensive internal edge separates a prefix from a suffix. -/
def pivot (d : DirectedMetric V) (τ : Nat) : V → List V → Option (List V × V × List V)
  | _, [] => none
  | a, b::bs =>
    if τ ≤ d.dist a b then some ([],b,bs)
    else (pivot d τ b bs).map fun (l,x,r) => (b::l,x,r)

theorem pivot_spec (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    match pivot d τ a xs with
    | none => (split d τ a xs).other=[]
    | some (l,b,r) => xs=l++b::r ∧ τ≤d.dist (last a l) b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : τ ≤ d.dist a x
    · simp only [pivot,if_pos h]; exact ⟨rfl,h⟩
    · simp only [pivot,if_neg h]
      specialize ih x
      cases hres : pivot d τ x xs with
      | none => simpa [hres,split,h] using ih
      | some val =>
        obtain ⟨l,b,r⟩ := val
        simp only [hres,Option.map_some] at ih ⊢
        exact ⟨by rw [ih.1]; rfl,ih.2⟩

def cutTour (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :=
  match pivot d τ a xs with
  | none => (split d τ a xs).family a
  | some (l,b,r) => (split d τ b (r++a::l)).family b

theorem cutTour_spec (d : DirectedMetric V) (τ : Nat) (a : V) (xs : List V) :
    let Q := cutTour d τ a xs
    (Q.flatMap nodes).Perm (a::xs) ∧
    familyCost d Q ≤ route (capped d τ).dist a xs a ∧
    (Q.length=1 ∨ τ*Q.length ≤ route (capped d τ).dist a xs a) := by
  let D := (capped d τ).dist
  have h := pivot_spec d τ a xs
  cases hp : pivot d τ a xs with
  | none =>
    simp only [hp] at h
    have eq := split_cost d τ a xs
    dsimp only at eq
    simp only [h,List.length_nil,Nat.mul_zero,Nat.add_zero] at eq
    simp only [cutTour,hp]
    refine ⟨(split_order d τ a xs) ▸ List.Perm.refl _,?_,Or.inl (by simp [Chunks.family,h])⟩
    rw [eq,route_eq_edgeSum,edge_append]; omega
  | some val =>
    obtain ⟨l,b,r⟩ := val
    simp only [hp] at h
    obtain ⟨rfl,heavy⟩ := h
    simp only [cutTour,hp,split_order]
    have ord : ((b::r)++(a::l)).Perm ((a::l)++(b::r)) := List.perm_append_comm
    have walk : edgeSum D b (r++a::l) + τ = route D a (l++b::r) a := by
      rw [edge_append,route_append]
      change edgeSum D b r + (D (last b r) a + edgeSum D a l)+τ =
        edgeSum D a l + (D (last a l) b + route D b r a)
      have e : D (last a l) b=τ := Nat.min_eq_right heavy
      have e₂ : route D b r a=edgeSum D b r + D (last b r) a := by
        rw [route_eq_edgeSum,edge_append]; simp [edgeSum]
      omega
    have eq := split_cost d τ b (r++a::l)
    dsimp only at eq
    change _+_=edgeSum D b (r++a::l) at eq
    refine ⟨ord,?_,Or.inr ?_⟩
    · change _ ≤ route D a (l++b::r) a; omega
    · change τ*((split d τ b (r++a::l)).other.length+1)≤route D a (l++b::r) a
      rw [Nat.mul_add,Nat.mul_one]; omega

theorem cutTour_zero (d : DirectedMetric V) (τ : Nat)
    (light : ∀ x y, d.dist x y < τ → d.dist x y=0) (a : V) (xs : List V) :
    familyCost d (cutTour d τ a xs)=0 := by
  unfold cutTour
  split <;> apply split_zero d τ light

end PathATSP.CappedReference

end

/-! The threshold grid in Lemma A.1 depends on the number of vertices and
pairs. Assigning retained nonterminal occurrences across all walks gives
the n+k bound on the number of edges in the comparison solution. -/
set_option autoImplicit false
namespace PathATSP.CappedReference
open Metric Local
variable {V : Type}

def prices (d : DirectedMetric V) : V → List V → List Nat
  | _, [] => []
  | a, b::bs => d.dist a b :: prices d b bs

def fees (d : DirectedMetric V) (P : List (Trace V)) :=
  P.flatMap fun w => prices d w.first w.tail

private theorem prices_sum (d : DirectedMetric V) (a : V) (xs : List V) :
    (prices d a xs).sum=edgeSum d.dist a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [prices,edgeSum,ih]

private theorem sum_app (x y : List Nat) : (x++y).sum=x.sum+y.sum := by
  induction x with | nil => simp | cons a as ih => simp [ih,Nat.add_assoc]

theorem fees_sum (d : DirectedMetric V) (P : List (Trace V)) :
    (fees d P).sum=familyCost d P := by
  induction P with
  | nil => rfl
  | cons w ws ih =>
    change (prices d w.first w.tail ++ fees d ws).sum = cost d w + familyCost d ws
    rw [sum_app,prices_sum,ih,cost]

private theorem prices_length (d : DirectedMetric V) (a : V) (xs : List V) :
    (prices d a xs).length=xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b bs ih => simp [prices,ih]

private theorem prices_entry (d : DirectedMetric V) (a : V) (xs : List V) (u : Nat)
    (h : u∈prices d a xs) : ∃x y, d.dist x y=u := by
  induction xs generalizing a with
  | nil => contradiction
  | cons b bs ih =>
    obtain h | h := List.mem_cons.mp h
    · exact ⟨a,b,h.symm⟩
    · exact ih b h

theorem fees_entry (d : DirectedMetric V) (P : List (Trace V)) (u : Nat) (h : u∈fees d P) :
    ∃x y, d.dist x y=u := by
  obtain ⟨w,_,hs⟩ := List.mem_flatMap.mp h
  exact prices_entry d w.first w.tail u hs

theorem compact_aux [DecidableEq V] (d : DirectedMetric V) (P : List (Trace V)) :
    ∃ (Q : List (Trace V)) (used : List V), Q.length=P.length ∧
      used.Nodup ∧ used ⊆ Q.flatMap nodes ∧ P.flatMap nodes ⊆ Q.flatMap nodes ∧
      (fees d Q).length=used.length+Q.length ∧ familyCost d Q≤familyCost d P ∧
      profile Q=profile P := by
  induction P with
  | nil => exact ⟨[],[],rfl,List.nodup_nil,List.Subset.refl _,List.Subset.refl _,rfl,Nat.le_refl _,rfl⟩
  | cons w ws ih =>
    obtain ⟨qs,labels,len,uniq,sub,vis,sz,price,ends⟩ := ih
    let kept := fresh labels w.tail
    let p : Trace V := ⟨w.first,kept++[finish w]⟩
    have inside : kept⊆nodes p := fun _ hm => List.mem_cons_of_mem _ (List.mem_append_left _ hm)
    have freshOrd : (kept++labels).Nodup := List.pairwise_append.mpr
      ⟨fresh_nodup ..,uniq,fun x hx y hy e => (mem_fresh labels w.tail x |>.mp hx).2 (e ▸ hy)⟩
    refine ⟨p::qs,kept++labels,by simp [len],freshOrd,?_,?_,?_,?_,?_⟩
    · intro v hv; obtain h | h := List.mem_append.mp hv
      · exact List.mem_append_left _ (inside h)
      · exact List.mem_append_right _ (sub h)
    · intro v hv
      obtain hm | hm := List.mem_append.mp hv
      · obtain e | h := List.mem_cons.mp hm
        · exact List.mem_append_left _ (List.mem_cons.mpr (Or.inl e))
        · by_cases old : v∈labels
          · exact List.mem_append_right _ (sub old)
          · exact List.mem_append_left _ (inside ((mem_fresh ..).mpr ⟨h,old⟩))
      · exact List.mem_append_right _ (vis hm)
    · change (prices d p.first p.tail ++ fees d qs).length = _
      simp [prices_length,p,sz,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · have h := shortcut_cost d w.first (finish w) (fresh_sublist labels w.tail)
      rw [route_eq_edgeSum] at h
      have orig : route d.dist w.first w.tail (finish w)=cost d w := by
        rw [route_eq_edgeSum,edge_append]
        simp [cost,finish,edgeSum,d.self]
      rw [orig] at h
      exact Nat.add_le_add h price
    · simp [profile,p,finish,last_append,last] at ends ⊢
      exact ends

private theorem nodup_length [DecidableEq V] (xs ys : List V) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, uniq⟩ := List.nodup_cons.mp nd
    have hm : a ∈ ys := sub List.mem_cons_self
    have hs : xs ⊆ ys.erase a := by
      intro x hx
      apply (List.mem_erase_of_ne (show x ≠ a from fun h => fresh (h ▸ hx))).mpr
      exact sub (List.mem_cons_of_mem _ hx)
    have h := ih (ys.erase a) uniq hs
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    simp <;> omega

theorem compact [DecidableEq V] (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs)
    (P : List (Trace V)) (cov : Covers P) :
    ∃Q, profile Q=profile P ∧ Covers Q ∧ (fees d Q).length≤vs.length+P.length ∧
      familyCost d Q≤familyCost d P := by
  obtain ⟨Q,labels,len,uniq,_,vis,size,price,ports⟩ := compact_aux d P
  refine ⟨Q,ports,fun v => List.mem_flatMap.mp (vis (List.mem_flatMap.mpr (cov v))),?_,price⟩
  rw [size,len]; exact Nat.add_le_add_right (nodup_length labels vs uniq (fun v _ => all v)) _

def ceilLog (n : Nat) := if n≤1 then 0 else (n-1).log2+1

theorem ceilLog_spec (n : Nat) : n ≤ 2^ceilLog n := by
  by_cases h : n≤1
  · simp [ceilLog,h]
  · have z : n-1 < 2^((n-1).log2+1) := Nat.lt_log2_self
    simp only [ceilLog,if_neg h]; omega

theorem first_power (j c t : Nat) (positive : 0<c) (lo : c≤t) (hi : t≤2^j*c) :
    ∃ i≤j, t≤2^i*c ∧ 2^i*c<2*t := by
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,hi,by simp at *; omega⟩
  | succ j ih =>
    by_cases smaller : t≤2^j*c
    · obtain ⟨i,h,hl,hu⟩ := ih smaller; exact ⟨i,by omega,hl,hu⟩
    · exact ⟨j+1,Nat.le_refl _,hi,by rw [Nat.pow_succ,Nat.mul_right_comm]; omega⟩

def distances (d : DirectedMetric V) (vs : List V) := (States.pairs vs).map fun p => d.dist p.1 p.2

def thresholds (d : DirectedMetric V) (vs : List V) (k : Nat) :=
  ((distances d vs).filter (fun c => decide (0<c))).flatMap fun c =>
    (List.range (ceilLog (vs.length+k)+1)).map fun j => 2^j*c

theorem threshold_mem (d : DirectedMetric V) (vs : List V) (k c i : Nat)
    (mem : c∈distances d vs) (pos : 0<c) (upper : i≤ceilLog (vs.length+k)) :
    2^i*c∈thresholds d vs k :=
  List.mem_flatMap.mpr ⟨c,List.mem_filter.mpr ⟨mem,decide_eq_true pos⟩,
    List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩⟩

theorem distance_mem (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs) (x y : V) :
    d.dist x y∈distances d vs :=
  List.mem_map.mpr ⟨(x,y),(States.mem_pairs ..).mpr ⟨all x,all y⟩,rfl⟩

private theorem sum_max (xs : List Nat) (positive : 0<xs.sum) :
    ∃ c∈xs, 0<c ∧ c≤xs.sum ∧ xs.sum≤xs.length*c := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : 0<xs.sum
    · obtain ⟨c,hc,cp,cl,ch⟩ := ih h
      by_cases cmp : x≤c
      · refine ⟨c,List.mem_cons_of_mem _ hc,cp,by simp; omega,?_⟩
        simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
      · have mul := Nat.mul_le_mul_left xs.length (Nat.le_of_lt (Nat.lt_of_not_ge cmp))
        refine ⟨x,List.mem_cons_self,by omega,by simp,?_⟩
        simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    · simp only [List.sum_cons,List.length_cons] at positive ⊢
      exact ⟨x,List.mem_cons_self,by omega,by omega,by rw [Nat.add_mul,Nat.one_mul]; omega⟩

theorem good_threshold (d : DirectedMetric V) (vs : List V) (all : ∀v,v∈vs)
    (Q : List (Trace V)) (k : Nat) (sz : (fees d Q).length ≤ vs.length+k)
    (pos : 0<familyCost d Q) :
    ∃ τ∈thresholds d vs k, familyCost d Q ≤ τ ∧ τ < 2*familyCost d Q := by
  rw [←fees_sum] at pos ⊢
  obtain ⟨c,hc,cp,cl,ch⟩ := sum_max _ pos
  obtain ⟨x,y,heq⟩ := fees_entry _ _ _ hc
  obtain ⟨i,hi,hl,hu⟩ := first_power (ceilLog (vs.length+k)) c _ cp cl
    (Nat.le_trans ch (Nat.mul_le_mul_right _ (Nat.le_trans sz (ceilLog_spec _))))
  exact ⟨_,threshold_mem d vs k c i (heq ▸ distance_mem d vs all x y) cp hi,hl,hu⟩

end PathATSP.CappedReference
