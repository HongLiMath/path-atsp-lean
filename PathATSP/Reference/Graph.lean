import PathATSP.Graph.Walks
import PathATSP.Reference.CappedMetric

/-! The reference family for one terminal pair in an unweighted digraph
(Appendix A.2). Delete traversals of the artificial path in cyclic order
and keep walks of length zero. When cuts occur, join the first and last
linear segments at the tour root to form one walk. -/
set_option autoImplicit false
namespace PathATSP.GraphReference
open Graph Metric Local Initialization WidthParameters
variable {V : Type}

private def lastEnd (x : V) : List (Trace V) → V
  | [] => x
  | q::qs => lastEnd (finish q) qs

private theorem split_end [DecidableEq V] (g : Digraph V) (s t : V) (m : Nat)
    (x : Aug V m) (xs : List (Aug V m)) (leg : Legal (augmented g s t m) x xs) :
    let chunks := Graph.split t x xs
    lastEnd (last (project t x) chunks.firstTail) chunks.other = project t (last x xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih y leg.2
    have arc := leg.1
    cases x <;> cases y
    case inl.inl a b => exact tail
    case inl.inr a j =>
      obtain ⟨eq,_⟩ := of_decide_eq_true arc
      subst a; exact tail
    case inr.inl i b => exact tail
    case inr.inr i j => exact tail

private def appendLast (tail : List V) (q : Trace V) : List (Trace V) → List (Trace V)
  | [] => [⟨q.first,q.tail++tail⟩]
  | r::rs => q :: appendLast tail r rs

private theorem append_spec (g : Digraph V) (h q : Trace V) (qs : List (Trace V))
    (link : lastEnd (finish q) qs=h.first) (headLeg : Legal g h.first h.tail)
    (leg : legalFamily g (q::qs)) :
    let out := appendLast h.tail q qs
    legalFamily g out ∧ out.length=(q::qs).length ∧ uses out = uses (q::qs)+h.tail.length ∧
      visited out = visited (q::qs)++h.tail ∧ h.first∈visited (q::qs) := by
  induction qs generalizing q with
  | nil =>
    have qLeg := leg q List.mem_cons_self
    change last q.first q.tail=h.first at link
    have both := (legal_append g q.first q.tail h.tail).mpr ⟨qLeg,link ▸ headLeg⟩
    have endMem := Graph.last_in q.first q.tail
    rw [link] at endMem
    simpa [appendLast,legalFamily,uses,visited,nodes] using And.intro both endMem
  | cons r rs ih =>
    have qLeg := leg q List.mem_cons_self
    have rest : legalFamily g (r::rs) := fun w hw => leg w (List.mem_cons_of_mem _ hw)
    obtain ⟨ok,len,price,vis,hit⟩ := ih r link rest
    have newLeg : legalFamily g (q::appendLast h.tail r rs) := by
      intro w hw
      rcases List.mem_cons.mp hw with eq | hm
      · exact eq ▸ qLeg
      · exact ok w hm
    refine ⟨newLeg,by change (appendLast h.tail r rs).length+1 = _; rw [len]; rfl,?_,?_,?_⟩
    · change q.tail.length+uses (appendLast h.tail r rs) = (q.tail.length+uses (r::rs))+h.tail.length
      rw [price,Nat.add_assoc]
    · change nodes q++visited (appendLast h.tail r rs) = (nodes q++visited (r::rs))++h.tail
      rw [vis,List.append_assoc]
    · exact List.mem_append_right (nodes q) hit

def cyclic (s : V) (chunks : Chunks V) : List (Trace V) :=
  match chunks.other with
  | [] => [⟨s,chunks.firstTail⟩]
  | q::qs => appendLast chunks.firstTail q qs

private theorem cyclic_spec (g : Digraph V) (s : V) (chunks : Chunks V)
    (link : lastEnd (last s chunks.firstTail) chunks.other = s)
    (leg : legalFamily g (chunks.family s)) :
    let out := cyclic s chunks
    legalFamily g out ∧ out.length = max 1 chunks.other.length ∧ uses out=uses (chunks.family s) ∧
      visited (chunks.family s) ⊆ visited out := by
  cases chunks with
  | mk tail qs =>
    cases qs with
    | nil => exact ⟨leg,rfl,rfl,fun _ h => h⟩
    | cons q qs =>
      have headLeg := leg ⟨s,tail⟩ List.mem_cons_self
      have rest : legalFamily g (q::qs) := fun w hw => leg w (List.mem_cons_of_mem _ hw)
      obtain ⟨ok,len,price,vis,hit⟩ := append_spec g ⟨s,tail⟩ q qs link headLeg rest
      refine ⟨ok,?_,?_,?_⟩
      · change (appendLast tail q qs).length=max 1 (q::qs).length
        rw [len,Nat.max_eq_right (by simp)]
      · change uses (appendLast tail q qs) = tail.length + uses (q::qs)
        exact price.trans (Nat.add_comm ..)
      · intro v hv
        change v∈(s::tail)++visited (q::qs) at hv
        change v∈visited (appendLast tail q qs)
        rw [vis]
        rcases List.mem_append.mp hv with h | h
        · rcases List.mem_cons.mp h with eq | ht
          · exact List.mem_append_left _ (eq ▸ hit)
          · exact List.mem_append_right _ ht
        · exact List.mem_append_left _ h

def trial {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (m : Nat) : Option (List (Trace V)) :=
  (request alg (augmented g s t m) (augVertices vs m) (aug_all vs all m) (augVertices vs m)
    (.inl s)).map (fun walk => cyclic s (Graph.split t (.inl s) walk))

private theorem tour_ref [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (m : Nat) (walk : List (Aug V m))
    (valid : Tour (augmented g s t m) (augVertices vs m) (.inl s) walk) :
    let chunks := Graph.split t (.inl s) walk
    let Q := cyclic s chunks
    legalFamily g Q ∧ (∀v,v∈visited Q) ∧ Q.length=max 1 chunks.other.length ∧
    uses Q + (m+2)*chunks.other.length = walk.length := by
  let chunks := Graph.split t (.inl s) walk
  obtain ⟨ok,bill⟩ := split_spec g s t m (.inl s) walk valid.1
  have link := split_end g s t m (.inl s) walk valid.1
  rw [valid.2.1] at link bill
  change uses (chunks.family s)+(m+2)*chunks.other.length+0=walk.length+0 at bill
  obtain ⟨leg,n,pr,members⟩ := cyclic_spec g s chunks link ok
  exact ⟨leg,fun v => members (split_visits g s t m (.inl s) walk valid.1 v
    ((valid.2.2 _).mpr (aug_all vs all m _))),n,by rw [pr]; exact bill⟩

/-- Add one directed unit edge t→s. In a parallel-edge tie the splitter
keeps the original edge. -/
def unitGraph [DecidableEq V] (g : Digraph V) (s t : V) : Digraph V :=
  ⟨fun x y => g.arc x y || decide (x=t ∧ y=s)⟩

def unitSplit (g : Digraph V) (x : V) : List V → Chunks V
  | [] => ⟨[],[]⟩
  | y::ys =>
    let rest := unitSplit g y ys
    if g.arc x y then ⟨y::rest.firstTail,rest.other⟩
    else ⟨[],⟨y,rest.firstTail⟩::rest.other⟩

private theorem unit_split_spec (g : Digraph V) (x : V) (walk : List V) :
    let c := unitSplit g x walk
    let Q := c.family x
    legalFamily g Q ∧ uses Q + c.other.length = walk.length ∧
      lastEnd (last x c.firstTail) c.other = last x walk ∧ x::walk ⊆ visited Q := by
  induction walk generalizing x with
  | nil => simp [unitSplit,Chunks.family,legalFamily,Legal,uses,lastEnd,last,visited,nodes]
  | cons y ys ih =>
    let c := unitSplit g y ys
    obtain ⟨legs,bill,ends,cover⟩ := ih y
    have hleg := legs ⟨y,c.firstTail⟩ List.mem_cons_self
    have otherLeg : legalFamily g c.other := fun q h => legs q (List.mem_cons_of_mem _ h)
    change c.firstTail.length + uses c.other + c.other.length = ys.length at bill
    by_cases orig : g.arc x y = true
    · simp only [unitSplit,if_pos orig]
      refine ⟨?_,?_,ends,?_⟩
      · intro q h
        rcases List.mem_cons.mp h with eq | mem
        · subst q; exact ⟨orig,hleg⟩
        · exact otherLeg q mem
      · change (c.firstTail.length+1) + uses c.other + c.other.length = ys.length+1
        omega
      · exact List.cons_subset_cons x cover
    · simp only [unitSplit,if_neg orig]
      refine ⟨?_,?_,ends,?_⟩
      · intro q h
        rcases List.mem_cons.mp h with eq | mem
        · subst q; trivial
        · exact legs q mem
      · change 0 + (c.firstTail.length + uses c.other) + (c.other.length+1) = ys.length+1
        omega
      · exact List.cons_subset_cons x cover

private theorem unit_ref (g : Digraph V) (s : V) (walk : List V)
    (closed : last s walk=s) (covers : ∀v,v∈s::walk) :
    let c := unitSplit g s walk
    let Q := cyclic s c
    legalFamily g Q ∧ (∀v,v∈visited Q) ∧ Q.length=max 1 c.other.length ∧
      uses Q+c.other.length=walk.length := by
  obtain ⟨legs,bill,ends,vis⟩ := unit_split_spec g s walk
  obtain ⟨good,len,cost,members⟩ := cyclic_spec g s _ (ends.trans closed) legs
  exact ⟨good,fun v => members (vis (covers v)),len,by rw [cost]; exact bill⟩

private theorem unit_competitor [DecidableEq V] (g : Digraph V) (vs : List V) (all : ∀v,v∈vs)
    (s t : V) (xs : List V) (leg : Legal g s xs) (ends : last s xs=t) (cover : ∀v,v∈s::xs) :
    Tour (unitGraph g s t) vs s (xs++[s]) := by
  have lift (x : V) (ys : List V) (ok : Legal g x ys) : Legal (unitGraph g s t) x ys := by
    induction ys generalizing x with
    | nil => trivial
    | cons y ys ih => exact ⟨by simp [unitGraph,ok.1],ih y ok.2⟩
  refine ⟨(legal_append ..).mpr ⟨lift s xs leg,?_⟩,by simp [last_append,last],?_⟩
  · rw [ends]
    exact ⟨by simp [unitGraph],trivial⟩
  · exact fun v => ⟨fun _ => all v,fun _ => List.mem_append_left [s] (cover v)⟩

/-- For τ = 1 the artificial path is the edge (t, s). For τ ≥ 2 it
has τ−1 new internal vertices. -/
def trialAt {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (τ : Nat) : Option (List (Trace V)) :=
  if τ=1 then (request alg (unitGraph g s t) vs all vs s).map fun z => cyclic s (unitSplit g s z)
  else trial alg g vs all s t (τ-2)

private theorem at_valid {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (τ : Nat) (Q : List (Trace V))
    (hit : trialAt alg g vs all s t τ=some Q) : legalFamily g Q ∧ ∀v,v∈visited Q := by
  by_cases u : τ=1
  · simp only [trialAt,if_pos u] at hit
    cases h : request alg (unitGraph g s t) vs all vs s with
    | none => simp [h] at hit
    | some z =>
      rw [h] at hit
      have eq : cyclic s (unitSplit g s z)=Q := Option.some.inj hit
      subst Q
      have good := request_valid _ _ _ _ _ _ _ h
      have data := unit_ref g s z good.2.1 (fun v => (good.2.2 v).mpr (all v))
      exact ⟨data.1,data.2.1⟩
  · simp only [trialAt,if_neg u,trial] at hit
    let k := τ-2
    cases h : request alg (Graph.augmented g s t k) (augVertices vs k) (aug_all vs all k)
        (augVertices vs k) (.inl s) with
    | none => simp [k,h] at hit
    | some z =>
      rw [h] at hit
      have eq : cyclic s (Graph.split t (.inl s) z)=Q := Option.some.inj hit
      subst Q
      have data := tour_ref g vs all s t k z (request_valid _ _ _ _ _ _ _ h)
      exact ⟨data.1,data.2.1⟩

private theorem at_cost {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (xs : List V) (leg : Legal g s xs)
    (ends : last s xs=t) (cover : ∀v,v∈s::xs) (τ : Nat) (pos : 0<τ) :
    ∃ Q b N, trialAt alg g vs all s t τ=some Q ∧ Q.length=max 1 b ∧
      uses Q + τ*b=N ∧ f.den*N≤f.num*(xs.length+τ) := by
  by_cases u : τ=1
  · subst τ
    obtain ⟨walk,got,valid,price⟩ := request_spec alg (unitGraph g s t) vs all vs s (xs++[s])
      (unit_competitor g vs all s t xs leg ends cover)
    have data := unit_ref g s walk valid.2.1 (fun v => (valid.2.2 v).mpr (all v))
    exact ⟨_,_,_,by simp [trialAt,got],data.2.2.1,by simpa using data.2.2.2,by simpa using price⟩
  · let m := τ-2
    have mu : m+2=τ := by dsimp [m]; omega
    let cmp := xs.map (Sum.inl : V → Aug V m) ++ artificialPath s m
    obtain ⟨walk,got,valid,price⟩ := request_spec alg _ _ (aug_all vs all m) _ (.inl s) cmp
      (closed_competitor g vs all s t xs leg ends cover m)
    have data := tour_ref g vs all s t m walk valid
    refine ⟨_,_,walk.length,?_,data.2.2.1,?_,?_⟩
    · simp only [trialAt,if_neg u,trial]
      rw [got]; rfl
    · rw [←mu]; exact data.2.2.2
    · simpa only [cmp,List.length_append,List.length_map,(artificialPath_spec g s t m).2.2.1,mu] using price

def guesses (n : Nat) :=
  (List.range (CappedReference.ceilLog ((n+1)*(n-1))+1)).map (fun j => 2^j)

theorem guess_count (n : Nat) : (guesses n).length=CappedReference.ceilLog ((n+1)*(n-1))+1 := by
  simp [guesses]

/-- For n≥2 a guess is at most 2N, where N=(n+1)(n−1) as in Lemma A.2. -/
theorem guess_size (n τ : Nat) (hn : 2≤n) (tried : τ∈guesses n) :
    0<τ ∧ τ≤2*((n+1)*(n-1)) := by
  let N := (n+1)*(n-1)
  have positive : 0<N := Nat.mul_pos (by omega) (by omega)
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tried
  have le : j≤CappedReference.ceilLog N := Nat.le_of_lt_succ (List.mem_range.mp hj)
  refine ⟨Nat.two_pow_pos _,Nat.le_trans (Nat.pow_le_pow_right (by decide) le) ?_⟩
  change 2^CappedReference.ceilLog N ≤ 2*N
  by_cases small : N≤1
  · simp only [CappedReference.ceilLog,if_pos small,Nat.pow_zero]; omega
  · have low := Nat.log2_self_le (n:=N-1) (by omega)
    rw [CappedReference.ceilLog,if_neg small,Nat.pow_succ]
    omega

theorem query_vertices (vs : List V) (τ : Nat) (hn : 2≤vs.length) (tried : τ∈guesses vs.length) :
    (if τ=1 then vs.length else (augVertices vs (τ-2)).length) ≤
      vs.length + 2*((vs.length+1)*(vs.length-1)) := by
  have ⟨pos,size⟩ := guess_size _ _ hn tried
  rw [aug_size]; split <;> omega

def limit (f : Factor) := ceilDiv (2*f.num) f.den

def graphic {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) :=
  DP.cheapest uses (((guesses vs.length).filterMap (trialAt alg g vs all s t)).filter
    fun Q => decide (Q.length≤limit f))

theorem graphic_spec {f : Factor} (alg : Graph.Algorithm f) [DecidableEq V] (g : Digraph V)
    (vs : List V) (all : ∀v,v∈vs) (s t : V) (st : s≠t) (xs : List V) (leg : Legal g s xs)
    (finish : last s xs=t) (cover : ∀v,v∈s::xs) (size : xs.length≤(vs.length+1)*(vs.length-1)) :
    ∃ Q, graphic alg g vs all s t=some Q ∧ legalFamily g Q ∧ (∀v,v∈visited Q) ∧
      Q.length≤ceilDiv (2*f.num) f.den ∧ f.den*uses Q≤3*f.num*xs.length := by
  have pos : 0<xs.length := by
    cases xs with
    | nil => exact False.elim (st finish)
    | cons => simp
  let top := (vs.length+1)*(vs.length-1)
  obtain ⟨j,hj,lower,upper⟩ := CappedReference.first_power (CappedReference.ceilLog top) 1 xs.length
    (by decide) pos (by simpa using Nat.le_trans size (CappedReference.ceilLog_spec top))
  let τ := 2^j
  have lo : xs.length≤τ := by simpa only [τ,Nat.mul_one] using lower
  have hi : τ<2*xs.length := by simpa only [τ,Nat.mul_one] using upper
  have fit : τ∈guesses vs.length := List.mem_map.mpr ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩
  obtain ⟨candidate,b,N,found,n,bill,cost⟩ := at_cost alg g vs all s t xs leg finish cover τ (Nat.two_pow_pos _)
  have count : f.den*b ≤ 2*f.num := by
    apply Nat.le_of_mul_le_mul_left (c:=τ) _ (Nat.two_pow_pos _)
    calc
      _ = f.den*(τ*b) := by ac_rfl
      _ ≤ f.den*N := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := cost
      _ ≤ f.num*(2*τ) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ac_rfl
  have ceiling := le_ceil_mul (2*f.num) f.den f.positive
  have count' : b ≤ limit f := by
    apply Nat.le_of_mul_le_mul_left (c:=f.den) _ f.positive
    exact Nat.le_trans count (by simpa only [limit,Nat.mul_comm f.den] using ceiling)
  have one : 1≤limit f := by
    have pp := f.positive
    have nn : f.den≤f.num := Nat.le_add_right ..
    change 2*f.num ≤ limit f*f.den at ceiling
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at ceiling; omega
  have candCost : f.den*uses candidate ≤ 3*f.num*xs.length := calc
    _ ≤ f.den*N := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := cost
    _ ≤ f.num*(3*xs.length) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ac_rfl
  let choices := ((guesses vs.length).filterMap (trialAt alg g vs all s t)).filter
    fun Q => decide (Q.length≤limit f)
  have cap : candidate.length≤limit f := n ▸ Nat.max_le.mpr ⟨one,count'⟩
  have inChoices : candidate∈choices := List.mem_filter.mpr
    ⟨List.mem_filterMap.mpr ⟨τ,fit,found⟩,decide_eq_true cap⟩
  obtain ⟨Q,hit,cheap⟩ := (DP.cheapest_spec uses choices).2 _ inChoices
  obtain ⟨raw,sz⟩ := List.mem_filter.mp ((DP.cheapest_spec uses choices).1 Q hit)
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp raw
  have ⟨legs,covers⟩ := at_valid alg g vs all s t k Q hk
  exact ⟨Q,hit,legs,covers,of_decide_eq_true sz,Nat.le_trans (Nat.mul_le_mul_left _ cheap) candCost⟩

end PathATSP.GraphReference
