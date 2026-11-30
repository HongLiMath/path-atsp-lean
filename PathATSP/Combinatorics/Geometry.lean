import PathATSP.Combinatorics.Partition

/-! A finite exhaustive list of vertices supplies the geometry used by every
refinement step. This choice belongs to the existence proof of the tree. -/
namespace PathATSP.Partition

variable {V : Type}

/-- Every occupied class has diameter-attaining vertices. Choices on unused
labels only make the total functions well-defined. -/
theorem geometry_exists (d : Metric.DirectedMetric V) (old : V → Nat)
    (ground : List V) (live : ground ≠ []) (cover : ∀ x, x ∈ ground) :
    Nonempty (Geometry d old) := by
  classical
  let keys := Metric.fresh [] (ground.map old)
  have inKeys (k : Nat) : k ∈ keys ↔ ∃ x ∈ ground, old x = k := by
    simp [keys, Metric.mem_fresh, List.mem_map]
  let block := fun k => ground.filter (fun x => decide (old x = k))
  have inBlock (k : Nat) (x : V) : x ∈ block k ↔ old x = k := by
    simp [block,cover x]
  obtain ⟨defaultVertex,_⟩ := List.exists_mem_of_ne_nil ground live
  have pair (k : Nat) : ∃ ab : V × V, k ∈ keys →
      old ab.1 = k ∧ old ab.2 = k ∧
        ∀ x y, old x = k → old y = k → d.dist x y ≤ d.dist ab.1 ab.2 := by
    by_cases occupied : k ∈ keys
    · obtain ⟨v,_,hv⟩ := (inKeys k).mp occupied
      have nonempty : block k ≠ [] := by
        intro hemp
        have hm := (inBlock k v).mpr hv
        simp [hemp] at hm
      obtain ⟨a,ha,b,hb,hmax⟩ := Height.diameter_pair d (block k) nonempty
      exact ⟨(a,b),fun _ => ⟨(inBlock k a).mp ha, (inBlock k b).mp hb,
        fun x y hx hy => hmax x ((inBlock k x).mpr hx) y ((inBlock k y).mpr hy)⟩⟩
    · exact ⟨(defaultVertex,defaultVertex), fun hk => False.elim (occupied hk)⟩
  let choice := fun k => Classical.choose (pair k)
  have spec (k : Nat) := Classical.choose_spec (pair k)
  exact ⟨{
    keys := keys
    distinct := Metric.fresh_nodup _ _
    covers := fun x => (inKeys _).mpr ⟨x,cover x,rfl⟩
    root := fun k => (choice k).1
    far := fun k => (choice k).2
    diam := fun k => d.dist (choice k).1 (choice k).2
    rootIn := fun k hk => (spec k hk).1
    farIn := fun k hk => (spec k hk).2.1
    attains := fun _ _ => rfl
    bounds := fun k hk => (spec k hk).2.2
  }⟩

noncomputable def finiteGeometry (d : Metric.DirectedMetric V) (old : V → Nat)
    (ground : List V) (live : ground ≠ []) (cover : ∀ x, x ∈ ground) : Geometry d old :=
  Classical.choice (geometry_exists d old ground live cover)

/-- Finite metric structural theorem. The geometry of every successive
partition is supplied by its attained ordered diameters. -/
theorem finite_structural (d : Metric.DirectedMetric V) (vs : List V) (cover : ∀ v, v ∈ vs) (v : V)
    (P Q : List (Trace V)) (A B a den e f opt : Nat) (hA : 0 < A) (hB : 0 < B)
    (hd : 0 < den) (he : 0 < e) (choiceA : 4*f*(a+den)*(den+3*a) ≤ A*e*den*den)
    (initial : width A P Q (fun _ => true) ≤ B)
    (hp : Budget.costOf (occurrences d P) ≤ opt)
    (hq : den*Budget.costOf (occurrences d Q) ≤ 3*a*opt) :
    ∃ final : V → Nat, ∃ G : Geometry d final,
      f*(a+den)*ErrorSum d P G ≤ den*e*opt ∧
      Tree (fun s => width A P Q s ≤ Budget.capacity (A*B) ((16*f*(a+den))*(A+3*a)))
        (fun s => ∃ x, s = verticesOf final (final x)) (fun _ => true) := by
  have live : vs ≠ [] := by intro h; have hv := cover v; simp [h] at hv
  exact structural d vs cover v (fun old => finiteGeometry d old vs live cover) P Q
    A B a den e f opt hA hB hd he choiceA initial hp hq

end PathATSP.Partition
