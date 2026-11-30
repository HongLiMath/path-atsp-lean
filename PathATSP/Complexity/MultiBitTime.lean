import PathATSP.Complexity.DPBits
import PathATSP.Complexity.MultiTime
import PathATSP.Complexity.OracleAdapter

section

/-! DP seed packets and their size bounds for prescribed terminal pairs. -/
namespace PathATSP.Multi.Bit
open Metric Local Encoding OraclePackets Complexity
variable {V : Type} [DecidableEq V]

theorem rows_poly (N : Nat) : TimeDP.Poly (fun n => rowBound n N) := by
  unfold rowBound regionBound profileBound
  repeat' first | exact TimeDP.Poly.c _ | exact TimeDP.Poly.x | apply TimeDP.Poly.add | apply TimeDP.Poly.mul | apply TimeDP.Poly.pow

omit [DecidableEq V] in
theorem seed_size (order : List V) (s t : V) (N : Nat) (d : DirectedMetric V) (q : Query V)
    (hq : q ∈ OraclePackets.seeds d N order s t) :
    q.region.length ≤ order.length ∧ q.metric=d := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  have origin (ss : List (DP.State V)) (p : List V×V) (h : p ∈ seedRequests ss) :
      ∃ st ∈ ss, st.region=p.1 := by
    induction ss with
    | nil => contradiction
    | cons st ss ih =>
      unfold seedRequests at h
      split at h
      · obtain ⟨q,hq,he⟩ := ih h; exact ⟨q,List.mem_cons_of_mem _ hq,he⟩
      next x y xs he =>
        rcases List.mem_cons.mp h with e|h
        · exact ⟨st,List.mem_cons_self,by rw [e]⟩
        · obtain ⟨q,hq,he⟩ := ih h; exact ⟨q,List.mem_cons_of_mem _ hq,he⟩
  obtain ⟨st,hm,hr⟩ := origin _ _ ha
  refine ⟨?_,rfl⟩
  change a.1.length ≤ order.length
  rw [← hr]
  rcases List.mem_cons.mp hm with rfl|hm
  · exact Nat.le_refl _
  · exact (state_bounds _ _ hm).1.length_le

end PathATSP.Multi.Bit

end

/-! Encoding size, normalization, and adapter charges for the multi-pair solver. -/
namespace PathATSP.Multi.Bit
open Metric Local RealParameter Encoding OraclePackets GeneratorCost
variable {V : Type} [DecidableEq V] [Inhabited V]

def inputSize (d : RationalMetric V) (vs : List V) (k : Nat) :=
  vs.length+inputBits (entries d vs)+2*k+1

def adapter (n wire : Nat) := 64*((n+1)^2+wire+1)
def normalization (n B : Nat) := 64*((n+1)^2+B+1)
def adapters (n : Nat) (qs : List (Query V)) := (qs.map (fun q => adapter n (packetBits q))).sum

/-- Exclusive cell work after removing the separately priced oracle call.
The recovered, rotated output and the return duration use the same call. -/
def adapterWork {extra : Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p) (calls : List (Query V×V)) :=
  AdapterTime.exclusive b calls

theorem adapterWork_le {extra : Nonnegative} {p : BitModel.Poly} (b : Clocked V extra p)
    (m n : Nat) (calls : List (Query V×V)) (small : ∀ qa ∈ calls, qa.1.region.length ≤ n) :
    adapterWork b calls ≤ adapters n (calls.map Prod.fst) := by
  induction calls with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h := (AdapterTime.invoke_spec b m x.1 x.2).2
    have eq : (AdapterTime.invoke b x.1 x.2).ticks - (b.exec (words x.1)).ticks ≤
        adapter x.1.region.length (packetBits x.1) := by unfold adapter; omega
    have len := Nat.pow_le_pow_left (Nat.add_le_add_right (small x List.mem_cons_self) 1) 2
    have up := Nat.le_trans eq (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.add_le_add_right len _) 1))
    have ht := ih (fun q hq => small q (List.mem_cons_of_mem _ hq))
    exact Nat.add_le_add up ht

end PathATSP.Multi.Bit
