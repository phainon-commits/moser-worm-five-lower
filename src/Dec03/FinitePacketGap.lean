import Dec03.CutPacket
import Dec03.AngleRoots
import Prior2483FullBridge
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Later
namespace FifthStrict.DirectRoute

def actualPins : List Box :=
  [Prior2483FullBridge.raw,Native449a1b84.original,Native455a1b9.bxb1_9,Native270a17854b17914.bxb17854_17914]

theorem actualPins_ok : Endpoint.AllClear actualPins := by
  intro b h
  simp only [actualPins,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact Prior2483FullBridge.strict_five
  · exact Adaptive449Closed.fromFrozenRoot
  · exact Native455a1b9.entire
  · exact ClosedNative270a17854.window

def wholeBand (b : Box) : Prop := ∃ i ∈ AngleRoots.ids, AngleRoots.atRoot i = some b

inductive FiniteChain (pins : List Box) : Ledger → Ledger → Prop where
  | done (a : Ledger) : FiniteChain pins a a
  | cons {a b c : Ledger} : VerifiedLink a b pins → FiniteChain pins b c → FiniteChain pins a c

theorem finite_walk {pins : List Box} (signed : Endpoint.AllClear pins)
    {a z : Ledger} (chain : FiniteChain pins a z) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : member (nativeCoord p) a) : U4 < normArea5 p w ∨ member (nativeCoord p) z := by
  induction chain with
  | done => exact .inr hit
  | cons link _ tail =>
    rcases link_sound signed link p w hit with yes|s
    · exact .inl yes
    · exact tail s

theorem global_gap (more : List Box) (more_ok : Endpoint.AllClear more) (start terminal : Ledger)
    (chain : FiniteChain (actualPins++more) start terminal)
    (endRows : ∀ k b, terminal k = some b → ∀ p w, Endpoint.NativeInside p b → U4 < normArea5 p w)
    (roots : ∀ (g j : Nat) (r : Row) (b : Box), Partition.partGroups[g]? = some r → r.cuts[j]? = some b →
       ¬wholeBand b → ∃ t, checkCut start (actualPins++more) t b = true) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  have signed := Endpoint.boxes_append actualPins_ok more_ok
  have allPose (g : FivePose) : U4 < area5 g := by
    by_contra! small
    obtain ⟨p,w,angle,eq⟩ := normalize_five g
    have cap := eq.trans_le small
    obtain ⟨r,list,j,b,found,inside⟩ := Partition.small_pose_in_part p w angle cap
    obtain ⟨group,addr⟩ := List.getElem?_of_mem list
    apply not_lt_of_ge cap
    by_cases band : wholeBand b
    · obtain ⟨i,listed,atId⟩ := band
      exact AngleRoots.whole i listed b atId p w inside
    obtain ⟨t,ok⟩ := roots group j r b addr found band
    rcases cut_sound _ _ signed t b ok p w inside with yes|m
    · exact yes
    rcases finite_walk signed chain p w m with yes|⟨k,c,loc,h⟩
    · exact yes
    · exact endRows k c loc p w h
  have h5 := le_mu5 U4 (fun g => (allPose g).le)
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  linarith
#print axioms actualPins_ok
#print axioms global_gap
end FifthStrict.DirectRoute
