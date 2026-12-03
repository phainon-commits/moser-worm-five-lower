import Dec03.FrozenRegistryGap
import Dec03.OriginalPureRoots000

open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical.Later
namespace FifthStrict.SemanticRoute
open TerminalCutArea
open TerminalCutArea.Registry

/-- A pose propagated through a ledger stage retains its original geometric coordinates. -/
def Carries (a z : Ledger) : Prop := ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ),
  member (nativeCoord p) a → U4 < normArea5 p w ∨ member (nativeCoord p) z

theorem compose {a b c : Ledger} (ab : Carries a b) (bc : Carries b c) : Carries a c := by
  intro p w h
  rcases ab p w h with high | atB
  · exact .inl high
  · exact bc p w atB

theorem checked_stage {a z : Ledger} {pins : List Box} (known : Endpoint.AllClear pins)
    (link : DirectRoute.VerifiedLink a z pins) : Carries a z := DirectRoute.link_sound known link

def Enters (ledger : Ledger) (b : Box) : Prop := ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ),
  Endpoint.NativeInside p b → U4 < normArea5 p w ∨ member (nativeCoord p) ledger

theorem closed_root {s : Ledger} {b : Box} (h : ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ),
    Endpoint.NativeInside p b → U4 < normArea5 p w) : Enters s b :=
  fun p w inside => .inl (h p w inside)

theorem final_bound (geom : RemainingGeometry) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (h : member (nativeCoord p) frozen) : U4 < normArea5 p w := by
  obtain ⟨k,b,found,inBox⟩ := h
  obtain ⟨i,row,hr,_,rfl⟩ := exact_key found
  change (blocks[i/128]?.bind fun b => b.rows[i%128]?) = some row at hr
  cases hb : blocks[i/128]? with
  | none => simp [hb] at hr
  | some blk =>
    have atRow : blk.rows[i%128]? = some row := by simpa [hb] using hr
    obtain ⟨c,selected,inside⟩ := WormCoverage.TerminalIntegerCutRegistry.covered nativeReal
      nativeReal_mono le_trans le_total (nativeCoord p) 0 blk row (List.mem_of_getElem? atRow) inBox
    by_cases pinned : inSignedBox c
    · exact of_signed_box pinned p w inside
    · exact geom _ _ _ _ _ hb atRow selected pinned p w inside

def Known (b : Box) : Prop :=
  DirectRoute.wholeBand b ∨ (∃ a ∈ DirectRoute.actualPins, contained b a = true) ∨
    AngleRoots.atRoot 329 = some b ∨ AngleRoots.atRoot 967 = some b ∨
    AngleRoots.atRoot 379 = some b ∨ AngleRoots.atRoot 837 = some b

theorem known_strict {b : Box} (h : Known b) (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p b) : U4 < normArea5 p w := by
  rcases h with ⟨i,mem,loc⟩ | ⟨a,mem,sub⟩ | r | r | r | r
  · exact AngleRoots.whole i mem b loc p w hit
  · exact DirectRoute.actualPins_ok a mem p w (DirectRoute.widen sub hit)
  · exact OriginalPure329.strict b r p w hit
  · exact OriginalPure967.strict b r p w hit
  · exact OriginalPure379.strict b r p w hit
  · exact OriginalPure837.strict b r p w hit

theorem global_gap (start : Ledger)
    (roots : ∀ (g j : Nat) (row : Row) (b : Box), Partition.partGroups[g]? = some row →
      row.cuts[j]? = some b → ¬Known b → Enters start b)
    (chain : Carries start frozen) (geom : RemainingGeometry) :
    U4-Tight.tight ≤ mu5-mu4 := by
  have allPose (z : FivePose) : U4 < area5 z := by
    by_contra! low
    obtain ⟨p,w,angle,eq⟩ := normalize_five z
    have cap := eq.trans_le low
    obtain ⟨row,listed,j,b,located,inside⟩ := Partition.small_pose_in_part p w angle cap
    obtain ⟨g,atGroup⟩ := List.getElem?_of_mem listed
    apply not_lt_of_ge cap
    by_cases k : Known b
    · exact known_strict k p w inside
    rcases roots g j row b atGroup located k p w inside with high|atStart
    · exact high
    rcases chain p w atStart with high|atEnd
    · exact high
    · exact final_bound geom p w atEnd
  have h5 := le_mu5 U4 (fun z => (allPose z).le)
  have h4 := (mu4_le Upper.upperPose).trans Tight.actual_tight
  linarith
#print axioms final_bound
#print axioms global_gap
end FifthStrict.SemanticRoute
