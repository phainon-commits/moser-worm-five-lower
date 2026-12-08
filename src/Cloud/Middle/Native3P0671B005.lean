import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0671B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def boxR00LL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 8, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def boxR00RL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def boxR00RLL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR00RR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(4079545190056917,5439393586742556),(2152720621883097,4305441243766194)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 12, 1, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def boxR01L : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def boxR01LL : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR01LR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (0,1) (.branch (1,1) .done (.branch (2,1) .done .done)) .done) .done)
def boxR01R : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 9, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 9, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def boxR03L : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def boxR03LL : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 5]⟩,.terminal⟩] .done
def boxR03LR : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 9, 4, 5, 10]⟩,(.cut 2 8 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done
def boxR03R : Box := [(9432317002704587,18864634005409174),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((671,846,0,0),boxR00),((671,973,0,0),boxR01),((671,973,1,0),boxR02),((671,973,2,0),boxR03)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 671 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 671 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (671,846,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (671,973,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (671,973,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (671,973,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
end FifthStrict.CloudMiddle.Native3P0671B005
