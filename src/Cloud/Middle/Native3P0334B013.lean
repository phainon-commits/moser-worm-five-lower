import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0334B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LRL : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (334,479,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LLL : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(14148475504056880,18864634005409174),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR01LRL : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(14148475504056880,18864634005409174),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(14148475504056880,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(0,2719696793371278),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (334,479,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02L : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR02RL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR02RLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RLL : native3View.lookup (334,486,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02RLR : native3View.lookup (334,486,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 6 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR02RRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,7534522176590839),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RRL : native3View.lookup (334,486,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR02RRR : native3View.lookup (334,486,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (334,486,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03L : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03LL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03LLL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (334,486,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(7534522176590839,8610882487532388),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR03LLR : native3View.lookup (334,486,5,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,5,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

def boxR03LRL : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,7534522176590839),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (334,486,6,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,6,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(7534522176590839,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]

theorem exactR03LRR : native3View.lookup (334,486,7,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,486,7,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(3537118876014219,4716158501352293),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,4079545190056917),(5381801554707742,6458161865649291),(-1359848396685640,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 4, 7]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (334,486,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,3) (.branch (2,1) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done) .done))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (334,490,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR05LLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (334,490,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,490,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (334,490,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,490,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(6458161865649291,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨21067083694252288,[8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23859260322954752,[10, 1, 11, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 4 9 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2813817860914176,[1, 4, 7, 12, 0, 9, 8, 5]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5570817787218176,[3, 1, 6, 4, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2775479914093312,[2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨10533258983963392,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨5437875474531840,[7, 0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (334,490,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR06RLL : native3View.lookup (334,494,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,494,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (334,494,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (334,494,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,494,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨40989510344336896,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15868739407095296,[9, 2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 1 6 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6312719374818816,[4, 7, 0, 8, 2, 5, 3, 1]⟩,(.cut 1 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6009072700315904,[3, 1, 6, 4, 7, 12, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2877552211361024,[8, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (334,494,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 11, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,0) .done .done) .done) .done)) .done))

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (334,496,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨29988355284123136,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28293472637911040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8752227541245696,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5023538574648064,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (334,496,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR10L : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨29988355284123136,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28293472637911040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8752227541245696,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5023538574648064,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨29988355284123136,[1, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨28293472637911040,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8752227541245696,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨5023538574648064,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR10RRL : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR10RRR : native3View.lookup (334,496,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,496,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 5 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (334,496,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(14148475504056880,16506554754733027),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(14148475504056880,16506554754733027),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 0 3 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (334,496,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LRL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRL : native3View.lookup (334,497,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12LRR : native3View.lookup (334,497,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 5 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(0,3537118876014220),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR12RRL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RRL : native3View.lookup (334,497,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (0,0) .done .done)))

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (334,497,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(0,7074237752028440),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (334,497,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (334,497,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (334,497,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (334,497,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 5 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def boxR15RLL : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLL : native3View.lookup (334,497,5,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,5,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-1359848396685640,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (334,497,6,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(334,497,6,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 5 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(16506554754733027,18864634005409174),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (334,497,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0334B013
