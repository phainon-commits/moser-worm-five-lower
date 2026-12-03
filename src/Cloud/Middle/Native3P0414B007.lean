import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0414B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,8610882487532388)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (414,1258,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1258,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (414,1258,1,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1258,1,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR00LRL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,219301370312881648),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 6, 4, 10, 11]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(219301370312881648,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(212227132560853208,226375608064910089),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (414,1258,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4, 10, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (0,0) .done .done))) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (414,1258,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02L : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02LL : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4]⟩,(.cut 3 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(198078657056796327,212227132560853208),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def boxR02RL : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 9, 6, 4]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,18864634005409174),(120262041784483484,123799160660497704),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,10878787173485113),(0,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 1, 6, 4, 7, 0, 8]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (414,1268,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (414,1600,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04LLL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04LLL : native3View.lookup (414,1600,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04LLR : native3View.lookup (414,1600,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04LRR : native3View.lookup (414,1600,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04RLL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04RLL : native3View.lookup (414,1600,3,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,3,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04RLR : native3View.lookup (414,1600,4,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,4,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 9, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR04RRR : native3View.lookup (414,1600,5,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1600,5,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (414,1600,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 6, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (414,1600,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,226375608064910089),(-10878787173485114,0),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(198078657056796327,212227132560853208),(-10878787173485114,0),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(9432317002704587,14148475504056880),(120262041784483484,127336279536511924),(212227132560853208,226375608064910089),(-10878787173485114,0),(12916323731298582,15069044353181679),(-10878787173485114,0),(8610882487532388,10763603109415485),(0,10878787173485113),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (414,1600,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (2,1) .done (.branch (0,0) .done .done))) .done)

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR07RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR07RLL : native3View.lookup (414,1664,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1664,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

theorem exactR07RLR : native3View.lookup (414,1664,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1664,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (414,1664,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR08LLL : native3View.lookup (414,1664,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1664,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08RL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08RLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

theorem exactR08RLL : native3View.lookup (414,1664,3,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1664,3,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (414,1664,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(0,8610882487532388)]

def boxR09LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(4305441243766194,8610882487532388)]

theorem exactR09LLR : native3View.lookup (414,1667,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1667,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(0,8610882487532388)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (414,1667,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,0),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR10L : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR10LL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR10LLL : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(0,5439393586742556),(12916323731298582,17221764975064777)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 8 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(116724922908469264,120262041784483484),(212227132560853208,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,0),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 6, 4, 11]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (414,1667,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(0,17221764975064777)]

def boxR11L : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def boxR11LL : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 9, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(0,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 4]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR11RL : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR11RLL : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11RLL : native3View.lookup (414,1676,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1676,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(198078657056796327,212227132560853208),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR11RRL : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

theorem exactR11RRL : native3View.lookup (414,1676,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,1676,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,18864634005409174),(113187804032455044,127336279536511924),(212227132560853208,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (414,1676,0,0) = some boxR11 := by native_decide
end FifthStrict.CloudMiddle.Native3P0414B007
