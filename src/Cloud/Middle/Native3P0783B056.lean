import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B056
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LLL : Box := [(9432317002704587,14148475504056880),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LLL : native3View.lookup (783,5254,2,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5254,2,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(9432317002704587,14148475504056880),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 6, 1, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(9432317002704587,14148475504056880),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (783,5254,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5254,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(9432317002704587,14148475504056880),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 6, 1, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,5254,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(9432317002704587,14148475504056880),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LLL : native3View.lookup (783,5254,4,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5254,4,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(9432317002704587,14148475504056880),(435065621749749076,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 6, 1, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,14148475504056880),(431528502873734856,438602740625763297),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨57908567504992256,[0, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨14149026532935680,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,5254,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02RRL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 8, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR02RRR : native3View.lookup (783,5265,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 5 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,5265,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LRL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR03LRL : native3View.lookup (783,5265,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR03LRR : native3View.lookup (783,5265,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03RRL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR03RRL : native3View.lookup (783,5265,3,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,3,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR03RRR : native3View.lookup (783,5265,4,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,4,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,5265,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR04LRL : native3View.lookup (783,5265,5,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,5,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR04LRR : native3View.lookup (783,5265,6,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,6,0),boxR04LRR,exactR04LRR,hit⟩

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

def boxR04R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04RRL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR04RRL : native3View.lookup (783,5265,7,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,7,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR04RRR : native3View.lookup (783,5265,8,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,8,0),boxR04RRR,exactR04RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,5265,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 8, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05RLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR05RLR : native3View.lookup (783,5265,9,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,9,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done) .done))

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,5265,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06LL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06LLL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR06LLR : native3View.lookup (783,5265,10,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,10,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06LRL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR06LRR : native3View.lookup (783,5265,11,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,11,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 3 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR06RLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) .done .done) .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR06RLR : native3View.lookup (783,5265,12,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,12,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 4, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,5265,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,14148475504056880),(424454265121706416,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LLL : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR07LLR : native3View.lookup (783,5265,13,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,13,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(9432317002704587,14148475504056880),(424454265121706416,438602740625763297),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 7, 8, 4, 12, 9]⟩,(.cut 2 7 true (.side 11 true) (.cut 2 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR07RLR : native3View.lookup (783,5265,14,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5265,14,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨19157084106027520,[0, 2, 10, 1, 11, 4, 12, 9]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 2 6 true (.side 9 true) .terminal .terminal))⟩,⟨⟨25749136550843392,[11, 4, 9, 2, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨22060923408006912,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨3208038901248768,[11, 4, 12, 9, 0, 10, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1882411071801344,[4, 0, 2, 10, 1, 11]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(9432317002704587,14148475504056880),(438602740625763297,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 7, 4, 12, 9]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 3 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,5265,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 8, 4, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 4, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR08RLR : native3View.lookup (783,5303,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5303,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))))

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 6 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,5303,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR09LLR : native3View.lookup (783,5303,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5303,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR09LRR : native3View.lookup (783,5303,2,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5303,2,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09RL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR09RRL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR09RRL : native3View.lookup (783,5303,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5303,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9687242798473936),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR09RRR : native3View.lookup (783,5303,4,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5303,4,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 6 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,5303,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(9432317002704587,11790396253380733),(424454265121706416,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10L : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10LL : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 2, 9, 6, 10, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RLL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 4, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))))

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 6 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR10RRL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR10RRR : native3View.lookup (783,5304,0,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5304,0,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,5304,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(9432317002704587,11790396253380733),(438602740625763297,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR11L : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR11LL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR11LLL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR11LRL : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(9432317002704587,11790396253380733),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

theorem exactR11LRR : native3View.lookup (783,5304,1,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5304,1,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 6 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR11RL : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 10, 1, 4, 8]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(9432317002704587,11790396253380733),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,5304,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR12L : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR12RL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR12RLL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR12RLR : native3View.lookup (783,5315,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5315,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 6 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR12RRL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR12RRR : native3View.lookup (783,5315,1,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5315,1,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 6 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 5 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,5315,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR13L : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR13LL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR13LLL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR13LLL : native3View.lookup (783,5315,3,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5315,3,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR13LRL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

theorem exactR13LRL : native3View.lookup (783,5315,4,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,5315,4,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-17678029156913310,-16318180760227671),(13992684042240130,15069044353181679),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 7, 8, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit)

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,5315,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR14L : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 6, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,11790396253380733),(424454265121706416,431528502873734856),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,5322,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15L : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15LL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 6, 10, 1, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[5, 9, 6, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def boxR15RL : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(9432317002704587,11790396253380733),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 10, 1, 8, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,5322,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B056
