import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0812B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (812,346,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01LL : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def boxR01LLL : Box := [(0,9432317002704587),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,9432317002704587),(353711887601422013,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(0,10878787173485113),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 8, 4, 0]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(339563412097365133,367860363105478894),(14148475504056880,21222713256085320),(-10878787173485114,0),(4305441243766194,8610882487532388),(10878787173485113,21757574346970226),(0,17221764975064777),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 8, 4, 0]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (812,346,1,0) = some boxR01 := by native_decide
end FifthStrict.CloudMiddle.Native3P0812B000
