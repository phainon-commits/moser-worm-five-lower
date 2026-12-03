import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0012B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR00LL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 8, 12]⟩,(.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(9432317002704587,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (12,179,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,17221764975064777),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR01L : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def boxR01LL : Box := [(9432317002704587,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 0, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(9432317002704587,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 0, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 1 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(9432317002704587,18864634005409174),(0,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(8610882487532388,17221764975064777),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 8, 0, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (12,179,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 4, 8, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done))

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR02LRL : native3View.lookup (12,309,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,309,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 3 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 4, 8, 0]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (12,309,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (12,309,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

theorem exactR04LLL : native3View.lookup (12,334,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,334,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 8, 0, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 3 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

theorem exactR04LRL : native3View.lookup (12,334,1,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,334,1,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

theorem exactR04LRR : native3View.lookup (12,334,2,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,334,2,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 3 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8, 0, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (12,334,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR05LLL : native3View.lookup (12,367,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,367,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(0,7074237752028440),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 3 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR05LRL : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR05LRL : native3View.lookup (12,367,1,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,367,1,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR05LRR : native3View.lookup (12,367,2,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,367,2,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 3 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (12,367,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 4, 8, 0]⟩,(.rotate 3 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(0,14148475504056880),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (12,367,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(14148475504056880,21222713256085320),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR07LLL : Box := [(16506554754733027,18864634005409174),(14148475504056880,21222713256085320),(21222713256085320,24759832132099540),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 11, 7, 4, 8, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(16506554754733027,18864634005409174),(14148475504056880,21222713256085320),(21222713256085320,24759832132099540),(-19037877553598949,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR07LLR : native3View.lookup (12,367,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,367,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 3 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,18864634005409174),(21222713256085320,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 4, 8, 0]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (12,367,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 4, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(16506554754733027,18864634005409174),(14148475504056880,28296951008113761),(21222713256085320,24759832132099540),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 4, 8, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (12,367,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR09L : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR09LL : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR09LLL : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR09LLL : native3View.lookup (12,380,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,380,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR09LRL : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR09LRL : native3View.lookup (12,380,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,380,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (12,380,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10L : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10LL : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10LLL : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,9432317002704587),(0,14148475504056880),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 5 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR10LRL : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 3, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,0) (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done))) .done) .done) .done)

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,9432317002704587),(14148475504056880,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(0,28296951008113761),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (12,380,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR11L : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 7, 4, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (12,380,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(28296951008113761,56593902016227522),(21222713256085320,28296951008113761),(-21757574346970227,-10878787173485114),(0,2152720621883097),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (12,380,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]

def boxR13L : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR13RL : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR13RLL : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def boxR13RRL : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(9432317002704587,18864634005409174),(7074237752028440,14148475504056880),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(-2152720621883098,0)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 3 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (12,468,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR14L : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR14LL : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 4, 8, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR14LRL : Box := [(14148475504056880,16506554754733027),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (12,534,0,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,534,0,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(14148475504056880,16506554754733027),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

theorem exactR14LRR : native3View.lookup (12,534,1,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,534,1,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR14RL : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 4, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR14RRL : Box := [(14148475504056880,16506554754733027),(0,7074237752028440),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(14148475504056880,16506554754733027),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

theorem exactR14RRR : native3View.lookup (12,534,2,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,534,2,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 1 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (12,534,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15L : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 4, 8, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,1) (.branch (2,0) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done)) .done))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15RL : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 6, 1, 4, 8, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(14148475504056880,16506554754733027),(0,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR15RRL : Box := [(14148475504056880,16506554754733027),(0,7074237752028440),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

theorem exactR15RRL : native3View.lookup (12,534,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(12,534,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(14148475504056880,16506554754733027),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 10, 1, 7, 4, 8, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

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

theorem source_R15 : hybridView.lookup (12,534,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0012B000
