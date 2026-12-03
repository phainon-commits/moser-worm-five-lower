import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0318B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR00LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR00LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (318,278,0,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,278,0,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨53624590409016320,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨6448298416404224,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨11984705212507392,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR00LRL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (318,278,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,278,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨53624590409016320,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨6448298416404224,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨11984705212507392,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 3 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (318,278,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,28296951008113761),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,28296951008113761),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR01LL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def boxR01LLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (318,278,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,278,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,21222713256085320),(-2719696793371279,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨53624590409016320,[6, 4, 7, 0, 2, 3, 1]⟩,.terminal⟩,⟨⟨6448298416404224,[6, 4, 7, 0, 2, 1]⟩,.terminal⟩,⟨⟨11984705212507392,[6, 4, 0, 2, 3, 1]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(21222713256085320,28296951008113761),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(14148475504056880,28296951008113761),(-5439393586742557,0),(6458161865649291,8610882487532388),(0,2719696793371278),(10763603109415485,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 4 8 true (.side 11 true) .terminal (.cut 0 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (318,278,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR02LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (318,345,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,345,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-5439393586742557,-4079545190056918),(8610882487532388,10763603109415485),(0,1359848396685639),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (318,345,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR03L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨34110388204845824,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨575500457445888,[1, 11, 6, 4, 12, 0, 8, 5]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4185879975302656,[6, 4, 7, 0, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19125214298213120,[4, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14060611102120448,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (318,353,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨34110388204845824,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨575500457445888,[1, 11, 6, 4, 12, 0, 8, 5]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4185879975302656,[6, 4, 7, 0, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19125214298213120,[4, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14060611102120448,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨34110388204845824,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨575500457445888,[1, 11, 6, 4, 12, 0, 8, 5]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4185879975302656,[6, 4, 7, 0, 2, 8, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨19125214298213120,[4, 0, 2, 8, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14060611102120448,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (318,353,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR05LLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (318,380,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,380,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (318,380,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,380,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(0,4305441243766194)]

def boxR05RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,4305441243766194)]

def boxR05RLL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]

theorem exactR05RLL : native3View.lookup (318,380,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,380,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (318,380,3,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,380,3,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 8 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (318,380,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR06LL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def boxR06LRL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 8 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR06RL : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(0,2719696793371278),(4305441243766194,8610882487532388)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(8610882487532388,10763603109415485),(0,1359848396685639),(8610882487532388,9687242798473936),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (318,380,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07LLL : native3View.lookup (318,404,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07LLR : native3View.lookup (318,404,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨60862536862788864,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2558490131677696,[1, 11, 6, 4, 0, 5, 10]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4326071532821760,[6, 4, 7, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4150238599914496,[5, 1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨160256910725120,[4, 0, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR07RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR07RLL : native3View.lookup (318,404,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (318,404,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨60862536862788864,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2558490131677696,[1, 11, 6, 4, 0, 5, 10]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4326071532821760,[6, 4, 7, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4150238599914496,[5, 1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨160256910725120,[4, 0, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (318,404,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08LLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR08LLL : native3View.lookup (318,404,4,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,4,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨60862536862788864,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2558490131677696,[1, 11, 6, 4, 0, 5, 10]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4326071532821760,[6, 4, 7, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4150238599914496,[5, 1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨160256910725120,[4, 0, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,8610882487532388)]

def boxR08RLL : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(4305441243766194,6458161865649291)]

theorem exactR08RLL : native3View.lookup (318,404,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,404,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(0,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨60862536862788864,[6, 4, 7, 0, 2, 8, 5, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2558490131677696,[1, 11, 6, 4, 0, 5, 10]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4326071532821760,[6, 4, 7, 0, 2, 5, 10, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4150238599914496,[5, 1, 11, 6, 4, 7, 0, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨160256910725120,[4, 0, 9, 5, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (318,404,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2039772595028458,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(0,2152720621883097)]

def boxR09L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2039772595028458,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(0,1076360310941548)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2039772595028458,2719696793371278),(8610882487532388,9687242798473936),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (318,409,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]

def boxR10L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR10LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR10LRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (318,450,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,450,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (318,450,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,450,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (318,450,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def boxR11LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-1359848396685640,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨27362474265084160,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20905366709411072,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16910990235655168,[4, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6878762827777536,[4, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨27362474265084160,[4, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20905366709411072,[4, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16910990235655168,[4, 0, 2, 3, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6878762827777536,[4, 0, 2, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) (.branch (0,0) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (318,452,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(123799160660497704,125567720098504814),(0,7074237752028440),(-679924198342820,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (318,464,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR13LLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (318,467,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,467,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

def boxR13RLL : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(0,2152720621883097)]

theorem exactR13RLL : native3View.lookup (318,467,1,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,467,1,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(0,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (318,467,2,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,467,2,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(2719696793371278,4079545190056917),(9687242798473936,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (318,467,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]

def boxR14L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR14LLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (318,471,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,471,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (318,471,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,471,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def boxR14LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,2719696793371278),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (318,471,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(318,471,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (318,471,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,28296951008113761),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,8610882487532388)]

def boxR15L : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,28296951008113761),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(14148475504056880,28296951008113761),(-1359848396685640,0),(8610882487532388,10763603109415485),(4079545190056917,5439393586742556),(8610882487532388,10763603109415485),(0,5439393586742556),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (318,471,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0318B001
