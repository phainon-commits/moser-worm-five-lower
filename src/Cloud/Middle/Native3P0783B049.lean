import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B049
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LLL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (783,4796,0,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,0,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (783,4796,1,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,1,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00LRR : native3View.lookup (783,4796,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,2,0),boxR00LRR,exactR00LRR,hit⟩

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

def boxR00R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,4796,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR01LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR01LRL : native3View.lookup (783,4796,3,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,3,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR01LRR : native3View.lookup (783,4796,4,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,4,0),boxR01LRR,exactR01LRR,hit⟩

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

def boxR01R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,4796,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12, 5]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRL : native3View.lookup (783,4796,5,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,5,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR02LRR : native3View.lookup (783,4796,6,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,6,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,4796,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,3) .done (.branch (2,1) .done .done)))) .done)

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR03LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,3) (.branch (1,0) .done .done) .done)) .done))) .done)

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR03LRR : native3View.lookup (783,4796,7,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,7,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,4796,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (783,4796,8,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,8,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (783,4796,9,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,9,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR04LRL : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR04LRL : native3View.lookup (783,4796,10,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,10,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR04LRR : native3View.lookup (783,4796,11,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,11,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 1 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,4796,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (783,4796,12,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,12,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (783,4796,13,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,13,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05LRL : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR05LRL : native3View.lookup (783,4796,14,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,14,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR05LRR : native3View.lookup (783,4796,15,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,15,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,4796,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 8]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))) .done)

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,4796,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR07LLL : native3View.lookup (783,4796,16,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,16,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR07LLR : native3View.lookup (783,4796,17,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,17,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LRL : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))) .done)

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR07LRR : native3View.lookup (783,4796,18,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4796,18,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,4796,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (783,4807,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4807,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,4807,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (783,4807,1,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4807,1,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,4807,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR10LRL : native3View.lookup (783,4815,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR10LRR : native3View.lookup (783,4815,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,4815,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (783,4815,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (783,4815,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,4815,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LLL : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(0,7074237752028440),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12LLL : native3View.lookup (783,4815,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12LLR : native3View.lookup (783,4815,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR12LRL : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(0,7074237752028440),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (783,4815,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR12LRR : native3View.lookup (783,4815,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,4815,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (2,0) .done (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done)))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 8, 12]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,4815,3,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (783,4815,8,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,8,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (783,4815,9,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,9,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14LRL : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (783,4815,10,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,10,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (783,4815,11,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,11,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,4815,4,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (783,4815,12,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,12,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (783,4815,13,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,13,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 2 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR15LRL : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (783,4815,14,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,14,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (783,4815,15,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,4815,15,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 2 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,4815,5,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B049
