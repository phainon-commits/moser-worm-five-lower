import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR00LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLL : native3View.lookup (527,435,1,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,1,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR00LLR : native3View.lookup (527,435,2,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,2,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR00LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR00LRL : native3View.lookup (527,435,3,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,3,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

def boxR00R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,435,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR01L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,435,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR02LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR02LLL : native3View.lookup (527,435,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 11, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 1, 4, 5, 12]⟩,(.cut 3 6 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,435,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (527,435,5,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,5,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (527,435,6,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,6,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR03LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR03LRL : native3View.lookup (527,435,7,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,7,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 4, 5, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-21757574346970227,-16318180760227671),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,435,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (527,435,8,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,8,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (527,435,9,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,9,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 2 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR04LRL : native3View.lookup (527,435,10,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,10,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,435,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLL : native3View.lookup (527,435,11,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,11,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR05LLR : native3View.lookup (527,435,12,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,12,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05LRL : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05LRL : native3View.lookup (527,435,13,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,435,13,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-16318180760227671,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,435,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,440,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,440,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨46001262240116992,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17681503476019456,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,440,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR09LRL : native3View.lookup (527,441,0,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,0,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (527,441,1,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,1,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR09RRL : native3View.lookup (527,441,2,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,2,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (527,441,3,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,3,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,441,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10LRR : native3View.lookup (527,441,4,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,4,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 8 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10RRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,441,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR11LRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR11LRL : native3View.lookup (527,441,5,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,5,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨14244599559692288,[11, 5, 0, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7116481751795968,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨7756534570374144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16180323694403072,[2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10826899706567168,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨15932754755095296,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RRL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR11RRL : native3View.lookup (527,441,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,441,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨14244599559692288,[11, 5, 0, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7116481751795968,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨7756534570374144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16180323694403072,[2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10826899706567168,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨15932754755095296,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,3) .done .done))))

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 8 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,441,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LLL : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 4, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨14244599559692288,[11, 5, 0, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7116481751795968,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨7756534570374144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16180323694403072,[2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10826899706567168,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨15932754755095296,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(309497901651244261,311266461089251372),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨14244599559692288,[11, 5, 0, 2, 7, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7116481751795968,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨7756534570374144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16180323694403072,[2, 7, 1, 4, 12]⟩,.terminal⟩,⟨⟨10826899706567168,[0, 9, 7, 1, 5]⟩,.terminal⟩,⟨⟨15932754755095296,[5, 0, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,441,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨46681186438460672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17001579277675776,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13LRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (527,442,0,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,442,0,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR13RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨46681186438460672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17001579277675776,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 5 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,442,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨46681186438460672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17001579277675776,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done .done) .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,442,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨46681186438460672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17001579277675776,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15LRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (527,442,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,442,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (527,442,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,442,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨46681186438460672,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨17001579277675776,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨8374828321791488,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (527,442,3,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,442,3,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(11839963420357033,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRR : native3View.lookup (527,442,4,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,442,4,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,442,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B003
