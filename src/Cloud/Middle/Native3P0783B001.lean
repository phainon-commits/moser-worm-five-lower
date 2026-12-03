import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00LL : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 7, 8]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00LRL : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00LRL : native3View.lookup (783,232,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,232,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR00RRL : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

theorem exactR00RRL : native3View.lookup (783,232,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,232,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,232,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,232,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 9]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(0,7074237752028440),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(14148475504056880,16506554754733027),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(9687242798473936,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,232,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR03LLL : native3View.lookup (783,238,0,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,0,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (783,238,1,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,1,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR03RL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR03RLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR03RLL : native3View.lookup (783,238,2,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,2,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 7, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,238,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR04L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,238,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR05LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05LRL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05LRL : native3View.lookup (783,238,3,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,3,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05LRR : native3View.lookup (783,238,4,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,4,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 1 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR05RL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05RRL : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR05RRL : native3View.lookup (783,238,5,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,238,5,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,238,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR06L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-24477271140341506,-21757574346970227),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,238,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07L : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR07RL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07RLL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR07RLL : native3View.lookup (783,247,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR07RLR : native3View.lookup (783,247,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def boxR07RRL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07RRL : native3View.lookup (783,247,2,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,2,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR07RRR : native3View.lookup (783,247,3,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,3,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,247,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR08L : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR08RL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RLL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08RLL : native3View.lookup (783,247,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR08RLR : native3View.lookup (783,247,5,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,5,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08RRL : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(0,7074237752028440),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RRL : native3View.lookup (783,247,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR08RRR : native3View.lookup (783,247,7,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,247,7,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,247,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09LL : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09LLL : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (783,268,0,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,0,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 8 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR09LRL : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR09LRL : native3View.lookup (783,268,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,268,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(16506554754733027,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,268,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (783,268,2,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,2,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11LRL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (783,268,3,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,3,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR11LRR : native3View.lookup (783,268,4,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,4,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR11RL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,268,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LLL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit)

def boxR12LLR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR12LLR : native3View.lookup (783,268,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12LRL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR12LRL : native3View.lookup (783,268,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR12LRR : native3View.lookup (783,268,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,268,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR12RL : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(16506554754733027,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 7, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,268,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13LL : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13LRL : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (783,269,0,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,0,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR13LRR : native3View.lookup (783,269,1,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,1,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,269,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LL : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRL : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR14LRR : native3View.lookup (783,269,2,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,2,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(14148475504056880,18864634005409174),(424454265121706416,438602740625763297),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,269,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR15L : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR15LL : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR15LLL : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (783,269,3,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,3,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR15LLR : native3View.lookup (783,269,4,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,4,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR15LRL : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (783,269,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388)]

theorem exactR15LRR : native3View.lookup (783,269,6,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,269,6,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 8 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(14148475504056880,18864634005409174),(438602740625763297,452751216129820178),(0,14148475504056880),(-23117422743655867,-21757574346970227),(11839963420357033,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,269,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B001
