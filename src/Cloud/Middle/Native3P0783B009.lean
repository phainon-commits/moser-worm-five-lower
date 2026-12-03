import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 8, 12, 9]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 8, 9]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (0,1) .done (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))) .done) .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00RRL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR00RRL : native3View.lookup (783,1533,14,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1533,14,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19717801751941769,-19037877553598949),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 8, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,1533,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01LLL : native3View.lookup (783,1536,0,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,0,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01LLR : native3View.lookup (783,1536,1,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,1,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨53244394953281536,[0, 2, 6, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5697867169166592,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨13115331915479808,[2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR01RLL : native3View.lookup (783,1536,2,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,2,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR01RLR : native3View.lookup (783,1536,3,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,3,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨53244394953281536,[0, 2, 6, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5697867169166592,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨13115331915479808,[2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1536,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02LLL : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR02LLL : native3View.lookup (783,1536,4,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,4,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR02LLR : native3View.lookup (783,1536,5,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1536,5,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨53244394953281536,[0, 2, 6, 1, 7, 4, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5697867169166592,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨13115331915479808,[2, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(436834181187756186,438602740625763297),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩] (.branch (1,1) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,1536,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨65459273080237312,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨1632784972307712,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨4965535985382912,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03LLR : native3View.lookup (783,1549,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1549,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03RLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨65459273080237312,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨1632784972307712,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨4965535985382912,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR03RLR : native3View.lookup (783,1549,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1549,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨65459273080237312,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨1632784972307712,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨4965535985382912,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR03RRR : native3View.lookup (783,1549,2,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1549,2,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 5 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,1549,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR04LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR04LLL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨65459273080237312,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨1632784972307712,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨4965535985382912,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR04LLR : native3View.lookup (783,1549,3,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1549,3,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 5 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04LRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨65459273080237312,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨1632784972307712,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨4965535985382912,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR04LRR : native3View.lookup (783,1549,4,0) = some boxR04LRR := by native_decide

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1549,4,0),boxR04LRR,exactR04LRR,hit⟩

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 5 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,1549,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLL : native3View.lookup (783,1555,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05LLR : native3View.lookup (783,1555,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 8 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,1555,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLL : native3View.lookup (783,1555,2,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,2,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LLR : native3View.lookup (783,1555,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1555,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR07LLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR07LLL : native3View.lookup (783,1555,4,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,4,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8, 12, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 8 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR07RLL : native3View.lookup (783,1555,5,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1555,5,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 8 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1555,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨64037292474523392,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨8020301563404544,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LRL : native3View.lookup (783,1558,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08LRR : native3View.lookup (783,1558,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 7 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨64037292474523392,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨8020301563404544,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08RRL : native3View.lookup (783,1558,2,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,2,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR08RRR : native3View.lookup (783,1558,3,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,3,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 7 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1558,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09LL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨64037292474523392,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨8020301563404544,[0, 6, 1, 4, 8]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR09LRL : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR09LRL : native3View.lookup (783,1558,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR09LRR : native3View.lookup (783,1558,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1558,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 8]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done .done) .done)) .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (783,1558,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(435065621749749076,436834181187756186),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def boxR10L : Box := [(0,9432317002704587),(435065621749749076,436834181187756186),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨3193726738934784,[8, 0, 9, 6, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8013013211573504,[2, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨27320011570453760,[0, 2, 6, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29404892225732608,[9, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨2872565945295616,[0, 9, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1253384345937664,[10, 1, 4, 0, 9, 6]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(435065621749749076,436834181187756186),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(1076360310941548,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 7, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,1586,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11LLL : native3View.lookup (783,1601,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11LLR : native3View.lookup (783,1601,1,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,1,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 3 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11LRL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11LRL : native3View.lookup (783,1601,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11LRR : native3View.lookup (783,1601,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 3 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 0 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11RL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11RLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11RLR : native3View.lookup (783,1601,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11RRL : native3View.lookup (783,1601,5,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,5,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR11RRR : native3View.lookup (783,1601,6,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,6,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 0 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,1601,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12L : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12LL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12LLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12LLL : native3View.lookup (783,1601,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12LLR : native3View.lookup (783,1601,8,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,8,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12LRL : native3View.lookup (783,1601,9,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,9,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12LRR : native3View.lookup (783,1601,10,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,10,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 0 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12RL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12RLL : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12RLL : native3View.lookup (783,1601,11,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,11,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,4716158501352293),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12RLR : native3View.lookup (783,1601,12,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,12,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12RRL : native3View.lookup (783,1601,13,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,13,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(5305678314021330,7074237752028440),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(1614540466412322,2152720621883097)]

theorem exactR12RRR : native3View.lookup (783,1601,14,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1601,14,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 0 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1601,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LLL : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLR : native3View.lookup (783,1619,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1619,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨40006729273882112,[9, 6, 1, 8, 0]⟩,.terminal⟩,⟨⟨1727126872936192,[6, 1, 11, 8, 0]⟩,.terminal⟩,⟨⟨26793194649097472,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨3530543242012160,[9, 1, 11, 8, 0]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13RL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 6, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨40006729273882112,[9, 6, 1, 8, 0]⟩,.terminal⟩,⟨⟨1727126872936192,[6, 1, 11, 8, 0]⟩,.terminal⟩,⟨⟨26793194649097472,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨3530543242012160,[9, 1, 11, 8, 0]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,1619,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨40006729273882112,[9, 6, 1, 8, 0]⟩,.terminal⟩,⟨⟨1727126872936192,[6, 1, 11, 8, 0]⟩,.terminal⟩,⟨⟨26793194649097472,[9, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨3530543242012160,[9, 1, 11, 8, 0]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,1619,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LLL : Box := [(0,4716158501352293),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLL : native3View.lookup (783,1619,1,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1619,1,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(4716158501352293,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15LLR : native3View.lookup (783,1619,2,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1619,2,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 0 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 7, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(431528502873734856,438602740625763297),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,1619,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B009
