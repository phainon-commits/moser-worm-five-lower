import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B023
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,3537118876014220),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨39681233226937088,[12, 0, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1141299340051200,[10, 1, 11, 4, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7157179700350208,[6, 1, 11, 7, 8, 9, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2804874227781120,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨7180801433131520,[9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3272918451355904,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6685477905464320,[9, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨4133809752856576,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR00RLL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,3537118876014220),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 8, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨39681233226937088,[12, 0, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1141299340051200,[10, 1, 11, 4, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7157179700350208,[6, 1, 11, 7, 8, 9, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2804874227781120,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨7180801433131520,[9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3272918451355904,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6685477905464320,[9, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨4133809752856576,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 8, 12, 9]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,1920,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,3537118876014220),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨39681233226937088,[12, 0, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1141299340051200,[10, 1, 11, 4, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7157179700350208,[6, 1, 11, 7, 8, 9, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2804874227781120,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨7180801433131520,[9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3272918451355904,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6685477905464320,[9, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨4133809752856576,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,3537118876014220),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨39681233226937088,[12, 0, 10, 1, 11, 4]⟩,(.cut 2 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1141299340051200,[10, 1, 11, 4, 9, 0]⟩,(.cut 0 2 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7157179700350208,[6, 1, 11, 7, 8, 9, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2804874227781120,[0, 6, 1, 11, 4]⟩,.terminal⟩,⟨⟨7180801433131520,[9, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨3272918451355904,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6685477905464320,[9, 10, 1, 11, 8]⟩,.terminal⟩,⟨⟨4133809752856576,[6, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(4716158501352293,9432317002704587),(433297062311741966,435065621749749076),(0,7074237752028440),(-19037877553598949,-17678029156913310),(12916323731298582,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1920,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,3229080932824645)]

theorem exactR02LLL : native3View.lookup (783,1928,0,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1928,0,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(3229080932824645,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-16318180760227671,-14958332363542032),(16145404664123228,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 7, 4, 8]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR02RLL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(3229080932824645,4305441243766194)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 11, 7, 4, 8, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 8 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-14958332363542032,-13598483966856393),(16145404664123228,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,1928,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,3229080932824645)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(3229080932824645,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 11, 7, 4, 12]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 8 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-13598483966856393,-12238635570170754),(16145404664123228,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-12238635570170754,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-12238635570170754,-10878787173485114),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-12238635570170754,-10878787173485114),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(2152720621883097,3229080932824645)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-12238635570170754,-10878787173485114),(15069044353181679,16145404664123228),(-5439393586742557,-4759469388399738),(3229080932824645,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 1, 11, 7, 8, 4, 12]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(435065621749749076,436834181187756186),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(13454503886769356,13992684042240130),(-12238635570170754,-10878787173485114),(16145404664123228,17221764975064777),(-5439393586742557,-4759469388399738),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,1928,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR04LLL : native3View.lookup (783,1945,0,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,0,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR04LLR : native3View.lookup (783,1945,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 7 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR04RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR04RLL : native3View.lookup (783,1945,2,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,2,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 8, 5]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (1,1) (.branch (0,1) (.branch (2,1) .done .done) .done) .done)) .done)

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 7 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (783,1945,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR05LLL : native3View.lookup (783,1945,3,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,3,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR05LLR : native3View.lookup (783,1945,4,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,4,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 7 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,1945,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLL : native3View.lookup (783,1945,5,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,5,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06LLR : native3View.lookup (783,1945,6,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,6,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 3 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR06RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLL : native3View.lookup (783,1945,7,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,7,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

theorem exactR06RLR : native3View.lookup (783,1945,8,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,8,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1945,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07L : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07LL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07LLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07LLL : native3View.lookup (783,1945,9,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,9,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07LLR : native3View.lookup (783,1945,10,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,10,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(0,7074237752028440),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR07RLL : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 8]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

theorem exactR07RLR : native3View.lookup (783,1945,11,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1945,11,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨39787328204175872,[6, 1, 7, 4, 8, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32270265833752064,[0, 6, 1, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1945,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LLL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLL : native3View.lookup (783,1960,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR08LLR : native3View.lookup (783,1960,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨6639415067520768,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨21731991156036608,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨27970555737831424,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨15715632076539136,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 8]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1960,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,0),(0,4305441243766194)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09LLL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLL : native3View.lookup (783,1960,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR09LLR : native3View.lookup (783,1960,3,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,3,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨6639415067520768,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨21731991156036608,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨27970555737831424,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨15715632076539136,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RLL : native3View.lookup (783,1960,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR09RLR : native3View.lookup (783,1960,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨6639415067520768,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨21731991156036608,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨27970555737831424,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨15715632076539136,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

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

theorem source_R09 : hybridView.lookup (783,1960,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LLL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR10LLL : native3View.lookup (783,1960,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR10LLR : native3View.lookup (783,1960,7,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,7,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨6639415067520768,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨21731991156036608,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨27970555737831424,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨15715632076539136,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10RLL : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR10RLL : native3View.lookup (783,1960,8,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,8,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR10RLR : native3View.lookup (783,1960,9,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1960,9,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(4716158501352293,9432317002704587),(438602740625763297,445676978377791737),(0,7074237752028440),(-19037877553598949,-16318180760227671),(4305441243766194,8610882487532388),(-20397725950284588,-19037877553598949),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨6639415067520768,[0, 2, 6, 1, 8]⟩,.terminal⟩,⟨⟨21731991156036608,[2, 6, 1, 7, 8]⟩,.terminal⟩,⟨⟨27970555737831424,[0, 2, 1, 4, 8]⟩,.terminal⟩,⟨⟨15715632076539136,[2, 6, 1, 4, 8]⟩,.terminal⟩] (.branch (1,3) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (783,1960,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LLL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LLL : native3View.lookup (783,1980,0,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1980,0,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 4, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(0,4305441243766194)]

def boxR11LRL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR11LRL : native3View.lookup (783,1980,1,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1980,1,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR11LRR : native3View.lookup (783,1980,2,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1980,2,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR11RLL : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

theorem exactR11RLL : native3View.lookup (783,1980,3,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1980,3,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR11RLR : native3View.lookup (783,1980,4,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1980,4,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,4716158501352293),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-20397725950284588,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (783,1980,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,7074237752028440),(438602740625763297,440371300063770407),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(438602740625763297,440371300063770407),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(438602740625763297,440371300063770407),(0,3537118876014220),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 10, 1, 11, 4, 8, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,7074237752028440),(438602740625763297,440371300063770407),(3537118876014220,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 4, 8]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,7074237752028440),(438602740625763297,440371300063770407),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-19717801751941769,-19037877553598949),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 6, 1, 11, 4, 8, 9]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1982,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,8610882487532388)]

def boxR13L : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LLL : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LLL : native3View.lookup (783,2018,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2018,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 7 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR13LRL : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR13LRL : native3View.lookup (783,2018,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2018,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR13LRR : native3View.lookup (783,2018,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2018,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 7 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RL : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR13RLL : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 7, 8, 9, 0]⟩,(.cut 1 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

theorem exactR13RLR : native3View.lookup (783,2018,3,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2018,3,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 7 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(438602740625763297,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-19037877553598949,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,2018,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LLL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LLL : native3View.lookup (783,2034,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LLR : native3View.lookup (783,2034,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LRL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LRL : native3View.lookup (783,2034,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR14LRR : native3View.lookup (783,2034,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 3 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(0,7074237752028440),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 4, 8]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,2034,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LLL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LLL : native3View.lookup (783,2034,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LLR : native3View.lookup (783,2034,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 4 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15LRL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LRL : native3View.lookup (783,2034,6,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,6,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

theorem exactR15LRR : native3View.lookup (783,2034,7,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,7,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 4 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 3 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RLL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RLL : native3View.lookup (783,2034,8,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,8,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 4, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RRL : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

theorem exactR15RRL : native3View.lookup (783,2034,9,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,2034,9,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,2358079250676146),(440371300063770407,442139859501777517),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,12916323731298582),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 3 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 7 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,2034,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B023
