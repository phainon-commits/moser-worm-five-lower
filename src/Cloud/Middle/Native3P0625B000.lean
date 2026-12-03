import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(311266461089251372,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00LLL : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 6 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00LRL : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR00LRL : native3View.lookup (625,91,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,91,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(56593902016227524,66026219018932111),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 6 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RL : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RLL : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (625,91,1,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,91,1,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR00RRL : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (625,91,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,91,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(56593902016227524,66026219018932111),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,91,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR01LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨41830228874920448,[1, 5, 0, 9, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11025951524336640,[9, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19201413638670848,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR01LRL : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-9687242798473938),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨41830228874920448,[1, 5, 0, 9, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11025951524336640,[9, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19201413638670848,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(9518938776799473,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 8, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 5 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(0,3537118876014220),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-15069044353181680),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨41830228874920448,[1, 5, 0, 9, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11025951524336640,[9, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨19201413638670848,[5, 0, 6, 2, 7, 1]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (625,161,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨54425444465053696,[0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2428095574523392,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6442348154677760,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1893100576679936,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6868605266993152,[6, 2, 7, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨54425444465053696,[0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2428095574523392,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6442348154677760,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1893100576679936,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6868605266993152,[6, 2, 7, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR02RRL : native3View.lookup (625,209,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,209,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨54425444465053696,[0, 6, 2, 7, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2428095574523392,[5, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6442348154677760,[5, 0, 9, 6, 2, 10, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1893100576679936,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6868605266993152,[6, 2, 7, 3, 5, 12, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 1 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,209,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 10, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,242,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR04RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR04RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,318340698841279812),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 3 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR04RRL : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(66026219018932111,70742377520284405),(318340698841279812,325414936593308252),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 3 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,242,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05RLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 3 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR05RRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 3 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,242,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 3, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,248,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (0,3) .done .done) .done))) .done)) .done)

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 11, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(332489174345336692,339563412097365133),(0,7074237752028440),(19037877553598947,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR07LRR : native3View.lookup (625,248,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,248,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 3 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(0,7074237752028440),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-4305441243766195,0),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 3, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,248,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR08LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

theorem exactR08LRR : native3View.lookup (625,250,0,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,250,0,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,250,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR09LL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def boxR09LRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

theorem exactR09LRL : native3View.lookup (625,250,1,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,250,1,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-5381801554707744)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,250,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10LLL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done .done))

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 3, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 7 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10LRL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR10LRL : native3View.lookup (625,308,0,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,0,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR10LRR : native3View.lookup (625,308,1,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,1,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 7 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR10RLL : native3View.lookup (625,308,2,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,2,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR10RLR : native3View.lookup (625,308,3,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,3,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-17221764975064777,-12916323731298583),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 5 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,308,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LLL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR11LLL : native3View.lookup (625,308,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LLR : native3View.lookup (625,308,5,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,5,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11LRL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR11LRL : native3View.lookup (625,308,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11LRR : native3View.lookup (625,308,7,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,7,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR11RLL : native3View.lookup (625,308,8,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,8,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11RLR : native3View.lookup (625,308,9,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,9,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR11RRL : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

theorem exactR11RRL : native3View.lookup (625,308,10,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,10,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(66026219018932111,75458536021636699),(318340698841279812,325414936593308252),(0,3537118876014220),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

theorem exactR11RRR : native3View.lookup (625,308,11,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,308,11,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 5 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,308,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def boxR12L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-6458161865649292,-4305441243766195)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,518,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def boxR13L : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨39614320394169344,[6, 2, 7, 1, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1096623151638016,[0, 9, 2, 7, 1]⟩,.terminal⟩,⟨⟨8594943272875776,[0, 9, 6, 7, 10, 1, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨986593391508736,[0, 9, 2, 1, 5]⟩,.terminal⟩,⟨⟨516219452682752,[9, 2, 10, 1, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨21248894375053312,[9, 2, 10, 1, 3, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(10611356628042660,14148475504056880),(13598483966856391,16318180760227669),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,686,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR14LL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done .done) .done)

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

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

theorem source_R14 : hybridView.lookup (625,892,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 10, 11, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

theorem exactR15LRR : native3View.lookup (625,892,0,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,892,0,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 5 true (.side 3 true) .terminal .terminal))⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(5439393586742556,8159090380113834),(-6458161865649292,-4305441243766195)]

theorem exactR15RRR : native3View.lookup (625,892,1,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,892,1,0),boxR15RRR,exactR15RRR,hit⟩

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

theorem source_R15 : hybridView.lookup (625,892,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B000
