import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0625B118
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (625,5571,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RLL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RLL : native3View.lookup (625,5571,1,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5571,1,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RLR : native3View.lookup (625,5571,2,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5571,2,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR01RRL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

theorem exactR01RRL : native3View.lookup (625,5571,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5571,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

theorem exactR01RRR : native3View.lookup (625,5571,4,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5571,4,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (625,5571,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RLL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 7 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR02RRL : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,0)]

theorem exactR02RRL : native3View.lookup (625,5571,5,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5571,5,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4843621399236970),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (625,5571,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03L : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03LL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR03RL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR03RLL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR03RLL : native3View.lookup (625,5573,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5573,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR03RLR : native3View.lookup (625,5573,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5573,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 8 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR03RRL : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR03RRL : native3View.lookup (625,5573,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5573,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(56593902016227524,58951981266903670),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR03RRR : native3View.lookup (625,5573,3,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5573,3,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (625,5573,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04L : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04LL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04LRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,3) .done .done))

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR04RL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR04RLL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

theorem exactR04RLR : native3View.lookup (625,5574,0,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5574,0,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR04RRL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR04RRL : native3View.lookup (625,5574,1,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5574,1,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

theorem exactR04RRR : native3View.lookup (625,5574,2,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5574,2,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (625,5574,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05L : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 11, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal (.cut 3 6 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 2 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (1,1) (.branch (0,1) .done .done) .done)) .done) .done) .done)

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(58951981266903670,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (625,5574,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR06L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR06LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR06LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

theorem exactR06LLL : native3View.lookup (625,5575,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5575,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 8 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06LRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06LRL : native3View.lookup (625,5575,1,0) = some boxR06LRL := by native_decide

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5575,1,0),boxR06LRL,exactR06LRL,hit⟩

def boxR06LRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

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

def boxR06R : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR06RL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,0)]

def boxR06RLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-2152720621883098,-1076360310941549)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,0)]

def boxR06RRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]

theorem exactR06RRL : native3View.lookup (625,5575,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5575,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-1076360310941549,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (625,5575,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR07RL : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 1, 3, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,11558711371827932),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 3, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (625,5576,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR08L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR08LRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,1359848396685639),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LRL : native3View.lookup (625,5577,0,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5577,0,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(1359848396685639,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (625,5577,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5577,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (625,5577,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(0,2719696793371278),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (625,5577,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (625,5577,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR11L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (2,0) (.branch (0,3) .done (.branch (0,1) (.branch (1,3) .done .done) .done)) .done) .done))

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def boxR11LRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,4079545190056917),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRL : native3View.lookup (625,5577,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5577,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR11LRR : native3View.lookup (625,5577,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5577,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 5 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (625,5577,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (625,5577,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR13L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(11558711371827932,12238635570170752),(-4843621399236970,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨70293012358443264,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨1764581679484672,[0, 2, 1, 3, 5]⟩,.terminal⟩] (.branch (0,1) (.branch (0,0) .done .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (625,5577,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LLL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LLL : native3View.lookup (625,5579,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5579,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,3537118876014220),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨11799018031155968,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35017568028384256,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18630701731945216,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6610306246442496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def boxR14LRL : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

theorem exactR14LRL : native3View.lookup (625,5579,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(625,5579,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨11799018031155968,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35017568028384256,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18630701731945216,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6610306246442496,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨11799018031155968,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35017568028384256,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18630701731945216,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6610306246442496,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (625,5579,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(56593902016227524,61310060517579817),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(61310060517579817,66026219018932111),(311266461089251372,314803579965265592),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-8072702332061615,-7534522176590841),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨11799018031155968,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨35017568028384256,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨18630701731945216,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨6610306246442496,[0, 2, 7, 1, 5]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 0 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (625,5579,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0625B118
