import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0655B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 12, 1, 8, 5, 4, 10]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 5, 10]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (655,2356,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 4, 5, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (655,2356,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR02LRL : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR02LRL : native3View.lookup (655,2517,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2517,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR02LRR : native3View.lookup (655,2517,1,0) = some boxR02LRR := by native_decide

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2517,1,0),boxR02LRR,exactR02LRR,hit⟩

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 6 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨61599187581461760,[1, 4, 10, 11, 2, 12]⟩,.terminal⟩,⟨⟨10458406456466176,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (655,2517,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-16318180760227671,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨61599187581461760,[1, 4, 10, 11, 2, 12]⟩,.terminal⟩,⟨⟨10458406456466176,[2, 12, 1, 4, 11]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (655,2517,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR04L : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(318340698841279812,325414936593308252),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 4, 5]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (655,2522,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR05L : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR05LL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR05LRL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR05LRL : native3View.lookup (655,2522,0,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2522,0,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(318340698841279812,325414936593308252),(219301370312881648,222838489188895868),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (655,2522,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06L : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06LL : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06LLL : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06LLL : native3View.lookup (655,2577,0,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2577,0,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨57906612504913408,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨2160850032440320,[2, 12, 1, 4, 5]⟩,.terminal⟩,⟨⟨7930604557019648,[0, 2, 12, 1, 5]⟩,.terminal⟩,⟨⟨4059526943554560,[12, 1, 8, 5, 11, 2]⟩,.terminal⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RL : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RLL : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

theorem exactR06RLL : native3View.lookup (655,2577,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2577,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨57906612504913408,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨2160850032440320,[2, 12, 1, 4, 5]⟩,.terminal⟩,⟨⟨7930604557019648,[0, 2, 12, 1, 5]⟩,.terminal⟩,⟨⟨4059526943554560,[12, 1, 8, 5, 11, 2]⟩,.terminal⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def boxR06RRL : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 5, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(13992684042240130,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,3229080932824645)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨57906612504913408,[2, 12, 1, 4, 11]⟩,.terminal⟩,⟨⟨2160850032440320,[2, 12, 1, 4, 5]⟩,.terminal⟩,⟨⟨7930604557019648,[0, 2, 12, 1, 5]⟩,.terminal⟩,⟨⟨4059526943554560,[12, 1, 8, 5, 11, 2]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (655,2577,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 12, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 12, 1, 4, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (655,2621,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR08L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR08RL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR08RLL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR08RLR : native3View.lookup (655,2687,0,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2687,0,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,4716158501352293),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (655,2687,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 4, 5, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR09RLL : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

theorem exactR09RLL : native3View.lookup (655,2687,1,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2687,1,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,224607048626902978),(-13598483966856393,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4, 5, 11]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 3 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,4716158501352293),(318340698841279812,325414936593308252),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (655,2687,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 12, 1, 8, 4, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (655,2687,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 4, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(3229080932824645,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (655,2687,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 12, 1, 8, 4]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 12, 1, 8, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (655,2702,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 8, 4, 5, 11]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (655,2702,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 8, 4, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (655,2702,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-24477271140341506,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,9432317002704587),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-24477271140341506,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-24477271140341506,-21757574346970227),(0,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (655,2752,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0655B002
