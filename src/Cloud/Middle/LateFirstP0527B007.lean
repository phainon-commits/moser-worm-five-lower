import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-17678029156913310,-16998104958570491),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,4716158501352293),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨47493248214606848,[8, 5, 0, 2, 7, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24564345823321088,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,2656,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LLLL : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-12238635570170754),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LLLLL : Box := [(4716158501352293,7074237752028440),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-12238635570170754),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLLL : EfficientHigh.check ruleR01LLLLL boxR01LLLLL = true := by decide +kernel

theorem areaR01LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLL boxR01LLLLL).symm.trans geometryR01LLLLL) hit

def boxR01LLLLR : Box := [(7074237752028440,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-12238635570170754),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LLLLR : EfficientHigh.check ruleR01LLLLR boxR01LLLLR = true := by decide +kernel

theorem areaR01LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLLR boxR01LLLLR).symm.trans geometryR01LLLLR) hit

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLL 0 hit with left | right
  · exact areaR01LLLLL p w left
  · exact areaR01LLLLR p w right

def boxR01LLLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-12238635570170754,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01LLLRL : Box := [(4716158501352293,7074237752028440),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-12238635570170754,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LLLRL : EfficientHigh.check ruleR01LLLRL boxR01LLLRL = true := by decide +kernel

theorem areaR01LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLRL boxR01LLLRL).symm.trans geometryR01LLLRL) hit

def boxR01LLLRR : Box := [(7074237752028440,9432317002704587),(314803579965265592,315687859684269147),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-12238635570170754,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 5]⟩,.terminal⟩] .done

theorem geometryR01LLLRR : EfficientHigh.check ruleR01LLLRR boxR01LLLRR = true := by decide +kernel

theorem areaR01LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLRR boxR01LLLRR).symm.trans geometryR01LLLRR) hit

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLLR 0 hit with left | right
  · exact areaR01LLLRL p w left
  · exact areaR01LLLRR p w right

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 5 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(315687859684269147,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,11301783264886259),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 1 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(11301783264886259,11839963420357033),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(11839963420357033,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,16737071009920536),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (527,2662,10,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-5439393586742557,-2719696793371279),(461502228503134,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨39999448939309568,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨16642467846188032,[2, 0, 7, 1, 5]⟩,.terminal⟩,⟨⟨15415677252430336,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (527,2670,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-21757574346970227,-19037877553598949),(12916323731298582,13383463025383305),(-13598483966856393,-10878787173485114),(15069044353181679,17030235890111965),(-2719696793371279,0),(400741824058472,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨39999448939309568,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨16642467846188032,[2, 0, 7, 1, 5]⟩,.terminal⟩,⟨⟨15415677252430336,[2, 0, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,2670,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(0,7074237752028440),(-19037877553598949,-16814808183520532),(12916323731298582,13992684042240130),(-15849904397309030,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-307378240615410),(4305441243766194,5744982637298006)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 5, 2]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (527,2670,13,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(311266461089251372,314803579965265592),(0,7074237752028440),(-16318180760227671,-13598483966856393),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(9922000675241983,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨60914066102034432,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨3041097558192896,[0, 2, 3, 1, 5]⟩,.terminal⟩,⟨⟨8102430377700608,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (527,2713,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(6458161865649291,7534522176590839),(-16318180760227671,-13598483966856393),(12916323731298582,15261582965026964),(-5439393586742557,0),(0,4278246707776281)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨63017675218795008,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨779359467884800,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨8260559351248128,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,2715,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07LL : Box := [(4716158501352293,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12647233653563194,12781778692430888),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨24369340087082240,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨47688253950845696,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(4716158501352293,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(7074237752028440,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-16318180760227671,-15978218661056262),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12781778692430888,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨24369340087082240,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨47688253950845696,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,9432317002704587),(312592880667756704,313035020527258482),(7074237752028440,10611356628042660),(-15978218661056262,-15638256561884852),(9687242798473936,10431350587338183),(-11898673470999344,-11558711371827934),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨24369340087082240,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨47688253950845696,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,2734,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,9367622693207423),(-10878787173485114,-9518938776799475),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,3756255011382067)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨39814648675631360,[1, 8, 5, 0, 2, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16382044870195456,[7, 1, 8, 4, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15860900492101120,[0, 7, 1, 4, 5]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (527,2871,7,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(247913431711550,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (527,2887,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,7074237752028440),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LL : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10225422953944710),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨52810757198556672,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246836839371264,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR10LLRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10LLRLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR10LLRLLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10LLRLLL : FullHigh.Rule := .corner [⟨⟨52810757198556672,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246836839371264,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLRLLL : EfficientHigh.check ruleR10LLRLLL boxR10LLRLLL = true := by decide +kernel

theorem areaR10LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLLL boxR10LLRLLL).symm.trans geometryR10LLRLLL) hit

def boxR10LLRLLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10LLRLLR : FullHigh.Rule := .corner [⟨⟨51436589603704576,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨20621004434223360,[0, 2, 7, 1, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR10LLRLLR : EfficientHigh.check ruleR10LLRLLR boxR10LLRLLR = true := by decide +kernel

theorem areaR10LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLLR boxR10LLRLLR).symm.trans geometryR10LLRLLR) hit

theorem areaR10LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRLL 3 hit with left | right
  · exact areaR10LLRLLL p w left
  · exact areaR10LLRLLR p w right

def boxR10LLRLR : Box := [(4716158501352293,5895198126690366),(312150740808254927,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR10LLRLR : FullHigh.Rule := .corner [⟨⟨52810757198556672,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246836839371264,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LLRLR : EfficientHigh.check ruleR10LLRLR boxR10LLRLR = true := by decide +kernel

theorem areaR10LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRLR boxR10LLRLR).symm.trans geometryR10LLRLR) hit

theorem areaR10LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLRL 1 hit with left | right
  · exact areaR10LLRLL p w left
  · exact areaR10LLRLR p w right

def boxR10LLRR : Box := [(4716158501352293,5895198126690366),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(10225422953944710,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR10LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLRR : EfficientHigh.check ruleR10LLRR boxR10LLRR = true := by decide +kernel

theorem areaR10LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRR boxR10LLRR).symm.trans geometryR10LLRR) hit

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLR 7 hit with left | right
  · exact areaR10LLRL p w left
  · exact areaR10LLRR p w right

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(5895198126690366,7074237752028440),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨52810757198556672,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246836839371264,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 0 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,7074237752028440),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨52810757198556672,[0, 2, 7, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19246836839371264,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (527,2887,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11L : Box := [(0,2358079250676146),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LL : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR11LLL : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit

def boxR11LLR : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨38471896921780992,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12144436425592832,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21441260690554112,[0, 7, 1, 8, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,0) (.branch (1,3) (.branch (1,1) .done .done) .done) .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10538825074313705,-10198862975142295),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨38471896921780992,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12144436425592832,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21441260690554112,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (527,2918,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR12L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR12LLL : Box := [(0,2358079250676146),(313035020527258482,313919300246262037),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12LLL : EfficientHigh.check ruleR12LLL boxR12LLL = true := by decide +kernel

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLL boxR12LLL).symm.trans geometryR12LLL) hit

def boxR12LLR : Box := [(0,2358079250676146),(313919300246262037,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨38471896921780992,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12144436425592832,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21441260690554112,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11032693187150872,11301783264886259),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨38471896921780992,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12144436425592832,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21441260690554112,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 4 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨38471896921780992,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12144436425592832,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21441260690554112,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (527,2918,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16381284477630445),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,2918,10,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(15069044353181679,16430664105672757),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,2918,14,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11301783264886259),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR15LLLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLLLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLLLLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLLLLLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLLLLL : EfficientHigh.check ruleR15LLLLLLL boxR15LLLLLLL = true := by decide +kernel

theorem areaR15LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLLL boxR15LLLLLLL).symm.trans geometryR15LLLLLLL) hit

def boxR15LLLLLLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLLLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LLLLLLR : EfficientHigh.check ruleR15LLLLLLR boxR15LLLLLLR = true := by decide +kernel

theorem areaR15LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLLR boxR15LLLLLLR).symm.trans geometryR15LLLLLLR) hit

theorem areaR15LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLLLL 6 hit with left | right
  · exact areaR15LLLLLLL p w left
  · exact areaR15LLLLLLR p w right

def boxR15LLLLLR : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR15LLLLLRL : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLLLRL : EfficientHigh.check ruleR15LLLLLRL boxR15LLLLLRL = true := by decide +kernel

theorem areaR15LLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLRL boxR15LLLLLRL).symm.trans geometryR15LLLLLRL) hit

def boxR15LLLLLRR : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(13992684042240130,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15LLLLLRR : EfficientHigh.check ruleR15LLLLLRR boxR15LLLLLRR = true := by decide +kernel

theorem areaR15LLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLLRR boxR15LLLLLRR).symm.trans geometryR15LLLLLRR) hit

theorem areaR15LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLLLR 6 hit with left | right
  · exact areaR15LLLLLRL p w left
  · exact areaR15LLLLLRR p w right

theorem areaR15LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLLL 1 hit with left | right
  · exact areaR15LLLLLL p w left
  · exact areaR15LLLLLR p w right

def boxR15LLLLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10538825074313705,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR15LLLLR : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LLLLR : EfficientHigh.check ruleR15LLLLR boxR15LLLLR = true := by decide +kernel

theorem areaR15LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLLR boxR15LLLLR).symm.trans geometryR15LLLLR) hit

theorem areaR15LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLL 5 hit with left | right
  · exact areaR15LLLLL p w left
  · exact areaR15LLLLR p w right

def boxR15LLLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LLLRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LLLRLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LLLRLLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,13992684042240130),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LLLRLLL : EfficientHigh.check ruleR15LLLRLLL boxR15LLLRLLL = true := by decide +kernel

theorem areaR15LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLLL boxR15LLLRLLL).symm.trans geometryR15LLLRLLL) hit

def boxR15LLLRLLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(13992684042240130,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR15LLLRLLR : EfficientHigh.check ruleR15LLLRLLR boxR15LLLRLLR = true := by decide +kernel

theorem areaR15LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLLR boxR15LLLRLLR).symm.trans geometryR15LLLRLLR) hit

theorem areaR15LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLRLL 6 hit with left | right
  · exact areaR15LLLRLLL p w left
  · exact areaR15LLLRLLR p w right

def boxR15LLLRLR : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR15LLLRLRL : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(12916323731298582,13992684042240130),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR15LLLRLRL : EfficientHigh.check ruleR15LLLRLRL boxR15LLLRLRL = true := by decide +kernel

theorem areaR15LLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLRL boxR15LLLRLRL).symm.trans geometryR15LLLRLRL) hit

def boxR15LLLRLRR : Box := [(2358079250676146,4716158501352293),(313477160386760259,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10538825074313705),(13992684042240130,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LLLRLRR : EfficientHigh.check ruleR15LLLRLRR boxR15LLLRLRR = true := by decide +kernel

theorem areaR15LLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRLRR boxR15LLLRLRR).symm.trans geometryR15LLLRLRR) hit

theorem areaR15LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLRLR 6 hit with left | right
  · exact areaR15LLLRLRL p w left
  · exact areaR15LLLRLRR p w right

theorem areaR15LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLRL 1 hit with left | right
  · exact areaR15LLLRLL p w left
  · exact areaR15LLLRLR p w right

def boxR15LLLRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,313919300246262037),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10538825074313705,-10198862975142295),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR15LLLRR : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LLLRR : EfficientHigh.check ruleR15LLLRR boxR15LLLRR = true := by decide +kernel

theorem areaR15LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLLRR boxR15LLLRR).symm.trans geometryR15LLLRR) hit

theorem areaR15LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLLR 5 hit with left | right
  · exact areaR15LLLRL p w left
  · exact areaR15LLLRR p w right

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LLL 7 hit with left | right
  · exact areaR15LLLL p w left
  · exact areaR15LLLR p w right

def boxR15LLR : Box := [(2358079250676146,4716158501352293),(313919300246262037,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(10763603109415485,11032693187150872),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(11032693187150872,11301783264886259),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(11301783264886259,11839963420357033),(-10878787173485114,-10198862975142295),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨38217317910881280,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨12030858903182848,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨21809417223863808,[0, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (527,2919,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B007
